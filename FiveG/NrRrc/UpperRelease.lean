import FiveG.NrRrc.Reading

/-! The release of the RRC connection that upper layers ask for (38.331 5.3.9), and what the UE releases when lower layers ask it to release PUCCH or SRS resources (5.3.12).

Upper layers ask for the release with `askedByUpper releaseRequest`, and with `upperBarringDetail` as detail when they indicate that the PCell is to be barred. The UE then initiates the procedure (`upperInitiation`). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)

/-! ## Release requested by upper layers (5.3.9) -/

def upperBarringDetail := "with barring of the PCell"
def upperInitiation := initiates "RRC connection release requested by upper layers"
def upperTreatsBarred := carriesOut "treating the PCell used before entering RRC_IDLE as barred, as 38.304 says"
/-- Fact: the UE would release the connection to save power. -/
def upperForPowerSaving := fact "releasing the RRC connection to save power"
/-- The cause is a request of upper layers to release the RRC connection, with or without barring. -/
def upperAsked {l : List Act} (x : RrcDeed l) : Bool := x.cause.verb == (askedByUpper "").verb && x.cause.name == releaseRequest

/-- When upper layers ask for the release of the RRC connection, and the UE does not seek to save power by it, it initiates the procedure. -/
abbrev upperInitiatesOnRequest : Rule (RrcDeed [upperInitiation]) where
  sources := [⟨"38.331", "5.3.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := upperAsked x = true ∧ x.isNot upperForPowerSaving
  demands x := x.done = true
  respected := upon (askedByUpper releaseRequest) upperInitiation
  broken := upon (askedByUpper releaseRequest) upperInitiation (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperInitiatesOnRequest.watch : Watch upperInitiatesOnRequest where read := rrcDeeds [upperInitiation]

/-- The UE initiates this procedure only on a request of upper layers. -/
abbrev upperOnlyOnRequest : Rule (RrcDeed [upperInitiation]) where
  sources := [⟨"38.331", "5.3.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := upperAsked x = false
  demands x := x.done = false
  respected := upon (meetsInRrc "a quiet moment") upperInitiation (done := false)
  broken := upon (meetsInRrc "a quiet moment") upperInitiation
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperOnlyOnRequest.watch : Watch upperOnlyOnRequest where read := rrcDeeds [upperInitiation]

/-- The UE does not initiate this procedure to save power. -/
abbrev upperNotForPowerSaving : Rule (RrcDeed [upperInitiation]) where
  sources := [⟨"38.331", "5.3.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is upperForPowerSaving
  demands x := x.done = false
  respected := upon (askedByUpper releaseRequest) upperInitiation [upperForPowerSaving] (done := false)
  broken := upon (askedByUpper releaseRequest) upperInitiation [upperForPowerSaving]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperNotForPowerSaving.watch : Watch upperNotForPowerSaving where read := rrcDeeds [upperInitiation]

/-- In the procedure, when upper layers indicate that the PCell is to be barred, the UE treats the PCell that it used before entering RRC_IDLE as barred, as 38.304 says. -/
abbrev upperBarsPCell : Rule (RrcDeed [upperTreatsBarred]) where
  sources := [⟨"38.331", "5.3.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := upperAsked x = true ∧ x.cause.value = upperBarringDetail ∧ x.didEarlier upperInitiation
  demands x := x.done = true
  respected := { deed := upperTreatsBarred, cause := askedByUpper releaseRequest upperBarringDetail, earlier := [upperInitiation] }
  broken := { deed := upperTreatsBarred, done := false, cause := askedByUpper releaseRequest upperBarringDetail, earlier := [upperInitiation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperBarsPCell.watch : Watch upperBarsPCell where read := rrcDeeds [upperTreatsBarred]

/-- In the procedure, the UE performs the actions upon going to RRC_IDLE with the release cause 'other'. -/
abbrev upperGoesToIdle : Rule (RrcDeed [goesToIdle causeOther, goesToIdle causeFailure]) where
  sources := [⟨"38.331", "5.3.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := upperAsked x = true ∧ x.didEarlier upperInitiation
  demands x := x.done = true ∧ x.deed = goesToIdle causeOther
  respected := { deed := goesToIdle causeOther, cause := askedByUpper releaseRequest, earlier := [upperInitiation] }
  broken := { deed := goesToIdle causeFailure, cause := askedByUpper releaseRequest, earlier := [upperInitiation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperGoesToIdle.watch : Watch upperGoesToIdle where read := rrcDeeds [goesToIdle causeOther, goesToIdle causeFailure]

/-! ## PUCCH and SRS release requests (5.3.12)

Each release is for all the bandwidth parts of the serving cell that lower layers indicate. -/

def upperCsiResources := releasing "PUCCH-CSI-Resources of CSI-ReportConfig, in all BWPs of the indicated cell"
def upperLtmCsiResources := releasing "PUCCH-CSI-Resources of LTM-CSI-ReportConfig, in all BWPs of the indicated cell"
def upperSrResources := releasing "SchedulingRequestResourceConfig instances of PUCCH-Config, in all BWPs of the indicated cell"
def upperInitiatedReport := releasing "pucch-Resource of the associated CSI-ReportUE-Initiated, in all BWPs of the indicated cell"
def upperSrsResources := releasing "SRS-Resource instances of SRS-Config, in all BWPs of the indicated cell"
def upperAggBw := releasing "SRS-PosResourceSetLinkedForAggBW"
def upperTeg := releasing "ue-TxTEG-RequestUL-TDOA-Config"
def upperPosInactive := releasing "srs-PosRRC-Inactive"
def upperHopping := releasing "srs-PosTx-Hopping"
/-- Fact: the indicated cell is the pucch-Cell of a CSI-ReportUE-Initiated of a CSI-ReportConfig. -/
def upperPucchCell := fact "with the indicated cell as pucch-Cell of a CSI-ReportUE-Initiated"

/-- On a PUCCH release request, the UE releases the PUCCH-CSI-Resources of CSI-ReportConfig and of LTM-CSI-ReportConfig, and the SchedulingRequestResourceConfig instances of PUCCH-Config; and the pucch-Resource of a CSI-ReportUE-Initiated whose pucch-Cell is the indicated cell. -/
abbrev upperReleasesPucch : Rule (RrcDeed [upperCsiResources, upperLtmCsiResources, upperSrResources, upperInitiatedReport]) where
  sources := [⟨"38.331", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (toldByLower pucchReleaseRequest) ∧ (x.deed ≠ upperInitiatedReport ∨ x.is upperPucchCell)
  demands x := x.done = true
  respected := upon (toldByLower pucchReleaseRequest) upperSrResources
  broken := upon (toldByLower pucchReleaseRequest) upperSrResources (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperReleasesPucch.watch : Watch upperReleasesPucch where read := rrcDeeds [upperCsiResources, upperLtmCsiResources, upperSrResources, upperInitiatedReport]

/-- On an SRS release request, the UE releases the SRS-Resource instances of SRS-Config, and ue-TxTEG-RequestUL-TDOA-Config if configured; on one for the positioning SRS of RRC_INACTIVE, srs-PosRRC-Inactive, and srs-PosTx-Hopping if configured; on either, SRS-PosResourceSetLinkedForAggBW if configured. -/
abbrev upperReleasesSrs : Rule (RrcDeed [upperSrsResources, upperTeg, upperPosInactive, upperHopping, upperAggBw]) where
  sources := [⟨"38.331", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (toldByLower srsReleaseRequest) ∧ (x.deed = upperSrsResources ∨ (x.deed = upperTeg ∧ x.is (configuredWith "ue-TxTEG-RequestUL-TDOA-Config")))) ∨
    (x.after (toldByLower posSrsInactiveReleaseRequest) ∧ (x.deed = upperPosInactive ∨ (x.deed = upperHopping ∧ x.is (configuredWith "srs-PosTx-Hopping")))) ∨
    ((x.after (toldByLower srsReleaseRequest) ∨ x.after (toldByLower posSrsInactiveReleaseRequest)) ∧ x.deed = upperAggBw ∧ x.is (configuredWith "SRS-PosResourceSetLinkedForAggBW"))
  demands x := x.done = true
  respected := upon (toldByLower posSrsInactiveReleaseRequest) upperAggBw [configuredWith "SRS-PosResourceSetLinkedForAggBW"]
  broken := upon (toldByLower posSrsInactiveReleaseRequest) upperAggBw [configuredWith "SRS-PosResourceSetLinkedForAggBW"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperReleasesSrs.watch : Watch upperReleasesSrs where read := rrcDeeds [upperSrsResources, upperTeg, upperPosInactive, upperHopping, upperAggBw]

/-! ## Pairs -/

theorem upperInitiatesOnRequest_apart_upperOnlyOnRequest : Apart upperInitiatesOnRequest upperOnlyOnRequest := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k)⟩
theorem upperInitiatesOnRequest_apart_upperNotForPowerSaving : Apart upperInitiatesOnRequest upperNotForPowerSaving := ⟨fun x h k => x.notBoth upperForPowerSaving k h.2⟩
/-- A UE that would release the connection to save power, without a request: it does not. -/
def upperOnlyOnRequest_with_upperNotForPowerSaving : Agree upperOnlyOnRequest upperNotForPowerSaving :=
  ⟨upon (meetsInRrc "a quiet moment") upperInitiation [upperForPowerSaving] (done := false), by decide +kernel⟩

end FiveG.NrRrc
