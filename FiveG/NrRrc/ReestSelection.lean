import FiveG.NrRrc.ReestInitiation

/-! The re-establishment after the UE has selected a suitable NR cell (38.331 5.3.7.3), or a suitable L2 U2N Relay UE (5.3.7.3a), while T311 runs.

How to write it: the cause is `meetsInRrc reestSuitableCell` or `meetsInRrc reestSuitableRelay`, while T311 runs; the facts of the selected cell are said before it. A Remote UE that keeps its relay does the steps of 5.3.7.3a in the turn where it initiated the procedure, after `actsAs "5.3.7.3a"`.
The selection of an inter-RAT cell is in `ReestMessages.lean`, with the other ways the procedure ends in RRC_IDLE. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops)

/-! ## First steps after the selection -/

/-- Facts, said before the cause. -/
def reestRelaySelecting := fact "in the relay selection or reselection procedure"
def reestCellSelecting := fact "in the cell selection procedure"
def reestNewRelay := fact "selecting a new L2 U2N Relay UE"

def reestEssentialSi := carriesOut "acquisition of valid and up to date essential system information as in 5.2.2.2"
def reestStopsRelaySelection : Act := { verb := "stops the procedure", name := "relay selection or reselection" }
def reestStopsCellSelection : Act := { verb := "stops the procedure", name := "cell selection" }
def reestNewRelayLink := informsUpper "trigger of PC5 unicast link establishment with the selected L2 U2N Relay UE"

/-- What the UE does first after the selection, with when it is due: valid and up to date essential system information; the stop of T311; if T390 runs, its stop for all access categories and the actions of 5.3.14.4;
after a cell, the stop of a relay selection or reselection under way; after a relay, the stop of a cell selection under way and, if the relay is a new one, the indication to upper layers to trigger the PC5 unicast link establishment with it. -/
def reestSelectionTable : List (Act × Bool × Bool × Option Act) :=
  [(reestEssentialSi, true, true, none), (stops t311, true, true, none), (stops t390, true, true, some (timerRuns t390)), (alleviationActions, true, true, some (timerRuns t390)),
   (reestStopsRelaySelection, true, false, some reestRelaySelecting), (reestStopsCellSelection, false, true, some reestCellSelecting), (reestNewRelayLink, false, true, some reestNewRelay)]
def reestFirstDeeds : List Act := reestSelectionTable.map (·.1)

/-- The deed is due after this selection. -/
def reestSelectionDue {l : List Act} (x : RrcDeed l) : Bool :=
  reestSelectionTable.any fun (d, cell, relay, f) => x.deed == d && ((cell && reestCellChosen x) || (relay && reestRelayChosen x)) && f.all x.is

/-- After selecting a suitable NR cell, or a suitable relay, while T311 runs, the UE does each deed of `reestSelectionTable` that is due. -/
abbrev reestSelectionSteps : Rule (RrcDeed reestFirstDeeds) where
  sources := [⟨"38.331", "5.3.7.3"⟩, ⟨"38.331", "5.3.7.3a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestSelectionDue x = true
  demands x := x.done = true
  respected := upon (meetsInRrc reestSuitableCell) alleviationActions [timerRuns t311, timerRuns t390]
  broken := upon (meetsInRrc reestSuitableRelay) (stops t311) [remoteUe, timerRuns t311] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestSelectionSteps.watch : Watch reestSelectionSteps where read := rrcDeeds reestFirstDeeds

/-! ## Recovery by conditional reconfiguration or by LTM -/

def reestChoCellId := setsValue "choCellId of VarRLF-Report" "global cell identity of the selected cell, or else its physical cell identity and carrier frequency"
def reestApplyCondReconfig := applying "stored condRRCReconfig of the selected cell"
def reestLtmRecoveryCellId := setsValue "ltm-RecoveryCellId of VarRLF-Report" "global cell identity of the selected cell, or else its physical cell identity and carrier frequency"

/-- When the selected cell serves for conditional reconfiguration (`reestChoCase`) and not also for LTM, the UE applies the stored condRRCReconfig of the cell and acts as 5.3.5.3 says; if it supports RLF-Report for conditional handover, it first sets choCellId in VarRLF-Report to the identity of the cell. -/
abbrev reestChoRecovery : Rule (RrcDeed [reestChoCellId, reestApplyCondReconfig, actsAs "5.3.5.3"]) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestChoCase x = true ∧ reestLtmCase x = false ∧ (x.deed ∈ [reestApplyCondReconfig, actsAs "5.3.5.3"] ∨ (x.deed = reestChoCellId ∧ x.is (supporting "RLF-Report for conditional handover") = true))
  demands x := x.done = true
  respected := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.3") [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", reestChoCandidate]
  broken := upon (meetsInRrc reestSuitableCell) reestApplyCondReconfig [timerRuns t311, reestDueTo reestMobilityFailure, configuredWith "attemptCondReconfig", reestChoCandidate] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestChoRecovery.watch : Watch reestChoRecovery where read := rrcDeeds [reestChoCellId, reestApplyCondReconfig, actsAs "5.3.5.3"]

/-- When the selected cell serves for LTM (`reestLtmCase`) and not also for conditional reconfiguration, the UE performs the LTM cell switch to it as 5.3.5.18.6 says; if it supports RLF-Report for MCG LTM cell switch, it first sets ltm-RecoveryCellId in VarRLF-Report to the identity of the cell. -/
abbrev reestLtmRecovery : Rule (RrcDeed [reestLtmRecoveryCellId, actsAs "5.3.5.18.6"]) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestLtmCase x = true ∧ reestChoCase x = false ∧ (x.deed = actsAs "5.3.5.18.6" ∨ (x.deed = reestLtmRecoveryCellId ∧ x.is (supporting "RLF-Report for MCG LTM cell switch") = true))
  demands x := x.done = true
  respected := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.18.6") [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptLTM-Switch", reestLtmCandidate, reestLtmSameServing]
  broken := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.18.6") [timerRuns t311, reestDueTo reestLtmSync, configuredWith "attemptLTM-Switch", reestLtmCandidate, reestLtmNoIds] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestLtmRecovery.watch : Watch reestLtmRecovery where read := rrcDeeds [reestLtmRecoveryCellId, actsAs "5.3.5.18.6"]

/-- When the cell serves for both, the UE recovers by one of them, which it chooses: the actions of 5.3.5.3 or those of 5.3.5.18.6 (write first the one that it does). -/
abbrev reestEitherRecovery : Rule (RrcDeed [actsAs "5.3.5.3", actsAs "5.3.5.18.6"]) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestChoCase x = true ∧ reestLtmCase x = true ∧ x.deed ∈ [actsAs "5.3.5.3", actsAs "5.3.5.18.6"]
  demands x := x.done = true ∨ x.didEarlier (actsAs "5.3.5.3") = true ∨ x.didEarlier (actsAs "5.3.5.18.6") = true
  respected := reestLater [actsAs "5.3.5.18.6"] (upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.3")
    [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", configuredWith "attemptLTM-Switch", reestChoCandidate, reestLtmCandidate, reestLtmNoIds] (done := false))
  broken := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.3")
    [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", configuredWith "attemptLTM-Switch", reestChoCandidate, reestLtmCandidate, reestLtmNoIds] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestEitherRecovery.watch : Watch reestEitherRecovery where read := rrcDeeds [actsAs "5.3.5.3", actsAs "5.3.5.18.6"]

/-! ## The request, after a cell or a relay -/

/-- What the UE does after a cell that serves neither for conditional reconfiguration nor for LTM, with the fact that each needs: with attemptCondReconfig or attemptLTM-Switch, the suspension of all RBs and of the BH RLC channels of an IAB-MT, except SRB0 and broadcast MRBs (the other releases are in `reestReleasesConfigurations`);
the removal of the entries of the MCG VarConditionalReconfig, the LTM configuration release of 5.3.5.18.7 for the MCG and the SCG, the removal of the measurements of condTriggerConfig reports and of servingSecurityCellSetId, the release of the PC5 RLC entity for SL-RLC0;
the start of T301; the default L1 parameter values except those of SIB1, the default MAC Cell Group configuration, the CCCH configuration, timeAlignmentTimerCommon of SIB1; the transmission of RRCReestablishmentRequest as 5.3.7.4 says. -/
def reestCellTable : List (Act × Option Act) :=
  [(suspending "all RBs and the BH RLC channels of an IAB-MT, except SRB0 and broadcast MRBs", some (configuredWith "attemptCondReconfig")),
   (suspending "all RBs and the BH RLC channels of an IAB-MT, except SRB0 and broadcast MRBs", some (configuredWith "attemptLTM-Switch")),
   (discarding "entries of the MCG VarConditionalReconfig", some (hasInfoIn "MCG VarConditionalReconfig")), (ltmRelease, none),
   (removesCondTriggerMeasurements, some (configuredWith "condTriggerConfig")), (removesSecurityCellSet, some (hasInfoIn "VarServingSecurityCellSetID")),
   (releasing "PC5 RLC entity for SL-RLC0", some (established "PC5 RLC entity for SL-RLC0")), (starts t301, none),
   (defaultL1, none), (defaultMacCellGroup, none), (ccchConfiguration, none), (timeAlignmentCommon, none), (actsAs "5.3.7.4", none)]
def reestCellDeeds : List Act := reestCellTable.map (·.1)

/-- After a cell that serves neither for conditional reconfiguration nor for LTM, the UE does each deed of `reestCellTable` whose fact holds. -/
abbrev reestCellRequestSteps : Rule (RrcDeed reestCellDeeds) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestElseBranch x = true ∧ (reestCellTable.any fun (d, f) => x.deed == d && f.all x.is) = true
  demands x := x.done = true
  respected := upon (meetsInRrc reestSuitableCell) (starts t301) [timerRuns t311]
  broken := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.7.4") [timerRuns t311] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestCellRequestSteps.watch : Watch reestCellRequestSteps where read := rrcDeeds reestCellDeeds

/-- What a Remote UE does after selecting a relay, with the fact that each needs: the start of T301; the release of the RLC entity for SRB0; a SRAP entity if none is established; the configuration of SL-RLC0 of 9.1.1.4; the SDAP and PDCP configuration of 9.1.1.2 for SRB0; the transmission of RRCReestablishmentRequest as 5.3.7.4 says. -/
def reestRelayTable : List (Act × Option Act) :=
  [(starts t301, none), (releasing "RLC entity for SRB0", some (established "RLC entity for SRB0")), (srapIfNone, none), (slRlc0Specified, none), (srb0SdapPdcp, none), (actsAs "5.3.7.4", none)]
def reestRelayDeeds : List Act := reestRelayTable.map (·.1)

/-- After selecting a suitable relay while T311 runs, or keeping its relay as 5.3.7.2 allows, a Remote UE does each deed of `reestRelayTable` whose fact holds, a SRAP entity only where none is established. -/
abbrev reestRelayRequestSteps : Rule (RrcDeed reestRelayDeeds) where
  sources := [⟨"38.331", "5.3.7.3a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestRelayChosen x = true ∧ (reestRelayTable.any fun (d, f) => x.deed == d && f.all x.is) = true ∧ (x.deed = srapIfNone → x.isNot (established "SRAP entity") = true)
  demands x := x.done = true
  respected := upon (meetsInRrc reestSuitableRelay) srapIfNone [remoteUe, timerRuns t311]
  broken := upon (meetsInRrc reestSuitableRelay) (starts t301) [remoteUe, timerRuns t311] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRelayRequestSteps.watch : Watch reestRelayRequestSteps where read := rrcDeeds reestRelayDeeds

end FiveG.NrRrc
