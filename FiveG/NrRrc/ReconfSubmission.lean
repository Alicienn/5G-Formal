import FiveG.NrRrc.ReconfComplete

/-! How the answer to RRCReconfiguration leaves, and what the UE does around it: the activation of the SCG, the Random Access to it, the reports of a successful handover or PSCell change, the bearers after a re-establishment (38.331 5.3.5.3). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact stops)

/-! ## The ways out -/

/-- Deed: RRCReconfigurationComplete leaves this way. -/
def reconfVia (way : String) : Act := { verb := "submits RRCReconfigurationComplete", name := way }
def reconfViaSrb1 := "on SRB1, with the new configuration"
def reconfViaSrb3 := "on SRB3, with the new configuration"
def reconfViaTransfer := "on SRB1, in ULInformationTransferMRDC as 5.7.2a.3"
def reconfViaEutraTransfer := "through the E-UTRA MCG, in ULInformationTransferMRDC as 36.331 5.6.2a"
def reconfViaEutraResume := "through E-UTRA, in RRCConnectionResumeComplete as 36.331 5.3.3.4a"
def reconfViaEutra := "through E-UTRA, in RRCConnectionReconfigurationComplete as 36.331 5.3.5.3"
def reconfVias : List Act := [reconfViaSrb1, reconfViaSrb3, reconfViaTransfer, reconfViaEutraTransfer, reconfViaEutraResume, reconfViaEutra].map reconfVia
/-- The UE has nr-SecondaryCellGroupConfig of E-UTRA, if only by the message that brings this one. -/
def reconfEutraMaster {l : List Act} (x : RrcDeed l) : Bool := reconfInEnDc x || [reconfEutraResume, reconfEutraMobility, reconfEutraInTransfer].contains (reconfWay x) || (reconfWay x == reconfEutraSrb1 && x.message.has "secondaryCellGroup")
/-- The way out that the text names, if it names one. An answer to a message in nr-SCG that names none only goes into nr-SCG-Response; the answer to a sidelink configuration alone in an E-UTRA message is not built. -/
def reconfWayOut {l : List Act} (x : RrcDeed l) : Option String :=
  let way := reconfWay x
  if reconfEutraWays.contains way then
    if !reconfEutraMaster x then none else if x.is reconfByCond && x.is reconfFromScg then some reconfViaEutraTransfer else if way == reconfEutraResume then some reconfViaEutraResume else some reconfViaEutra
  else if way == reconfEutraInTransfer then some reconfViaEutra
  else if way == reconfSrb3 then some reconfViaSrb3
  else if way == reconfScgOnSrb1 || way == reconfScgInResume then (if (x.is reconfByCond || x.is reconfByLtm) && x.is reconfFromScg then some reconfViaTransfer else none)
  else if way == reconfScgInTransfer then none
  else some reconfViaSrb1

/-- A UE that carries out an RRCReconfiguration answers it with RRCReconfigurationComplete, whether this one leaves by itself or in another message. -/
abbrev reconfSubmitsComplete : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.submits rrcReconfigurationComplete ∧ (reconfWayOut x).isSome
  demands x := x.done = true
  respected := reconfRich
  broken := reconfAt [("measConfig", present)] (submitsNamed rrcReconfigurationComplete) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSubmitsComplete.watch : Watch reconfSubmitsComplete where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- The UE submits RRCReconfigurationComplete by the way that fits how the message came, and by no other.
    With an SCG of NR beside an E-UTRA MCG: for a message in an E-UTRA one on SRB1 or in MobilityFromNRCommand, through E-UTRA, in ULInformationTransferMRDC if the message is applied because of a CPC that nr-SecondaryCellGroupConfig configured, else in RRCConnectionResumeComplete if it came in RRCConnectionResume, else in RRCConnectionReconfigurationComplete; in this last one too for a message of nr-SecondaryCellGroupConfig that came on SRB3 in a DLInformationTransferMRDC.
    On SRB3, for a message on SRB3 that is in no DLInformationTransferMRDC. On SRB1 in ULInformationTransferMRDC, for a message of nr-SCG applied because of a CPC, a subsequent CPAC or an LTM cell switch that nr-SCG configured. On SRB1 as such, for a message on SRB1 in no other, for one on SRB3 in a DLInformationTransferMRDC but not in nr-SCG, and for one from another RAT. On SRB1 and SRB3 as such, with the new configuration. -/
abbrev reconfSubmitsByWay : Rule (RrcDeed reconfVias) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := x.done = (reconfWayOut x == some x.deed.name)
  respected := reconfAt [("measConfig", present)] (reconfVia reconfViaSrb3) [generalNrScg] (way := reconfSrb3)
  broken := reconfAt [("measConfig", present)] (reconfVia reconfViaSrb3) [generalNrScg] (way := reconfInTransfer)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSubmitsByWay.watch : Watch reconfSubmitsByWay where read := rrcDeeds reconfVias

/-! ## The secondary cell group -/

/-- Facts: the SCG was deactivated before the message; bfd-and-RLM was then configured to true; lower layers say that the activation of the SCG needs a Random Access; that the one of an LTM cell switch is to be skipped. -/
def reconfScgDeactivated := fact "with a deactivated SCG"
def reconfBfdAndRlm := configuredWith "bfd-and-RLM" "true"
def reconfNeedsAccess := fact "told by lower layers that a Random Access is needed for the activation of the SCG"
def reconfSkipsAccess := fact "told by lower layers to skip the Random Access of the LTM cell switch"
def reconfStartsAccess := initiates "Random Access on the PSCell, as 38.321"
def reconfWayIn (l : List String) : SiCase := fun x => l.contains (reconfWay x)
/-- The ways on which the text has the UE activate the SCG; those on which it only has the Random Access done after a sync; all those of the SCG in another message. -/
def reconfActivatingWays : List String := reconfEutraWays ++ [reconfScgOnSrb1, reconfScgInResume]
def reconfTransferWays : List String := [reconfEutraInTransfer, reconfScgInTransfer]
def reconfScgWayIn : SiCase := fun x => (reconfWayIn reconfScgWays x || reconfWayIn [reconfEutraInTransfer] x || (reconfWayIn reconfEutraWays x && reconfEutraMaster x))
/-- A message of the MCG that leaves the SCG as it is: it has no mrdc-SecondaryCellGroupConfig. -/
def reconfMcgWayIn : SiCase := fun x => !x.message.has "mrdc-SecondaryCellGroupConfig" && reconfWayIn [reconfSrb1, reconfInTransfer, reconfOtherRat] x && reconfInNrDc x
def reconfWakesScg : SiCase := fun x => reconfScgWayIn x && reconfWayIn reconfActivatingWays x && !reconfScgOff x
def reconfScgCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.13a", reconfWakesScg), (actsAs "5.3.5.13b", fun x => (reconfScgWayIn x || reconfMcgWayIn x) && reconfScgOff x), (actsAs "5.3.5.13b1", fun x => reconfMcgWayIn x && reconfWay x != reconfInTransfer && !reconfScgOff x),
   (reconfStartsAccess, fun x => reconfScgWayIn x && !reconfScgOff x && if reconfSyncs x.message "SCG" then !(x.is reconfByLtm && x.is reconfSkipsAccess && reconfWayIn [reconfScgOnSrb1, reconfScgInResume] x)
     else reconfWakesScg x && x.is reconfScgDeactivated && (x.isNot reconfBfdAndRlm || x.is reconfNeedsAccess))]

/-- For an RRCReconfiguration of an SCG of NR in another message, of E-UTRA or of NR: when that message has no scg-State, the UE activates the SCG as in 5.3.5.13a, unless it came in a DLInformationTransferMRDC; when it has scg-State, the UE deactivates the SCG as in 5.3.5.13b.
    Without scg-State, it initiates the Random Access on the PSCell if spCellConfig of the SCG has reconfigurationWithSync, except, for nr-SCG on SRB1, in an LTM cell switch whose Random Access lower layers say to skip; without that field, in the cases where it activates an SCG that was deactivated, if bfd-and-RLM was not true before the message or if lower layers say that a Random Access is needed. In no other case does RRC initiate it, nor with scg-State.
    In NR-DC, for a message of the MCG without mrdc-SecondaryCellGroupConfig: with scg-State the UE deactivates the SCG as in 5.3.5.13b; without it, it activates the SCG without SN message as in 5.3.5.13b1, unless the message came in a DLInformationTransferMRDC. -/
abbrev reconfActivatesScg : Rule (RrcDeed (reconfScgCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfWay x ≠ reconfSrb3 ∧ siInCases x reconfScgCases ∧ (x.deed ≠ actsAs "5.3.5.13a" ∨ (reconfTransferWays.contains (reconfWay x) && !reconfScgOff x) = false)
  demands x := x.done = siDue x reconfScgCases
  respected := reconfAt [("secondaryCellGroup", present), (generalWithSync, present)] reconfStartsAccess [asSecurityOn] (way := reconfScgOnSrb1)
  broken := reconfAt [("secondaryCellGroup", present)] reconfStartsAccess [asSecurityOn, reconfScgDeactivated, reconfBfdAndRlm] (way := reconfScgOnSrb1)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfActivatesScg.watch : Watch reconfActivatesScg where read := rrcDeeds (reconfScgCases.map (·.1))

/-! ## Reports of a successful handover or PSCell change -/

/-- Facts: the UE has the successPSCell-Config, or successHO-Config, that this source node gave it, or the thresholdPercentageT304 of the target PCell; the last RRCReconfiguration came while T316 ran. -/
def reconfPsCellConfigOf (source : String) : Act := configuredWith "successPSCell-Config" source
def reconfHoConfig := configuredWith "successHO-Config" "source PCell"
def reconfT304Threshold := configuredWith "thresholdPercentageT304" "target PCell"
def reconfDuringT316 := fact "having received the RRCReconfiguration while T316 ran"
def reconfDropsPsCellConfig (source : String) : Act := { releasing "successPSCell-Config" with value := source }
def reconfDropsHoConfig : Act := { releasing "successHO-Config" with value := "source PCell" }
def reconfDropsT304Threshold : Act := { releasing "thresholdPercentageT304" with value := "target PCell" }
def reconfAround : SiCase := fun x => [reconfSrb1, reconfOtherRat].contains (reconfWay x)
/-- The bearers and channels that come back, each with the kind of UE that it is for. -/
def reconfResumed : List (String × SiCase) :=
  ["SRB2", "SRB4", "SRB6", "all suspended DRBs", "all suspended multicast MRBs"].map (fun b => (b, siAlways)) ++ [("all suspended BH RLC channels", siAll [iabMt]), ("all suspended Uu Relay RLC channels", siAll [relayUe])]
def reconfFirstAfterReest := fact "receiving the first RRCReconfiguration since a successful RRC re-establishment"
def reconfAroundCases : List (Act × SiCase) :=
  [(reconfDropsPsCellConfig "source PCell", fun x => reconfHasSync x && x.is (reconfPsCellConfigOf "source PCell")),
   (reconfDropsPsCellConfig "source PSCell", fun x => reconfWayIn reconfScgWays x && reconfScgOff x && reconfSyncs x.message "SCG" && x.is (reconfPsCellConfigOf "source PSCell")),
   (reconfDropsHoConfig, fun x => reconfHasSync x && x.is reconfHoConfig && x.runs t316), (reconfDropsT304Threshold, fun x => reconfHasSync x && x.is reconfHoConfig && x.runs t316 && x.is reconfT304Threshold),
   (tellsLower "TA report initiation", fun x => reconfAround x && reconfHasSync x && reestTaReport x)] ++
  reconfResumed.map fun (b, c) => (resuming b, fun x => reconfAround x && x.is reconfFirstAfterReest && x.is (resumeSuspended b) && c x)

/-- On RRCReconfiguration, each in its case. With a sync of the MCG, the UE releases the successPSCell-Config of the source PCell, if it has it, and, if the message comes while T316 runs and the UE has the successHO-Config of the source PCell, this one and the thresholdPercentageT304 of the target PCell. With a sync of the SCG in a message of nr-SCG whose outer message has scg-State, it releases the successPSCell-Config of the source PSCell, if it has it.
    For a message on SRB1 in no other, or from another RAT: with a sync of the MCG, a UE that supports TA reporting, with ta-Report or ta-ReportATG enabled, indicates the initiation of a TA report to lower layers, and not without these conditions; if it is the first RRCReconfiguration since a successful re-establishment, it resumes SRB2, SRB4, SRB6, the DRBs, the multicast MRBs, as IAB-MT the BH RLC channels, and as L2 U2N Relay UE in single hop or L2 Last U2N Relay UE the Uu Relay RLC channels, where they are suspended. -/
abbrev reconfStepsAround : Rule (RrcDeed (reconfAroundCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfJudged x reconfAroundCases (reconfAroundCases.map (·.1) |>.filter (· != tellsLower "TA report initiation"))
  demands x := x.done = siDue x reconfAroundCases
  respected := reconfAt [] (resuming "SRB2") [reconfFirstAfterReest, resumeSuspended "SRB2"]
  broken := reconfAt [("masterCellGroup", present)] (tellsLower "TA report initiation") [configuredWith "ta-Report" "enabled", supporting "TA reporting"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStepsAround.watch : Watch reconfStepsAround where read := rrcDeeds (reconfAroundCases.map (·.1))

def reconfReportsHo := actsAs "5.7.10.6"
def reconfReportsPsCell := actsAs "5.7.10.7"
/-- Fact, on the completion of the sync of the SCG: the RRCReconfiguration that asked for it came on SRB3, in no DLInformationTransferMRDC. -/
def reconfSyncOnSrb3 := fact "with the sync of the SCG asked for by an RRCReconfiguration on SRB3, in no DLInformationTransferMRDC"
/-- The stored message is applied after a cell selection made while T311 ran. -/
def reconfAfterT311 {l : List Act} (x : RrcDeed l) : Bool := (x.is reconfByCond && x.is reconfCondAfterT311) || (x.is reconfByLtm && x.is reconfLtmAfterT311)
/-- Once the Random Access of a sync of the MCG succeeds, or its LTM cell switch, a UE with the successHO-Config of the source PCell determines the successful handover report as 5.7.10.6 says, if the message did not come while T316 ran; not without that configuration, nor if the message came while T316 ran and was applied upon a cell selection made while T311 ran. The text can be read in two ways for a message that came while T316 ran but was not applied upon such a selection: the rule leaves it open. -/
abbrev reconfReportsHandover : Rule (RrcDeed [reconfReportsHo]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (reconfAccessDone "MCG") ∨ x.after (reconfSwitchDone "MCG")) ∧ (x.isNot reconfHoConfig ∨ x.isNot reconfDuringT316 ∨ reconfAfterT311 x = true)
  demands x := x.done = (x.is reconfHoConfig && x.isNot reconfDuringT316)
  respected := reconfDoneAt (reconfAccessDone "MCG") [(generalWithSync, present)] reconfReportsHo [reconfHoConfig]
  broken := reconfDoneAt (reconfAccessDone "MCG") [(generalWithSync, present)] reconfReportsHo [reconfHoConfig] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReportsHandover.watch : Watch reconfReportsHandover where read := rrcDeeds [reconfReportsHo]

/-- Once the Random Access of a sync of the SCG succeeds, a UE in NR-DC that has the successPSCell-Config of the source PSCell, or, unless the message came on SRB3 in no DLInformationTransferMRDC, that of the PCell, determines the report of a successful PSCell change or addition as 5.7.10.7 says; not without such a configuration, nor after the Random Access to the MCG. -/
abbrev reconfReportsPsCellChange : Rule (RrcDeed [reconfReportsPsCell]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (reconfAccessDone "SCG") ∧ reconfInNrDc x) ∨ x.after (reconfAccessDone "MCG")
  demands x := x.done = (x.after (reconfAccessDone "SCG") && (x.is (reconfPsCellConfigOf "source PSCell") || (x.is (reconfPsCellConfigOf "source PCell") && x.isNot reconfSyncOnSrb3)))
  respected := reconfDoneAt (reconfAccessDone "SCG") [] reconfReportsPsCell [generalNrScg, reconfPsCellConfigOf "source PSCell"]
  broken := reconfDoneAt (reconfAccessDone "SCG") [] reconfReportsPsCell [generalNrScg, reconfPsCellConfigOf "source PCell", reconfSyncOnSrb3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReportsPsCellChange.watch : Watch reconfReportsPsCellChange where read := rrcDeeds [reconfReportsPsCell]

/-! ## The indirect path -/

def rrcReconfigurationCompleteSidelink := "RRCReconfigurationCompleteSidelink"
/-- Fact: SRB1 is a split SRB with pdcp-Duplication configured. -/
def reconfSplitSrb1 := configuredWith "split SRB1 with pdcp-Duplication"
/-- After an RRCReconfiguration with sl-IndirectPathAddChange, the UE stops T421: if SRB1 is a split SRB with pdcp-Duplication configured, when the target L2 U2N Relay UE acknowledges RRCReconfigurationComplete on PC5 RLC, and not when it sends RRCReconfigurationCompleteSidelink; otherwise when it sends that message, and not on the acknowledgement. -/
abbrev reconfStopsT421 : Rule (RrcDeed [stops t421]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after reconfAcknowledged ∨ x.got rrcReconfigurationCompleteSidelink) ∧ x.runs t421 ∧ x.pending.has "sl-IndirectPathAddChange"
  demands x := x.done = (x.after reconfAcknowledged == x.is reconfSplitSrb1)
  respected := reconfDoneAt reconfAcknowledged [("sl-IndirectPathAddChange", present)] (stops t421) [timerRuns t421, reconfSplitSrb1]
  broken := reconfDoneAt reconfAcknowledged [("sl-IndirectPathAddChange", present)] (stops t421) [timerRuns t421]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStopsT421.watch : Watch reconfStopsT421 where read := rrcDeeds [stops t421]

/-! ## Before the activation of security -/

theorem reconfNoSyncBefore {l : List Act} (x : RrcDeed l) (h : reconfHeeds x = true) (s : x.message.has generalWithSync = true) (n : x.isNot asSecurityOn = true) : False := by
  simp only [reconfHeeds, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  cases h.2 with
  | inl g => exact Bool.noConfusion (g.symm.trans s)
  | inr g => exact x.notBoth asSecurityOn g n
theorem reconfCompletesHeeds {l : List Act} (x : RrcDeed l) (h : reconfCompletes x = true) : reconfHeeds x = true := by
  simp only [reconfCompletes, Bool.and_eq_true] at h; exact h.1.1
theorem reconfSubmitsComplete_apart_generalSyncNeedsSecurity : Apart reconfSubmitsComplete generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x h.1 k.2.1 k.2.2.1⟩
theorem reconfCompleteTxDc_apart_generalSyncNeedsSecurity : Apart reconfCompleteTxDc generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteScg_apart_generalSyncNeedsSecurity : Apart reconfCompleteScg generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteExecution_apart_generalSyncNeedsSecurity : Apart reconfCompleteExecution generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteLogs_apart_generalSyncNeedsSecurity : Apart reconfCompleteLogs generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h.1) k.2.1 k.2.2.1⟩
theorem reconfCompleteReports_apart_generalSyncNeedsSecurity : Apart reconfCompleteReports generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteLogsOnlyOnSync_apart_generalSyncNeedsSecurity : Apart reconfCompleteLogsOnlyOnSync generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h.1) k.2.1 k.2.2.1⟩
theorem reconfCompleteAppLayer_apart_generalSyncNeedsSecurity : Apart reconfCompleteAppLayer generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteGaps_apart_generalSyncNeedsSecurity : Apart reconfCompleteGaps generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteInterruption_apart_generalSyncNeedsSecurity : Apart reconfCompleteInterruption generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩
theorem reconfCompleteFlightPath_apart_generalSyncNeedsSecurity : Apart reconfCompleteFlightPath generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h.1) k.2.1 k.2.2.1⟩
theorem reconfCompleteLocations_apart_generalSyncNeedsSecurity : Apart reconfCompleteLocations generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h.1) k.2.1 k.2.2.1⟩
theorem reconfCompleteApplicability_apart_generalSyncNeedsSecurity : Apart reconfCompleteApplicability generalSyncNeedsSecurity := ⟨fun x h k => reconfNoSyncBefore x (reconfCompletesHeeds x h) k.2.1 k.2.2.1⟩

/-! ## The subjects -/

/-- A UE gets an NR-DC reconfiguration on SRB1, whose nr-SCG it applies first, then completes the access to the SCG; another answers through E-UTRA a CPC; a third reconfigures on SRB3. -/
def reconfSubmissionScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("secondaryCellGroup", present), (generalWithSync, present)]) reconfScgOnSrb1) [asSecurityOn, generalNrScg, reconfPsCellConfigOf "source PSCell"] [reconfScgCases, reconfAroundCases] ++
     reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", setupValue), ("mrdc-SecondaryCellGroup", "nr-SCG")])) [] [reconfScgCases] ++ [(.deed, submitsRrc { name := rrcReconfigurationComplete, fields := [("nr-SCG-Response", rrcReconfigurationComplete)] }), (.deed, reconfVia reconfViaSrb1)] ++
     siPlain (reconfAccessDone "SCG") [] [reconfReportsPsCell],
   siPlain (receivesRrc (reconfMsg [("secondaryCellGroup", present)]) reconfEutraSrb1) [asSecurityOn, generalNrScgOfLte, reconfByCond, reconfFromScg] [reconfVia reconfViaEutraTransfer, submitsNamed rrcReconfigurationComplete] [reconfVia reconfViaEutra],
   siPlain (receivesRrc (reconfMsg [("measConfig", present)]) reconfSrb3) [asSecurityOn, generalNrScg] [reconfVia reconfViaSrb3, submitsNamed rrcReconfigurationComplete]]
def reconfSubmissionSubject : Subject where
  title := "How the answer to a reconfiguration leaves, and the SCG"
  members := [⟨reconfSubmitsComplete.watch⟩, ⟨reconfSubmitsByWay.watch⟩, ⟨reconfActivatesScg.watch⟩, ⟨reconfReportsPsCellChange.watch⟩]
  scenario := reconfSubmissionScenario
  together := Or.inr (by decide +kernel)

/-- The first reconfiguration after a re-establishment; a handover with a TA report and a successful handover report; an indirect path that is added. -/
def reconfAroundScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [])) [asSecurityOn, reconfFirstAfterReest, resumeSuspended "SRB2", resumeSuspended "all suspended DRBs"] [reconfAroundCases],
   reconfTurn (receivesRrc (reconfMsg [("masterCellGroup", present), (generalWithSync, present)])) [asSecurityOn, configuredWith "ta-Report" "enabled", supporting "TA reporting", reconfHoConfig] [reconfAroundCases] ++ siPlain (reconfAccessDone "MCG") [] [reconfReportsHo],
   siPlain (receivesRrc (reconfMsg [("sl-IndirectPathAddChange", present)])) [asSecurityOn, timerRuns t421] [] ++ siPlain reconfAcknowledged [] [] [stops t421] ++ siPlain (receivesRrc { name := rrcReconfigurationCompleteSidelink }) [] [stops t421]]
def reconfAroundSubject : Subject where
  title := "What the UE does around its answer"
  members := [⟨reconfStepsAround.watch⟩, ⟨reconfReportsHandover.watch⟩, ⟨reconfStopsT421.watch⟩]
  scenario := reconfAroundScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
