import FiveG.NrRrc.AssistTriggers
import FiveG.NrRrc.MeasReporting

/-! What UEAssistanceInformation tells of overheating, of IDC, of the preferences of the UE for power saving and of MUSIM (38.331 5.7.4.1, 5.7.4.3, 5.7.4.3a), and the way that it takes.

A field of the message is named with the field that holds it, as in `reducedCCsDL of reducedMaxCCs of maxCC-Preference`. What the UE prefers is in the fact `assistOwn`, under the same names without the outer field. Each rule compares the two: a value that the UE prefers is in the message, and one on which it has no preference is absent. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-- A submission of UEAssistanceInformation, done or not, with its situation.
From: none, it is a name for what the rules of these files judge -/
abbrev assistDeed := RrcDeed [submission ueAssistanceInformation]

/-! ## The message as a whole -/

/-- Each field of UEAssistanceInformation with the kinds of information for which it is there. -/
def assistFieldKinds : List (String × List String) :=
  (["delayBudgetReport", "overheatingAssistance", "idc-Assistance", "idc-FDM-Assistance", "idc-TDM-Assistance", "drx-Preference", "maxBW-Preference", "maxCC-Preference", "maxMIMO-LayerPreference", "minSchedulingOffsetPreference", "releasePreference", "referenceTimeInfoPreference", "ul-GapFR2-Preference",
    "rlm-MeasRelaxationState", "bfd-MeasRelaxationState", "nonSDT-DataIndication", "scg-DeactivationPreference", "uplinkData", "rrm-MeasRelaxationFulfilment", "propagationDelayDifference", "multiRx-PreferenceFR2", "flightPathInfoAvailable", "ul-TrafficInfo", "n3c-RelayUE-InfoList", "gapOccasionCancelRatio",
    "lpwus-OffsetPreference", "applicabilityReportList", "dataCollectionPreference", "loggedDataCollectionAssistance", "assisted-SSB-MTC-MG-Report", "fbs-Preference", "musim-NeedForGapsInfoNR"].map fun f => (f, [f])) ++
  [("maxBW-PreferenceFR2-2", ["maxBW-Preference"]), ("maxMIMO-LayerPreferenceFR2-2", ["maxMIMO-LayerPreference"]), ("minSchedulingOffsetPreferenceExt", ["minSchedulingOffsetPreference"]),
   ("sl-UE-AssistanceInformationNR", ["sl-UE-AssistanceInformationNR", "sl-PRS-UE-AssistanceInformationNR"]), ("sl-PRS-UE-AssistanceInformationNR", ["sl-UE-AssistanceInformationNR", "sl-PRS-UE-AssistanceInformationNR"]),
   ("musim-PreferredRRC-State", ["musim-PreferredRRC-State", assistGapList]), (assistGapList, ["musim-PreferredRRC-State", assistGapList]), ("musim-GapPriorityPreferenceList", ["musim-PreferredRRC-State", assistGapList]), ("musim-GapKeepPreference", ["musim-PreferredRRC-State", assistGapList]),
   ("musim-CapRestriction", [assistOnCells, assistOnBands, assistNoRestriction])]
/-- UEAssistanceInformation informs the network of what the UE set out to provide, and each of its fields stands for one such thing: a field is there only if the UE started the transmission to provide the information that it carries. These are, field by field, the delay budget, overheating, IDC problems (three fields), the preferences for power saving on DRX or cell DTX/DRX, aggregated bandwidth, number of secondary component carriers, MIMO layers and minimum scheduling offset, the preferred RRC state, the grant assistance for NR sidelink communication and for NR sidelink positioning, reference time information, the FR2 UL gap, the state preferred for MUSIM, the MUSIM gaps, their priority and the keeping of those that collide, the MUSIM capability restriction and the gap requirements that go with it, the relaxation states for RLM and BFD measurements, data that SDT does not carry, the deactivation of the SCG, uplink data while it is deactivated, the criterion for relaxing RRM measurements, the propagation delay differences, multi-Rx operation for FR2, the flight path, UL traffic, the relay UEs reached over non-3GPP connections, the gap occasion cancellation ratio, the time offset for LP-WUS monitoring, the applicability of configurations, UE-side data collection, the logging for network-side data collection, the closest reference locations and L3 fast beam sweeping. -/
abbrev assistOnlyAsked : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.1"⟩, ⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ (assistActs x ∨ assistAsked x ≠ [])
  demands x := assistFieldKinds.all fun (f, kinds) => !x.sent.has f || kinds.any (assistTells x)
  respected := assistMsg [assistProvides "referenceTimeInfoPreference"] [assistPrefers "referenceTimeInfoPreference"] [("referenceTimeInfoPreference", "true")]
  broken := assistMsg [assistProvides "referenceTimeInfoPreference"] [] [("referenceTimeInfoPreference", "false"), ("uplinkData", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistOnlyAsked.watch : Watch assistOnlyAsked where read := rrcDeeds [submission ueAssistanceInformation]

/-- When the steps of the procedure start a transmission, the UE submits UEAssistanceInformation; when they start none, it submits none. -/
abbrev assistSubmits : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.2"⟩, ⟨"38.331", "5.7.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits ueAssistanceInformation ∧ (assistActs x ∨ assistAsked x ≠ [])
  demands x := x.done = (assistAsked x != [])
  respected := assistMsg [assistProvides "uplinkData"] [] [("uplinkData", "true")]
  broken := siAfterDeeds (upon assistTurn (submitsNamed ueAssistanceInformation) [] false) [assistProvides "uplinkData"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistSubmits.watch : Watch assistSubmits where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## The way of the message -/

/-- Deed: the UE submits the UEAssistanceInformation that it has just set to lower layers in this way. -/
def assistVia (way : String) : Act := { verb := "submits UEAssistanceInformation", name := way }
/-- Where the text names no bearer: to lower layers, in a UE without a second cell group. -/
def assistViaLower := "to lower layers"
/-- Facts: the RRCReconfiguration that configured the information was embedded in an E-UTRA RRCConnectionReconfiguration; the configuration that triggered this information is associated with the SCG. -/
def assistFromLte := fact "configured for its sidelink grant assistance by an RRCReconfiguration embedded in an E-UTRA RRCConnectionReconfiguration"
def assistOfScg := fact "triggered by a UE assistance configuration associated with the SCG"
def assistWay {l : List Act} (x : RrcDeed l) : String :=
  let for_ (kind : String) := (assistAskedBefore x).any (·.value == kind); let srb3 := x.is (established "SRB3") && x.isNot reconfScgDeactivated
  if for_ "sl-UE-AssistanceInformationNR" && x.is assistFromLte then measViaIrat
  else if for_ "scg-DeactivationPreference" || for_ "uplinkData" then measViaSrb1
  else if reconfInEnDc x then if srb3 then measViaSrb3 else measViaLteTransfer
  else if reconfInNrDc x then if x.is assistOfScg then if srb3 then measViaSrb3 else measViaTransfer else measViaSrb1 else assistViaLower
def assistWays : List Act := [measViaIrat, measViaSrb1, measViaSrb3, measViaLteTransfer, measViaTransfer, assistViaLower].map assistVia
/-- The UE submits UEAssistanceInformation in one way and in no other, the first of these whose case holds:
    grant assistance information for NR sidelink communication asked for by an RRCReconfiguration embedded in an E-UTRA RRCConnectionReconfiguration: on SRB1, inside the E-UTRA message ULInformationTransferIRAT; its preference on the deactivation of the SCG, or uplink data for a DRB without MCG RLC bearer while the SCG is deactivated: on SRB1;
    in (NG)EN-DC: on SRB3 if it is configured and the SCG is not deactivated, and if not through the E-UTRA MCG, inside the E-UTRA message ULInformationTransferMRDC;
    in NR-DC, for a configuration associated with the SCG: on SRB3 under the same conditions, and if not through the NR MCG inside the NR message ULInformationTransferMRDC; for another configuration: on SRB1. In the other cases it submits it to lower layers, the text naming no bearer. -/
abbrev assistTakesWay : Rule (RrcDeed assistWays) where
  sources := [⟨"38.331", "5.7.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistAskedBefore x ≠ []
  demands x := x.done = (x.deed.name == assistWay x)
  respected := siAfterDeeds (assistStep (assistVia measViaTransfer) [generalNrScg, assistOfScg, established "SRB3", reconfScgDeactivated]) [reconfOn (assistProvides "drx-Preference") "SCG", submitsRrc { name := ueAssistanceInformation, fields := [("drx-Preference", present)] }]
  broken := siAfterDeeds (assistStep (assistVia measViaSrb3) [generalNrScgOfLte, established "SRB3"]) [assistProvides "uplinkData", submitsNamed ueAssistanceInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistTakesWay.watch : Watch assistTakesWay where read := rrcDeeds assistWays

/-! ## Delay budget, release, reference time, FR2 UL gap -/

/-- A delay budget report has in type1 the value that the UE wants: how much its long DRX cycle should be longer or shorter than the present one, in milliseconds. -/
abbrev assistDelayTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "delayBudgetReport"
  demands x := x.sent.has "delayBudgetReport" ∧ x.sent.has "type1 of delayBudgetReport" ∧ assistSame x.sent (assistHeld x "delayBudgetReport") "type1 of delayBudgetReport" "type1"
  respected := assistMsg [assistProvides "delayBudgetReport"] [assistOwn "delayBudgetReport" "" [("type1", "msMinus40")]] [("delayBudgetReport", "type1"), ("type1 of delayBudgetReport", "msMinus40")]
  broken := assistMsg [assistProvides "delayBudgetReport"] [assistOwn "delayBudgetReport" "" [("type1", "msMinus40")]] [("delayBudgetReport", "type1"), ("type1 of delayBudgetReport", "ms40")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistDelayTold.watch : Watch assistDelayTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- What the UE wishes about its RRC state, and the value that says it. -/
def assistStates : List (String × String) :=
  [("release to RRC_IDLE", "idle"), ("release to RRC_INACTIVE", "inactive"), ("return on an earlier indication to leave RRC_CONNECTED", "connected"), ("release, to no state in particular", "outOfConnected")]
/-- A message for a release preference has releasePreference with preferredRRC-State set to the state that the UE wants when it sends the message: idle to be released to RRC_IDLE, inactive to RRC_INACTIVE, connected to take back an earlier indication that it would leave RRC_CONNECTED, outOfConnected to be released without a preferred state to go to. -/
abbrev assistReleaseTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "releasePreference"
  demands x := x.sent.has "releasePreference" ∧ ((assistHeld x "releasePreference").get "wish").isSome ∧ x.sent.get "preferredRRC-State of releasePreference" = (((assistHeld x "releasePreference").get "wish").bind fun w => assistStates.lookup w)
  respected := assistMsg [assistProvides "releasePreference"] [assistOwn "releasePreference" "" [("wish", "release to RRC_IDLE")]] [("releasePreference", present), ("preferredRRC-State of releasePreference", "idle")]
  broken := assistMsg [assistProvides "releasePreference"] [assistOwn "releasePreference" "" [("wish", "release, to no state in particular")]] [("releasePreference", present), ("preferredRRC-State of releasePreference", "idle")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistReleaseTold.watch : Watch assistReleaseTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A UE that is not configured with connectedReporting does not set preferredRRC-State to connected. -/
abbrev assistConnectedOnlyAsked : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ x.isNot (configuredWith "connectedReporting")
  demands x := x.sent.says "preferredRRC-State of releasePreference" "connected" = false
  respected := assistMsg [assistProvides "releasePreference"] [assistOwn "releasePreference" "" [("wish", "release to RRC_INACTIVE")]] [("releasePreference", present), ("preferredRRC-State of releasePreference", "inactive")]
  broken := assistMsg [assistProvides "releasePreference"] [] [("releasePreference", present), ("preferredRRC-State of releasePreference", "connected")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistConnectedOnlyAsked.watch : Watch assistConnectedOnlyAsked where read := rrcDeeds [submission ueAssistanceInformation]

/-- Fields that say yes or no, or one of two words: the field, the fact that decides, the value when it holds and the value when it does not. -/
def assistSingleRx := fact "with a preference not to receive at the same time with different QCL-typeD in FR2"
def assistTwoWays : List (String × Act × String × String) :=
  [("referenceTimeInfoPreference", assistPrefers "referenceTimeInfoPreference", "true", "false"), ("scg-DeactivationPreference", assistPrefers "scg-DeactivationPreference", "scg-DeactivationPreferred", "noPreference"), ("rrm-MeasRelaxationFulfilment", assistStationary, "true", "false"),
   ("multiRx-PreferenceFR2", assistSingleRx, "single", "multiple"), ("fbs-Preference", assistPrefers "fbs-Preference", "notPreferred", "preferred")]
/-- A message for one of these has its field, with the value that says how it is with the UE:
    referenceTimeInfoPreference, true if the UE prefers to be given reference time information, and false if not; scg-DeactivationPreference, scg-DeactivationPreferred if it prefers the SCG deactivated, and noPreference if not; rrm-MeasRelaxationFulfilment, true if it fulfils the criterion of 5.7.4.4 for relaxing RRM measurements in connected mode, and false if not; multiRx-PreferenceFR2, single if it prefers not to operate multi-Rx in FR2, and multiple if it prefers to; fbs-Preference, notPreferred if it prefers not to operate L3 fast beam sweeping, and preferred if it prefers to. -/
abbrev assistChoiceTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTwoWays.any fun (f, _) => assistTells x f
  demands x := assistTwoWays.all fun (f, sign, yes, no) => !assistTells x f || x.sent.get f == some (if x.is sign then yes else no)
  respected := assistMsg [assistProvides "fbs-Preference", assistProvides "scg-DeactivationPreference"] [assistPrefers "fbs-Preference"] [("fbs-Preference", "notPreferred"), ("scg-DeactivationPreference", "noPreference")]
  broken := assistMsg [assistProvides "rrm-MeasRelaxationFulfilment"] [] [("rrm-MeasRelaxationFulfilment", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistChoiceTold.watch : Watch assistChoiceTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the FR2 UL gap has in ul-GapFR2-Preference the gap pattern that the UE prefers, as ul-GapFR2-PatternPreference, and not this field if it has no preference for the configuration of the gap. -/
abbrev assistUlGapTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "ul-GapFR2-Preference"
  demands x := x.sent.has "ul-GapFR2-Preference" ∧ assistCopies x.sent (assistHeld x "ul-GapFR2-Preference") "ul-GapFR2-Preference" ["ul-GapFR2-PatternPreference"]
  respected := assistMsg [assistProvides "ul-GapFR2-Preference"] [assistOwn "ul-GapFR2-Preference" "" [] [("ul-GapFR2-PatternPreference", 2)]] [("ul-GapFR2-Preference", present)] [("ul-GapFR2-PatternPreference of ul-GapFR2-Preference", 2)]
  broken := assistMsg [assistProvides "ul-GapFR2-Preference"] [] [("ul-GapFR2-Preference", present)] [("ul-GapFR2-PatternPreference of ul-GapFR2-Preference", 2)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistUlGapTold.watch : Watch assistUlGapTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## Overheating -/

/-- The reductions that a UE may ask for against overheating, each with its two values, downlink and uplink. -/
def assistCcGroup : String × List String := ("reducedMaxCCs", ["reducedCCsDL", "reducedCCsUL"])
def assistBwGroups : List (String × List String) := [("reducedMaxBW-FR1", ["reducedBW-DL", "reducedBW-UL"]), ("reducedMaxBW-FR2", ["reducedBW-DL", "reducedBW-UL"])]
def assistBwFr22Group : String × List String := ("reducedMaxBW-FR2-2", ["reducedBW-FR2-2-DL", "reducedBW-FR2-2-UL"])
def assistMimoGroups : List (String × List String) := [("reducedMaxMIMO-LayersFR1", ["reducedMIMO-LayersFR1-DL", "reducedMIMO-LayersFR1-UL"]), ("reducedMaxMIMO-LayersFR2", ["reducedMIMO-LayersFR2-DL", "reducedMIMO-LayersFR2-UL"])]
def assistMimoFr22Group : String × List String := ("reducedMaxMIMO-LayersFR2-2", ["reducedMIMO-LayersFR2-2-DL", "reducedMIMO-LayersFR2-2-UL"])
def assistHeatGroups : List (String × List String) := [assistCcGroup] ++ assistBwGroups ++ [assistBwFr22Group] ++ assistMimoGroups ++ [assistMimoFr22Group]
/-- A message for overheating has overheatingAssistance. While the UE is overheated, each reduction that it prefers for the time being is there with its value for downlink and its value for uplink, and no other:
    reducedMaxCCs, the numbers of SCells at most; reducedMaxBW-FR1, reducedMaxBW-FR2 for FR2-1 and reducedMaxBW-FR2-2, the aggregated bandwidth at most over all carriers of the frequency range; reducedMaxMIMO-LayersFR1, reducedMaxMIMO-LayersFR2 for FR2-1 and reducedMaxMIMO-LayersFR2-2, the numbers of MIMO layers at most of each serving cell of the frequency range. Once it is no longer overheated, none of the seven is there. -/
abbrev assistHeatTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "overheatingAssistance"
  demands x := x.sent.has "overheatingAssistance" ∧ assistHeatGroups.all (assistWhole x.sent (if x.is assistOverheated then assistHeld x "overheatingAssistance" else {}) "overheatingAssistance")
  respected := assistMsg [assistProvides "overheatingAssistance"] [assistOverheated, assistOwn "overheatingAssistance" "" [("reducedMaxCCs", present)] [("reducedCCsDL of reducedMaxCCs", 2), ("reducedCCsUL of reducedMaxCCs", 1)]]
    [("overheatingAssistance", present), ("reducedMaxCCs of overheatingAssistance", present)] [("reducedCCsDL of reducedMaxCCs of overheatingAssistance", 2), ("reducedCCsUL of reducedMaxCCs of overheatingAssistance", 1)]
  broken := assistMsg [assistProvides "overheatingAssistance"] [] [("overheatingAssistance", present), ("reducedMaxCCs of overheatingAssistance", present)] [("reducedCCsDL of reducedMaxCCs of overheatingAssistance", 2), ("reducedCCsUL of reducedMaxCCs of overheatingAssistance", 1)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistHeatTold.watch : Watch assistHeatTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- Cause: 36.331 5.6.10.3 asks for the overheating indication for the SCG in (NG)EN-DC. Deed: the UE sets the contents of OverheatingAssistance for it. -/
def assistScgHot := meetsInRrc "overheating assistance indication for the SCG in (NG)EN-DC, as 36.331 5.6.10.3"
def assistSetsScgHeat (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := { verb := "sets the contents of OverheatingAssistance for the SCG", about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
/-- In (NG)EN-DC, when 36.331 has the UE give an overheating indication for the SCG, OverheatingAssistance has each reduction that the UE prefers for the SCG for the time being, with its value for downlink and its value for uplink, and no other: reducedMaxCCs, the numbers of PSCell and SCells of the SCG at most; reducedMaxBW-FR1, reducedMaxBW-FR2 for FR2-1 and reducedMaxBW-FR2-2, the aggregated bandwidth at most over all carriers of the SCG in the frequency range; reducedMaxMIMO-LayersFR1, reducedMaxMIMO-LayersFR2 for FR2-1 and reducedMaxMIMO-LayersFR2-2, the numbers of MIMO layers at most of each serving cell of the SCG in the frequency range. -/
abbrev assistScgHeatTold : Rule (RrcDeed [FiveG.NrIdle.kind (assistSetsScgHeat [])]) where
  sources := [⟨"38.331", "5.7.4.3a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after assistScgHot ∧ x.done
  demands x := (let m : RrcMessage := unpack x.deed.about; let own := assistHeld x "overheatingAssistance for the SCG"
  assistHeatGroups.all fun (g, parts) => m.has g == own.has g && parts.all fun p => if own.has g then m.has (resumeEntryOf p g) && assistSame m own (resumeEntryOf p g) (resumeEntryOf p g) else !m.has (resumeEntryOf p g)) = true
  respected := upon assistScgHot (assistSetsScgHeat [("reducedMaxBW-FR1", present), ("reducedBW-DL of reducedMaxBW-FR1", "mhz40"), ("reducedBW-UL of reducedMaxBW-FR1", "mhz20")]) [assistOwn "overheatingAssistance for the SCG" "" [("reducedMaxBW-FR1", present), ("reducedBW-DL of reducedMaxBW-FR1", "mhz40"), ("reducedBW-UL of reducedMaxBW-FR1", "mhz20")]]
  broken := upon assistScgHot (assistSetsScgHeat [] ) [assistOwn "overheatingAssistance for the SCG" "" [("reducedMaxCCs", present)] [("reducedCCsDL of reducedMaxCCs", 1), ("reducedCCsUL of reducedMaxCCs", 1)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistScgHeatTold.watch : Watch assistScgHeatTold where read := rrcDeeds [FiveG.NrIdle.kind (assistSetsScgHeat [])]

/-! ## Preferences for power saving -/

/-- The two fields of a preference that has one for FR2-2, or for the wide subcarrier spacings, beside the first: at least one of them is there, and the one that carries a value on which the UE has a preference. -/
def assistEither {l : List Act} (x : RrcDeed l) (kind twin : String) : Bool := x.sent.has kind || x.sent.has twin
def assistDrxParts : List String := ["preferredDRX-LongCycle", "preferredDRX-InactivityTimer", "preferredDRX-ShortCycle", "preferredDRX-ShortCycleTimer"]
/-- A message for the DRX preference of a cell group has drx-Preference, with each value on which the UE has a preference there, set to what it prefers: preferredDRX-LongCycle for the long DRX cycle or the cycle of cell DTX/DRX, preferredDRX-InactivityTimer for the inactivity timer, preferredDRX-ShortCycle for the short cycle, preferredDRX-ShortCycleTimer for the short cycle timer. A value on which it has no preference is absent, so all four are when it has none. -/
abbrev assistDrxTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "drx-Preference"
  demands x := x.sent.has "drx-Preference" ∧ assistCopies x.sent (assistHeld x "drx-Preference") "drx-Preference" assistDrxParts
  respected := assistMsg [assistProvides "drx-Preference"] [assistOwn "drx-Preference" "MCG" [("preferredDRX-LongCycle", "ms40"), ("preferredDRX-ShortCycle", "ms20")] [("preferredDRX-ShortCycleTimer", 2)]]
    [("drx-Preference", present), ("preferredDRX-LongCycle of drx-Preference", "ms40"), ("preferredDRX-ShortCycle of drx-Preference", "ms20")] [("preferredDRX-ShortCycleTimer of drx-Preference", 2)]
  broken := assistMsg [assistProvides "drx-Preference"] [assistOwn "drx-Preference" "SCG" [("preferredDRX-LongCycle", "ms40")]] [("drx-Preference", present), ("preferredDRX-LongCycle of drx-Preference", "ms40")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistDrxTold.watch : Watch assistDrxTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the preference on aggregated bandwidth of a cell group has maxBW-Preference, or maxBW-PreferenceFR2-2, or both. Each frequency range where the UE prefers to reduce the aggregated bandwidth has there its two values, what the UE wants at most over all downlink carriers and over all uplink carriers of that range in the cell group: reducedMaxBW-FR1 and, for FR2-1, reducedMaxBW-FR2 in the first field, reducedMaxBW-FR2-2 in the second. A frequency range where it has no such preference is absent. -/
abbrev assistBandwidthTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "maxBW-Preference"
  demands x := assistEither x "maxBW-Preference" "maxBW-PreferenceFR2-2" ∧ assistBwGroups.all (assistWhole x.sent (assistHeld x "maxBW-Preference") "maxBW-Preference") ∧ assistWhole x.sent (assistHeld x "maxBW-Preference") "maxBW-PreferenceFR2-2" assistBwFr22Group
  respected := assistMsg [assistProvides "maxBW-Preference"] [assistServes "FR1", assistOwn "maxBW-Preference" "MCG" [("reducedMaxBW-FR1", present), ("reducedBW-DL of reducedMaxBW-FR1", "mhz40"), ("reducedBW-UL of reducedMaxBW-FR1", "mhz20")]]
    [("maxBW-Preference", present), ("reducedMaxBW-FR1 of maxBW-Preference", present), ("reducedBW-DL of reducedMaxBW-FR1 of maxBW-Preference", "mhz40"), ("reducedBW-UL of reducedMaxBW-FR1 of maxBW-Preference", "mhz20")]
  broken := assistMsg [assistProvides "maxBW-Preference"] [assistOwn "maxBW-Preference" "MCG" [("reducedMaxBW-FR2-2", present), ("reducedBW-FR2-2-DL of reducedMaxBW-FR2-2", "mhz400"), ("reducedBW-FR2-2-UL of reducedMaxBW-FR2-2", "mhz400")]] [("maxBW-Preference", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistBandwidthTold.watch : Watch assistBandwidthTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the preference on the number of secondary component carriers of a cell group has maxCC-Preference; in it reducedMaxCCs, with the numbers of SCells that the UE wants at most in downlink and in uplink in that cell group, if it has such a preference, and not if it has none. -/
abbrev assistCarriersTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "maxCC-Preference"
  demands x := x.sent.has "maxCC-Preference" ∧ assistWhole x.sent (assistHeld x "maxCC-Preference") "maxCC-Preference" assistCcGroup
  respected := assistMsg [assistProvides "maxCC-Preference"] [] [("maxCC-Preference", present)]
  broken := assistMsg [assistProvides "maxCC-Preference"] [assistOwn "maxCC-Preference" "MCG" [("reducedMaxCCs", present)] [("reducedCCsDL of reducedMaxCCs", 1), ("reducedCCsUL of reducedMaxCCs", 0)]] [("maxCC-Preference", present), ("reducedMaxCCs of maxCC-Preference", present)] [("reducedCCsDL of reducedMaxCCs of maxCC-Preference", 1)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistCarriersTold.watch : Watch assistCarriersTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the preference on MIMO layers of a cell group has maxMIMO-LayerPreference, or maxMIMO-LayerPreferenceFR2-2, or both. Each frequency range where the UE prefers to reduce the number of MIMO layers has there its two values, the numbers of layers that it prefers at most in downlink, for each BWP of each serving cell of that range on which it operates in the cell group, and in uplink, for each such serving cell: reducedMaxMIMO-LayersFR1 and, for FR2-1, reducedMaxMIMO-LayersFR2 in the first field, reducedMaxMIMO-LayersFR2-2 in the second. A frequency range where it has no such preference is absent. -/
abbrev assistLayersTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "maxMIMO-LayerPreference"
  demands x := assistEither x "maxMIMO-LayerPreference" "maxMIMO-LayerPreferenceFR2-2" ∧ assistMimoGroups.all (assistWhole x.sent (assistHeld x "maxMIMO-LayerPreference") "maxMIMO-LayerPreference") ∧ assistWhole x.sent (assistHeld x "maxMIMO-LayerPreference") "maxMIMO-LayerPreferenceFR2-2" assistMimoFr22Group
  respected := assistMsg [assistProvides "maxMIMO-LayerPreference"] [assistServes "FR2-2", assistOwn "maxMIMO-LayerPreference" "MCG" [("reducedMaxMIMO-LayersFR2-2", present)] [("reducedMIMO-LayersFR2-2-DL of reducedMaxMIMO-LayersFR2-2", 2), ("reducedMIMO-LayersFR2-2-UL of reducedMaxMIMO-LayersFR2-2", 1)]]
    [("maxMIMO-LayerPreferenceFR2-2", present), ("reducedMaxMIMO-LayersFR2-2 of maxMIMO-LayerPreferenceFR2-2", present)] [("reducedMIMO-LayersFR2-2-DL of reducedMaxMIMO-LayersFR2-2 of maxMIMO-LayerPreferenceFR2-2", 2), ("reducedMIMO-LayersFR2-2-UL of reducedMaxMIMO-LayersFR2-2 of maxMIMO-LayerPreferenceFR2-2", 1)]
  broken := assistMsg [assistProvides "maxMIMO-LayerPreference"] [] [("maxMIMO-LayerPreference", present), ("reducedMaxMIMO-LayersFR1 of maxMIMO-LayerPreference", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistLayersTold.watch : Watch assistLayersTold where read := rrcDeeds [submission ueAssistanceInformation]

def assistSlots (spacings : List String) : List String := ["preferredK0", "preferredK2"].flatMap fun k => spacings.map fun s => k ++ "-SCS-" ++ s
def assistSlotsNarrow : List String := assistSlots ["15kHz", "30kHz", "60kHz", "120kHz"]
def assistSlotsWide : List String := assistSlots ["480kHz", "960kHz"]
/-- A message for the preference on the minimum scheduling offset of a cell group has minSchedulingOffsetPreference, or minSchedulingOffsetPreferenceExt, or both, with the value of K0, and that of K2, that the UE wants for cross-slot scheduling with each subcarrier spacing on which it has a preference: 15, 30, 60 and 120 kHz in the first field, 480 and 960 kHz in the second. A value on which it has no preference is absent. -/
abbrev assistOffsetTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "minSchedulingOffsetPreference"
  demands x := assistEither x "minSchedulingOffsetPreference" "minSchedulingOffsetPreferenceExt" ∧
    assistCopies x.sent (assistHeld x "minSchedulingOffsetPreference") "minSchedulingOffsetPreference" assistSlotsNarrow ∧ assistCopies x.sent (assistHeld x "minSchedulingOffsetPreference") "minSchedulingOffsetPreferenceExt" assistSlotsWide ∧
    (x.sent.has "minSchedulingOffsetPreference" ∨ assistSlotsNarrow.all fun p => !(assistHeld x "minSchedulingOffsetPreference").has p) ∧ (x.sent.has "minSchedulingOffsetPreferenceExt" ∨ assistSlotsWide.all fun p => !(assistHeld x "minSchedulingOffsetPreference").has p)
  respected := assistMsg [assistProvides "minSchedulingOffsetPreference"] [assistOwn "minSchedulingOffsetPreference" "MCG" [("preferredK0-SCS-30kHz", "sl2"), ("preferredK2-SCS-480kHz", "sl16")]]
    [("minSchedulingOffsetPreference", present), ("preferredK0-SCS-30kHz of minSchedulingOffsetPreference", "sl2"), ("minSchedulingOffsetPreferenceExt", present), ("preferredK2-SCS-480kHz of minSchedulingOffsetPreferenceExt", "sl16")]
  broken := assistMsg [assistProvides "minSchedulingOffsetPreference"] [assistOwn "minSchedulingOffsetPreference" "MCG" [("preferredK0-SCS-30kHz", "sl2")]] [("minSchedulingOffsetPreference", present), ("preferredK0-SCS-15kHz of minSchedulingOffsetPreference", "sl2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistOffsetTold.watch : Watch assistOffsetTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the preference on LP-WUS monitoring of a cell group has lpwus-OffsetPreference; in it timeOffset, set to the offset that the UE prefers, if it has a preference, and not if it has none. -/
abbrev assistWakeUpTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "lpwus-OffsetPreference"
  demands x := x.sent.has "lpwus-OffsetPreference" ∧ assistCopies x.sent (assistHeld x "lpwus-OffsetPreference") "lpwus-OffsetPreference" ["timeOffset"]
  respected := assistMsg [reconfOn (assistProvides "lpwus-OffsetPreference") "SCG"] [assistOwn "lpwus-OffsetPreference" "SCG" [("timeOffset", "ms13")]] [("lpwus-OffsetPreference", present), ("timeOffset of lpwus-OffsetPreference", "ms13")]
  broken := assistMsg [assistProvides "lpwus-OffsetPreference"] [] [("lpwus-OffsetPreference", present), ("timeOffset of lpwus-OffsetPreference", "ms13")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistWakeUpTold.watch : Watch assistWakeUpTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## Limits on these values, from the field descriptions -/

/-- Each frequency range with the fields that speak of it. -/
def assistRangeFields : List (String × List String) :=
  [("FR1", ["reducedMaxBW-FR1", "reducedMaxMIMO-LayersFR1"]), ("FR2-1", ["reducedMaxBW-FR2", "reducedMaxMIMO-LayersFR2"]), ("FR2-2", ["reducedMaxBW-FR2-2", "reducedMaxMIMO-LayersFR2-2"])]
def assistReducers : List String := ["overheatingAssistance", "maxBW-Preference", "maxBW-PreferenceFR2-2", "maxMIMO-LayerPreference", "maxMIMO-LayerPreferenceFR2-2"]
/-- A UE without a serving cell on a frequency range reports no reduction of the aggregated bandwidth or of the MIMO layers of that range, neither against overheating nor for power saving: FR1, FR2-1, whose fields are named for FR2, and FR2-2. Without a serving cell on FR2, it does not report multiRx-PreferenceFR2. -/
abbrev assistOnlyServedRanges : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := (assistRangeFields.all fun (range, fields) => x.is (assistServes range) || fields.all fun f => assistReducers.all fun outer => !x.sent.has (resumeEntryOf f outer)) ∧ (x.sent.has "multiRx-PreferenceFR2" → x.is (assistServes "FR2-1") ∨ x.is (assistServes "FR2-2"))
  respected := assistMsg [assistProvides "multiRx-PreferenceFR2"] [assistServes "FR2-1", assistSingleRx] [("multiRx-PreferenceFR2", "single")]
  broken := assistMsg [assistProvides "maxBW-Preference"] [assistServes "FR2-1"] [("maxBW-Preference", present), ("reducedMaxBW-FR1 of maxBW-Preference", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistOnlyServedRanges.watch : Watch assistOnlyServedRanges where read := rrcDeeds [submission ueAssistanceInformation]

/-- The number that a value such as mhz40 or ms13 is made of. -/
def assistNumber (s : String) : Nat := s.toList.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - 48) else n) 0
/-- Fact: what is active now in this cell group, under the names of the fields that may ask for less: the numbers of SCells, PSCell included; the aggregated bandwidths in MHz; the largest numbers of MIMO layers configured on the activated carriers of each frequency range. -/
def assistActive (group : String) (numbers : List (String × Nat)) : Act := { verb := "has active in the cell group", name := group, about := pack ({ numbers := numbers } : RrcMessage) }
def assistActiveIn {l : List Act} (x : RrcDeed l) (group : String) : RrcMessage := ((x.known.find? fun a => a.verb == (assistActive "" []).verb && a.name == group).map fun a => unpack a.about).getD {}
/-- Each preference for power saving with its groups of values. -/
def assistSavings : List (String × String × List (String × List String)) :=
  [("maxCC-Preference", "maxCC-Preference", [assistCcGroup]), ("maxBW-Preference", "maxBW-Preference", assistBwGroups), ("maxBW-Preference", "maxBW-PreferenceFR2-2", [assistBwFr22Group]), ("maxMIMO-LayerPreference", "maxMIMO-LayerPreference", assistMimoGroups), ("maxMIMO-LayerPreference", "maxMIMO-LayerPreferenceFR2-2", [assistMimoFr22Group])]
/-- A reduction asked for to save power goes at most up to what is active now in the cell group concerned: the numbers of SCells in downlink and in uplink, the PSCell counted; the aggregated bandwidth over the active BWPs of the activated carriers of FR1, FR2-1 or FR2-2; the largest number of MIMO layers configured on the activated carriers of that frequency range. A value of which the UE does not know what is active is not judged. -/
abbrev assistNotAboveActive : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := assistSavings.all fun (kind, outer, groups) => groups.all fun (g, parts) => parts.all fun p =>
    let place := resumeEntryOf p (resumeEntryOf g outer); let asked := ((x.sent.number place).map some).getD ((x.sent.get place).map assistNumber)
    asked.all fun n => ((assistActiveIn x (assistGroup x kind)).number (resumeEntryOf p g)).all fun m => decide (n ≤ m)
  respected := assistMsg [assistProvides "maxCC-Preference"] [assistActive "MCG" [("reducedCCsDL of reducedMaxCCs", 3), ("reducedCCsUL of reducedMaxCCs", 1)], assistOwn "maxCC-Preference" "MCG" [("reducedMaxCCs", present)] [("reducedCCsDL of reducedMaxCCs", 1), ("reducedCCsUL of reducedMaxCCs", 1)]]
    [("maxCC-Preference", present), ("reducedMaxCCs of maxCC-Preference", present)] [("reducedCCsDL of reducedMaxCCs of maxCC-Preference", 1), ("reducedCCsUL of reducedMaxCCs of maxCC-Preference", 1)]
  broken := assistMsg [assistProvides "maxBW-Preference"] [assistActive "MCG" [("reducedBW-DL of reducedMaxBW-FR1", 20)], assistServes "FR1"] [("maxBW-Preference", present), ("reducedMaxBW-FR1 of maxBW-Preference", present), ("reducedBW-DL of reducedMaxBW-FR1 of maxBW-Preference", "mhz40")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistNotAboveActive.watch : Watch assistNotAboveActive where read := rrcDeeds [submission ueAssistanceInformation]

/-- Against overheating, the UE does not use the value mhz0 for the aggregated bandwidth of FR1. -/
abbrev assistNoZeroBandwidth : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := ["reducedBW-DL", "reducedBW-UL"].all fun p => !x.sent.says (resumeEntryOf p "reducedMaxBW-FR1 of overheatingAssistance") "mhz0"
  respected := assistMsg [assistProvides "overheatingAssistance"] [assistServes "FR1", assistOverheated, assistOwn "overheatingAssistance" "" [("reducedMaxBW-FR1", present), ("reducedBW-DL of reducedMaxBW-FR1", "mhz10"), ("reducedBW-UL of reducedMaxBW-FR1", "mhz10")]]
    [("overheatingAssistance", present), ("reducedMaxBW-FR1 of overheatingAssistance", present), ("reducedBW-DL of reducedMaxBW-FR1 of overheatingAssistance", "mhz10"), ("reducedBW-UL of reducedMaxBW-FR1 of overheatingAssistance", "mhz10")]
  broken := assistMsg [assistProvides "overheatingAssistance"] [assistServes "FR1", assistOverheated] [("overheatingAssistance", present), ("reducedMaxBW-FR1 of overheatingAssistance", present), ("reducedBW-DL of reducedMaxBW-FR1 of overheatingAssistance", "mhz0")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistNoZeroBandwidth.watch : Watch assistNoZeroBandwidth where read := rrcDeeds [submission ueAssistanceInformation]

/-- In drx-Preference, a long cycle given together with a short cycle is a multiple of it, and a short cycle timer comes only together with a short cycle. -/
abbrev assistDrxConsistent : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := ((x.sent.get "preferredDRX-LongCycle of drx-Preference").all fun long => (x.sent.get "preferredDRX-ShortCycle of drx-Preference").all fun short => assistNumber long % assistNumber short == 0) ∧
    (x.sent.has "preferredDRX-ShortCycleTimer of drx-Preference" → x.sent.has "preferredDRX-ShortCycle of drx-Preference")
  respected := assistMsg [assistProvides "drx-Preference"] [assistOwn "drx-Preference" "MCG" [("preferredDRX-LongCycle", "ms64"), ("preferredDRX-ShortCycle", "ms16")]] [("drx-Preference", present), ("preferredDRX-LongCycle of drx-Preference", "ms64"), ("preferredDRX-ShortCycle of drx-Preference", "ms16")]
  broken := assistMsg [assistProvides "drx-Preference"] [] [("drx-Preference", present), ("preferredDRX-LongCycle of drx-Preference", "ms64"), ("preferredDRX-ShortCycle of drx-Preference", "ms10")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistDrxConsistent.watch : Watch assistDrxConsistent where read := rrcDeeds [submission ueAssistanceInformation]

/-- The stored value: the minimum time gap for LP-WUS that the UE capability reports. -/
def assistMinimumGap := "minimum time gap for LP-WUS of the UE capability"
/-- The time offset that a UE prefers for LP-WUS monitoring is not shorter than the minimum time gap that its capability reports. -/
abbrev assistOffsetLongEnough : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := (x.sent.get "timeOffset of lpwus-OffsetPreference").all fun t => (x.value assistMinimumGap).all fun least => decide (assistNumber least ≤ assistNumber t)
  respected := assistMsg [assistProvides "lpwus-OffsetPreference"] [assistOwn "lpwus-OffsetPreference" "MCG" [("timeOffset", "ms13")]] [("lpwus-OffsetPreference", present), ("timeOffset of lpwus-OffsetPreference", "ms13")] [] [(assistMinimumGap, "ms5")]
  broken := assistMsg [assistProvides "lpwus-OffsetPreference"] [] [("lpwus-OffsetPreference", present), ("timeOffset of lpwus-OffsetPreference", "ms5")] [] [(assistMinimumGap, "ms13")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistOffsetLongEnough.watch : Watch assistOffsetLongEnough where read := rrcDeeds [submission ueAssistanceInformation]

end FiveG.NrRrc
