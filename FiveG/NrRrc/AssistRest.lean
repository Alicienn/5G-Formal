import FiveG.NrRrc.AssistMore

/-! What UEAssistanceInformation tells of measurements, data, paths, UL traffic, sidelink, applicability and data collection (38.331 5.7.4.3), the criterion for relaxing measurements (5.7.4.4), and what the network takes from the message.

* **A QoS flow** is named by its PDU session and its QFI, as in `1 5`. The fact `assistOwn "ul-TrafficInfo"` has an entry `flow` for each one on which the UE intends to give UL traffic information. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-! ## Measurements and data -/

/-- Facts: the UE relaxes its RLM measurements on this cell group, as 38.133 says; its BFD measurements on the serving cell of this index. -/
def assistRelaxesRlm (group : String) : Act := { verb := "relaxes, as 38.133 says, its RLM measurements on the cell group", value := group }
def assistRelaxesBfd (cell : Nat) : Act := { verb := "relaxes, as 38.133 says, its BFD measurements on the serving cell", value := toString cell }
/-- Fact: this serving cell, by its servCellIndex, is configured in this cell group. -/
def assistCell (group : String) (cell : Nat) : Act := { verb := "has the serving cell", name := group, value := toString cell }
/-- The bits of a string, each with its place, the first at 0. -/
def assistBits (s : String) : List (Char × Nat) := s.toList.zipIdx
/-- A message for the relaxation state of the RLM measurements of a cell group has rlm-MeasRelaxationState: true if the UE relaxes them there as 38.133 says, false if not. -/
abbrev assistRlmTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "rlm-MeasRelaxationState"
  demands x := x.sent.get "rlm-MeasRelaxationState" = some (if x.is (assistRelaxesRlm (assistGroup x "rlm-MeasRelaxationState")) then "true" else "false")
  respected := assistMsg [reconfOn (assistProvides "rlm-MeasRelaxationState") "SCG"] [assistRelaxesRlm "SCG"] [("rlm-MeasRelaxationState", "true")]
  broken := assistMsg [assistProvides "rlm-MeasRelaxationState"] [assistRelaxesRlm "SCG"] [("rlm-MeasRelaxationState", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistRlmTold.watch : Watch assistRlmTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the relaxation state of the BFD measurements of a cell group has bfd-MeasRelaxationState, a string of bits. The bit n, counted from 1 at the most significant one, stands for the serving cell whose servCellIndex is n - 1: it is 1 if the UE relaxes its BFD measurements on that serving cell of the cell group, and 0 if it does not, or if no such serving cell is configured. The string is long enough for every serving cell of the cell group. -/
abbrev assistBfdTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "bfd-MeasRelaxationState"
  demands x := (let g := assistGroup x "bfd-MeasRelaxationState"; let bits := assistBits ((x.sent.get "bfd-MeasRelaxationState").getD "")
  !bits.isEmpty && bits.all (fun (b, i) => b == if x.is (assistCell g i) && x.is (assistRelaxesBfd i) then '1' else '0') && (List.range 32).all fun i => !x.is (assistCell g i) || decide (i < bits.length)) = true
  respected := assistMsg [assistProvides "bfd-MeasRelaxationState"] [assistCell "MCG" 0, assistCell "MCG" 2, assistRelaxesBfd 2] [("bfd-MeasRelaxationState", "0010")]
  broken := assistMsg [assistProvides "bfd-MeasRelaxationState"] [assistCell "MCG" 0, assistCell "MCG" 2, assistRelaxesBfd 2] [("bfd-MeasRelaxationState", "0100")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistBfdTold.watch : Watch assistBfdTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- The stored value: the resume cause that upper layers gave with the data that SDT does not carry. -/
def assistUpperCause := "resume cause received from upper layers"
/-- A message that says that data or signalling has come for radio bearers not configured for SDT, during SDT, has nonSDT-DataIndication; in it resumeCause, set by what upper layers gave, if they gave it, and not if they gave none. -/
abbrev assistSdtTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "nonSDT-DataIndication"
  demands x := x.sent.has "nonSDT-DataIndication" ∧ x.sent.get "resumeCause of nonSDT-DataIndication" = x.value assistUpperCause
  respected := assistMsg [assistProvides "nonSDT-DataIndication"] [] [("nonSDT-DataIndication", present), ("resumeCause of nonSDT-DataIndication", "mo-Data")] [] [(assistUpperCause, "mo-Data")]
  broken := assistMsg [assistProvides "nonSDT-DataIndication"] [] [("nonSDT-DataIndication", present)] [] [(assistUpperCause, "mo-Data")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistSdtTold.watch : Watch assistSdtTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- The fields that only have to be there. -/
def assistPlainFields : List String := ["uplinkData", "flightPathInfoAvailable"]
/-- A message that says that the UE has uplink data for a DRB without MCG RLC bearer while the SCG is deactivated has uplinkData; one that says that flight path information is available has flightPathInfoAvailable. -/
abbrev assistPresenceTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistPlainFields.any (assistTells x)
  demands x := assistPlainFields.all fun f => !assistTells x f || x.sent.has f
  respected := assistMsg [assistProvides "flightPathInfoAvailable"] [] [("flightPathInfoAvailable", "true")]
  broken := assistMsg [assistProvides "uplinkData"] [] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistPresenceTold.watch : Watch assistPresenceTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the service link propagation delay differences has in propagationDelayDifference one entry for each neighbour cell of neighCellInfoList, in the order of that list: the propagation delay of the service link of that cell minus that of the serving cell, in milliseconds. -/
abbrev assistDelaysTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "propagationDelayDifference"
  demands x := (x.sent.all "propagationDelayDifference").map some = ((assistHeld x "propagationDelayDifference").all "neighCellInfoList").map fun c => (assistHeld x "propagationDelayDifference").get (resumeEntryOf "delay of the cell minus delay of the serving cell" c)
  respected := assistMsg [assistProvides "propagationDelayDifference"] [assistOwn "propagationDelayDifference" "" [("neighCellInfoList", "a"), ("neighCellInfoList", "b"), ("delay of the cell minus delay of the serving cell of a", "-3"), ("delay of the cell minus delay of the serving cell of b", "12")]]
    [("propagationDelayDifference", "-3"), ("propagationDelayDifference", "12")]
  broken := assistMsg [assistProvides "propagationDelayDifference"] [assistOwn "propagationDelayDifference" "" [("neighCellInfoList", "a"), ("neighCellInfoList", "b"), ("delay of the cell minus delay of the serving cell of a", "-3"), ("delay of the cell minus delay of the serving cell of b", "12")]]
    [("propagationDelayDifference", "12"), ("propagationDelayDifference", "-3")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistDelaysTold.watch : Watch assistDelaysTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## UL traffic information -/

def assistTraffic := "ul-TrafficInfo"
/-- The transmission is started by 5.3.5.3, after a reconfiguration with sync, and not by the steps of 5.7.4.2. -/
def assistAgain {l : List Act} (x : RrcDeed l) : Bool := !assistActs x
def assistFlows {l : List Act} (x : RrcDeed l) : List String := (assistHeld x assistTraffic).all "flow"
/-- The flows that the message may tell of: T346l does not run for them, or is stopped because the UE sends again after a reconfiguration with sync. -/
def assistFreeFlows {l : List Act} (x : RrcDeed l) : List String := (assistFlows x).filter fun f => assistAgain x || x.isNot (reconfOn (timerRuns "T346l") f)
def assistFlowTimer := reconfStarts "T346l" "ul-TrafficInfoProhibitTimer"
/-- When a UE sends UL traffic information, it starts T346l, with the value of ul-TrafficInfoProhibitTimer, for each QoS flow on which it intends to give information and for which the timer does not run, and for no other flow. When the transmission comes from 5.3.5.3, it first stops T346l for each QoS flow on which it intends to give information, which leaves it free to start it; otherwise it does not stop it. -/
abbrev assistFlowTimers : Rule (RrcDeed [assistFlowTimer, stops "T346l"]) where
  sources := [⟨"38.331", "5.7.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistTells x assistTraffic ∧ (x.isDeed (stops "T346l") → x.done ∨ x.is (reconfOn (timerRuns "T346l") (reconfItem x)))
  demands x := x.done = if x.isDeed assistFlowTimer then (assistFreeFlows x).contains (reconfItem x) else assistAgain x && (assistFlows x).contains (reconfItem x)
  respected := siAfterDeeds (assistStep (reconfOn assistFlowTimer "1 5") [assistOwn assistTraffic "" [("flow", "1 5")]]) [assistProvides assistTraffic]
  broken := siAfterDeeds (assistStep (reconfOn assistFlowTimer "1 5") [assistOwn assistTraffic "" [("flow", "1 5")], reconfOn (timerRuns "T346l") "1 5"]) [assistProvides assistTraffic]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistFlowTimers.watch : Watch assistFlowTimers where read := rrcDeeds [assistFlowTimer, stops "T346l"]

/-- What the UE measures of a flow, and what it tells of its abilities on it. -/
def assistMeasured : List String := ["jitterRange", "burstArrivalTime", "trafficPeriodicity"]
def assistAbilities : List String := ["pdu-SetIdentification", "psi-Identification"]
/-- The UE has not told this of the flow since it was configured to provide UL traffic information, or it has changed since the last message with it. The entries `told` and `changed` of the fact name them. -/
def assistUntold (own : RrcMessage) (what : String) : Bool := !own.says "told" what || own.says "changed" what
/-- A message for UL traffic information has one entry, with pdu-SessionID, for each PDU session, and in it one entry, with qfi, for each QoS flow on which the UE intends to give information and for which T346l did not run, or was stopped because the UE sends again after a reconfiguration with sync. No other flow is there. For each flow:
    jitterRange, burstArrivalTime and trafficPeriodicity each have the latest value measured, if there is one and the UE has not given this information since it was configured to, or its value has changed since it last did; otherwise they are absent;
    pdu-SetIdentification and psi-Identification each say, true or false, whether the UE can identify the PDU Sets, or the PSIs, of the flow, if the UE has not said so since it was configured to or the answer has changed since it last did; otherwise they are absent. -/
abbrev assistTrafficTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x assistTraffic
  demands x := (let own := assistHeld x assistTraffic; let free := assistFreeFlows x; let session (f : String) := (own.get (resumeEntryOf "session" f)).getD ""
  (x.sent.all "pdu-SessionID").eraseDups == x.sent.all "pdu-SessionID" && (x.sent.all "pdu-SessionID").all (free.map session).contains && (free.map session).all (x.sent.all "pdu-SessionID").contains &&
  (free.all fun f => x.sent.says (resumeEntryOf "qfi" (session f)) ((own.get (resumeEntryOf "qfi" f)).getD "")) && ((x.sent.all "pdu-SessionID").all fun s => (x.sent.all (resumeEntryOf "qfi" s)).length == (free.filter fun f => session f == s).length) &&
  free.all fun f => assistMeasured.all (fun p => let w := resumeEntryOf p f; x.sent.get w == if assistUntold own w then own.get w else none) &&
    assistAbilities.all fun p => let w := resumeEntryOf p f; x.sent.get w == if assistUntold own w then some (if own.says "able" w then "true" else "false") else none) = true
  respected := assistMsg [assistProvides assistTraffic] [assistOwn assistTraffic "" [("flow", "1 5"), ("session of 1 5", "1"), ("qfi of 1 5", "5"), ("burstArrivalTime of 1 5", "SFN 3 slot 4"), ("trafficPeriodicity of 1 5", "16"), ("told", "trafficPeriodicity of 1 5"), ("able", "pdu-SetIdentification of 1 5")]]
    [("ul-TrafficInfo", present), ("pdu-SessionID", "1"), ("qfi of 1", "5"), ("burstArrivalTime of 1 5", "SFN 3 slot 4"), ("pdu-SetIdentification of 1 5", "true"), ("psi-Identification of 1 5", "false")]
  broken := assistMsg [assistProvides assistTraffic] [assistOwn assistTraffic "" [("flow", "1 5"), ("session of 1 5", "1"), ("qfi of 1 5", "5"), ("burstArrivalTime of 1 5", "SFN 3 slot 4"), ("told", "pdu-SetIdentification of 1 5"), ("told", "psi-Identification of 1 5")]]
    [("ul-TrafficInfo", present), ("pdu-SessionID", "1"), ("qfi of 1", "5")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistTrafficTold.watch : Watch assistTrafficTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- For each QoS flow of UL traffic information, the UE reports jitterRange only together with burstArrivalTime, or after it has reported burstArrivalTime; and it sets psi-Identification to true only if it sets pdu-SetIdentification to true as well, or had done so before for that flow. -/
abbrev assistTrafficConsistent : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := (let own := assistHeld x assistTraffic
  own.all "flow" |>.all fun f => (!x.sent.has (resumeEntryOf "jitterRange" f) || x.sent.has (resumeEntryOf "burstArrivalTime" f) || own.says "told" (resumeEntryOf "burstArrivalTime" f)) &&
    (!x.sent.says (resumeEntryOf "psi-Identification" f) "true" || x.sent.says (resumeEntryOf "pdu-SetIdentification" f) "true" || (!x.sent.has (resumeEntryOf "pdu-SetIdentification" f) && own.says "told as true" (resumeEntryOf "pdu-SetIdentification" f)))) = true
  respected := assistMsg [assistProvides assistTraffic] [assistOwn assistTraffic "" [("flow", "1 5"), ("session of 1 5", "1"), ("qfi of 1 5", "5"), ("burstArrivalTime of 1 5", "SFN 3 slot 4"), ("jitterRange of 1 5", "ms1 ms2"), ("able", "pdu-SetIdentification of 1 5"), ("able", "psi-Identification of 1 5")]]
    [("ul-TrafficInfo", present), ("pdu-SessionID", "1"), ("qfi of 1", "5"), ("burstArrivalTime of 1 5", "SFN 3 slot 4"), ("jitterRange of 1 5", "ms1 ms2"), ("pdu-SetIdentification of 1 5", "true"), ("psi-Identification of 1 5", "true")]
  broken := assistMsg [assistProvides assistTraffic] [assistOwn assistTraffic "" [("flow", "1 5"), ("jitterRange of 1 5", "ms1 ms2")]] [("ul-TrafficInfo", present), ("pdu-SessionID", "1"), ("qfi of 1", "5"), ("jitterRange of 1 5", "ms1 ms2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistTrafficConsistent.watch : Watch assistTrafficConsistent where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## Relays, gap occasions, sidelink, data collection, reference locations -/

/-- A message for the relay UEs reached over non-3GPP connections has n3c-RelayUE-InfoList, with an entry for each N3C relay UE that is available and for no other. -/
abbrev assistRelaysTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "n3c-RelayUE-InfoList"
  demands x := x.sent.has "n3c-RelayUE-InfoList" ∧ assistSame x.sent (assistHeld x "n3c-RelayUE-InfoList") "N3C-RelayUE-Info of n3c-RelayUE-InfoList" "available N3C relay UE"
  respected := assistMsg [assistProvides "n3c-RelayUE-InfoList"] [assistOwn "n3c-RelayUE-InfoList" "" [("available N3C relay UE", "a")]] [("n3c-RelayUE-InfoList", present), ("N3C-RelayUE-Info of n3c-RelayUE-InfoList", "a")]
  broken := assistMsg [assistProvides "n3c-RelayUE-InfoList"] [assistOwn "n3c-RelayUE-InfoList" "" []] [("n3c-RelayUE-InfoList", present), ("N3C-RelayUE-Info of n3c-RelayUE-InfoList", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistRelaysTold.watch : Watch assistRelaysTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- The ratios that do not go by measGapId, each with the gaps of measGapConfig of which one has to be configured. -/
def assistRatios : List (String × List String) := [("perUE", ["gapUE"]), ("fr1", ["gapFR1", "gapFR2"]), ("fr2", ["gapFR1", "gapFR2"])]
/-- A message for the gap occasion cancellation ratio has in gapOccasionCancelRatio each ratio that the UE prefers, where the gap that it is for is configured under measGapConfig, and no other: perUE for a gap per UE, if gapUE is configured; fr1 for FR1 and fr2 for FR2, if gapFR1 or gapFR2 is configured; if gapToAddModList is configured, one for each gap with a measGapId for which the UE prefers a ratio. -/
abbrev assistRatioTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "gapOccasionCancelRatio"
  demands x := (let own := assistHeld x "gapOccasionCancelRatio"; let set (g : String) := x.is (configuredWith "measGapConfig" g); let listed := if set "gapToAddModList" then own.all "measGapId" else []
  x.sent.has "gapOccasionCancelRatio" && assistRatios.all (fun (f, gaps) => x.sent.get (resumeEntryOf f "gapOccasionCancelRatio") == if gaps.any set then own.get f else none) &&
  x.sent.all "measGapId" == listed && listed.all fun g => x.sent.has (resumeEntryOf "gapOccasionRatio" g) && assistSame x.sent own (resumeEntryOf "gapOccasionRatio" g) (resumeEntryOf "gapOccasionRatio" g)) = true
  respected := assistMsg [assistProvides "gapOccasionCancelRatio"] [configuredWith "measGapConfig" "gapFR1", configuredWith "measGapConfig" "gapToAddModList", assistOwn "gapOccasionCancelRatio" "" [("fr1", "a"), ("perUE", "b"), ("measGapId", "3"), ("gapOccasionRatio of 3", "c")]]
    [("gapOccasionCancelRatio", present), ("fr1 of gapOccasionCancelRatio", "a"), ("measGapId", "3"), ("gapOccasionRatio of 3", "c")]
  broken := assistMsg [assistProvides "gapOccasionCancelRatio"] [configuredWith "measGapConfig" "gapFR1", assistOwn "gapOccasionCancelRatio" "" [("perUE", "b")]] [("gapOccasionCancelRatio", present), ("perUE of gapOccasionCancelRatio", "b")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistRatioTold.watch : Watch assistRatioTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- Each grant assistance for NR sidelink: its field, what configures it, the parts of each entry that have to be there and those that may be. -/
def assistSidelink : List (String × String × List String × List String) :=
  [("sl-UE-AssistanceInformationNR", "sl-AssistanceConfigNR", ["trafficPeriodicity", "timingOffset", "messageSize", "sl-QoS-FlowIdentity"], []), ("sl-PRS-UE-AssistanceInformationNR", "sl-PRS-AssistanceConfigNR", ["sl-PRS-Periodicity"], ["sl-PRS-Priority", "sl-PRS-DelayBudget", "sl-PRS-Bandwidth"])]
/-- A message for the grant assistance of NR sidelink has sl-UE-AssistanceInformationNR if the UE is configured to provide it for communication, and sl-PRS-UE-AssistanceInformationNR if it is configured to provide it for positioning, and neither otherwise. The first has an entry for each traffic pattern of the sidelink logical channels set up for NR sidelink communication: the periodicity of the arrival of data and its timing offset to subframe 0 of SFN 0, as the UE estimates them, the largest transport block size that the observed traffic needs, and the sidelink QoS flow. The second has an entry for each SL-PRS resource wanted: the periodicity of the transmission and, where given, the priority, the delay budget and the bandwidth as upper layers provide them. -/
abbrev assistSidelinkTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistSidelink.any fun (f, _) => assistTells x f
  demands x := (let own := assistHeld x "grant assistance for NR sidelink"
  assistSidelink.all fun (f, config, musts, mays) => x.sent.has f == x.is (assistSet config) && (!x.is (assistSet config) || (!(x.sent.all f).isEmpty && assistSame x.sent own f f && (x.sent.all f).all fun e =>
    musts.all (fun p => x.sent.has (resumeEntryOf p e)) && (musts ++ mays).all fun p => assistSame x.sent own (resumeEntryOf p e) (resumeEntryOf p e)))) = true
  respected := assistMsg [assistProvides "sl-PRS-UE-AssistanceInformationNR"] [assistSet "sl-PRS-AssistanceConfigNR", assistOwn "grant assistance for NR sidelink" "" [("sl-PRS-UE-AssistanceInformationNR", "p1"), ("sl-PRS-Periodicity of p1", "ms100")] [("sl-PRS-Priority of p1", 2)]]
    [("sl-PRS-UE-AssistanceInformationNR", "p1"), ("sl-PRS-Periodicity of p1", "ms100")] [("sl-PRS-Priority of p1", 2)]
  broken := assistMsg [assistProvides "sl-UE-AssistanceInformationNR"] [assistSet "sl-AssistanceConfigNR"] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistSidelinkTold.watch : Watch assistSidelinkTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for applicability has applicabilityReportList with one entry, with applicabilityCellId, for each serving cell that has a configuration whose applicability status has changed: a CSI-ReportConfig with csi-InferencePrediction, or, unless disableApplicabilityCSI-ReportConfig is configured, with configurationForBM-PredictionAndDataCollection and a reportQuantity-r19 of p-CRI, p-SSB-Index, p-CRI-RSRP or p-SSB-Index-RSRP; or an ApplicabilitySetConfigCSI that the UE stores.
    In the entry there is one for each such configuration, with its reportConfigId or its applicabilitySetConfigId, its applicabilityStatus, and releaseConfigurationPreference if this is inapplicable and the UE prefers the configuration released, and not otherwise. No other cell or configuration is there. -/
abbrev assistApplicabilityTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "applicabilityReportList" ∧ assistAgain x = false
  demands x := x.sent.has "applicabilityReportList" ∧ reconfApplicabilityRight x
  respected := assistMsg [assistProvides "applicabilityReportList"] [resumePredicts "1" "4", reconfStatusChanged "1" "4", resumePrefersRelease "1" "4", resumePredicts "1" "5"]
    [("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "4"), (resumeStatusOf "1" "4", "inapplicable"), ("releaseConfigurationPreference of 1 4", "true")] [] [(resumeStatusOf "1" "4", "inapplicable")]
  broken := assistMsg [assistProvides "applicabilityReportList"] [resumePredicts "1" "4", reconfStatusChanged "1" "4", resumePredicts "1" "5"]
    [("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "5"), (resumeStatusOf "1" "5", "applicable")] [] [(resumeStatusOf "1" "4", "inapplicable"), (resumeStatusOf "1" "5", "applicable")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistApplicabilityTold.watch : Watch assistApplicabilityTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- Facts on UE-side data collection: this candidate configuration is configured for the serving cell by dataCollectionPreferenceConfig, or stored; the UE prefers it; it collects data with this CSI-ReportConfig of the serving cell, and prefers to stop it. The UE prefers to be configured with radio resources to perform data collection; without this fact it no longer does. -/
def assistCandidateConfig (cell id : String) : Act := { verb := "has the candidate configuration for UE-side data collection in the serving cell", name := cell, value := id }
def assistPreferredConfig (cell id : String) : Act := { verb := "prefers for UE-side data collection the candidate configuration of the serving cell", name := cell, value := id }
def assistCollectsWith (cell id : String) : Act := { verb := "collects data on the UE side with the CSI-ReportConfig of the serving cell", name := cell, value := id }
def assistWantsStop (cell id : String) : Act := { verb := "prefers to stop the UE-side data collection of the CSI-ReportConfig of the serving cell", name := cell, value := id }
def assistWantsToCollect := fact "with a preference to be configured with radio resources for UE-side data collection"
def assistPairs {l : List Act} (x : RrcDeed l) (verb : String) : List (String × String) := (x.known.filter (·.verb == verb)).map fun a => (a.name, a.value)
/-- A list of serving cells, and for each the list of its identities, hold these pairs, each cell once, and no other. -/
def assistPairsRight (m : RrcMessage) (cells ids : String) (due : List (String × String)) : Bool :=
  (m.all cells).eraseDups == m.all cells && due.all (fun (c, i) => (m.all cells).contains c && (m.all (resumeEntryOf ids c)).contains i) && (m.all cells).all fun c => (due.map (·.1)).contains c && (m.all (resumeEntryOf ids c)).all fun i => due.contains (c, i)
/-- A message for UE-side data collection has dataCollectionPreference.
    If the UE prefers to be given radio resources to collect data: dataCollectionRequest if it is configured with dataCollectionPreferenceConfig and has no candidate configuration; if it has some, dataCollectionPreferredConfigurationList, with an entry for each serving cell where it prefers one or more of them, with the index of the cell in dataCollectionServCellIndex and the identities of those that it prefers in dataCollectionCandidateIdList.
    If it no longer prefers this: dataCollectionStopConfigurationList, with an entry for each serving cell where it prefers to stop a data collection that goes with a CSI-ReportConfig, with the index of the cell in dataCollectionStopServCellIndex and the reportConfigIds of those to stop in dataCollectionIdList. Each of the three is absent outside its case. -/
abbrev assistCollectionTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "dataCollectionPreference"
  demands x := (let wants := x.is assistWantsToCollect; let candidates := assistPairs x (assistCandidateConfig "" "").verb
  x.sent.has "dataCollectionPreference" && x.sent.has "dataCollectionRequest" == (wants && candidates.isEmpty && x.is (assistSet "dataCollectionPreferenceConfig")) &&
  assistPairsRight x.sent "dataCollectionPreferredConfigurationList" "dataCollectionCandidateIdList" (if wants then (assistPairs x (assistPreferredConfig "" "").verb).filter candidates.contains else []) &&
  assistPairsRight x.sent "dataCollectionStopConfigurationList" "dataCollectionIdList" (if wants then [] else (assistPairs x (assistWantsStop "" "").verb).filter (assistPairs x (assistCollectsWith "" "").verb).contains)) = true
  respected := assistMsg [assistProvides "dataCollectionPreference"] [assistSet "dataCollectionPreferenceConfig", assistWantsToCollect, assistCandidateConfig "0" "1", assistCandidateConfig "0" "2", assistPreferredConfig "0" "2"]
    [("dataCollectionPreference", present), ("dataCollectionPreferredConfigurationList", "0"), ("dataCollectionCandidateIdList of 0", "2")]
  broken := assistMsg [assistProvides "dataCollectionPreference"] [assistSet "dataCollectionPreferenceConfig", assistCollectsWith "0" "7", assistWantsStop "0" "7"] [("dataCollectionPreference", present), ("dataCollectionRequest", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistCollectionTold.watch : Watch assistCollectionTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the logging for network-side data collection has loggedDataCollectionAssistance; in it lowPowerState, true, if the UE has entered a low power state, and not otherwise; and memoryStatus: full if the memory reserved for the logging is full; otherwise aboveThreshold if loggedDataCollectionMemoryThreshold is configured and the logged data has reached it; otherwise absent. -/
abbrev assistLoggingTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "loggedDataCollectionAssistance"
  demands x := x.sent.has "loggedDataCollectionAssistance" ∧ x.sent.get "lowPowerState of loggedDataCollectionAssistance" = (if x.is assistPowerLow then some "true" else none) ∧
    x.sent.get "memoryStatus of loggedDataCollectionAssistance" = if x.is assistMemoryFull then some "full" else if x.is assistThresholdSet && x.is assistMemoryHigh then some "aboveThreshold" else none
  respected := assistMsg [assistProvides "loggedDataCollectionAssistance"] [assistThresholdSet, assistMemoryHigh, assistMemoryFull] [("loggedDataCollectionAssistance", present), ("memoryStatus of loggedDataCollectionAssistance", "full")]
  broken := assistMsg [assistProvides "loggedDataCollectionAssistance"] [assistThresholdSet, assistMemoryHigh, assistPowerLow] [("loggedDataCollectionAssistance", present), ("memoryStatus of loggedDataCollectionAssistance", "aboveThreshold")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistLoggingTold.watch : Watch assistLoggingTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- Fact: the reference location at this place of refLocList, counted from 1, is one of those closest to the UE, as many as closestLocsToReport says. -/
def assistIsClosest (place : Nat) : Act := { verb := "has among its closest reference locations, as many as closestLocsToReport says, that of refLocList at", value := toString place }
/-- A UE with all of this to tell at once. -/
def assistTellsAll : RrcDeed [submission ueAssistanceInformation] := assistJoined
  [assistOnlyAsked.respected, assistDelayTold.respected, assistReleaseTold.respected, assistChoiceTold.respected, assistUlGapTold.respected, assistHeatTold.respected, assistDrxTold.respected, assistBandwidthTold.respected, assistNotAboveActive.respected, assistLayersTold.respected, assistOffsetTold.respected, assistOffsetLongEnough.respected, assistOnlyServedRanges.respected, assistTdmTold.respected, assistRangesTold.respected, assistPrioritiesTold.respected, assistBandLimitsTold.respected, assistGapNeedsTold.respected, assistRlmTold.respected, assistBfdTold.respected, assistSdtTold.respected, assistPresenceTold.respected, assistDelaysTold.respected, assistTrafficConsistent.respected, assistRelaysTold.respected, assistRatioTold.respected, assistSidelinkTold.respected, assistApplicabilityTold.respected, assistCollectionTold.respected, assistLoggingTold.respected,
   assistMsg [assistProvides "assisted-SSB-MTC-MG-Report"] [assistIsClosest 2] [("assisted-SSB-MTC-MG-Report", "0100000")]]
/-- A message for the closest reference locations has assisted-SSB-MTC-MG-Report, seven bits: the bit at a place is 1 if the reference location at the same place of refLocList, the first bit for the first one, is among the closest to the UE, as many as closestLocsToReport says, and 0 if it is not. -/
abbrev assistLocationsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "assisted-SSB-MTC-MG-Report"
  demands x := (let bits := assistBits ((x.sent.get "assisted-SSB-MTC-MG-Report").getD ""); bits.length == 7 && bits.all fun (b, i) => b == if x.is (assistIsClosest (i + 1)) then '1' else '0') = true
  respected := assistTellsAll
  broken := assistMsg [assistProvides "assisted-SSB-MTC-MG-Report"] [assistIsClosest 2] [("assisted-SSB-MTC-MG-Report", "0000010")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistLocationsTold.watch : Watch assistLocationsTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## The criterion for a stationary UE -/

/-- Cause: the UE has a new L3 measurement of the SS-RSRP of its PCell. Fact: this SS-RSRP, its reference and SSearchDeltaP-StationaryConnected, in dB; the first two are counted from the same low level, so that they are not negative. -/
def assistMeasures := meetsInRrc "L3 measurement of the SS-RSRP of the PCell"
def assistLevels (current reference delta : Nat) : Act := { verb := "has for the criterion of 5.7.4.4 the SS-RSRP, its reference and SSearchDeltaP-StationaryConnected", about := pack ([current, reference, delta] : List Nat) }
def assistLevelsOf {l : List Act} (x : RrcDeed l) : Option (List Nat) := (x.known.find? fun a => a.verb == (assistLevels 0 0 0).verb).map fun a => unpack a.about
/-- The reference minus the current level is below the delta. -/
def assistMeets4 (v : List Nat) : Bool := decide (v.getD 1 0 < v.getD 0 0 + v.getD 2 0)
def assistCriterionMet := considering "relaxed measurement criterion for a stationary UE" "met"
/-- The UE takes the relaxed measurement criterion for a stationary UE as met when the reference SS-RSRP of its PCell minus its current L3 SS-RSRP, both based on SSB, is less than SSearchDeltaP-StationaryConnected, and not otherwise. -/
abbrev assistCriterion : Rule (RrcDeed [assistCriterionMet]) where
  sources := [⟨"38.331", "5.7.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after assistMeasures ∧ (assistLevelsOf x).isSome
  demands x := x.done = (assistLevelsOf x).any assistMeets4
  respected := upon assistMeasures assistCriterionMet [assistLevels 60 64 6]
  broken := upon assistMeasures assistCriterionMet [assistLevels 60 66 6]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistCriterion.watch : Watch assistCriterion where read := rrcDeeds [assistCriterionMet]

/-- Causes: the RRC reconfiguration procedure ends; MAC has completed a random access procedure after a reconfigurationWithSync in spCellConfig was applied; lower layers say that a RACH-less handover or an LTM cell switch is completed for the cell group. -/
def assistReconfigured := meetsInRrc "end of the RRC reconfiguration procedure"
def assistAccessed := toldByLower "successful completion of a random access procedure after reconfigurationWithSync was applied"
def assistSwitched := toldByLower "successful completion of a RACH-less handover or an LTM cell switch for the cell group"
/-- Facts: the RRCReconfiguration just applied has rrm-MeasRelaxationReportingConfig; the criterion has not been met for TSearchDeltaP-StationaryConnected. -/
def assistCriterionGiven := fact "with rrm-MeasRelaxationReportingConfig in the RRCReconfiguration just applied"
def assistLongUnmet := fact "with the criterion of 5.7.4.4 not met for TSearchDeltaP-StationaryConnected"
def assistResetsReference := setsValue "SS-RSRPRefStationaryConnected" "current SS-RSRP of the PCell"
def assistReferenceDue {l : List Act} (x : RrcDeed l) : Bool :=
  let set := x.is (assistSet "rrm-MeasRelaxationReportingConfig")
  (x.after assistReconfigured && x.is assistCriterionGiven) || ((x.after assistAccessed || x.after assistSwitched) && set) || (x.after assistMeasures && set && ((assistLevelsOf x).any (fun v => decide (v.getD 1 0 < v.getD 0 0)) || x.is assistLongUnmet))
/-- The UE sets the reference SS-RSRP of its PCell to the current SS-RSRP in these cases and no other: at the end of an RRC reconfiguration whose message has rrm-MeasRelaxationReportingConfig; while the criterion is configured, once MAC has completed a random access procedure after a reconfigurationWithSync was applied, or when lower layers say that a RACH-less handover or an LTM cell switch is completed for the cell group; when the current SS-RSRP is above the reference; when the criterion has not been met for TSearchDeltaP-StationaryConnected. -/
abbrev assistReference : Rule (RrcDeed [assistResetsReference]) where
  sources := [⟨"38.331", "5.7.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := [assistReconfigured, assistAccessed, assistSwitched, assistMeasures].any x.after
  demands x := x.done = assistReferenceDue x
  respected := upon assistMeasures assistResetsReference [assistSet "rrm-MeasRelaxationReportingConfig", assistLevels 66 64 6]
  broken := upon assistMeasures assistResetsReference [assistSet "rrm-MeasRelaxationReportingConfig", assistLevels 60 64 6]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistReference.watch : Watch assistReference where read := rrcDeeds [assistResetsReference]

/-! ## What the network takes from the message -/

/-- The fields whose absence has a meaning, each with the field that holds it. -/
def assistSilences : List (String × String) :=
  (assistDrxParts.map fun p => (p, "drx-Preference")) ++ [("reducedMaxBW-FR1", "maxBW-Preference"), ("reducedMaxBW-FR2", "maxBW-Preference"), ("reducedMaxBW-FR2-2", "maxBW-PreferenceFR2-2"), ("reducedMaxBW-FR1", "overheatingAssistance"), ("reducedMaxBW-FR2", "overheatingAssistance"), ("reducedMaxBW-FR2-2", "overheatingAssistance"), ("timeOffset", "lpwus-OffsetPreference")] ++
  (assistSlotsNarrow.map fun p => (p, "minSchedulingOffsetPreference")) ++ assistSlotsWide.map fun p => (p, "minSchedulingOffsetPreferenceExt")
/-- Deed of the network: it takes the UE as having no preference on what this field carries. -/
def assistTakesNone (p outer : String) : Act := considering ("preference of the UE on " ++ resumeEntryOf p outer) "none"
def assistSilenceDeeds : List Act := assistSilences.map fun (p, outer) => assistTakesNone p outer
/-- The network that receives one of these fields without one of its parts takes it that the UE has no preference on that part, and does not take it so when the part is there: in drx-Preference, the long cycle, the inactivity timer, the short cycle and the short cycle timer; in maxBW-Preference, maxBW-PreferenceFR2-2 and overheatingAssistance, the aggregated bandwidth of each frequency range; in minSchedulingOffsetPreference and minSchedulingOffsetPreferenceExt, K0 and K2 for each subcarrier spacing; in lpwus-OffsetPreference, the time offset. -/
abbrev assistSilenceMeans : Rule (RrcDeed assistSilenceDeeds) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.got ueAssistanceInformation ∧ assistSilences.any fun (p, outer) => x.isDeed (assistTakesNone p outer) && x.message.has outer
  demands x := x.done = assistSilences.any fun (p, outer) => x.isDeed (assistTakesNone p outer) && !x.message.has (resumeEntryOf p outer)
  respected := gets { name := ueAssistanceInformation, fields := [("drx-Preference", present)] } (assistTakesNone "preferredDRX-LongCycle" "drx-Preference")
  broken := gets { name := ueAssistanceInformation, fields := [("drx-Preference", present), ("preferredDRX-LongCycle of drx-Preference", "ms40")] } (assistTakesNone "preferredDRX-LongCycle" "drx-Preference")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistSilenceMeans.watch : Watch assistSilenceMeans where read := rrcDeeds assistSilenceDeeds

/-- Cause: the network needs to know whether the UE identifies the PDU Sets, or the PSIs, of a QoS flow. Fact: it has received this field for the flow. Deed: it takes it as false. -/
def assistAsksAbility := meetsInRrc "need to know what the UE identifies of a QoS flow"
def assistReceivedFor (field flow : String) : Act := { verb := "has received from the UE for a QoS flow", name := field, value := flow }
def assistTakesFalse (field : String) : Act := considering (field ++ " of the QoS flow") "false"
/-- As long as the network has not received pdu-SetIdentification for a QoS flow, it takes it as false; the same for psi-Identification. -/
abbrev assistAbilityUnknown : Rule (RrcDeed (assistAbilities.map assistTakesFalse)) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.after assistAsksAbility ∧ assistAbilities.any fun p => x.isDeed (assistTakesFalse p) && x.isNot (assistReceivedFor p (reconfItem x))
  demands x := x.done = true
  respected := upon assistAsksAbility (reconfOn (assistTakesFalse "psi-Identification") "1 5") [assistReceivedFor "pdu-SetIdentification" "1 5"]
  broken := upon assistAsksAbility (reconfOn (assistTakesFalse "pdu-SetIdentification") "1 5") [assistReceivedFor "pdu-SetIdentification" "1 6"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistAbilityUnknown.watch : Watch assistAbilityUnknown where read := rrcDeeds (assistAbilities.map assistTakesFalse)

end FiveG.NrRrc
