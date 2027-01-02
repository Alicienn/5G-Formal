import FiveG.NrRrc.UeInfoFields
import FiveG.NrRrc.FailReport
import FiveG.NrRrc.AssistMore
import FiveG.NrRrc.AssistRest

/-! What the first readings found missing in the reports of the UE (38.331 5.7.10.3, UEInformationResponse, UEAssistanceInformation): fields of the report of a failure, the contents of a logged entry, the end of the idle measurements, the bearer and the ranges of UEAssistanceInformation, and the lowest of two limits. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## UEInformationResponse -/

/-- The fields of the report of a failure that are about the last PCell: the PCell where the radio link failed, or the source PCell of the handover that failed. Each is named with what the UE holds it from. -/
def ueInfoOfLastPCell : List (String × String) := [("c-RNTI", "C-RNTI used in the last PCell"), ("measResultLastServCellRSSI", "RSSI on the frequency of the last PCell")]

/-- In rlf-Report, c-RNTI is the C-RNTI that the UE used in the PCell when the radio link failed, or in the source PCell when the handover failed; measResultLastServCellRSSI, if it is there, is the RSSI measured for the frequency of this same cell. -/
abbrev ueInfoLastPCellTold : Rule (RrcDeed [submission ueInformationResponse]) where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x = true
  demands x := (ueInfoOfLastPCell.all fun r => if r.1 == "c-RNTI" then ((ueInfoHeld x ueInfoFailure).get r.2).all fun v => x.sent.get (ueInfoInRlf r.1) == some v else !x.sent.has (ueInfoInRlf r.1) || x.sent.get (ueInfoInRlf r.1) == (ueInfoHeld x ueInfoFailure).get r.2) = true
  respected := ueInfoFailed [("failure", ueInfoHofKind), ("C-RNTI used in the last PCell", "4601"), ("RSSI on the frequency of the last PCell", "31")] [] [("connectionFailureType", "hof"), ("c-RNTI", "4601"), ("measResultLastServCellRSSI", "31")]
  broken := ueInfoFailed [("failure", ueInfoHofKind), ("C-RNTI used in the last PCell", "4601")] [] [("connectionFailureType", "hof"), ("c-RNTI", "4602")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoLastPCellTold.watch : Watch ueInfoLastPCellTold where read := rrcDeeds [submission ueInformationResponse]

def ueInfoFailedFrequency := "carrierFreq of failedPCellId"
def ueInfoBandFrequency := "ARFCN of the cell that failed, in the frequency band used when the failure occurred"

/-- Where failedPCellId has a carrier frequency, its ARFCN is the one of the frequency band in which the UE transmitted and received when the failure occurred, and not that of another band with the same frequency. -/
abbrev ueInfoFrequencyOfBand : Rule (RrcDeed [submission ueInformationResponse]) where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoTellsFailure x = true ∧ x.sent.has (ueInfoInRlf ueInfoFailedFrequency) = true ∧ (ueInfoHeld x ueInfoFailure).has ueInfoBandFrequency = true
  demands x := x.sent.get (ueInfoInRlf ueInfoFailedFrequency) = (ueInfoHeld x ueInfoFailure).get ueInfoBandFrequency
  respected := ueInfoFailed [("failure", reestRlf), (ueInfoBandFrequency, "620000")] [] [("connectionFailureType", "rlf"), (ueInfoFailedFrequency, "620000")]
  broken := ueInfoFailed [("failure", reestRlf), (ueInfoBandFrequency, "620000")] [] [("connectionFailureType", "rlf"), (ueInfoFailedFrequency, "636000")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFrequencyOfBand.watch : Watch ueInfoFrequencyOfBand where read := rrcDeeds [submission ueInformationResponse]

/-- Matter: what the UE knows of its failed setups and resumptions, for each entry of its reports on them. -/
def ueInfoAttempts := "failed setups and resumptions"
def ueInfoInARow (entry : String) : String := resumeEntryOf "latest number of failed setups and resumptions in a row in the cell" entry

/-- In a report on a failed establishment or resumption, numberOfConnFail is the latest number of setup or resume procedures that failed one after the other in the same cell, whatever changes of RRC state came between them. -/
abbrev ueInfoFailedInARow : Rule (RrcDeed [submission ueInformationResponse]) where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x = true ∧ (ueInfoFound x ueInfoAttempts).isSome = true
  demands x := ((x.sent.all "connEstFailReport" ++ x.sent.all "connEstFailReportList").all fun e => ((ueInfoHeld x ueInfoAttempts).number (ueInfoInARow e)).all fun n => x.sent.number (resumeEntryOf "numberOfConnFail" e) == some n) = true
  respected := ueInfoReply [("connEstFailReportReq", "true")] [asSecurityOn, establishmentReportHeld, establishmentReportOurs, ueInfoHolds "VarConnEstFailReport" [("connEstFailReport", "e1")] [("time since the failure of e1", 30)], ueInfoHolds ueInfoAttempts [] [(ueInfoInARow "e1", 3)]] [("connEstFailReport", "e1")] [("timeSinceFailure of e1", 30), ("numberOfConnFail of e1", 3)]
  broken := ueInfoReply [("connEstFailReportReq", "true")] [asSecurityOn, establishmentReportHeld, establishmentReportOurs, ueInfoHolds "VarConnEstFailReport" [("connEstFailReport", "e1")] [("time since the failure of e1", 30)], ueInfoHolds ueInfoAttempts [] [(ueInfoInARow "e1", 3)]] [("connEstFailReport", "e1")] [("timeSinceFailure of e1", 30), ("numberOfConnFail of e1", 1)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoFailedInARow.watch : Watch ueInfoFailedInARow where read := rrcDeeds [submission ueInformationResponse]

/-! ## The UE information procedure (5.7.10.3) -/

/-- Each logged entry that the answer has in logMeasInfoList is there with all the information that VarLogMeasReport stores for it: no field that the UE logged in this entry is left out or changed. -/
abbrev ueInfoWholeEntries : Rule (RrcDeed [submission ueInformationResponse]) where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAnswers x = true ∧ x.sent.has ueInfoLogged = true
  demands x := ((x.sent.all ueInfoLogged).all fun e => let own := ueInfoHeld x "VarLogMeasReport"; (own.fields.all fun (f, v) => !f.endsWith (" of " ++ e) || x.sent.says f v) && own.numbers.all fun (f, n) => !f.endsWith (" of " ++ e) || x.sent.number f == some n) = true
  respected := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("traceReference", "ref"), ("traceRecordingSessionRef", "s"), ("tce-Id", "c"), ("logMeasInfoList", "1"), ("bt-LocationInfo of 1", "b"), ("measResultServingCell of 1", "m")]] ([("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("traceReference of logMeasReport", "ref"), ("traceRecordingSessionRef of logMeasReport", "s"), ("tce-Id of logMeasReport", "c"), (ueInfoLogged, "1"), ("bt-LocationInfo of 1", "b"), ("measResultServingCell of 1", "m")])
  broken := ueInfoReply [("logMeasReportReq", "true")] [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("traceReference", "ref"), ("traceRecordingSessionRef", "s"), ("tce-Id", "c"), ("logMeasInfoList", "1"), ("bt-LocationInfo of 1", "b"), ("measResultServingCell of 1", "m")]] ([("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("traceReference of logMeasReport", "ref"), ("traceRecordingSessionRef of logMeasReport", "s"), ("tce-Id of logMeasReport", "c"), (ueInfoLogged, "1"), ("bt-LocationInfo of 1", "b")])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoWholeEntries.watch : Watch ueInfoWholeEntries where read := rrcDeeds [submission ueInformationResponse]

/-- A request with idleModeMeasurementReq makes the UE discard VarMeasIdleReport, if this has measurements of cells other than the PCell, once lower layers confirm that UEInformationResponse was delivered. It does so even if the answer had no idle or inactive result, as when none was still valid. -/
abbrev ueInfoDiscardsIdleResults : Rule (RrcDeed [discarding "VarMeasIdleReport"]) where
  sources := [⟨"38.331", "5.7.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ueInfoDelivered = true ∧ x.answered.name = ueInformationResponse ∧ x.pending.name = ueInformationRequest ∧ resumeIdleAsked x x.pending = true
  demands x := x.done = true
  respected := { (upon ueInfoDelivered (discarding "VarMeasIdleReport") [asSecurityOn, resumeNrIdleResults] : RrcDeed [discarding "VarMeasIdleReport"]) with answered := { name := ueInformationResponse }, pending := { name := ueInformationRequest, fields := [("idleModeMeasurementReq", "true")] } }
  broken := { (upon ueInfoDelivered (discarding "VarMeasIdleReport") [asSecurityOn, resumeNrIdleResults] false : RrcDeed [discarding "VarMeasIdleReport"]) with answered := { name := ueInformationResponse }, pending := { name := ueInformationRequest, fields := [("idleModeMeasurementReq", "true")] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoDiscardsIdleResults.watch : Watch ueInfoDiscardsIdleResults where read := rrcDeeds [discarding "VarMeasIdleReport"]

/-! ## UEAssistanceInformation -/

/-- Deed: the UE sends UEAssistanceInformation with this bearer, logical channel or RLC mode. -/
def assistSentWith (what : String) : Act := { verb := "sends UEAssistanceInformation with", name := what }
def assistTransports : List (String × Bool) := [("SRB0", false), ("SRB1", true), ("SRB2", false), ("SRB3", true), ("SRB4", false), ("SRB5", false), ("SRB6", false), ("CCCH", false), ("DCCH", true), ("RLC TM", false), ("RLC UM", false), ("RLC AM", true)]

/-- UEAssistanceInformation is a message of SRB1 or SRB3, on the DCCH logical channel, with the acknowledged mode of RLC: the UE sends it with no other bearer, channel or mode. -/
abbrev assistTransport : Rule (RrcDeed (assistTransports.map fun t => assistSentWith t.1)) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := assistTransports.contains (x.deed.name, true) = true
  respected := upon assistTurn (assistSentWith "SRB3") [asSecurityOn]
  broken := upon assistTurn (assistSentWith "RLC UM") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistTransport.watch : Watch assistTransport where read := rrcDeeds (assistTransports.map fun t => assistSentWith t.1)

/-- The limits of the fields of UEAssistanceInformation that are numbers, and the most entries that its lists have.
From: 38.331 UEAssistanceInformation -/
def assistNumberRanges : List (String × Nat × Nat) :=
  [("preferredDRX-ShortCycleTimer", 1, 16), ("reducedMIMO-LayersFR1-DL", 1, 8), ("reducedMIMO-LayersFR1-UL", 1, 4), ("reducedMIMO-LayersFR2-DL", 1, 8), ("reducedMIMO-LayersFR2-UL", 1, 4), ("reducedMIMO-LayersFR2-2-DL", 1, 8), ("reducedMIMO-LayersFR2-2-UL", 1, 4),
   ("reducedCCsDL", 0, 31), ("reducedCCsUL", 0, 31), ("musim-MIMO-Layers-DL", 1, 8), ("musim-MIMO-Layers-UL", 1, 4)] ++ assistCcLimits.map (fun f => (f, 1, 32)) ++
  [("ul-GapFR2-PatternPreference", 0, 3), ("timingOffset", 0, 10239), ("startOffset", 0, 10239), ("slotOffset", 0, 31), ("trafficPeriodicity", 1, 640000), ("referenceSFN", 0, 1023), ("referenceSlot", 0, 639), ("sl-PRS-Priority", 1, 8), ("sl-PRS-DelayBudget", 0, 1023)]
def assistListSizes : List (String × Nat) := [("propagationDelayDifference", 4), (assistGapList, 4), (assistPriorities, 3), ("n3c-RelayUE-InfoList", 8), ("musim-CellToRelease", 32), ("musim-CellToAffectList", 32)]
/-- A difference of delays in milliseconds, written in digits with a sign if it is negative, is between -270 and 270. -/
def assistDelayFits (v : String) : Bool := (List.range 271).any fun n => v == toString n || v == "-" ++ toString n

/-- The values of UEAssistanceInformation fit its ASN.1. Each number is within the range of its field, as `assistNumberRanges` has them: for example 1 to 8 MIMO layers in downlink and 1 to 4 in uplink, 1 to 32 component carriers for MUSIM. A difference of propagation delays is from -270 to 270 ms, and there are at most 4 of them. musim-GapPreferenceList has at most 4 gaps, musim-GapPriorityPreferenceList at most 3 priorities, n3c-RelayUE-InfoList at most 8 relays, and the lists of serving cells of MUSIM at most 32 cells. -/
abbrev assistWithinRanges : Rule (RrcDeed [submission ueAssistanceInformation]) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x = true
  demands x := (x.sent.numbers.all fun (f, n) => assistNumberRanges.all fun (g, least, most) => !(f == g || f.startsWith (g ++ " of ")) || (decide (least ≤ n) && decide (n ≤ most))) = true ∧ (assistListSizes.all fun (f, most) => decide ((x.sent.all f).length ≤ most)) = true ∧ (x.sent.all "propagationDelayDifference").all assistDelayFits = true
  respected := assistMsg [assistProvides "propagationDelayDifference"] [] [("propagationDelayDifference", "-270"), ("propagationDelayDifference", "12")]
  broken := assistMsg [assistProvides "propagationDelayDifference"] [] [("propagationDelayDifference", "271")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistWithinRanges.watch : Watch assistWithinRanges where read := rrcDeeds [submission ueAssistanceInformation]

/-- Fact of the network: what the UE capability allows at most on the bands, under the same names as in `assistGivesBands`. -/
def assistAllowsBands (numbers : List (String × Nat)) : Act := { verb := "knows of the UE capability that it allows at most", about := pack ({ numbers := numbers } : RrcMessage) }
/-- All the limits known for this number: that of the UE capability, and those that the UE told for MUSIM on bands that the configuration has. -/
def assistLimitsOn {l : List Act} (x : RrcDeed l) (p : String) : List Nat :=
  let allowed : List RrcMessage := (x.known.filter (·.verb == (assistAllowsBands []).verb)).map fun a => unpack a.about
  (allowed ++ assistToldOf x (assistToldRestricted [] []).verb).filterMap (·.number p)

/-- For a band or a combination of bands that the UE restricts for MUSIM, what it supports at most is the lowest of two values: the one that it told in musim-AffectedBandsList, and the one of its UE capability. This goes for the MIMO layers and for the bandwidth, in downlink and in uplink. A configuration on these bands that goes above either value is beyond what the UE supports. -/
abbrev assistLowestCounts : Rule (RrcDeed [FiveG.NrIdle.kind (assistGivesBands [])]) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .should
  actors := ["network"]
  applies x := x.done = true ∧ (assistToldOf x (assistToldRestricted [] []).verb).isEmpty = false
  demands x := ((generalContent x).numbers.all fun (p, n) => (assistLimitsOn x p).all fun most => decide (n ≤ most)) = true
  respected := upon assistToConfigure (assistGivesBands ["1"] [("musim-MIMO-Layers-DL of 1", 2)]) [assistToldRestricted ["1"] [("musim-MIMO-Layers-DL of 1", 4)], assistAllowsBands [("musim-MIMO-Layers-DL of 1", 2)]]
  broken := upon assistToConfigure (assistGivesBands ["1"] [("musim-MIMO-Layers-DL of 1", 4)]) [assistToldRestricted ["1"] [("musim-MIMO-Layers-DL of 1", 4)], assistAllowsBands [("musim-MIMO-Layers-DL of 1", 2)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistLowestCounts.watch : Watch assistLowestCounts where read := rrcDeeds [FiveG.NrIdle.kind (assistGivesBands [])]

/-- One UE reports a radio link failure; another its failed setups; a third its log; a fourth has no valid idle result to tell, and discards what it had. -/
def reportRepairScenario : List Event := siCourse
  [siPlain (receivesRrc { name := ueInformationRequest, fields := [("rlf-ReportReq", "true")] }) [asSecurityOn, setupRlfHere, setupRplmnInRlf, ueInfoHolds "VarRLF-Report" [("rlf-Report", "f")] [("time since the last failure", 90)], ueInfoHolds ueInfoFailure [("failure", reestRlf), ("C-RNTI used in the last PCell", "4601"), (ueInfoBandFrequency, "620000")]]
     [submitsRrc { name := ueInformationResponse, fields := [("rlf-Report", "f"), ("connectionFailureType of rlf-Report", "rlf"), ("c-RNTI of rlf-Report", "4601"), (ueInfoInRlf ueInfoFailedFrequency, "620000")], numbers := [("timeSinceFailure of rlf-Report", 90)] }],
   siPlain (receivesRrc { name := ueInformationRequest, fields := [("connEstFailReportReq", "true")] }) [asSecurityOn, establishmentReportHeld, establishmentReportOurs, ueInfoHolds "VarConnEstFailReport" [("connEstFailReport", "e1")] [("time since the failure of e1", 30)], ueInfoHolds ueInfoAttempts [] [(ueInfoInARow "e1", 3)]]
     [submitsRrc { name := ueInformationResponse, fields := [("connEstFailReport", "e1")], numbers := [("timeSinceFailure of e1", 30), ("numberOfConnFail of e1", 3)] }],
   siPlain (receivesRrc { name := ueInformationRequest, fields := [("logMeasReportReq", "true")] }) [asSecurityOn, setupLogsForNetwork, ueInfoHolds "VarLogMeasReport" [("absoluteTimeInfo", "t"), ("traceReference", "ref"), ("traceRecordingSessionRef", "s"), ("tce-Id", "c"), ("logMeasInfoList", "1"), ("bt-LocationInfo of 1", "b"), ("measResultServingCell of 1", "m")]]
     [submitsRrc { name := ueInformationResponse, fields := [("logMeasReport", present), ("absoluteTimeStamp of logMeasReport", "t"), ("traceReference of logMeasReport", "ref"), ("traceRecordingSessionRef of logMeasReport", "s"), ("tce-Id of logMeasReport", "c"), (ueInfoLogged, "1"), ("bt-LocationInfo of 1", "b"), ("measResultServingCell of 1", "m")] }],
   siPlain (receivesRrc { name := ueInformationRequest, fields := [("idleModeMeasurementReq", "true"), ("validatedMeasurementsReq", "true")] }) [asSecurityOn, resumeNrIdleResults, resumeIdleDuration] [submitsRrc { name := ueInformationResponse }] ++ uponCause ueInfoDelivered [discarding "VarMeasIdleReport"]]
def reportRepairSubject : Subject where
  title := "Reports of the UE: failures, logs, idle measurements"
  members := [⟨ueInfoLastPCellTold.watch⟩, ⟨ueInfoFrequencyOfBand.watch⟩, ⟨ueInfoFailedInARow.watch⟩, ⟨ueInfoWholeEntries.watch⟩, ⟨ueInfoDiscardsIdleResults.watch⟩]
  scenario := reportRepairScenario
  together := Or.inr (by decide +kernel)

/-- A UE tells its delays; the network configures another on a band that it restricts. -/
def assistRepairScenario : List Event := siCourse
  [siPlain assistTurn [asSecurityOn] [assistProvides "propagationDelayDifference", assistSentWith "SRB1", submitsRrc { name := ueAssistanceInformation, fields := [("propagationDelayDifference", "-3"), ("propagationDelayDifference", "12")] }],
   siPlain assistToConfigure [assistToldRestricted ["1"] [("musim-MIMO-Layers-DL of 1", 4)], assistAllowsBands [("musim-MIMO-Layers-DL of 1", 2)]] [assistGivesBands ["1"] [("musim-MIMO-Layers-DL of 1", 2)]]]
def assistRepairSubject : Subject where
  title := "UEAssistanceInformation: bearer, ranges, and the lowest limit"
  members := [⟨assistTransport.watch⟩, ⟨assistWithinRanges.watch⟩, ⟨assistLowestCounts.watch⟩]
  scenario := assistRepairScenario
  together := Or.inr (by decide +kernel)

/-- One answer to three requests: the report of a failure, the one of failed setups, and a log. -/
def ueInfoThreeReports : RrcDeed [submission ueInformationResponse] := ueInfoJoined [ueInfoFrequencyOfBand.respected, ueInfoFailedInARow.respected, ueInfoWholeEntries.respected]
def ueInfoLastPCellTold_with_ueInfoFailedInARow : Agree ueInfoLastPCellTold ueInfoFailedInARow := ⟨ueInfoThreeReports, by decide +kernel⟩
def ueInfoLastPCellTold_with_ueInfoWholeEntries : Agree ueInfoLastPCellTold ueInfoWholeEntries := ⟨ueInfoThreeReports, by decide +kernel⟩
def ueInfoFrequencyOfBand_with_ueInfoFailedInARow : Agree ueInfoFrequencyOfBand ueInfoFailedInARow := ⟨ueInfoThreeReports, by decide +kernel⟩
def ueInfoFrequencyOfBand_with_ueInfoWholeEntries : Agree ueInfoFrequencyOfBand ueInfoWholeEntries := ⟨ueInfoThreeReports, by decide +kernel⟩
def ueInfoFailedInARow_with_ueInfoWholeEntries : Agree ueInfoFailedInARow ueInfoWholeEntries := ⟨ueInfoThreeReports, by decide +kernel⟩

end FiveG.NrRrc
