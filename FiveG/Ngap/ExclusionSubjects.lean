import FiveG.Ngap.Exclusions
import FiveG.Ngap.ElementExclusions
import FiveG.Ngap.MobilityScenarios
import FiveG.Ngap.InterfaceScenarios

/-! The subjects of what the text leaves out (`Exclusions.lean`) and of the limits of messages and elements (`ElementExclusions.lean`), each with a short course of events where its rules are at work. -/
namespace FiveG.Ngap

/-! ## A handover cancelled -/

/-- UE 2: to EPS, cancelled; a HANDOVER COMMAND comes all the same. UE 3: cancelled; a HANDOVER PREPARATION FAILURE comes with the CAG information of a cell. UE 4: a HANDOVER REQUEST with the No PDU Session Indication IE, for a UE that is not a mobile IAB-MT. -/
def cancelScenario : List Event := inOrder (
  twoNodes ["Cell CAG Information"] ["No PDU Session Indication"] [] [] ++
  -- the UE 2
  sourceSays 2 [.connection 2 72, .hasSession 5 [1] 210] ++ [fromSource 2 handoverRequired (required "5GStoEPS" [group "Source eNB to Target eNB Transparent Container" [raw "RRC Container" [1]]])] ++
  [fromSource 2 handoverCancel [word "Cause" "TNGRELOCprep expiry"]] ++
  [toSource 2 handoverCommand [word "Handover Type" "5GStoEPS", raw "NAS Security Parameters from NG-RAN" [1], withSessions preparation.okList preparation.okTransfer [(5, [])], group "Target to Source Transparent Container" [group "Target eNB to Source eNB Transparent Container" [raw "RRC Container" [2]]]]] ++
  sourceSays 2 [.does "ignores the message", .does "stops the timer TNGRELOCprep" "" false, .does "starts the timer TNGRELOCOverall" "" false, .usesNot "NAS Security Parameters from NG-RAN" "TS 33.501"] ++
  -- the UE 3
  sourceSays 3 [.connection 3 73, .hasSession 5 [1] 220] ++ [fromSource 3 handoverRequired (required "Intra5GS" [leastSource]), fromSource 3 handoverCancel [word "Cause" "Unspecified"]] ++
  [toSource 3 preparationFailure [word "Cause" "Unspecified", withRefusal [group "Cell CAG Information" [num "NG-RAN CGI" 1, list "Cell CAG List" [[num "CAG ID" 1], [num "CAG ID" 2]]]]]] ++
  sourceSays 3 [.does "ignores the message", .holdsNot "Cell CAG Information"] ++
  -- the UE 4
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 84, oneSession [], word "No PDU Session Indication" "true", withContainer leastSource.parts] ++ leastHandover "Intra5GS") [] 4] ++
  inNode "gNB2" 4 [.usesNot "No PDU Session Indication" "mobile IAB-MT without PDU sessions"])

def cancelSubject : Subject where
  title := "NGAP: what a source NG-RAN node does not do after cancelling a handover, and an indication for mobile IAB-MTs only"
  members := [⟨ignoresCommandAfterCancel.watch⟩, ⟨ignoresCommandIesAfterCancel.watch⟩, ⟨keepsCagAfterCancel.watch⟩, ⟨ignoresNoSessionIndicationOtherwise.watch⟩, ⟨cagListOfThisRelease.watch⟩]
  scenario := cancelScenario
  together := Or.inr (by decide +kernel)

/-! ## Warnings and trace -/

/-- The number 300 is that of the warning messages of the gNB: a warning already broadcast in the area 5 is asked for again. Then the gNB reports a cell traffic trace for the UE 1. -/
def limitScenario : List Event := inOrder (
  theNodes [] [] [] ++
  inNode "gNB" 300 [.broadcasts (num "TAI" 5) [(4370, 1)]] ++
  [toRanOn 300 "WRITE-REPLACE WARNING REQUEST" (warned 1 5 ([num "Number of Broadcasts Requested" 0, raw "Warning Security Information" (List.replicate 50 0)] ++ warningText))] ++
  inNode "gNB" 300 [.uses (num "Message Identifier" 4370) "warning broadcast to the UE", .uses (num "Data Coding Scheme" 1) "warning broadcast to the UE"] ++
  [toAmfOn 300 "WRITE-REPLACE WARNING RESPONSE" [num "Message Identifier" 4370, num "Serial Number" 1, group "Broadcast Completed Area List" [group "TAI Broadcast NR" [list "TAI Broadcast" [[num "TAI" 5, list "Completed Cell in TAI List" [[num "NR CGI" 1]]]]]]]] ++
  ran [.connection 5 70, .isTrue_ (raw "Trace Reference" [2, 248, 89, 0, 0, 1]), .isTrue_ (raw "Trace Recording Session Reference" [0, 7])] ++
  [toAmf "CELL TRAFFIC TRACE" [raw "NG-RAN Trace ID" [2, 248, 89, 0, 0, 1, 0, 7], num "NG-RAN CGI" 1, num "Trace Collection Entity IP Address" 4]])

def limitSubject : Subject where
  title := "NGAP: sizes in the tables of messages, the parts of the NG-RAN Trace ID, and a warning asked for again"
  members := [⟨keepsTheSizes.watch⟩, ⟨traceIdLaidOut.watch⟩, ⟨givesTheWarningAsReceived.watch⟩, ⟨listsTheOngoingBroadcast.watch⟩]
  scenario := limitScenario
  together := Or.inr (by decide +kernel)

/-! ## Codings of elements -/

/-- The AMF gives the UE 1 a deactivated timer of the periodic registration update, a logged MDT for the neighbour cells of one NR frequency, then a PDU session whose QoS flow has a window for the burst arrival time and no Burst Arrival Time. -/
def codingLimitScenario : List Event := inOrder (
  theNodes [] [] [] ++ ran [.connection 5 70] ++
  amf [.means timerName offFact, .means "NR ARFCN" "it is the RF reference frequency of TS 38.104 clause 5.4.2.1: where common resource block 0 of the carrier lies, whose lowest subcarrier is Point A", .amount "Burst Arrival Time Window Start" 300 false] ++
  [toRan contextSetup.request [num "GUAMI" 3, allowedSlices, capabilities, num "Security Key" 1,
    group "Core Network Assistance Information for RRC INACTIVE" [group "UE Identity Index Value" [bits "Index Length 10" "1001111000"], bits "Periodic Registration Update Timer" "11100000", list "TAI List for RRC Inactive" [[num "TAI" 5]]],
    group "Trace Activation" [raw "NG-RAN Trace ID" (List.replicate 8 1), bits "Interfaces to Trace" "10000000", word "Trace Depth" "minimum", num "Trace Collection Entity IP Address" 1,
      group "MDT Configuration" [group "MDT Configuration-NR" [word "MDT Activation" "Logged MDT only", group "PLMN wide" [], group "Logged MDT" [word "Logging Interval" "320ms", word "Logging Duration" "10", group "Periodical" [],
        list "Area Scope of Neighbour Cells" [[group "NR Frequency Info" [num "NR ARFCN" 620000, list "NR Frequency Band List" [[num "NR Frequency Band" 78]]]]]]]]]]] ++
  [toRan setup.request [list setup.list [setupItem 5 [ambr 4, num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ipv4",
    list "QoS Flow Setup Request List" [flow 1 [plainQos, group "TSC Traffic Characteristics" [group "TSC Assistance Information Uplink" [num "Periodicity" 10,
      group "proactive" [group "Burst Arrival Time Window" [num "Burst Arrival Time Window Start" 300, num "Burst Arrival Time Window End" 200]]]]]]]]]] ++
  [toAmf setup.response [list setup.okList [sessionItem 5 setup.okTransfer [tnlFlows "DL QoS Flow per TNL Information" 204 [1]]]]])

def codingLimitSubject : Subject where
  title := "NGAP: a deactivated timer, the NR ARFCN, the burst arrival time window, and IEs that a condition keeps out"
  members := [⟨deactivatedTimerIs111.watch⟩, ⟨arfcnIsPointA.watch⟩, ⟨windowStartIsNegative.watch⟩, ⟨omitsWhatItsConditionExcludes.watch⟩, ⟨omitsDelayBudgetWithoutBurst.watch⟩]
  scenario := codingLimitScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
