import FiveG.Ngap.MobilityScenarios
import FiveG.Ngap.ElementConditions
import FiveG.Ngap.Meanings
import FiveG.Ngap.Errors

/-! Courses of events in which the rules about the elements of the radio network layer and about errors in messages (38.413 9.3.1 and 10) are at work. -/
namespace FiveG.Ngap

/-! ## Elements -/

def servingNid : Ie := group "NPN Mobility Information" [group "SNPN Mobility Information" [num "Serving NID" 7]]
def restrictions : Ie := group "Mobility Restriction List" [num "Serving PLMN" 20895, list "RAT Restrictions" [[num "PLMN Identity" 20895, bits "RAT Restriction Information" "10000000"]], servingNid]
def algorithms (first : UInt8) : Ie := group securityCapabilities (["NR Encryption Algorithms", "NR Integrity Protection Algorithms", "E-UTRA Encryption Algorithms", "E-UTRA Integrity Protection Algorithms"].map fun n => raw n [first, 0])
def schedule : Ie := group "UE Differentiation Information" [group "Scheduled Communication Time" [bits "Day of Week" "1000000", num "Time of Day Start" 3600, num "Time of Day End" 7200]]
/-- The QoS parameters of a Non-GBR QoS flow, with a budget of 300 ms. -/
def nonGbrQos : Ie := group flowQos [group "Dynamic 5QI" [group "Dynamic 5QI Descriptor" [num "Priority Level" 5, num "Packet Delay Budget" 600, group "Packet Error Rate" [num "Scalar" 1, num "Exponent" 3], num "Extended Packet Delay Budget" 30000]],
  group "Allocation and Retention Priority" [num "Priority Level" 8, word "Pre-emption Capability" "shall not trigger pre-emption", word "Pre-emption Vulnerability" "pre-emptable"], word "Reflective QoS Attribute" "subject to"]
def securedSession : List Ie := [num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ipv4", group "Security Indication" [word "Integrity Protection Indication" "required", word "Confidentiality Protection Indication" "preferred", word "Maximum Integrity Protected Data Rate Uplink" "64kbps"], list "QoS Flow Setup Request List" [[num "QoS Flow Identifier" 1, nonGbrQos]]]
def gnbId : Ie := bits "gNB ID" "1010000000000000000001"
def cgi (last : String) : Ie := group "NG-RAN CGI" [group "NR" [group "NR CGI" [num "PLMN Identity" 20895, bits "NR Cell Identity" ("10100000000000000000010000000000000" ++ last)]]]
def sourceToTarget : String := "Source to Target Transparent Container"
def container : Ie := group sourceToTarget [group sourceNodeContainer [raw "RRC Container" [1], list "PDU Session Resource Information List" [[num "PDU Session ID" 5, list "QoS Flow Information List" [[num "QoS Flow Identifier" 1]]]], num "Target Cell ID" 8,
  list "UE History Information" [[group "Last Visited Cell Information" [group "NG-RAN Cell" [num "Last Visited NG-RAN Cell Information" 7]]]]]]

/-- The number 100 is the interface. The UE 1 connects, gets its context with one PDU session, is handed over and is released; for the UE 2 the context cannot be set up. -/
def elementScenario : List Event := inOrder (
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "gNB2" "NG-RAN node", fun n => nodeIs n "AMF1" "AMF"] ++
  inNode "gNB" 100 [.servesCells gnbId [bits "NR Cell Identity" "101000000000000000000100000000000001"]] ++
  [msg "gNB" "AMF1" setupNg [group "Global RAN Node ID" [group "gNB" [group "Global gNB ID" [num "PLMN Identity" 20895, gnbId]]], num "Supported TA List" 1, word "Default Paging DRX" "128"] [] 100] ++
  ran [.isSo "the UE falls back from a re-establishment to an RRC connection establishment"] ++
  [msg "gNB" "AMF1" initialUe [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [1], num "User Location Information" 1, word "RRC Establishment Cause" "notAvailable"]] ++
  amf [.nasCapabilities (algorithms 224), .means "Pre-emption Capability" "the QoS flow may pre-empt other QoS flows when resources are allocated for it" false (some 5) (some 1), .means "RAT Restriction Information" "e-UTRA is restricted for the UE",
    .means "RAT Restriction Information" "nR is restricted for the UE" false, .amount "Packet Delay Budget" 30000 true (some 5) (some 1), .isGbr 5 1 false] ++
  [toRan contextSetup.request [num "GUAMI" 3, list "PDU Session Resource Setup Request List" [sessionItem 5 setup.transfer securedSession [slice1]], num "Allowed NSSAI" 1, algorithms 224, raw "Security Key" (List.replicate 32 1), restrictions, schedule, num "NR UE Sidelink Aggregate Maximum Bit Rate" 1000]
    [("NPN Mobility Information", .reject), ("RAT Restriction Information", .reject)]] ++
  ran [.understands "Pre-emption Vulnerability" "the QoS flow may be pre-empted by other QoS flows, for its entire duration unless modified" true (some 5) (some 1), .considersError "NR UE Sidelink Aggregate Maximum Bit Rate" false, .holds (algorithms 224),
    .usesNot "Packet Delay Budget" "resource allocation" (some 5) (some 1), .prefers "Priority Level" 5 8, .interprets "Associated Session ID" false, .interprets "Transport Layer Address" false] ++
  [toAmf contextSetup.response []] ++
  ran [.means sourceToTarget "it carries the Source NG-RAN Node to Target NG-RAN Node Transparent Container IE"] ++
  [toAmf handoverRequired [word "Handover Type" "Intra5GS", word "Cause" "Handover desirable for radio reasons", num "Target ID" 2, container],
   msg "AMF1" "gNB2" handoverRequest [num "AMF UE NGAP ID" 70, word "Handover Type" "Intra5GS", word "Cause" "Handover desirable for radio reasons", algorithms 224, container]] ++
  ran [.visited "Recommended Cells for Paging" [(true, 1), (false, 1), (true, 2)]] ++
  [toAmf releaseComplete [group "Information on Recommended Cells and RAN Nodes for Paging" [group "Recommended Cells for Paging" [list "Recommended Cell List" [[cgi "1", num "Time Stayed in Cell" 60], [cgi "0"], [cgi "1", num "Time Stayed in Cell" 4095]]],
    group "Recommended RAN Nodes for Paging" [list "Recommended RAN Node List" [[num "TAI" 1]]]]]] ++
  inNode "gNB" 2 [.connection 6 71, .means "Radio Network Layer Cause" "the related capability is missing"] ++
  [msg "gNB" "AMF1" contextSetupFailed.response [num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 6, word "Cause" "Slice(s) not supported",
    group "Criticality Diagnostics" [list "Information Element Criticality Diagnostics" [[word "IE Criticality" "notify", num "IE ID" 148, word "Type of Error" "not understood"]]]] [] 2])

/-! ## Errors -/

/-- The IEs of a message that reports errors: its cause, and the items for the IEs. -/
def diagnosis (cause : String) (items : List (Nat × String × String)) (more : List Ie := []) : List Ie := [word "Cause" cause,
  group "Criticality Diagnostics" (more ++ [list "Information Element Criticality Diagnostics" (items.map fun (n, c, t) => [word "IE Criticality" c, num "IE ID" n, word "Type of Error" t])])]
/-- What an ERROR INDICATION says of the message with the error, which initiates a procedure. -/
def about (code : Nat) (criticality : String) : List Ie := [num "Procedure Code" code, word "Triggering Message" "initiating message", word "Procedure Criticality" criticality]

/-- One UE for each case: 1, an IE missing, reported by the failure message; 2, an IE not comprehended, in a procedure without failure message; 3, one to be ignored and one to be notified; 4, errors in a response; 5, an unknown procedure; 6, a message that cannot be decoded; 7, a falsely constructed message; 8, a logical error in a message without response;
9, an error in an ERROR INDICATION; 10, an answer whose receiver is unknown; 11, an unknown AP ID; 12, the same in a last message. -/
def errorScenario : List Event := inOrder (
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "AMF1" "AMF"] ++
  [toSource 1 modifyContext []] ++ sourceSays 1 [.treatsAs "mandatory IE missing" "Abstract Syntax Error", .detects "mandatory IE missing" 94, .reacts "reads the remaining message", .reacts "executes functional requests of the message" false] ++
  [fromSource 1 contextNotModified (diagnosis "Abstract syntax error (reject)" [(94, "reject", "missing")])] ++ sourceSays 1 [.settled] ++
  [toSource 2 releaseCommand []] ++ sourceSays 2 [.detects "unknown IE ID" 900, .reacts "terminates the procedure"] ++
  [fromSource 2 errorIndication (diagnosis "Abstract syntax error (reject)" [(900, "reject", "not understood")] (about 41 "reject"))] ++ sourceSays 2 [.settled] ++
  [toSource 3 modifyContext []] ++ sourceSays 3 [.detects "unknown IE ID" 901 .ignore, .detects "logical range violated" 31 .notify, .reacts "continues with the procedure", .reacts "uses the content of the IEs in error" false] ++
  [fromSource 3 contextModified (word "RRC State" "Connected" :: (diagnosis "" [(31, "notify", "not understood")]).drop 1)] ++ sourceSays 3 [.settled] ++
  [fromSource 4 handoverRequired [], toSource 4 handoverCommand []] ++ sourceSays 4 [.detects "mandatory IE missing" 29, .reacts "considers the procedure as unsuccessfully terminated", .reacts "initiates local error handling", .settled] ++
  [toSource 5 "PRIVATE MESSAGE" []] ++ sourceSays 5 [.detects "Procedure Code not comprehended" 0 .notify, .reacts "ignores the procedure"] ++ [fromSource 5 errorIndication [word "Cause" "Abstract syntax error (ignore and notify)", group "Criticality Diagnostics" (about 200 "notify")]] ++ sourceSays 5 [.settled] ++
  [toSource 6 downlinkNas []] ++ sourceSays 6 [.detects "message that cannot be decoded"] ++ [fromSource 6 errorIndication [word "Cause" "Transfer syntax error"]] ++ sourceSays 6 [.settled] ++
  [toSource 7 modifyContext []] ++ sourceSays 7 [.reacts "judges the order with an IE that its version does not specify" false, .detects "too many occurrences of an IE" 94] ++ [fromSource 7 contextNotModified [word "Cause" "Abstract syntax error (falsely constructed message)"]] ++ sourceSays 7 [.settled] ++
  [toSource 8 downlinkNas []] ++ sourceSays 8 [.detects "content not valid" 38, .reacts "terminates the procedure"] ++ [fromSource 8 errorIndication [word "Cause" "Semantic error", group "Criticality Diagnostics" ((about 4 "ignore").take 2)]] ++ sourceSays 8 [.settled] ++
  [toSource 9 errorIndication []] ++ sourceSays 9 [.detects "mandatory IE missing" 15, .reacts "initiates local error handling", .settled] ++
  [toSource 10 releaseCommand []] ++ sourceSays 10 [.detects "unknown IE ID" 900, .mayAnswer errorIndication false, .reacts "considers the procedure as unsuccessfully terminated", .reacts "initiates local error handling", .settled] ++
  [toSource 11 downlinkNas []] ++ sourceSays 11 [.apIdError "other" true false] ++ [fromSource 11 errorIndication [word "Cause" "Unknown local UE NGAP ID"]] ++ sourceSays 11 [.reacts "locally releases the connections with the erroneous AP IDs", .settled] ++
  inNode "AMF1" 11 [.reacts "locally releases the connections with the erroneous AP IDs"] ++
  [fromSource 12 releaseRequest [], toSource 12 releaseCommand [], fromSource 12 releaseComplete []] ++ inNode "AMF1" 12 [.apIdError "last" false true, .reacts "locally releases the connections with the erroneous AP IDs", .settled])

end FiveG.Ngap
