import FiveG.Ngap.Nas

/-! Courses of events in which the rules about NGAP are at work: one for the setup of PDU sessions, one for their release and modification, one for what the NG-RAN node notifies or indicates, one for NAS messages. -/
namespace FiveG.Ngap

/-- Events numbered as they come. -/
def inOrder (l : List (Nat → Event)) : List Event := l.zipIdx.map fun (f, i) => f (i + 1)
def msg (source target name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) (ue : Nat := 1) : Nat → Event := fun n => sends n n source target ue ⟨name, ies, criticality⟩
/-- What happens in the NG-RAN node, in the AMF and in the SMF, for the UE 1. -/
def ran (l : List Act) : List (Nat → Event) := l.map fun a n => say n n "gNB" 1 a
def amf (l : List Act) : List (Nat → Event) := l.map fun a n => say n n "AMF1" 1 a
def smf (l : List Act) : List (Nat → Event) := l.map fun a n => say n n "SMF1" 1 a
def toRan (name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) : Nat → Event := msg "AMF1" "gNB" name (ids ++ ies) criticality
def toAmf (name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) : Nat → Event := msg "gNB" "AMF1" name (ids ++ ies) criticality

/-- An NG-RAN node, an AMF and an SMF, with what they support. -/
def theNodes (ranSupports amfSupports smfSupports : List String) : List (Nat → Event) :=
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "AMF1" "AMF", fun n => nodeIs n "SMF1" "SMF"] ++ ranSupports.map (fun x n => nodeSupports n "gNB" x) ++ amfSupports.map (fun x n => nodeSupports n "AMF1" x) ++ smfSupports.map fun x n => nodeSupports n "SMF1" x

/-- The QoS Flow Level QoS Parameters of a QoS flow, with an Allocation and Retention Priority. -/
def qosWith (priority : Nat) (capability vulnerability : String) (others : List Ie) : Ie :=
  group "QoS Flow Level QoS Parameters" (group "Allocation and Retention Priority" [num "Priority Level" priority, word "Pre-emption Capability" capability, word "Pre-emption Vulnerability" vulnerability] :: others)
def plainQos : Ie := qosWith 8 "shall not trigger pre-emption" "not pre-emptable" []
def flow (f : Nat) (parts : List Ie) : List Ie := num "QoS Flow Identifier" f :: parts
/-- GBR QoS Flow Information with notification control and alternative QoS parameters sets. -/
def gbrWithAlternatives : Ie := group "GBR QoS Flow Information" [word "Notification Control" "notification requested", list "Alternative QoS Parameters Set List" [[num "Alternative QoS Parameters Set Index" 1], [num "Alternative QoS Parameters Set Index" 2]], word "Monitoring Request on Available Bitrate" "true"]
def ambr (n : Nat) : Ie := num "PDU Session Aggregate Maximum Bit Rate" n

/-! ## Setup -/

def mainQos : Ie := qosWith 5 "may trigger pre-emption" "pre-emptable" [word "QoS Monitoring Request" "both", num "PDU Set QoS Parameters" 1, num "Additional QoS Flow Information" 1]
def mainSession : List Ie := [ambr 4, num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ethernet", num "Network Instance" 1, num "Redundant UL NG-U UP TNL Information" 102,
  list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 101, num "Common Network Instance" 3]], list "Additional Redundant UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 103]],
  group "Security Indication" [word "Integrity Protection Indication" "required", word "Confidentiality Protection Indication" "preferred", num "Maximum Integrity Protected Data Rate Uplink" 64],
  group "Redundant PDU Session Information" [word "RSN" "v1", num "PDU Session Pair ID" 2], raw "Downlink TL Container" [1],
  list "QoS Flow Setup Request List" [flow 1 [mainQos, num "E-RAB ID" 5, group "TSC Traffic Characteristics" [group "TSC Assistance Information Uplink" [num "Burst Arrival Time" 9]]],
    flow 2 [qosWith 3 "shall not trigger pre-emption" "not pre-emptable" [gbrWithAlternatives]], flow 3 [plainQos], flow 4 [qosWith 3 "shall not trigger pre-emption" "not pre-emptable" [gbrWithAlternatives]]]]
/-- With the Common Network Instance, and no protection needed. -/
def otherSession : List Ie := [ambr 4, num "UL NG-U UP TNL Information" 104, word "PDU Session Type" "unstructured", num "Network Instance" 1, num "Common Network Instance" 3, list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 105]],
  group "Security Indication" [word "Integrity Protection Indication" "not needed", word "Confidentiality Protection Indication" "not needed"], list "QoS Flow Setup Request List" [flow 1 [plainQos]]]
/-- With a protection that the node cannot perform. -/
def protectedSession : List Ie := [ambr 4, num "UL NG-U UP TNL Information" 106, word "PDU Session Type" "ipv4", group "Security Indication" [word "Integrity Protection Indication" "not needed", word "Confidentiality Protection Indication" "required"], list "QoS Flow Setup Request List" [flow 1 [plainQos]]]
def mainAnswer : List Ie := [tnlFlows "DL QoS Flow per TNL Information" 200 [1], list "Additional DL QoS Flow per TNL Information" [[group "QoS Flow per TNL Information" [num "UP Transport Layer Information" 201, list "Associated QoS Flow List" [flow 2 [num "Current QoS Parameters Set Index" 2]]]]],
  list "Additional Redundant DL QoS Flow per TNL Information" [[tnlFlows "QoS Flow per TNL Information" 203 [2]]], tnlFlows "Redundant DL QoS Flow per TNL Information" 202 [1],
  group "Security Result" [word "Integrity Protection Result" "performed", word "Confidentiality Protection Result" "performed"], causes "QoS Flow Failed to Setup List" [(3, "IMS voice EPS fallback or RAT fallback triggered"), (4, "Radio resources not available")],
  list "QoS Flow TSC List" [flow 1 [num "AN Packet Delay Budget Uplink" 3]], raw "Uplink TL Container" [2], num "Global RAN Node ID of Secondary NG-RAN Node" 2, word "PDU Set based Handling Indicator" "supported", word "MBS Support Indicator" "multicast supported"]
def setupItem (session : Nat) (transfer : List Ie) (others : List Ie := []) : List Ie := sessionItem session setup.transfer transfer (raw "S-NSSAI" [1] :: others)

/-- A request for the PDU sessions 5, 6, 7 and, twice, 8: 5 and 6 are set up; the node cannot cipher for 7. A handover becomes necessary while the PDU session 9 is set up. Then a request to an ng-eNB, for another UE. -/
def setupScenario : List Event := inOrder (
  theNodes ["Network Instance", "Common Network Instance", "Redundant UL NG-U UP TNL Information", "Security Indication", "TSC Traffic Characteristics", "QoS Monitoring Request", "PDU Set QoS Parameters", "Downlink TL Container", "Global RAN Node ID of Secondary NG-RAN Node", "User Location Information"] [] ["MBS Support Indicator"] ++
  [fun n => nodeSupports n "gNB" "IMS voice" false] ++ ran [.connection 5 70] ++ [5, 6, 7, 8, 9].map (fun s n => say n n "AMF1" 1 (.smfIs s "SMF1")) ++ amf [.asksSetup [5, 6, 7, 8]] ++
  [toRan setup.request [num "RAN Paging Priority" 3, raw "NAS-PDU" [9], num "UE Aggregate Maximum Bit Rate" 50,
    list setup.list [setupItem 5 mainSession [raw "PDU Session NAS-PDU" [5]], setupItem 6 otherSession, setupItem 7 protectedSession [raw "PDU Session NAS-PDU" [7]], setupItem 8 [ambr 4, list "QoS Flow Setup Request List" [flow 1 [plainQos]]], setupItem 8 [ambr 4, list "QoS Flow Setup Request List" [flow 1 [plainQos]]]]]
    [("Message Type", .reject), ("RAN Paging Priority", .ignore), ("S-NSSAI", .reject)]] ++
  ran [.passesNas [9], .uses (num "RAN Paging Priority" 3) "priority for paging in RRC_INACTIVE", .holds (num "UE Aggregate Maximum Bit Rate" 50), .uses (num "UE Aggregate Maximum Bit Rate" 50) "all Non-GBR QoS flows",
    .resources 5, .executes 5, .allocated 5 true true, .drbs 5 [1, 2], .holds (num "UL NG-U UP TNL Information" 100) (some 5), .uses (num "UL NG-U UP TNL Information" 100) "uplink termination point of the user plane data" (some 5),
    .uses (num "Network Instance" 1) "selecting the transport network resource" (some 5), .usesNot "Network Instance" "selecting the transport network resource" (some 6), .uses (num "Common Network Instance" 3) "selecting the transport network resource" (some 6),
    .uses (num "PDU Session Pair ID" 2) "identifying the paired PDU sessions" (some 5), .compresses 5, .compresses 6 false, .canProtect 5 "integrity protection", .protects 5 "integrity protection", .protects 5 "ciphering", .protects 6 "integrity protection" false,
    .canProtect 7 "ciphering" false, .redundancyBy 5 (num "Global RAN Node ID of Secondary NG-RAN Node" 2), .allocatesBearer 5 "Additional UL NG-U UP TNL Information" 201 [2], .allocatesBearer 5 "Additional Redundant UL NG-U UP TNL Information" 203 [2], .endpoint 5 200,
    .uses mainQos "resource allocation" (some 5) (some 1), .holds (num "PDU Set QoS Parameters" 1) (some 5) (some 1), .needsPreemption 5 1, .triggersPreemption 5 1, .preempts 5 1 [(2, 12), (1, 9)], .needsPreemption 5 2, .triggersPreemption 5 2 false,
    .inPreemption 5 1, .inPreemption 5 2 false, .uses (num "Priority Level" 5) "pre-emption" (some 5) (some 1), .canFulfil 5 2 [2], .canFulfil 5 4 [], .accepts 5 true (some 2), .fulfils 5 2 2, .accepts 5 true (some 1), .accepts 5 false (some 4), .accepts 5, .accepts 7 false,
    .flowOnDrb 5 1 (some 1), .flowOnDrb 5 2 (some 2), .isImsVoice 5 3, .fallsBack 5 3, .fits ["Radio resources not available"] (some 5) (some 4), .fits ["UP confidentiality protection not possible"] (some 7), .fits ["Multiple PDU session ID instances"] (some 8)] ++
  [toAmf setup.response [list setup.okList [sessionItem 5 setup.okTransfer mainAnswer, sessionItem 6 setup.okTransfer [tnlFlows "DL QoS Flow per TNL Information" 204 [1]]],
    list setup.failedList [sessionItem 7 setup.failedTransfer [word "Cause" "UP confidentiality protection not possible"], sessionItem 8 setup.failedTransfer [word "Cause" "Multiple PDU session ID instances"]], location]] ++
  ran [.passesNas [5] (some 5), .passesNoNas (some 7), .holds (num "E-RAB ID" 5) (some 5) (some 1), .uses (num "E-RAB ID" 5) "TS 38.300" (some 5) (some 1), .uses (word "QoS Monitoring Request" "both") "delay measurement and QoS monitoring" (some 5) (some 1)] ++
  amf [.transfers 5 "SMF1" (group setup.okTransfer mainAnswer), .uses location "TS 23.501"] ++ smf [.uses (word "MBS Support Indicator" "multicast supported") "TS 23.247" (some 5), .takesBack 6 "Additional UL NG-U UP TNL Information"] ++
  [toRan setup.request [list setup.list [setupItem 9 [ambr 4, list "QoS Flow Setup Request List" [flow 1 [plainQos]]]]]] ++ ran [.needsHandover, .interrupts, .fits ["Xn handover triggered"] (some 9)] ++
  [toAmf setup.response [list setup.failedList [sessionItem 9 setup.failedTransfer [word "Cause" "Xn handover triggered"]], location]] ++ ran [.triggersHandover, .settled] ++
  [fun n => nodeIs n "eNB1" "ng-eNB", msg "AMF1" "eNB1" setup.request ([num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 5, num "UE Aggregate Maximum Bit Rate" 50, list setup.list [setupItem 7 protectedSession]]) [] 2, fun n => say n n "eNB1" 2 (.follows 7 "TS 33.501")])

/-! ## Release and modification -/

def newQos : Ie := qosWith 8 "shall not trigger pre-emption" "not pre-emptable" [num "MMSID" 1]
def redundantNoMore : Ie := word "Redundant QoS Flow Indicator" "false"
def modifiedItem : List Ie := flow 1 [newQos, redundantNoMore]
def oldSecurity : Ie := group "Security Indication" [word "Integrity Protection Indication" "required", num "Maximum Integrity Protected Data Rate Uplink" 64]
def newSecurity : Ie := group "Security Indication" [word "Integrity Protection Indication" "required", num "Maximum Integrity Protected Data Rate Uplink" 100]
/-- The PDU session 5 has the QoS flows 1, 2 and 3. The request modifies 1, releases 2, and has 3 both to modify and to release. -/
def modification : List Ie := [ambr 6, num "Common Network Instance" 3, list "UL NG-U UP TNL Modify List" [[num "UL NG-U UP TNL Information" 110, num "DL NG-U UP TNL Information" 200]], num "Redundant UL NG-U UP TNL Information" 112,
  list "QoS Flow Add or Modify Request List" [modifiedItem, flow 2 [plainQos, redundantNoMore], flow 3 [redundantNoMore]], list "QoS Flow to Release List" [[num "QoS Flow Identifier" 3, word "Cause" "Normal Release"]], newSecurity]
def modificationAnswer : List Ie := [num "DL NG-U UP TNL Information" 210, num "UL NG-U UP TNL Information" 110, num "Redundant DL NG-U UP TNL Information" 212, list "QoS Flow Add or Modify Response List" [flow 1 []],
  causes "QoS Flow Failed to Add or Modify List" [(2, "Radio resources not available"), (3, "Multiple QoS flow ID instances")]]
def modifyItem (session : Nat) (transfer : List Ie) (others : List Ie := []) : List Ie := sessionItem session modify.transfer transfer others

/-- The PDU session 5 is modified; 12 does not exist; the user plane of 6 and 7 failed, and the node replaces one tunnel and has the other released; 6 loses a bearer. Then 5 is released, listed twice. -/
def modifyScenario : List Event := inOrder (
  theNodes ["Common Network Instance", "Redundant QoS Flow Indicator", "Redundant UL NG-U UP TNL Information", "Security Indication", "MMSID", "User Plane Failure Indication", "Downlink TL Container", "User Location Information"] [] ["User Plane Failure Indication Report"] ++
  ran [.connection 5 70, .hasSession 5 [1, 2, 3] 200, .hasSession 6 [1] 205, .hasSession 7 [1] 207, .holds oldSecurity (some 5), .flowOnDrb 5 1 (some 1), .flowOnDrb 5 3 (some 3), .configurationIs 1 5 (some 2)] ++ [5, 6, 7, 12].map (fun s n => say n n "AMF1" 1 (.smfIs s "SMF1")) ++
  [toRan modify.request [list modify.list [modifyItem 5 modification [slice2, raw "NAS-PDU" [5]], modifyItem 12 [] [raw "NAS-PDU" [12]],
    modifyItem 6 [group "User Plane Failure Indication" [num "UL NG-U UP TNL Information" 120]], modifyItem 7 [group "User Plane Failure Indication" []]]]] ++
  ran [.needsModification 5, .resources 5, .executes 5, .drbs 5 [1, 2, 3], .holds slice2 (some 5), .holds (ambr 6) (some 5), .holds newSecurity (some 5), .holds (group "Item" modifiedItem) (some 5) (some 1), .uses (num "Common Network Instance" 3) "selecting the transport network resource" (some 5),
    .uses (ambr 6) "traffic policing for Non-GBR QoS flows" (some 5), .uses (num "MMSID" 1) "relation to a multi-modal service" (some 5) (some 1), .sendsUplinkTo 5 200 110, .redundant 5 false false, .changes 5 "DRB configuration", .accepts 5 true (some 1), .accepts 5,
    .flowOnDrb 5 1 (some 1), .releasesFlow 5 3 false, .allocatesBearer 5 "Redundant UL NG-U UP TNL Information" 212 [1], .configurationIs 1 5 (some 2), .accepts 12 false, .fits ["Unknown PDU session ID"] (some 12), .fits ["Multiple QoS flow ID instances"] (some 5) (some 3),
    .answersFailure 6 "replace", .answersFailure 7 "notify"] ++
  [toAmf modify.response [list modify.okList [sessionItem 5 modify.okTransfer modificationAnswer, sessionItem 6 modify.okTransfer [num "DL NG-U UP TNL Information" 215, word "User Plane Failure Indication Report" "new transport address allocated"],
    sessionItem 7 modify.okTransfer [word "User Plane Failure Indication Report" "QoS flows and tunnel to be released"]], list modify.failedList [sessionItem 12 modify.failedTransfer [word "Cause" "Unknown PDU session ID"]], location]] ++
  ran [.passesNas [5] (some 5), .passesNoNas (some 12), .configurationIs 1 5 (some 2), .sendsUplinkTo 6 215 120] ++ amf [.transfers 12 "SMF1" (group modify.failedTransfer [word "Cause" "Unknown PDU session ID"])] ++
  smf [.uses (num "DL NG-U UP TNL Information" 210) "new DL transport layer address" (some 5), .uses (word "User Plane Failure Indication Report" "new transport address allocated") "TS 23.527" (some 6)] ++ ran [.becomes 7 "released"] ++
  [toAmf notify.request [list notify.failedList [sessionItem 7 notify.failedTransfer [word "Cause" "Release due to user plane failure"]], location]] ++ ran [.settled] ++
  ran [.hasSession 8 [1, 2] 230, .flowOnDrb 8 2 (some 2)] ++ [toRan modify.request [list modify.list [modifyItem 8 [list "QoS Flow to Release List" [[num "QoS Flow Identifier" 2, word "Cause" "Normal Release"]]]]]] ++ ran [.flowOnDrb 8 2 none] ++
  [toAmf modify.response [list modify.okList [sessionItem 8 modify.okTransfer []], location]] ++ amf [.asksRelease [5]] ++
  [toRan release.request [num "RAN Paging Priority" 3, raw "NAS-PDU" [8], list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release", list "QoS Flow Additional Information List" [flow 1 [raw "Downlink TL Container" [1]]]], sessionItem 5 release.transfer [word "Cause" "Normal Release"]]]] ++
  ran [.uses (num "RAN Paging Priority" 3) "priority for paging in RRC_INACTIVE", .passesNas [8], .executes 5, .releasesSession 5, .allocated 5 false false] ++
  [toAmf release.response [list release.okList [sessionItem 5 release.okTransfer [num "Secondary RAT Usage Information" 1, list "QoS Flow Additional Information List" [flow 1 [raw "Uplink TL Container" [2]]]]], location]] ++
  ran [.preparedFor 5] ++ amf [.uses location "TS 23.501"] ++ smf [.uses (num "Secondary RAT Usage Information" 1) "TS 23.502" (some 5)] ++ ran [.settled])

/-! ## Notification and modification indication -/

def toTwoBearers : List Ie := [tnlFlows "DL QoS Flow per TNL Information" 200 [1], list "Additional DL QoS Flow per TNL Information" [[tnlFlows "QoS Flow per TNL Information" 201 [2, 3, 4]]], group "Security Result" [word "Integrity Protection Result" "performed"]]
def backToOne : List Ie := [tnlFlows "DL QoS Flow per TNL Information" 200 [1, 3, 4]]
def notification : List Ie := [list "QoS Flow Released List" [[num "QoS Flow Identifier" 2, word "Cause" "Radio resources not available"]], list "QoS Flow Notify List" [flow 4 [word "Notification Cause" "not fulfilled", num "Current QoS Parameters Set Index" 1]],
  list "QoS Flow Feedback List" [flow 1 [num "CN Packet Delay Budget Downlink" 3]]]

/-- The PDU session 5 gets a second bearer, while a modification that adds the QoS flow 4 is ongoing; the QoS flow 2 is released, 4 is not fulfilled anymore, 1 kept its old parameters in a path switch; then the second bearer is given up. The PDU session 6 is released by the node. -/
def notifyScenario : List Event := inOrder (
  theNodes ["User Location Information"] [] ["Additional DL QoS Flow per TNL Information", "User Plane Error Indicator"] ++ ran [.connection 5 70, .hasSession 5 [1, 2, 3] 200, .hasSession 6 [1] 206] ++ amf [.smfIs 5 "SMF1", .smfIs 6 "SMF1"] ++
  [toRan modify.request [list modify.list [modifyItem 5 [list "QoS Flow Add or Modify Request List" [flow 4 [qosWith 3 "shall not trigger pre-emption" "not pre-emptable" [gbrWithAlternatives]]]]]]] ++
  [toAmf modify.response [list modify.okList [sessionItem 5 modify.okTransfer [list "QoS Flow Add or Modify Response List" [flow 4 []]]], location]] ++
  [toRan modify.request [list modify.list [modifyItem 6 [ambr 5]]]] ++
  [toAmf indication.request [list indication.list [sessionItem 5 indication.transfer toTwoBearers], location]] ++ amf [.proceeds, .transfers 5 "SMF1" (group indication.transfer toTwoBearers)] ++ smf [.proceeds, .accepts 5, .accepts 5 false (some 3)] ++
  [toRan indication.response [list indication.okList [sessionItem 5 indication.okTransfer [list "QoS Flow Modify Confirm List" [flow 1 [], flow 2 [], flow 4 []], num "UL NG-U UP TNL Information" 100, list "Additional NG-U UP TNL Information" [[num "UL NG-U UP TNL Information" 101, num "DL NG-U UP TNL Information" 201]],
    causes "QoS Flow Failed to Modify List" [(3, "Unspecified")]]]]] ++
  smf [.uses (tnlFlows "DL QoS Flow per TNL Information" 200 [1]) "DL transport layer address of the associated QoS flows" (some 5), .uses (group "Security Result" [word "Integrity Protection Result" "performed"]) "security status of the PDU session" (some 5)] ++ ran [.afterRefusal 5 false true (some 3)] ++
  [toAmf modify.response [list modify.okList [sessionItem 6 modify.okTransfer []], location]] ++
  ran [.becomes 5 "released" (some 2), .becomes 5 "not fulfilled" (some 4), .becomes 5 "update not accepted" (some 1), .becomes 6 "released"] ++
  [toAmf notify.request [list notify.list [sessionItem 5 notify.transfer notification], list notify.failedList [sessionItem 6 notify.failedTransfer [word "Cause" "Release due to user plane failure", word "User Plane Error Indicator" "GTP-U Error Indication Received"]], location]] ++
  amf [.transfers 5 "SMF1" (group notify.transfer notification), .uses location "TS 23.501"] ++ smf [.uses (word "User Plane Error Indicator" "GTP-U Error Indication Received") "release due to a GTP-U Error Indication" (some 6), .actsInCore 5 (some 4)] ++
  ran [.willCarry 5 200 [1, 3, 4], .willCarry 5 201 []] ++ [toAmf indication.request [list indication.list [sessionItem 5 indication.transfer backToOne], location]] ++
  [toRan indication.response [list indication.okList [sessionItem 5 indication.okTransfer [list "QoS Flow Modify Confirm List" [flow 1 [], flow 3 [], flow 4 []], num "UL NG-U UP TNL Information" 100]]]] ++
  ran [.considersRemoved 5 201] ++ smf [.considersRemoved 5 201] ++
  [toAmf indication.request [list indication.list [sessionItem 5 indication.transfer backToOne], location]] ++ smf [.fits ["Unspecified"] (some 5)] ++ [toRan indication.response [list indication.failedList [sessionItem 5 indication.failedTransfer [word "Cause" "Unspecified"]]]] ++
  ran [.afterRefusal 5 false true, .settled] ++ amf [.settled])

/-! ## NAS messages -/

/-- What every INITIAL CONTEXT SETUP REQUEST has. The UE supports the algorithms NIA1, NIA2, NEA2, EIA2 and EEA2. -/
def capabilities : Ie := group "UE Security Capabilities" [raw "NR Encryption Algorithms" [64, 0], raw "NR Integrity Protection Algorithms" [192, 0], raw "E-UTRA Encryption Algorithms" [64, 0], raw "E-UTRA Integrity Protection Algorithms" [64, 0]]
def allowedSlices : Ie := list "Allowed NSSAI" [[slice1]]
def leastContext : List Ie := [num "GUAMI" 3, allowedSlices, capabilities, num "Security Key" 1]

def firstMessage : List Ie := [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [126, 0], location, word "RRC Establishment Cause" "mo-Signalling", num "5G-S-TMSI" 77, num "GUAMI" 3, word "UE Context Request" "requested", word "IAB Node Indication" "true"]
def reroutedParts : List Ie := [num "AMF Set ID" 9, list "Allowed NSSAI" [[slice1]], list "Partially Allowed NSSAI" [[slice2]]]

/-- The first NAS message of the UE is rerouted from AMF0 to AMF1, which answers; more NAS messages follow, and one is not delivered. A second UE has contradictory NSSAIs, and an expected 5G-S-TMSI is missing. -/
def nasScenario : List Event := inOrder (
  theNodes ["AMF Set ID", "Partially Allowed NSSAI", "SRVCC Operation Possible", "CE-mode-B Restricted", "Extended Old AMF"] ["AMF Set ID"] [] ++ [fun n => nodeSupports n "gNB" "NAS Node Selection Function" false, fun n => nodeIs n "AMF0" "AMF", fun n => nodeInAmfSet n "AMF1" 9] ++
  ran [.nasFromUe [126, 0], .fromRadio (num "5G-S-TMSI" 77), .fromRadio (num "GUAMI" 3), .selected (num "PLMN Identity" 20895), .isTrue_ (word "IAB Node Indication" "true")] ++
  [msg "gNB" "AMF0" initialUe firstMessage, msg "AMF0" "gNB" rerouteNas (num "RAN UE NGAP ID" 5 :: group "NGAP Message" [group initialUe firstMessage] :: reroutedParts), msg "gNB" "AMF1" initialUe (firstMessage ++ reroutedParts)] ++
  amf [.uses (word "IAB Node Indication" "true") "related to an IAB node", .uses (num "AMF Set ID" 9) "TS 23.502"] ++
  [toRan downlinkNas [raw "NAS-PDU" [1], word "Old AMF" "AMF0", word "Extended Old AMF" "AMF0", num "UE Aggregate Maximum Bit Rate" 9, num "Target NSSAI Information" 1, word "End Indication" "no further data", word "Enhanced Coverage Restriction" "restricted", word "CE-mode-B Restricted" "restricted", word "UE Capability Info Request" "requested"]] ++
  ran [.establishesConnection, .passesNas [1], .unrestricted, .cagAllowed false, .usesNot "Old AMF" "AMF from which the connection was redirected", .uses (word "Extended Old AMF" "AMF0") "AMF from which the connection was redirected", .holds (num "UE Aggregate Maximum Bit Rate" 9), .holdsNot "CE-mode-B Restricted",
    .uses (num "Target NSSAI Information" 1) "TS 23.501", .capabilityRetrieved] ++
  [toRan contextSetup.request leastContext, toAmf "UE RADIO CAPABILITY INFO INDICATION" [raw "UE Radio Capability" [1]]] ++ ran [.nasFromUe [126, 7]] ++ [toAmf uplinkNas [raw "NAS-PDU" [126, 7], location, group "W-AGF Identity Information" [group "WAgfInfo" []]]] ++
  [toRan downlinkNas [raw "NAS-PDU" [2]]] ++ ran [.undelivered [2] ["Xn handover triggered"]] ++ [toAmf nonDelivery [raw "NAS-PDU" [2], word "Cause" "Xn handover triggered"]] ++ ran [.settled] ++ amf [.settled] ++
  [fun n => say n n "gNB" 2 (.nasFromUe [126, 1]), fun n => say n n "AMF1" 2 (.expects "5G-S-TMSI"), msg "gNB" "AMF1" initialUe [num "RAN UE NGAP ID" 6, raw "NAS-PDU" [126, 1], location, word "RRC Establishment Cause" "mo-Signalling", list "Partially Allowed NSSAI" [[slice1]], list "Allowed NSSAI" [[slice1]]] [] 2,
    fun n => say n n "AMF1" 2 (.considersFailed initialUe)])

end FiveG.Ngap
