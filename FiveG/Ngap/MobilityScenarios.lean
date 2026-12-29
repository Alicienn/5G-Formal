import FiveG.Ngap.ContextScenarios
import FiveG.Ngap.MobilityCourse

/-! Courses of events in which the rules about the mobility of the UE (38.413 8.4) are at work: a handover that succeeds, handovers that do not or that come from another system, and path switches. -/
namespace FiveG.Ngap

/-! ## A handover -/

/-- The source NG-RAN node, the target NG-RAN node, the AMF and the SMF, with what each one supports. -/
def twoNodes (source target amf smf : List String) : List (Nat → Event) := theNodes source amf smf ++ [fun n => nodeIs n "gNB2" "NG-RAN node"] ++ target.map fun x n => nodeSupports n "gNB2" x
def atTarget (l : List Act) : List (Nat → Event) := inNode "gNB2" 1 l
/-- The identifiers of the UE 1 at the target. -/
def targetIds : List Ie := [num "AMF UE NGAP ID" 75, num "RAN UE NGAP ID" 15]
def toTarget (name : String) (ies : List Ie) : Nat → Event := msg "AMF1" "gNB2" name (targetIds ++ ies)
def fromTarget (name : String) (ies : List Ie) : Nat → Event := msg "gNB2" "AMF1" name (targetIds ++ ies)
/-- A UE without a security algorithm to negotiate, and the least that a HANDOVER REQUEST has beside its sessions and its container. -/
def leastHandover (type : String) : List Ie := [word "Handover Type" type, word "Cause" "Handover desirable for radio reasons", num "UE Aggregate Maximum Bit Rate" 50, capabilities, num "Security Context" 1, allowedSlices, num "GUAMI" 3]
def withContainer (content : List Ie) : Ie := group "Source to Target Transparent Container" [group "Source NG-RAN Node to Target NG-RAN Node Transparent Container" content]
def withAnswer (content : List Ie) : Ie := group "Target to Source Transparent Container" [group "Target NG-RAN Node to Source NG-RAN Node Transparent Container" content]
def withRefusal (content : List Ie) : Ie := group "Target to Source Failure Transparent Container" [group "Target NG-RAN Node to Source NG-RAN Node Failure Transparent Container" content]
def dlProposed : Ie := word "DL Forwarding" "DL forwarding proposed"
def ulProposed : Ie := word "UL Forwarding" "UL forwarding proposed"

/-- What the source says: the UE history, the PDU session 5 with two QoS flows and two DRBs, DAPS for the first one, an active MBS session, and two IEs whose support is asked. -/
def toldBySource : List Ie := [raw "RRC Container" [1], list "PDU Session Resource Information List" [[num "PDU Session ID" 5, list "QoS Flow Information List" [flow 1 [dlProposed, ulProposed, num "Source Transport Layer Address" 7], flow 2 []],
    list "DRBs to QoS Flows Mapping List" [[num "DRB ID" 1, list "Associated QoS Flow List" [flow 1 [word "QoS Flow Mapping Indication" "ul"]], group "DAPS Request Information" []], [num "DRB ID" 2, list "Associated QoS Flow List" [flow 2 []]]]]],
  num "Target Cell ID" 8, num "Index to RAT/Frequency Selection Priority" 3, list "UE History Information" [[group "Last Visited Cell Information" [group "NG-RAN Cell" [num "Last Visited NG-RAN Cell Information" 7]]]], num "UE History Information from UE" 1, num "Source Node ID" 1, num "UE Context Reference at Source" 5,
  list "MBS Active Session Information Source to Target List" [[num "MBS Session ID" 40, num "MBS Area Session ID" 2]], list "NGAP IE Support Information Request List" [[num "NGAP Protocol IE-Id" 170], [num "NGAP Protocol IE-Id" 400]]]
def toldByTarget : List Ie := [raw "RRC Container" [2], list "DAPS Response Information List" [[num "DRB ID" 1, word "DAPS Response Information" "DAPS HO accepted"]], word "Direct Forwarding Path Availability" "direct path available",
  list "MBS Active Session Information Target to Source List" [[num "MBS Session ID" 40, list "Data Forwarding Response MRB List" [[num "MRB ID" 1, num "DL Forwarding UP TNL Information" 340, num "MRB Progress Information" 4]]]],
  list "NGAP IE Support Information Response List" [[num "NGAP Protocol IE-Id" 170, word "NGAP Protocol IE Support Information" "supported", word "NGAP Protocol IE Presence Information" "present"],
    [num "NGAP Protocol IE-Id" 400, word "NGAP Protocol IE Support Information" "not-supported", word "NGAP Protocol IE Presence Information" "not present"]]]
/-- The PDU sessions 5, admitted, 6, that fails, and 7, for which no data can be forwarded. -/
def sessionsMoved : Ie := let item (s : Nat) (t : List Ie) := sessionItem s handover.transfer [group setup.transfer t] [raw "S-NSSAI" [1]]
  list handover.list [item 5 [ambr 4, num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ethernet", num "Redundant UL NG-U UP TNL Information" 102, word "Direct Forwarding Path Availability" "direct path available",
      group "Security Indication" [word "Integrity Protection Indication" "preferred", word "Confidentiality Protection Indication" "preferred"], group "Redundant PDU Session Information" [word "RSN" "v1", num "PDU Session Pair ID" 2],
      list "MBS Session Setup Request List" [[num "MBS Session ID" 40]], list "QoS Flow Setup Request List" [flow 1 [qosWith 8 "shall not trigger pre-emption" "not pre-emptable" [num "PDU Set QoS Parameters" 1, word "QoS Monitoring Request" "both"], num "ECN Marking or Congestion Information Reporting Request" 1], flow 2 [plainQos]]],
    item 6 [ambr 4, num "UL NG-U UP TNL Information" 103, word "PDU Session Type" "ipv4", list "QoS Flow Setup Request List" [flow 1 [plainQos]]],
    item 7 [ambr 4, num "UL NG-U UP TNL Information" 104, word "PDU Session Type" "ipv4", word "Data Forwarding Not Possible" "data forwarding not possible", list "QoS Flow Setup Request List" [flow 1 [plainQos]]]]
def mainAdmitted : List Ie := [num "DL NG-U UP TNL Information" 300, num "DL Forwarding UP TNL Information" 301, group "Security Result" [word "Integrity Protection Result" "performed", word "Confidentiality Protection Result" "not performed"],
  list "QoS Flow Setup Response List" [flow 1 [word "Data Forwarding Accepted" "data forwarding accepted", num "Current QoS Parameters Set Index" 1]], causes "QoS Flow Failed to Setup List" [(2, "Radio resources not available")],
  list "Data Forwarding Response DRB List" [[num "DRB ID" 1, num "DL Forwarding UP TNL Information" 302, num "UL Forwarding UP TNL Information" 303]], num "UL Forwarding UP TNL Information" 304, num "Redundant DL NG-U UP TNL Information" 305,
  num "Global RAN Node ID of Secondary NG-RAN Node" 9, word "MBS Support Indicator" "multicast supported", word "PDU Set based Handling Indicator" "supported", num "ECN Marking or Congestion Information Reporting Status" 1]
def plainAdmitted : List Ie := [num "DL NG-U UP TNL Information" 306, list "QoS Flow Setup Response List" [flow 1 []], word "PDU Set based Handling Indicator" "supported"]
def refusedMove : List Ie := [word "Cause" "Radio resources not available"]
def mainCommand : List Ie := [num "DL Forwarding UP TNL Information" 301, list "QoS Flow to be Forwarded List" [flow 1 []], list "Data Forwarding Response DRB List" [[num "DRB ID" 1, num "DL Forwarding UP TNL Information" 302, num "UL Forwarding UP TNL Information" 303]],
  num "UL Forwarding UP TNL Information" 304, causes "QoS Flow Failed to Setup List" [(2, "Radio resources not available")]]
def countOf12 (n : Nat) : List Ie := [num "PDCP SN Length 12" (n % 4096), num "HFN for PDCP SN Length 12" (n / 4096)]
def statusContainer : Ie := group "RAN Status Transfer Transparent Container" [list "DRBs Subject to Status Transfer List" [[num "DRB ID" 2, group "12 bits" [group "UL COUNT Value" (countOf12 4100), raw "Receive Status of UL PDCP SDUs" [128]], group "12 bits" [group "DL COUNT Value" (countOf12 90)]]]]
def earlyContainer : Ie := group "Early Status Transfer Transparent Container" [group "First DL COUNT" [list "DRBs Subject To Early Status Transfer List" [[num "DRB ID" 1, group "12 bits" [group "FIRST DL COUNT Value" (countOf12 50)]]]]]
def discardContainer : Ie := group "Early Status Transfer Transparent Container" [group "DL Discarding" [list "DRBs Subject To DL Discarding List" [[num "DRB ID" 1, group "12 bits" [group "DISCARD DL COUNT Value" (countOf12 60)]]]]]

def proposesForwarding : List Act := [.isSo "it proposes forwarding of downlink data" true [] (some 5) (some 1), .isSo "it proposes forwarding of uplink data" true [] (some 5) (some 1), .isSo "it proposes forwarding of downlink data for DRBs" true [1, 2] (some 5),
  .isSo "only the uplink or the downlink of the QoS flow is mapped to the DRB" true [] (some 5) (some 1), .isSo "it requests a DAPS handover for DRBs" true [1] (some 5)]

/-- The UE 1 goes from the source to the target, with DAPS for one DRB and status preservation for the other; the source is told, and then releases the UE. -/
def handoverScenario : List Event := inOrder (
  twoNodes [] ["Redundant PDU Session Information", "Global RAN Node ID of Secondary NG-RAN Node", "Redundant UL NG-U UP TNL Information", "PDU Set based Handling Indicator", "Source Node ID", "Direct Forwarding Path Availability", "UE History Information", "UE History Information from UE", "Source Transport Layer Address",
      "MBS Active Session Information Source to Target List", "NGAP IE Support Information Request List", "RRC Inactive Transition Report Request", "PDU Set QoS Parameters", "QoS Monitoring Request", "Security Indication", "Trace Activation", "MBS Session Setup Request List"] ["Notify Source NG-RAN Node", "RedCap Indication"]
      ["MBS Session Setup Request List", "MBS Support Indicator", "Global RAN Node ID of Secondary NG-RAN Node", "ECN Marking or Congestion Information Reporting Status"] ++
  ran [.connection 5 70, .hasSession 5 [1, 2] 200, .hasSession 6 [1] 201, .hasSession 7 [1] 202, .rrcState "Connected"] ++ [5, 6, 7].map (fun s n => say n n "AMF1" 1 (.smfIs s "SMF1")) ++
  ran (proposesForwarding ++ [.fits ["Handover desirable for radio reasons"]]) ++
  [toAmf handoverRequired [word "Handover Type" "Intra5GS", word "Cause" "Handover desirable for radio reasons", num "Target ID" 2, word "Direct Forwarding Path Availability" "direct path available",
    withSessions preparation.list preparation.transfer [(5, [word "Direct Forwarding Path Availability" "direct path available"]), (6, []), (7, [])], withContainer toldBySource]] ++
  ran [.does "starts the timer TNGRELOCprep", .timer "TNGRELOCprep"] ++ amf [.transfers 5 "SMF1" (group preparation.transfer [word "Direct Forwarding Path Availability" "direct path available"]), .uses (word "Direct Forwarding Path Availability" "direct path available") "TS 23.502"] ++
  smf [.uses (word "Direct Forwarding Path Availability" "direct path available") "TS 23.502" (some 5), .isSo "the UE has joined MBS sessions" true [40] (some 5)] ++
  -- the target
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 75, sessionsMoved, reporting subsequent, num "Location Reporting Request Type" 1, group "Trace Activation" [group "MDT Configuration" [mdt]], group "Mobility Restriction List" [num "Serving PLMN" 20895], withContainer toldBySource] ++ leastHandover "Intra5GS")] ++
  atTarget [.does "attempts to execute the requested PDU session configuration" handover.list, .does "behaves as defined in the PDU Session Resource Setup procedure" handover.list, .holds (num "UE Aggregate Maximum Bit Rate" 50), .uses (num "UE Aggregate Maximum Bit Rate" 50) "all Non-GBR QoS flows",
    .holds (num "Security Context" 1), .uses (num "Security Context" 1) "TS 33.501", .holds (reporting subsequent), .holds (num "Index to RAT/Frequency Selection Priority" 3), .uses (num "Index to RAT/Frequency Selection Priority" 3) "TS 23.501",
    .uses (group "Mobility Restriction List" [num "Serving PLMN" 20895]) "selection of an SCG", .does "performs the requested location reporting" "Location Reporting Request Type", .does "initiates the requested trace function" "Trace Activation", .cagAllowed false, .does "considers the area scope as defined only by this IE and the Area Scope of MDT IE" "Network Slice Area Scope of MDT",
    .does "collects the mandatory information of the UE history for as long as the UE stays in one of its cells" "UE History Information", .does "stores the information collected for future handover preparations" "UE History Information", .uses (num "UE History Information from UE" 1) "future handover preparations",
    .isSo "the appropriate address space applies", .does "assigns the information for direct data forwarding from the appropriate address space" "Direct Forwarding Path Availability" true (some 5), .isSo "the ACL functionality is deployed and a direct forwarding path is available",
    .holds (num "Source Transport Layer Address" 7) (some 5) (some 1), .uses (num "Source Transport Layer Address" 7) "ACL functionality for direct data forwarding" (some 5) (some 1), .uses (num "Source Node ID" 1) "whether a direct forwarding path is available", .isSo "a direct forwarding path is available",
    .uses (group "DAPS Request Information" []) "DAPS handover for the DRB" (some 5), .uses (num "UE Context Reference at Source" 5) "identifying an existing UE", .considersMbsActive (num "MBS Session ID" 40), .considersMbsActive (num "MBS Session ID" 41) false, .uses (num "MBS Area Session ID" 2) "MBS area session from which the UE is handed over",
    .isSo "it allocates resources for data forwarding of the MBS session" true [40], .knowsIeSupport 170 true true, .knowsIeSupport 400 false false, .holds (num "PDU Set QoS Parameters" 1) (some 5) (some 1), .uses (num "PDU Set QoS Parameters" 1) "TS 23.501" (some 5) (some 1),
    .uses (num "PDU Session Pair ID" 2) "identifying the paired PDU sessions" (some 5), .isSo "it uses redundant transmission" true [] (some 5), .protects 5 "integrity protection", .protects 5 "ciphering" false, .redundancyBy 5 (num "Global RAN Node ID of Secondary NG-RAN Node" 9), .endpoint 5 300, .resources 5, .resources 7,
    .isSo "it accepts data forwarding" true [] (some 5) (some 1), .isSo "it accepts uplink data forwarding" true [] (some 5) (some 1), .isSo "it accepts data forwarding for DRBs" true [1] (some 5), .isSo "it requests forwarding of uplink data for DRBs" true [1] (some 5),
    .accepts 5, .accepts 6 false, .accepts 7, .accepts 5 true (some 1), .accepts 5 false (some 2), .fits ["Radio resources not available"] (some 6), .succeeds handoverRequest, .isSo "the target cell supports the serving PLMN"] ++
  [fromTarget handoverAcknowledge [withSessions handover.okList handover.okTransfer [(5, mainAdmitted), (7, plainAdmitted)], withSessions handover.failedList handover.failedTransfer [(6, refusedMove)], withAnswer toldByTarget, word "RedCap Indication" "RedCap"]] ++
  amf [.uses (word "RedCap Indication" "RedCap") "TS 23.501", .transfers 5 "SMF1" (group handover.okTransfer mainAdmitted), .transfers 6 "SMF1" (group handover.failedTransfer refusedMove), .succeeds handoverRequired] ++
  smf [.uses (num "Global RAN Node ID of Secondary NG-RAN Node" 9) "TS 23.501" (some 5), .uses (word "MBS Support Indicator" "multicast supported") "TS 23.247" (some 5), .uses (num "Current QoS Parameters Set Index" 1) "currently fulfilled QoS parameters set" (some 5) (some 1)] ++
  -- the source
  [toRan handoverCommand [word "Handover Type" "Intra5GS", withSessions preparation.okList preparation.okTransfer [(5, mainCommand), (7, [])], withSessions preparation.failedList preparation.failedTransfer [(6, refusedMove)], withAnswer toldByTarget]] ++
  ran [.does "stops the timer TNGRELOCprep", .does "starts the timer TNGRELOCOverall", .does "initiates data forwarding for the QoS flows" "QoS Flow to be Forwarded List" true (some 5), .uses (num "DL Forwarding UP TNL Information" 302) "forwarding of downlink data accepted for the DRB" (some 5),
    .uses (num "UL Forwarding UP TNL Information" 304) "forwarding of uplink data accepted for the QoS flows" (some 5), .uses (num "DL Forwarding UP TNL Information" 340) "data forwarding of the MRB", .uses (num "MRB Progress Information" 4) "when to stop data forwarding",
    .isSo "DRBs are served by the source and the target simultaneously" true [1], .isSo "DAPS handover applies to DRBs" true [1]] ++
  [toAmf uplinkEarlyStatus [earlyContainer], toTarget downlinkEarlyStatus [earlyContainer]] ++ atTarget [.uses (group "FIRST DL COUNT Value" (countOf12 50)) "COUNT of the first downlink SDU forwarded"] ++
  [toAmf uplinkEarlyStatus [discardContainer], toTarget downlinkEarlyStatus [discardContainer]] ++ atTarget [.handlesPacket "discards the forwarded downlink SDU" 1 55, .handlesPacket "transmits the forwarded downlink SDU" 1 56 false, .handlesPacket "transmits the forwarded downlink SDU" 1 60] ++
  ran [.isSo "it has stopped assigning PDCP-SNs to downlink SDUs", .isSo "the transmitter and receiver status is frozen", .isSo "PDCP-SN and HFN status preservation applies to DRBs" true [2], .isSo "it has accepted the uplink forwarding requested for DRBs" true [2]] ++
  [toAmf uplinkStatus [statusContainer], toTarget downlinkStatus [statusContainer]] ++
  atTarget [.handlesPacket "delivers the uplink packet" 2 4099 false, .handlesPacket "delivers the uplink packet" 2 4100, .uses (group "DL COUNT Value" (countOf12 90)) "first downlink packet without a PDCP-SN", .uses (raw "Receive Status of UL PDCP SDUs" [128]) "Status Report to the UE",
    .isSo "the UE is identified in the target cell and the handover is completed"] ++
  [fromTarget handoverNotify [location, word "Notify Source NG-RAN Node" "NotifySource"], toRan handoverSuccess []] ++ amf [.settled] ++ atTarget [.settled, .rrcState "Inactive"] ++ [fromTarget inactiveReport [word "RRC State" "Inactive", location]] ++
  [msg "AMF1" "gNB" releaseCommand [group "UE NGAP ID pair" ids, word "Cause" "Successful handover"], toAmf releaseComplete [location]])

/-! ## Handovers that fail, that are cancelled, and between systems -/

/-- The least that a HANDOVER REQUIRED has, for the UE with these identifiers. -/
def required (type : String) (container : List Ie) : List Ie := [word "Handover Type" type, word "Cause" "Handover desirable for radio reasons", num "Target ID" 2, withSessions preparation.list preparation.transfer [(5, [])], group "Source to Target Transparent Container" container]
def idsOf (ue : Nat) : List Ie := [num "AMF UE NGAP ID" (70 + ue), num "RAN UE NGAP ID" ue]
def fromSource (ue : Nat) (name : String) (ies : List Ie) : Nat → Event := msg "gNB" "AMF1" name (idsOf ue ++ ies) [] ue
def toSource (ue : Nat) (name : String) (ies : List Ie) : Nat → Event := msg "AMF1" "gNB" name (idsOf ue ++ ies) [] ue
def sourceSays (ue : Nat) (l : List Act) : List (Nat → Event) := inNode "gNB" ue l
def leastSource : Ie := group "Source NG-RAN Node to Target NG-RAN Node Transparent Container" [raw "RRC Container" [1], num "Target Cell ID" 8, list "UE History Information" [[group "Last Visited Cell Information" [group "NG-RAN Cell" [num "Last Visited NG-RAN Cell Information" 7]]]]]
/-- One PDU session with one QoS flow. -/
def oneSession (others : List Ie) : Ie := list handover.list [sessionItem 5 handover.transfer [group setup.transfer ([ambr 4, num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ipv4", list "QoS Flow Setup Request List" [flow 1 [plainQos, num "E-RAB ID" 5]]] ++ others)] [raw "S-NSSAI" [1]]]
def cagInformation : Ie := num "Cell CAG Information" 4
def notToAccess : Ie := group "Mobility Restriction List" [num "Serving PLMN" 20895, group "NPN Mobility Information" [group "PNI-NPN Mobility Information" [num "Allowed PNI-NPN List" 1]]]
def modifyAsked : List Ie := [list modify.list [sessionItem 5 modify.transfer [ambr 5]]]

/-- UE 1: the target cell is not allowed to it. UE 2: no response before the expiry of the timer. UE 3: the AMF modifies a PDU session, and the source cancels the handover. UE 4: the source ends the modification instead. UE 5: to EPS, without a valid tunnel for a PDU session. UE 6: from EPS with a direct path, to a CAG cell. UE 7: from EPS with indirect forwarding. UE 8: a mobile IAB-MT without PDU sessions. -/
def refusalScenario : List Event := inOrder (
  twoNodes ["Cell CAG Information"] ["NGAP IE Support Information Request List", "Direct Forwarding Path Availability", "Mobile IAB Authorized", "No PDU Session Indication"] ["NPN Access Information", "No PDU Session Indication", "IAB-MT without PDU session"] [] ++
  -- the UE 1
  sourceSays 1 [.connection 1 71, .hasSession 5 [1] 200] ++ sourceSays 1 [.fits ["Handover desirable for radio reasons"]] ++ [fromSource 1 handoverRequired (required "Intra5GS" [leastSource])] ++
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 81, oneSession [], notToAccess, withContainer [list "NGAP IE Support Information Request List" [[num "NGAP Protocol IE-Id" 170]], raw "RRC Container" [1], num "Target Cell ID" 8]] ++ leastHandover "Intra5GS")] ++
  inNode "gNB2" 1 [.allows "integrity protection" ["NIA3"], .isSo "the Allowed PNI-NPN List allows access to the target cell" false, .knowsIeSupport 170 true false, .succeeds handoverRequest false, .fits ["NPN access denied"]] ++
  [msg "gNB2" "AMF1" handoverFailure [num "AMF UE NGAP ID" 81, word "Cause" "NPN access denied", withRefusal [cagInformation, list "NGAP IE Support Information Response List" [[num "NGAP Protocol IE-Id" 170, word "NGAP Protocol IE Support Information" "supported", word "NGAP Protocol IE Presence Information" "not present"]]]]] ++
  inNode "AMF1" 1 [.succeeds handoverRequired false, .fits ["NPN access denied"]] ++
  [toSource 1 preparationFailure [word "Cause" "NPN access denied", withRefusal [cagInformation, list "NGAP IE Support Information Response List" [[num "NGAP Protocol IE-Id" 170, word "NGAP Protocol IE Support Information" "supported", word "NGAP Protocol IE Presence Information" "not present"]]]]] ++ sourceSays 1 [.holds cagInformation] ++
  -- the UE 2
  sourceSays 2 [.connection 2 72, .hasSession 5 [1] 210] ++ [fromSource 2 handoverRequired (required "Intra5GS" [leastSource])] ++ sourceSays 2 [.timer "TNGRELOCprep", .timer "TNGRELOCprep" false, .fits ["TNGRELOCprep expiry"]] ++
  [fromSource 2 handoverCancel [word "Cause" "TNGRELOCprep expiry"]] ++ sourceSays 2 [.settled] ++ [toSource 2 preparationFailure [word "Cause" "Unspecified"]] ++ sourceSays 2 [.does "ignores the message", .isSo "the expected HANDOVER CANCEL ACKNOWLEDGE is missing", .does "considers the Handover Cancellation procedure as successfully terminated"] ++
  [fromSource 2 handoverRequired (required "Intra5GS" [leastSource])] ++
  -- the UE 3
  sourceSays 3 [.connection 3 73, .hasSession 5 [1] 220] ++ [fromSource 3 handoverRequired (required "Intra5GS" [leastSource]), toSource 3 modify.request modifyAsked] ++ sourceSays 3 [.fits ["Interaction with other procedure"]] ++
  [fromSource 3 handoverCancel [word "Cause" "Interaction with other procedure"], toSource 3 cancelAcknowledge []] ++ sourceSays 3 [.isSo "it continues the PDU session management procedure of the AMF"] ++
  [fromSource 3 modify.response [list modify.okList [sessionItem 5 modify.okTransfer []]]] ++ sourceSays 3 [.settled] ++
  -- the UE 4
  sourceSays 4 [.connection 4 74, .hasSession 5 [1] 230] ++ [fromSource 4 handoverRequired (required "Intra5GS" [leastSource]), toSource 4 modify.request modifyAsked] ++ sourceSays 4 [.interrupts, .fits ["NG intra-system handover triggered"] (some 5)] ++
  [fromSource 4 modify.response [list modify.failedList [sessionItem 5 modify.failedTransfer [word "Cause" "NG intra-system handover triggered"]]]] ++ sourceSays 4 [.isSo "it continues with the handover procedure", .triggersHandover, .settled] ++
  -- the UE 5
  sourceSays 5 [.connection 5 75, .hasSession 5 [1] 240] ++ [fromSource 5 handoverRequired (required "5GStoEPS" [group "Source eNB to Target eNB Transparent Container" [raw "RRC Container" [1]]]),
    toSource 5 handoverCommand [word "Handover Type" "5GStoEPS", raw "NAS Security Parameters from NG-RAN" [1], withSessions preparation.okList preparation.okTransfer [(5, [])], group "Target to Source Transparent Container" [group "Target eNB to Source eNB Transparent Container" [raw "RRC Container" [2]]]]] ++
  sourceSays 5 [.uses (raw "NAS Security Parameters from NG-RAN" [1]) "TS 33.501", .does "considers it as a logical error and acts as described in clause 10.4" preparation.okList true (some 5)] ++
  -- the UE 6
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 86, oneSession [word "Direct Forwarding Path Availability" "direct path available"], withContainer [raw "RRC Container" [1], num "Target Cell ID" 8, num "SgNB UE X2AP ID" 6, list "E-RAB Information List" [[num "E-RAB ID" 5, dlProposed]]]] ++ leastHandover "EPSto5GS") [] 6] ++
  inNode "gNB2" 6 [.unrestricted, .isSo "the target cell is a CAG cell", .isSo "it accepts data forwarding" true [] (some 5) (some 1), .isSo "it accepts downlink data forwarding for E-RABs" true [5] (some 5), .uses (num "SgNB UE X2AP ID" 6) "internal forwarding", .succeeds handoverRequest] ++
  [msg "gNB2" "AMF1" handoverAcknowledge [num "AMF UE NGAP ID" 86, num "RAN UE NGAP ID" 16, withSessions handover.okList handover.okTransfer [(5, [num "DL NG-U UP TNL Information" 306, list "QoS Flow Setup Response List" [flow 1 [word "Data Forwarding Accepted" "data forwarding accepted"]],
    list "Data Forwarding Response E-RAB List" [[num "E-RAB ID" 5, num "DL Forwarding UP TNL Information" 307]]])], withAnswer [raw "RRC Container" [2]], num "NPN Access Information" 3] [] 6] ++ inNode "AMF1" 6 [.uses (num "NPN Access Information" 3) "TS 23.501", .uses (num "NPN Access Information" 3) "target cell and serving PLMN of the UE"] ++
  inNode "gNB2" 6 [.isSo "it uses Full Configuration for the handover"] ++ [msg "AMF1" "gNB2" downlinkStatus [num "AMF UE NGAP ID" 86, num "RAN UE NGAP ID" 16, statusContainer] [] 6] ++ inNode "gNB2" 6 [.does "ignores the message"] ++
  -- the UE 7
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 87, oneSession [], withContainer [raw "RRC Container" [1], num "Target Cell ID" 8]] ++ leastHandover "EPSto5GS") [] 7] ++
  inNode "gNB2" 7 [.isSo "direct data forwarding is applied" false, .isSo "it accepts data forwarding" true [] (some 5) (some 1), .isSo "the S-NSSAI is dedicated to the backhaul of a WAB-MT" true [] (some 5), .does "acts as defined in TS 38.401" "S-NSSAI" true (some 5)] ++
  [msg "gNB2" "AMF1" handoverAcknowledge [num "AMF UE NGAP ID" 87, num "RAN UE NGAP ID" 17, withSessions handover.okList handover.okTransfer [(5, [num "DL NG-U UP TNL Information" 308, num "DL Forwarding UP TNL Information" 309, list "QoS Flow Setup Response List" [flow 1 [word "Data Forwarding Accepted" "data forwarding accepted"]]])], withAnswer [raw "RRC Container" [2]]] [] 7] ++
  -- the UE 8
  sourceSays 8 [.connection 8 78] ++ inNode "AMF1" 8 [.isMobileIabMt] ++ [fromSource 8 handoverRequired [word "Handover Type" "Intra5GS", word "Cause" "Handover desirable for radio reasons", num "Target ID" 2, withSessions preparation.list preparation.transfer [(0, [])], group "Source to Target Transparent Container" [leastSource]]] ++
  inNode "AMF1" 8 [.does "considers that the UE has no PDU session" preparation.list, .does "ignores the PDU Session Resource List" preparation.list] ++
  [msg "AMF1" "gNB2" handoverRequest ([num "AMF UE NGAP ID" 88, oneSession [], word "Mobile IAB Authorized" "authorized", word "No PDU Session Indication" "true", withContainer leastSource.parts] ++ leastHandover "Intra5GS") [] 8] ++
  inNode "gNB2" 8 [.uses (word "Mobile IAB Authorized" "authorized") "handover for a mobile IAB-node", .uses (word "No PDU Session Indication" "true") "mobile IAB-MT without PDU sessions", .does "ignores the PDU Session Resource Setup List and takes no action to set up PDU sessions" "No PDU Session Indication"] ++
  [msg "gNB2" "AMF1" handoverAcknowledge [num "AMF UE NGAP ID" 88, num "RAN UE NGAP ID" 18, withSessions handover.okList handover.okTransfer [(5, [num "DL NG-U UP TNL Information" 0, list "QoS Flow Setup Response List" [flow 1 []]])], withAnswer [raw "RRC Container" [2]]] [] 8] ++
  inNode "AMF1" 8 [.does "ignores the PDU Session Resource Admitted List" handover.okList])

/-! ## Path switch -/

/-- The transfer of the PDU session 5, with two QoS flows of which one is on a further NG-U transport bearer. -/
def mainSwitch : List Ie := [num "DL NG-U UP TNL Information" 400, word "DL NG-U TNL Information Reused" "true", group "User Plane Security Information" [group "Security Result" [word "Integrity Protection Result" "performed", word "Confidentiality Protection Result" "performed"]],
  list "QoS Flow Accepted List" [flow 1 [num "Current QoS Parameters Set Index" 1], flow 2 []], list "Additional DL QoS Flow per TNL Information" [[tnlFlows "QoS Flow per TNL Information" 401 [2]]], word "PDU Set based Handling Indicator" "supported", num "ECN Marking or Congestion Information Reporting Status" 1]
def plainSwitch : List Ie := [num "DL NG-U UP TNL Information" 402, list "QoS Flow Accepted List" [flow 1 []], word "PDU Set based Handling Indicator" "supported", num "ECN Marking or Congestion Information Reporting Status" 1]
def movedIds (ue : Nat) : List Ie := [num "RAN UE NGAP ID" (20 + ue), num "Source AMF UE NGAP ID" (70 + ue)]
def newIds (ue : Nat) : List Ie := [num "RAN UE NGAP ID" (20 + ue), num "AMF UE NGAP ID" (70 + ue)]
def pathAsked (ue : Nat) (sessions : List (Nat × List Ie)) (others : List Ie) : Nat → Event := msg "gNB2" "AMF1" pathSwitchRequest (movedIds ue ++ [location, capabilities, withSessions pathSwitch.list pathSwitch.transfer sessions] ++ others) [] ue
def pathAnswer (ue : Nat) (name : String) (ies : List Ie) : Nat → Event := msg "AMF1" "gNB2" name (newIds ue ++ ies) [] ue
def acknowledged (transfer : List Ie) : Ie := withSessions pathSwitch.okList pathSwitch.okTransfer [(5, transfer)]

/-- UE 1: the path is switched for the PDU session 5, not for 6, and 7 failed to be set up; the node refuses a packet delay budget, and reports the RRC state at once and at each change. UE 2: the same PDU session is twice in the request. UE 3: the NSSAIs contradict each other. UE 4: an IAB-MT without PDU sessions. UE 5: one report at once, while the UE is in RRC_INACTIVE state, and one more. -/
def pathSwitchScenario : List Event := inOrder (
  twoNodes [] ["Source AMF GUAMI", "PDU Set based Handling Indicator", "ECN Marking or Congestion Information Reporting Status", "RRC Inactive Transition Report Request", "CN Packet Delay Budget Downlink", "NR V2X Services Authorized", "notification of parameters not accepted", "IAB-MT without PDU session", "Core Network Assistance Information for RRC INACTIVE",
      "CN MT Communication Handling"] ["IAB-MT without PDU session"] ["PDU Set based Handling Indicator", "DL NG-U TNL Information Reused", "ECN Marking or Congestion Information Reporting Status"] ++
  ran [.connection 1 71, .hasSession 5 [1, 2] 200, .hasSession 6 [1] 201, .hasSession 7 [1] 202] ++ [5, 6, 7].map (fun s n => say n n "AMF1" 1 (.smfIs s "SMF1")) ++ amf [.mtHandling 5] ++
  atTarget [.rrcState "Connected", .available (group "Source AMF GUAMI" [num "GUAMI" 3]), .isSo "it has accepted QoS flows" true [1, 2] (some 5), .isSo "it failed to set up PDU sessions" true [7]] ++
  [pathAsked 1 [(5, mainSwitch), (6, plainSwitch)] [withSessions pathSwitch.failedList "" [], group "Source AMF GUAMI" [num "GUAMI" 3], withSessions "PDU Session Resource Failed to Setup List" "Path Switch Request Setup Failed Transfer" [(7, refusedMove)]]] ++
  amf [.does "deactivates the MT communication handling", .mtHandling 5 false, .transfers 5 "SMF1" (group pathSwitch.transfer mainSwitch), .uses (withSessions "PDU Session Resource Failed to Setup List" "Path Switch Request Setup Failed Transfer" [(7, refusedMove)]) "TS 23.502"] ++
  smf [.uses (word "PDU Set based Handling Indicator" "supported") "TS 23.501" (some 5), .uses (word "DL NG-U TNL Information Reused" "true") "DL TNL information reused" (some 5), .uses (list "Additional DL QoS Flow per TNL Information" [[tnlFlows "QoS Flow per TNL Information" 401 [2]]]) "downlink termination point of the associated QoS flows" (some 5),
    .uses (num "Current QoS Parameters Set Index" 1) "currently fulfilled QoS parameters set" (some 5) (some 1)] ++ amf [.succeeds pathSwitchRequest, .fits ["Unspecified"] (some 6)] ++
  [pathAnswer 1 pathSwitchAcknowledge [num "Security Context" 2, allowedSlices, acknowledged [num "UL NG-U UP TNL Information" 410, group "Security Indication" [word "Integrity Protection Indication" "required", word "Confidentiality Protection Indication" "required"], list "QoS Flow Parameters List" [flow 1 [num "CN Packet Delay Budget Downlink" 2]]],
    withSessions pathSwitch.failedList pathSwitch.failedTransfer [(6, [word "Cause" "Unspecified"])], reporting subsequent, group "NR V2X Services Authorized" [word "Vehicle UE" "not authorized"], group assistance [num "CN MT Communication Handling" 1]]] ++
  atTarget [.does "releases the QoS flows of the PDU sessions listed" pathSwitch.failedList, .does "regards the PDU sessions listed as released" pathSwitch.failedList, .does "initiates actions so that the UE no longer accesses what is not authorized" "NR V2X Services Authorized", .holds (num "Security Context" 2), .uses (num "Security Context" 2) "TS 33.501",
    .holds (num "UL NG-U UP TNL Information" 410) (some 5), .uses (num "UL NG-U UP TNL Information" 410) "uplink termination point of the user plane data" (some 5), .holds (reporting subsequent), .becomes 5 "update not accepted" (some 1), .does "continues to use the old values received from the source NG-RAN node" "" true (some 5)] ++
  [pathAnswer 1 notify.request [list notify.list [sessionItem 5 notify.transfer [list "QoS Flow Feedback List" [flow 1 []]]], location] |> fun f n => match f n with | .packet p => .packet { p with src := "gNB2", dst := "AMF1" } | e => e] ++
  [msg "gNB2" "AMF1" inactiveReport (newIds 1 ++ [word "RRC State" "Connected", location])] ++ atTarget [.settled, .rrcState "Inactive"] ++ [msg "gNB2" "AMF1" inactiveReport (newIds 1 ++ [word "RRC State" "Inactive", location])] ++
  [msg "gNB2" "AMF1" mtRequest (newIds 1 ++ [group "HLCom Activate" [num "NR Paging Long eDRX Information for RRC INACTIVE" 1], list "PDU Session Resource List" [[num "PDU Session ID" 5]]])] ++
  -- the UE 2
  inNode "gNB" 2 [.connection 2 72, .hasSession 5 [1] 210] ++ [pathAsked 2 [(5, plainSwitch), (5, plainSwitch)] []] ++ inNode "AMF1" 2 [.succeeds pathSwitchRequest false] ++ [pathAnswer 2 pathSwitchFailure [withSessions pathSwitch.failedList pathSwitch.failedTransfer [(5, [word "Cause" "Multiple PDU session ID instances"])]]] ++
  inNode "gNB2" 2 [.does "releases the QoS flows of the PDU sessions listed" pathSwitch.failedList] ++
  -- the UE 3
  inNode "gNB" 3 [.connection 3 73, .hasSession 5 [1] 220] ++ [pathAsked 3 [(5, plainSwitch)] [], pathAnswer 3 pathSwitchAcknowledge [num "Security Context" 2, allowedSlices, acknowledged [], list "Partially Allowed NSSAI" [[slice1]]]] ++ inNode "gNB2" 3 [.considersFailed pathSwitchAcknowledge] ++
  -- the UE 4
  inNode "gNB" 4 [.connection 4 74] ++ inNode "AMF1" 4 [.isSo "the UE is an IAB-MT"] ++ [pathAsked 4 [(0, plainSwitch)] []] ++ inNode "AMF1" 4 [.does "considers that the UE has no PDU session" pathSwitch.list] ++
  [pathAnswer 4 pathSwitchAcknowledge [num "Security Context" 2, allowedSlices, withSessions pathSwitch.okList pathSwitch.okTransfer [(0, [])]]] ++ inNode "gNB2" 4 [.does "ignores the PDU Session Resource Switched List" pathSwitch.okList] ++
  -- the UE 5
  inNode "gNB" 5 [.connection 5 75, .hasSession 5 [1] 230, .rrcState "Inactive"] ++ [pathAsked 5 [(5, plainSwitch)] [], pathAnswer 5 pathSwitchAcknowledge [num "Security Context" 2, allowedSlices, acknowledged [], reporting single]] ++
  [msg "gNB2" "AMF1" inactiveReport (newIds 5 ++ [word "RRC State" "Inactive", location]) [] 5] ++ inNode "gNB2" 5 [.settled, .rrcState "Connected"] ++ [msg "gNB2" "AMF1" inactiveReport (newIds 5 ++ [word "RRC State" "Connected", location]) [] 5] ++ inNode "gNB2" 5 [.settled])

end FiveG.Ngap
