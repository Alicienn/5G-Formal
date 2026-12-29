import FiveG.Ngap.Scenarios
import FiveG.Ngap.ContextMessages

/-! Courses of events in which the rules about the UE context (38.413 8.3) are at work. -/
namespace FiveG.Ngap

/-- What happens in this node for this UE. -/
def inNode (node : String) (ue : Nat) (l : List Act) : List (Nat → Event) := l.map fun a n => say n n node ue a

/-! ## Initial Context Setup -/

def assistance : String := "Core Network Assistance Information for RRC INACTIVE"
def paging (rats : List String) : Ie := group "UE Radio Capability for Paging" (rats.map fun r => num ("UE Radio Capability for Paging of " ++ r) 1)
def mdt : Ie := group "MDT Configuration-NR" [word "MDT Activation" "Immediate MDT only", group "PNI-NPN Based MDT" [], num "PNI-NPN Area Scope of MDT" 1, num "Network Slice Area Scope of MDT" 1, group "Immediate MDT" [num "MDT Location Information" 1, num "WLAN Measurement Configuration" 1]]
def assisted : Ie := group assistance [num "UE Specific DRX" 1, word "MICO All PLMN" "true", list "TAI List for RRC Inactive" [], paging ["NR"], num "CN MT Communication Handling" 1]
def splitAsked : List Ie := [ambr 4, num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ipv4", list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 101]], list "QoS Flow Setup Request List" [flow 1 [qosWith 8 "shall not trigger pre-emption" "not pre-emptable" [num "PDU Set QoS Parameters" 1]]]]
def fullContext : List Ie := leastContext ++ [word "Old AMF" "AMF0", word "Extended Old AMF" "AMF0", num "UE Aggregate Maximum Bit Rate" 50, assisted,
  list setup.list [setupItem 5 splitAsked [num "PDU Session Expected UE Activity Behaviour" 1], setupItem 6 [ambr 4, num "UL NG-U UP TNL Information" 102, word "PDU Session Type" "ipv4", list "QoS Flow Setup Request List" [flow 1 [plainQos]]]],
  group "Trace Activation" [raw "Interfaces to Trace" [128], word "Trace Depth" "minimum", group "MDT Configuration" [mdt, word "MN Only MDT Collection" "MN only"]], num "Index to RAT/Frequency Selection Priority" 3, raw "UE Radio Capability" [1], raw "NAS-PDU" [9],
  num "Location Reporting Request Type" 1, num "CN Assisted RAN Parameters Tuning" 1, word "Emergency Fallback Indicator" "Emergency Fallback Requested", word "Enhanced Coverage Restriction" "restricted", word "CE-mode-B Restricted" "restricted", num "AMF UE NGAP ID 2" 70]
def failedSetup (cause : String) : List Ie := [word "Cause" cause]

/-- The UE 1 gets a UE context with two PDU sessions, of which the second fails. For the UE 2, no algorithm is common to it and the node. The UE 3 has a signalling only connection, and its radio capability is not known. The UE 4 only has null algorithms, and contradictory NSSAIs. -/
def contextScenario : List Event := inOrder (
  theNodes ["Trace Activation", "PNI-NPN Area Scope of MDT", "MDT Location Information", "WLAN Measurement Configuration", "MN Only MDT Collection", assistance, "UE Specific DRX", "MICO All PLMN", "UE Radio Capability for Paging", "Extended Old AMF", "Enhanced Coverage Restriction", "CE-mode-B Restricted", "Emergency Fallback Indicator",
    "PDU Session Expected UE Activity Behaviour", "PDU Set QoS Parameters", "UE Radio Capability"] [] [] ++
  [fun n => say n n "gNB" 1 (.nasFromUe [126, 0]), msg "gNB" "AMF1" initialUe firstMessage] ++ amf [.available (num "Index to RAT/Frequency Selection Priority" 3), .smfIs 5 "SMF1", .smfIs 6 "SMF1", .isTrue_ allowedSlices] ++
  [toRan contextSetup.request fullContext] ++ smf [.preparedForData 5] ++
  ran [.establishesConnection, .passesNas [9], .allows "integrity protection" ["NIA2"], .allows "ciphering" ["NEA2"], .securityNeeded, .dualConnectivity, .holds (num "UE Aggregate Maximum Bit Rate" 50), .uses (num "UE Aggregate Maximum Bit Rate" 50) "Non-GBR QoS flows", .holds (num "Security Key" 1),
    .uses (num "Security Key" 1) "security of the UE", .holds capabilities, .holds (raw "UE Radio Capability" [1]), .uses (num "Index to RAT/Frequency Selection Priority" 3) "TS 23.501", .holdsNot "CE-mode-B Restricted", .usesNot "Old AMF" "AMF from which the connection was redirected",
    .uses (word "Extended Old AMF" "AMF0") "AMF from which the connection was redirected", .usesNot "Interfaces to Trace" "trace", .usesNot "TAI List for RRC Inactive" "registration area of the UE", .usesNot "PNI-NPN Area Scope of MDT" "MDT area scope in PNI-NPN areas",
    .uses (group "PNI-NPN Based MDT" []) "MDT area scope in PNI-NPN areas", .uses (num "UE Specific DRX" 1) "RAN paging", .uses (num "CN Assisted RAN Parameters Tuning" 1) "TS 23.501", .unrestricted, .cagAllowed false,
    .does "attempts to execute the requested PDU session configuration" setup.list, .does "behaves as defined in the PDU Session Resource Setup procedure" setup.list, .does "stores an initial value for the Next Hop Chaining Count", .does "initiates the requested trace function" "Trace Activation",
    .does "initiates the requested MDT session" "MDT Activation", .does "considers the MDT configuration as only applicable for the MN" "MN Only MDT Collection", .does "considers the area scope as defined only by this IE and the Area Scope of MDT IE" "Network Slice Area Scope of MDT",
    .does "checks and updates it with all the radio capabilities for paging of the UE" "UE Radio Capability for Paging", .does "performs the requested location reporting" "Location Reporting Request Type", .does "takes mobility actions for the emergency service fallback" "Emergency Fallback Indicator",
    .holds (num "PDU Set QoS Parameters" 1) (some 5) (some 1), .uses (num "PDU Set QoS Parameters" 1) "TS 23.501" (some 5) (some 1), .uses (num "PDU Session Expected UE Activity Behaviour" 1) "TS 23.501" (some 5), .pagingRats ["NR", "E-UTRA"], .succeeds contextSetup.request, .accepts 5, .accepts 6 false] ++
  [toAmf contextSetup.response [list setup.okList [sessionItem 5 setup.okTransfer [tnlFlows "DL QoS Flow per TNL Information" 200 [1]]], list setup.failedList [sessionItem 6 setup.failedTransfer (failedSetup "Radio resources not available")]],
    toAmf capabilityInfo [raw "UE Radio Capability" [1], paging ["NR", "E-UTRA"]]] ++
  amf [.transfers 5 "SMF1" (group setup.okTransfer [tnlFlows "DL QoS Flow per TNL Information" 200 [1]]), .transfers 6 "SMF1" (group setup.failedTransfer (failedSetup "Radio resources not available"))] ++
  smf [.does "removes the Additional Transport Layer Information" "" true (some 5)] ++ ran [.settled] ++
  -- the UE 2
  inNode "gNB" 2 [.connection 6 71, .allows "integrity protection" ["NIA3"]] ++ [msg "AMF1" "gNB" contextSetup.request ([num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 6, raw "NAS-PDU" [3]] ++ leastContext) [] 2] ++ inNode "gNB" 2 [.succeeds contextSetup.request false] ++
  [msg "gNB" "AMF1" contextSetupFailed.response [num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 6, word "Cause" "Encryption and/or integrity protection algorithms not supported"] [] 2] ++ inNode "AMF1" 2 [.does "considers the NAS PDU of the request as not delivered"] ++
  -- the UE 3
  [msg "gNB" "AMF1" initialUe [num "RAN UE NGAP ID" 7, raw "NAS-PDU" [4], location, word "RRC Establishment Cause" "mo-Signalling"] [] 3, msg "AMF1" "gNB" contextSetup.request ([num "AMF UE NGAP ID" 72, num "RAN UE NGAP ID" 7] ++ leastContext) [] 3] ++
  inNode "gNB" 3 [.does "requests the UE Radio Capability information from the UE", .capabilityRetrieved] ++
  [msg "gNB" "AMF1" capabilityInfo [num "AMF UE NGAP ID" 72, num "RAN UE NGAP ID" 7, raw "UE Radio Capability" [2]] [] 3, msg "gNB" "AMF1" contextSetup.response [num "AMF UE NGAP ID" 72, num "RAN UE NGAP ID" 7] [] 3] ++ inNode "gNB" 3 [.settled] ++
  -- the UE 4
  inNode "gNB" 4 [.connection 8 73, .allows "integrity protection" ["NIA0"]] ++
  [msg "AMF1" "gNB" contextSetup.request [num "AMF UE NGAP ID" 73, num "RAN UE NGAP ID" 8, num "GUAMI" 3, allowedSlices, list "Partially Allowed NSSAI" [[slice1]], num "Security Key" 1,
    group "UE Security Capabilities" [raw "NR Encryption Algorithms" [0, 0], raw "NR Integrity Protection Algorithms" [0, 0], raw "E-UTRA Encryption Algorithms" [0, 0], raw "E-UTRA Integrity Protection Algorithms" [0, 0]]] [] 4] ++
  inNode "gNB" 4 [.considersFailed contextSetup.request, .usesNot "Security Key" "security of the UE", .does "takes the EIA0 or NIA0 algorithm into use" "UE Security Capabilities"])

/-! ## Modification and release -/

def withSessions (name transfer : String) (l : List (Nat × List Ie)) : Ie := list name (l.map fun (s, t) => sessionItem s transfer t)
def reporting (what : String) : Ie := word "RRC Inactive Transition Report Request" what
def subsequent : String := "Subsequent state transition report"
def single : String := "Single RRC connected state report"
def stateReport (state : String) : Nat → Event := toAmf inactiveReport [word "RRC State" state, location]

/-- The UE context is modified: a new key, a service that is no longer authorized, reports of the RRC state. The MT communication handling is activated, and the UE is paged. A second modification fails, one with a new AMF UE NGAP ID comes during a handover preparation. Then the context is released, on request of the node.
The UE 2 returned to the node; for the UE 3, the timer expired. -/
def modificationScenario : List Event := inOrder (
  theNodes ["RRC Inactive Transition Report Request", "5G ProSe Authorized", "5G ProSe UE PC5 Aggregate Maximum Bit Rate", assistance, "CN MT Communication Handling", "DL Signalling"] ["GW Context Release Indication", recommendedCells, "Paging Assistance Data for CE Capable UE"] [] ++
  ran [.connection 5 70, .hasSession 5 [1] 200, .rrcState "Connected"] ++ amf [.smfIs 5 "SMF1"] ++
  [toRan modifyContext [num "RAN Paging Priority" 3, num "Security Key" 2, group "5G ProSe Authorized" [word "5G ProSe Direct Discovery" "not authorized"], num "5G ProSe UE PC5 Aggregate Maximum Bit Rate" 1, reporting subsequent, group assistance [num "CN MT Communication Handling" 1]]] ++
  ran [.uses (num "RAN Paging Priority" 3) "priority for paging in RRC_INACTIVE", .holds (num "Security Key" 2), .uses (num "Security Key" 2) "AS key re-keying", .holds (reporting subsequent), .usesNot "5G ProSe UE PC5 Aggregate Maximum Bit Rate" "5G ProSe sidelink communication in network scheduled mode",
    .does "initiates actions so that the UE no longer accesses what is not authorized" "5G ProSe Authorized", .succeeds modifyContext] ++
  [toAmf contextModified [word "RRC State" "Connected", location]] ++ ran [.rrcState "Inactive"] ++ [stateReport "Inactive"] ++ amf [.uses (word "RRC State" "Inactive") "actions for the RRC state"] ++
  [toAmf mtRequest [group "HLCom Activate" [num "NR Paging Long eDRX Information for RRC INACTIVE" 1], list "PDU Session Resource List" [[num "PDU Session ID" 5]]]] ++
  amf [.succeeds mtRequest, .uses (num "NR Paging Long eDRX Information for RRC INACTIVE" 1) "MT communication handling", .mtHandling 5] ++ [toRan mtResponse []] ++ amf [.downlinkPending] ++ [toRan ranPaging [word "DL Signalling" "true"]] ++
  ran [.does "performs RAN Paging for the UE", .uses (word "DL Signalling" "true") "RAN paging"] ++ [toRan modifyContext [reporting single]] ++ ran [.succeeds modifyContext] ++ [toAmf contextModified [word "RRC State" "Inactive", location]] ++
  ran [.rrcState "Connected"] ++ [stateReport "Connected"] ++ ran [.settled] ++
  [toAmf handoverRequired [word "Handover Type" "Intra5GS", word "Cause" "Radio resources not available", num "Target ID" 2, withSessions preparation.list preparation.transfer [(5, [])], group "Source to Target Transparent Container" []], toRan modifyContext [num "New AMF UE NGAP ID" 80]] ++ ran [.does "is prepared to receive the response with the new AMF UE NGAP ID" "New AMF UE NGAP ID", .succeeds modifyContext false, .fits ["Unspecified"]] ++
  [toAmf contextNotModified [word "Cause" "Unspecified"], toRan preparationFailure [word "Cause" "Unspecified"]] ++ amf [.downlinkPending false] ++ ran [.dualConnectivity, .pscellKnown, .fits ["User inactivity"]] ++
  [toAmf releaseRequest [list "PDU Session Resource List" [[num "PDU Session ID" 5]], word "Cause" "User inactivity", word "GW Context Release Indication" "true"]] ++ ran [.does "stores the PSCell information in the UE context"] ++
  amf [.uses (list "PDU Session Resource List" [[num "PDU Session ID" 5]]) "TS 23.502", .uses (word "GW Context Release Indication" "true") "UE context may be released"] ++
  [msg "AMF1" "gNB" releaseCommand [group "UE NGAP ID pair" ids, word "Cause" "Normal release"]] ++ amf [.settled] ++ ran [.does "releases all related signalling and user data transport resources"] ++
  [toAmf releaseComplete [location, num recommendedCells 1, list "PDU Session Resource List" [[num "PDU Session ID" 5, group release.okTransfer [num "Secondary RAT Usage Information" 1]]], num "Paging Assistance Data for CE Capable UE" 1]] ++
  amf [.uses location "TS 23.502", .holds (num recommendedCells 1), .uses (num recommendedCells 1) "subsequent paging", .uses (num "Paging Assistance Data for CE Capable UE" 1) "subsequent paging"] ++ smf [.uses (num "Secondary RAT Usage Information" 1) "TS 23.502" (some 5)] ++
  inNode "gNB" 2 [.connection 6 71, .timer "TNGRELOCOverall", .ueReturns, .does "stops the timer TNGRELOCOverall", .does "continues to serve the UE"] ++
  inNode "gNB" 3 [.connection 7 72, .timer "TNGRELOCOverall", .timer "TNGRELOCOverall" false, .fits ["TNGRELOCOverall expiry"]] ++ [msg "gNB" "AMF1" releaseRequest [num "AMF UE NGAP ID" 72, num "RAN UE NGAP ID" 7, word "Cause" "TNGRELOCOverall expiry"] [] 3] ++ inNode "gNB" 3 [.settled])

/-! ## Cellular IoT: indication, relocation, suspension, resumption -/

def ofUe2 : List Ie := [num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 9]

/-- The node retrieves information on the UE 1, which moves from the ng-eNB `eNB1` to `eNB2`, with the AMF as witness; the UE 2 is suspended and resumed, but one PDU session and one QoS flow; it is suspended again at once, and then cannot be resumed; the relocation of the UE 3 is refused. -/
def iotScenario : List Event := inOrder (
  [fun n => nodeIs n "eNB1" "ng-eNB", fun n => nodeIs n "eNB2" "ng-eNB", fun n => nodeIs n "AMF1" "AMF", fun n => nodeIs n "SMF1" "SMF", fun n => nodeSupports n "eNB2" "UE Radio Capability", fun n => nodeSupports n "eNB2" "NB-IoT UE Priority", fun n => nodeSupports n "AMF1" recommendedCells,
    fun n => nodeSupports n "AMF1" "Suspend Request Indication", fun n => nodeSupports n "SMF1" "Suspend Indicator"] ++ inNode "eNB1" 1 [.connection 5 70] ++ amf [.hadSent "UE Aggregate Maximum Bit Rate"] ++
  [msg "AMF1" "eNB1" downlinkNas (ids ++ [raw "NAS-PDU" [1]]), msg "eNB2" "AMF1" ranRelocation [num "RAN UE NGAP ID" 5, num "5G-S-TMSI" 77, num "E-UTRA CGI" 1, num "TAI" 1, num "UL CP Security Information" 1]] ++
  amf [.uses (num "UL CP Security Information" 1) "authentication of the request", .authenticates] ++ [msg "AMF1" "eNB2" establishment [num "AMF UE NGAP ID" 75, num "RAN UE NGAP ID" 5, num "DL CP Security Information" 1, num "NB-IoT UE Priority" 2, word "End Indication" "no further data"]] ++
  inNode "eNB2" 1 [.uses (num "DL CP Security Information" 1) "forwarding to the UE", .uses (word "End Indication" "no further data") "no further NAS PDUs", .holds (num "NB-IoT UE Priority" 2), .does "requests the UE Radio Capability information from the UE", .capabilityRetrieved] ++
  [msg "eNB2" "AMF1" capabilityInfo [num "AMF UE NGAP ID" 75, num "RAN UE NGAP ID" 5, raw "UE Radio Capability" [1]]] ++ inNode "eNB2" 1 [.settled] ++
  [msg "AMF1" "eNB1" amfRelocation (ids ++ [slice1])] ++ inNode "eNB1" 1 [.does "terminates the delivery of the NAS messages received from the AMF", .usesNot "S-NSSAI" "TS 23.501", .undelivered [1] ["Unspecified"]] ++
  [msg "eNB1" "AMF1" nonDelivery (ids ++ [raw "NAS-PDU" [1], word "Cause" "Unspecified"]), msg "AMF1" "eNB1" releaseCommand [group "UE NGAP ID pair" ids, word "Cause" "Normal release"], msg "eNB1" "AMF1" releaseComplete ids] ++ amf [.settled] ++
  [msg "eNB2" "AMF1" retrieveInformation [num "5G-S-TMSI" 78] [] 4, msg "AMF1" "eNB2" informationTransfer [num "5G-S-TMSI" 78, num "NB-IoT UE Priority" 2, slice1] [] 4] ++ inNode "eNB2" 4 [.holds (num "NB-IoT UE Priority" 2), .uses slice1 "TS 23.501"] ++
  -- the UE 2
  inNode "eNB2" 2 [.connection 9 71, .hasSession 5 [1, 2] 200, .hasSession 6 [1] 201] ++
  [msg "eNB2" "AMF1" suspendRequest (ofUe2 ++ [num recommendedCells 1, withSessions "PDU Session Resource Suspend List" "UE Context Suspend Request Transfer" [(5, [word "Suspend Indicator" "true"]), (6, [])]]) [] 2] ++
  inNode "AMF1" 2 [.does "acts as defined in TS 23.502", .holds (num recommendedCells 1), .uses (num recommendedCells 1) "subsequent paging", .succeeds suspendRequest] ++ inNode "SMF1" 2 [.uses (word "Suspend Indicator" "true") "PDU session considered as suspended" (some 5)] ++
  [msg "AMF1" "eNB2" suspendResponse (ofUe2 ++ [num "Security Context" 1]) [] 2] ++ inNode "eNB2" 2 [.holds (num "Security Context" 1), .does "removes any existing unused stored NH and NCC" "Security Context", .does "suspends the UE context, the connection and the PDU session contexts", .does "sends the UE to RRC_IDLE",
    .admits 5, .admits 6 false] ++
  [msg "eNB2" "AMF1" resumeRequest (ofUe2 ++ [word "RRC Resume Cause" "mo-Data", withSessions "PDU Session Resource Resume List" "UE Context Resume Request Transfer" [(5, [])], list "PDU Session Resource Failed to Resume List" [[num "PDU Session ID" 6, word "Cause" "Radio resources not available"]], word "Suspend Request Indication" "suspend-requested"]) [] 2] ++
  inNode "AMF1" 2 [.does "acts as defined in TS 23.502", .uses (word "Suspend Request Indication" "suspend-requested") "immediate transition to RRC IDLE with Suspend", .succeeds resumeRequest] ++ inNode "SMF1" 2 [.admits 5 true (some 1), .admits 5 false (some 2)] ++
  [msg "AMF1" "eNB2" resumeResponse (ofUe2 ++ [withSessions "PDU Session Resource Resume List" "UE Context Resume Response Transfer" [(5, [causes "QoS Flow Failed to Resume List" [(2, "Unspecified")]])], num "Security Context" 2, word "Suspend Response Indication" "suspend-indicated"]) [] 2] ++
  inNode "eNB2" 2 [.does "releases the resources of what failed to resume" "" true (some 6), .does "assumes that the 5GC has released what failed to resume" "" true (some 5) (some 2), .holds (num "Security Context" 2), .uses (num "Security Context" 2) "next suspend, resume or handover", .does "sends the UE to RRC_IDLE" "Suspend Response Indication"] ++
  [msg "eNB2" "AMF1" resumeRequest (ofUe2 ++ [word "RRC Resume Cause" "mo-Data"]) [] 2] ++ inNode "AMF1" 2 [.succeeds resumeRequest false] ++ [msg "AMF1" "eNB2" resumeFailure (ofUe2 ++ [word "Cause" "Unspecified"]) [] 2] ++
  inNode "eNB2" 2 [.does "releases the RRC connection", .does "releases all related signalling and user data transport resources"] ++
  -- the UE 3
  [msg "eNB2" "AMF1" ranRelocation [num "RAN UE NGAP ID" 11, num "5G-S-TMSI" 79, num "E-UTRA CGI" 1, num "TAI" 1, num "UL CP Security Information" 3] [] 3] ++ inNode "AMF1" 3 [.authenticates false, .does "locally releases the allocated NG resources"] ++
  [msg "AMF1" "eNB2" establishment [num "AMF UE NGAP ID" 77, num "RAN UE NGAP ID" 11] [] 3] ++ inNode "eNB2" 3 [.does "fails the RRC re-establishment", .does "locally releases the allocated NG resources"])

end FiveG.Ngap
