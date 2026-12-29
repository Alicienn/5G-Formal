import FiveG.Ngap.ContextScenarios
import FiveG.Ngap.InterfaceServices

/-! Courses of events in which the rules about paging, the NG-C interface, configuration transfer, warnings, trace, location and MBS sessions (38.413 8.5 and 8.7 to 8.19) are at work. -/
namespace FiveG.Ngap

/-- A message about no UE, or about another one, with the number that stands for what it is about. -/
def toRanOn (about : Nat) (name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) : Nat → Event := msg "AMF1" "gNB" name ies criticality about
def toAmfOn (about : Nat) (name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) : Nat → Event := msg "gNB" "AMF1" name ies criticality about
/-- An endpoint of a TNL association, in the IE with this name. -/
def tnlAs (name : String) (address : Nat) (port : List Nat := []) : Ie := group name (num "Endpoint IP Address" address :: port.map (num "Port Number"))

/-! ## Interface management -/

def ranNode (n : Nat) : Ie := num "Global RAN Node ID" n
def snpn : Ie := group "NPN Support" [group "SNPN" [num "NID" 7]]
def trackingAreas (tac : Nat) : Ie := list "Supported TA List" [[num "TAC" tac, list "Broadcast PLMN List" [[num "PLMN Identity" 20895, num "TAI Slice Support List" 1, snpn, num "TAI NSAG Support List" 1]], word "Configured TAC Indication" "true", word "RAT Information" "nb-IoT"]]
def ranSetup : List Ie := [ranNode 1, word "RAN Node Name" "A", trackingAreas 5, word "Default Paging DRX" "128", word "UE Retention Information" "ues-retained", word "NB-IoT Default Paging DRX" "256", word "Extended RAN Node Name" "Node A", num "Additional ULI" 4]
def plmnItem (slices : Nat) : List Ie := [num "PLMN Identity" 20895, num "Slice Support List" slices, snpn, word "Onboarding Support" "true"]
def servedGuamis (backup : String) : Ie := list "Served GUAMI List" [[num "GUAMI" 3, word "Backup AMF Name" backup, word "GUAMI Type" "native"]]
def amfSetup : List Ie := [word "AMF Name" "AMF1", servedGuamis "AMF2", num "Relative AMF Capacity" 100, list "PLMN Support List" [plmnItem 1], word "UE Retention Information" "ues-retained", word "IAB Supported" "true"]
def ranChange : List Ie := [trackingAreas 6, ranNode 1, list ranRemovals [[tnlAs "TNL Association Transport Layer Address" 11]], word "Extended RAN Node Name" "Node B"]
def amfChange : List Ie := [word "AMF Name" "AMF1b", servedGuamis "AMF3", num "Relative AMF Capacity" 90, list "PLMN Support List" [plmnItem 2],
  list addList [[tnlAs "AMF TNL Association Address" 21, word "TNL Association Usage" "ue", num "TNL Address Weight Factor" 5], [tnlAs "AMF TNL Association Address" 22 [5000], num "TNL Address Weight Factor" 5]],
  list amfRemovals [[tnlAs "AMF TNL Association Address" 20 [38412], tnlAs "TNL Association Transport Layer Address NG-RAN" 12]], list amfChanges [[tnlAs "AMF TNL Association Address" 23, num "TNL Address Weight Factor" 9]]]
def connections (l : List (List Ie)) : Ie := list "UE-associated Logical NG-connection List" l
def overload : List Ie := [group "AMF Overload Response" [word "Overload Action" "Permit Emergency Sessions and mobile terminated services only"], list "Overload Start NSSAI List" [[list "Slice Overload List" [[slice1]]]], list "GUAMI List" [[num "GUAMI" 3]]]

/-- The number 100 is the interface of the gNB with AMF1: it is set up, updated by both, reset, overloaded and removed. On 101, AMF1 refuses the setup of the same gNB twice; an update of 102 gets no answer. The number 120 is the interface with an AIOTF. -/
def interfaceScenario : List Event := inOrder (
  theNodes ["IAB Supported", "Backup AMF Name", "Onboarding Support", addList, amfRemovals, amfChanges, "TNL Association Usage", "TNL Address Weight Factor", "GUAMI List", "Timer Approach for GUAMI Removal"] ["Additional ULI", "TAI NSAG Support List", ranRemovals, "A-IoT Support"] [] ++
  [fun n => nodeIs n "gNB2" "NG-RAN node", fun n => nodeIs n "AIOTF1" "AIOTF", fun n => nodeSupports n "AIOTF1" "A-IoT Support"] ++
  inNode "gNB" 100 [.isSo "the first TNL association has become operational"] ++ [toAmfOn 100 setupNg ranSetup] ++
  inNode "AMF1" 100 [.succeeds setupNg, .isSo "it supports IAB", .isSo "a backup AMF name is available for a GUAMI served", .usesNot "RAN Node Name" "human readable name of the NG-RAN node", .uses (word "Extended RAN Node Name" "Node A") "human readable name of the NG-RAN node",
    .uses (word "NB-IoT Default Paging DRX" "256") "paging", .holds (num "Additional ULI" 4), .uses (num "Additional ULI" 4) "the NG-RAN node supports the WAB-gNB functionality", .uses (word "Configured TAC Indication" "true") "optimisation of the NG-C signalling towards the NG-RAN node"] ++
  [toRanOn 100 ngSetUp amfSetup] ++
  inNode "gNB" 100 [.holds (list "PLMN Support List" [plmnItem 1]), .does forgetsContexts "" false, .holds (word "IAB Supported" "true"), .uses (word "IAB Supported" "true") "AMF selection for the IAB-MT", .holds (word "GUAMI Type" "native"), .does "clears the AMF overload state information"] ++
  inNode "AMF1" 100 [.holds (trackingAreas 5), .does forgetsContexts "" false] ++
  -- the gNB updates its configuration
  [toAmfOn 100 ranUpdate ranChange] ++ inNode "AMF1" 100 [.holds (trackingAreas 6), .uses (trackingAreas 6) "registration area management of the UE", .uses (ranNode 1) "association of the TNLA with the NG-C interface instance", .holds (word "Extended RAN Node Name" "Node B"), .removesTnl (11, 5000) (20, 38412), .succeeds ranUpdate] ++
  [toRanOn 100 "RAN CONFIGURATION UPDATE ACKNOWLEDGE" []] ++ inNode "AMF1" 100 [.holds (word "Default Paging DRX" "128"), .does forgetsContexts "" false] ++
  -- the AMF updates its own
  [toRanOn 100 amfUpdate amfChange] ++
  inNode "gNB" 100 [.holds (word "AMF Name" "AMF1b"), .uses (word "AMF Name" "AMF1b") "identification of the AMF", .uses (word "AMF Name" "AMF1b") "human readable name of the AMF", .holds (servedGuamis "AMF3"), .holds (list "PLMN Support List" [plmnItem 2]), .takesPort 21 38412, .establishesTnl 21 none,
    .establishesTnl 22 (some 5000) false, .removesTnl (12, 5000) (20, 38412), .updatesTnl (12, 5000) (23, 38412), .succeeds amfUpdate] ++
  [toAmfOn 100 "AMF CONFIGURATION UPDATE ACKNOWLEDGE" [list "AMF TNL Association Setup List" [[tnlAs "AMF TNL Association Address" 21]], list "AMF TNL Association Failed to Setup List" [[tnlAs "TNL Association Address" 22 [5000], word "Cause" "unspecified"]]]] ++
  -- a reset, for a connection that is known, one that is not, and two empty items
  inNode "AMF1" 100 [.isSo lostReferences] ++ [toRanOn 100 resetNg [word "Cause" "O&M intervention", group "Part of NG interface" [connections [ids, [], [num "RAN UE NGAP ID" 99], []]]]] ++ inNode "AMF1" 100 [.settled] ++
  inNode "gNB" 100 [.does "removes the UE contexts indicated, with their NGAP IDs", .does "identifies the UE associations to be reset by the identifiers given" "UE-associated Logical NG-connection List", .does "ignores the items without an identifier" "UE-associated Logical NG-connection List",
    .isSo "the resources and identifiers on NG are released", .isSo "the release of radio resources is completed" false] ++ [toAmfOn 100 resetAcknowledge [connections [ids, [], [num "RAN UE NGAP ID" 99]]]] ++ inNode "gNB" 100 [.holds (list "PLMN Support List" [plmnItem 2])] ++
  -- an error, about an NB-IoT UE of which only the 5G-S-TMSI is known
  inNode "gNB" 2 [.isSo "a detected error of an incoming message cannot be reported by an appropriate failure message", .isSo "the error is in a message with UE-associated signalling", .isSo "only the 5G-S-TMSI is used to identify the UE"] ++
  [toAmfOn 2 "ERROR INDICATION" [word "Cause" "unspecified", num "5G-S-TMSI" 77]] ++ inNode "AMF1" 2 [.isSo "the UE is an NB-IoT UE using Control Plane CIoT 5GS Optimisation", .uses (num "5G-S-TMSI" 77) "identification of the UE"] ++
  -- overload, then removal
  [toRanOn 100 amfStatus [list "Unavailable GUAMI List" [[num "GUAMI" 3, word "Backup AMF Name" "AMF2"]]]] ++ inNode "gNB" 100 [.does "considers that the GUAMIs indicated will be unavailable" "Unavailable GUAMI List", .uses (word "Backup AMF Name" "AMF2") "AMF reselection, as specified in TS 23.501"] ++
  inNode "AMF1" 100 [.isSo "the AMF is overloaded"] ++ [toRanOn 100 "OVERLOAD START" overload] ++
  inNode "gNB" 100 [.does "assumes that the AMF is overloaded", .uses (word "Overload Action" "Permit Emergency Sessions and mobile terminated services only") "identification of the signalling traffic to be rejected", .sendsSignalling "NR" "mo-data" [slice2] (some (num "GUAMI" 3)) false,
    .sendsSignalling "NR" "mt-Access" [slice1] (some (num "GUAMI" 3)) false, .sendsSignalling "NR" "emergency" [slice2] (some (num "GUAMI" 3))] ++
  inNode "AMF1" 100 [.isSo "the overload situation has ended"] ++ [toRanOn 100 "OVERLOAD STOP" [list "GUAMI List" [[num "GUAMI" 3]]]] ++ inNode "gNB" 100 [.does "resumes normal operation for the applicable traffic towards the AMF"] ++
  [toAmfOn 100 "NG REMOVAL REQUEST" [ranNode 1]] ++ inNode "AMF1" 100 [.succeeds "NG REMOVAL REQUEST"] ++ [toRanOn 100 "NG REMOVAL RESPONSE" [word "AMF Name" "AMF1b", word "Extended AMF Name" "First AMF"]] ++
  inNode "gNB" 100 [.does "initiates removal of the TNL association towards the AMF", .does "removes all resources associated with the interface", .usesNot "AMF Name" "human readable name of the AMF", .uses (word "Extended AMF Name" "First AMF") "human readable name of the AMF", .holdsNot "PLMN Support List"] ++
  -- 101: refused, then refused again
  [toAmfOn 101 setupNg ranSetup] ++ inNode "AMF1" 101 [.succeeds setupNg false, .fits ["Not enough user plane processing resources"]] ++ [toRanOn 101 "NG SETUP FAILURE" [word "Cause" "Not enough user plane processing resources", word "Time to Wait" "10s"]] ++
  inNode "gNB" 101 [.isSo "the time to wait has elapsed"] ++ [toAmfOn 101 setupNg ranSetup] ++ inNode "AMF1" 101 [.isSo "it identifies none of the PLMNs and SNPNs indicated", .fits ["Unknown PLMN or SNPN"]] ++ [toRanOn 101 "NG SETUP FAILURE" [word "Cause" "Unknown PLMN or SNPN"]] ++
  -- 102: no answer; 103: no agreement on the UE contexts
  [toAmfOn 102 ranUpdate [word "Default Paging DRX" "64"]] ++ inNode "gNB" 102 [.isSo "neither the acknowledgement nor the failure of the update came"] ++ [toAmfOn 102 ranUpdate [word "Default Paging DRX" "64"]] ++ inNode "AMF1" 102 [.succeeds ranUpdate false, .fits ["unspecified"]] ++
  [toRanOn 102 "RAN CONFIGURATION UPDATE FAILURE" [word "Cause" "unspecified"], toAmfOn 103 setupNg [ranNode 1, trackingAreas 5, word "Default Paging DRX" "128"]] ++ inNode "AMF1" 103 [.succeeds setupNg] ++
  [toRanOn 103 ngSetUp [word "AMF Name" "AMF1", list "Served GUAMI List" [[num "GUAMI" 3]], num "Relative AMF Capacity" 100, list "PLMN Support List" [plmnItem 1]]] ++ inNode "gNB" 103 [.does forgetsContexts] ++
  -- 120: a node that only supports A-IoT, and the AIOTF
  [msg "gNB2" "AIOTF1" setupNg [ranNode 2, trackingAreas 5, word "Default Paging DRX" "128", word "A-IoT Support" "A-IoT only"] [] 120] ++
  inNode "AIOTF1" 120 [.uses (word "A-IoT Support" "A-IoT only") "the NG-RAN node only supports A-IoT radio", .usesNot "RAT Information" "TS 23.502", .succeeds setupNg] ++
  [msg "AIOTF1" "gNB2" ngSetUp (amfSetup ++ [num "AIOTF Identifier" 1, word "AIOTF Name" "AIOTF1"]) [] 120] ++ inNode "gNB2" 120 [.usesNot "GUAMI Type" "further AMF selection, as specified in TS 23.501"])

/-! ## Configuration transfer and RIM -/

def tai (plmn : Nat) : Ie := group "Selected TAI" [num "PLMN Identity" plmn, num "TAC" 5]
def xnItem : List Ie := [num "IP-Sec Transport Layer Address" 31, list "Xn GTP Transport Layer Addresses" [[num "GTP Transport Layer Address" 32]]]
def sonTransfer (source target : Nat) (information : List Ie) (others : List Ie := []) : Ie :=
  group "SON Configuration Transfer" ([group "Target RAN Node ID SON" ([ranNode target, tai 20895] ++ if has information "SON Information Reply" then [] else [num "NR CGI" 8]), group "Source RAN Node ID" [ranNode source, tai 20895], group "SON Information" information] ++ others)
def xnRequest : Ie := sonTransfer 1 2 [word "SON Information Request" "Xn TNL Configuration Info"] [group "Xn TNL Configuration Info" [list "Xn Extended Transport Layer Addresses" [xnItem]], num "Requested TNL Information" 20895]
def xnReply : Ie := sonTransfer 2 1 [group "SON Information Reply" [group "Xn TNL Configuration Info" [list "Xn Extended Transport Layer Addresses" [xnItem]]]]
def rim : Ie := group "RIM Information Transfer" [group "Target RAN Node ID RIM" [ranNode 2, tai 20895], group "Source RAN Node ID" [ranNode 1, tai 20895], num "RIM Information" 1]

/-- The gNB asks gNB2 for its Xn addresses, through AMF1, on the numbers 100 and 110; gNB2 answers, and the gNB sends traffic. Then a RIM transfer. -/
def transferScenario : List Event := inOrder (
  theNodes [] ["NR CGI"] [] ++ [fun n => nodeIs n "gNB2" "NG-RAN node", fun n => nodeSupports n "gNB2" "Requested TNL Information"] ++
  [toAmfOn 100 uplinkSon [xnRequest]] ++ inNode "AMF1" 100 [.uses (num "NR CGI" 8) "identification of the target gNB, as specified in TS 38.300", .usesNot "Global RAN Node ID" "identification of the target NG-RAN node", .forwards xnRequest (num "NR CGI" 8)] ++
  [msg "AMF1" "gNB2" downlinkSon [xnRequest] [] 110] ++ inNode "gNB2" 110 [.uses (num "Requested TNL Information" 20895) "PLMN of the Xn TNL configuration information to be sent", .usesNot "Xn TNL Configuration Info" "ACL functionality configuration",
    .does "transfers back the requested information by the Uplink RAN Configuration Transfer procedure" "SON Information Request", .sendsXnTraffic "GTP" xnItem (some 32) (some 31)] ++
  [msg "gNB2" "AMF1" uplinkSon [xnReply] [] 110] ++ inNode "gNB2" 110 [.settled] ++ inNode "AMF1" 110 [.forwards xnReply (ranNode 1)] ++
  [toRanOn 100 downlinkSon [xnReply]] ++ inNode "gNB" 100 [.isSo "it had requested the SON information", .uses (group "Xn TNL Configuration Info" [list "Xn Extended Transport Layer Addresses" [xnItem]]) "initiation of the Xn TNL establishment",
    .isSo "it uses one IPsec tunnel for all NG and Xn traffic", .does "routes the traffic to the peer NG-RAN node through its IPsec tunnel" "Xn TNL Configuration Info", .usesNot "IP-Sec Transport Layer Address" "ACL functionality configuration"] ++
  [toAmfOn 100 "UPLINK RIM INFORMATION TRANSFER" [rim]] ++ inNode "AMF1" 100 [.forwards rim (ranNode 2)] ++
  [msg "AMF1" "gNB2" "DOWNLINK RIM INFORMATION TRANSFER" [rim] [] 110] ++ inNode "gNB2" 110 [.uses rim "RIM functionality, as specified in TS 38.300"])

/-! ## Paging, warnings, trace, location and radio capability -/

def pagingIes : List Ie := [group "UE Paging Identity" [num "5G-S-TMSI" 77], word "Paging DRX" "128", list "TAI List for Paging" [[num "TAI" 5]], word "Paging Priority" "PRIOLEVEL1", word "Paging Origin" "non-3GPP", word "NB-IoT Paging DRX" "256",
  group "NB-IoT Paging eDRX Information" [word "NB-IoT Paging eDRX Cycle" "hf2"], word "LP-WUS Disable Indication" "true"]
def warned (serial : Nat) (area : Nat) (others : List Ie) : List Ie := [num "Message Identifier" 4370, num "Serial Number" serial, group "Warning Area List" [group "TAIs for Warning" [list "TAI List for Warning" [[num "TAI" area]]]], num "Repetition Period" 10] ++ others
def warningText : List Ie := [num "Data Coding Scheme" 1, raw "Warning Message Contents" [1]]
def concurrentToo : Ie := word "Concurrent Warning Message Indicator" "true"
def requestType (event : String) (others : List Ie := []) : Ie := group "Location Reporting Request Type" ([word "Event Type" event, word "Report Area" "cell"] ++ others)
def areas (l : List Nat) : Ie := list "Area of Interest List" (l.map fun n => [num "Area of Interest" n, num "Location Reporting Reference ID" n])
def locationWithPscell : Ie := group "User Location Information" [group "NR user location information" [num "NR CGI" 1, num "TAI" 5, num "PSCell Information" 9]]

/-- The UE 1 is paged, traced, located and asked for its radio capability; its secondary RAT usage is reported. The number 300 is that of the warning messages of the gNB, 310 that of the radio capability mapping. -/
def serviceScenario : List Event := inOrder (
  theNodes ["NB-IoT Paging eDRX Information", "LP-WUS Disable Indication", "UE Radio Capability ID", "User Location Information"] ["XR Device with 2Rx"] [] ++
  [msg "AMF1" "gNB" paging_ pagingIes] ++ ran [.usesNot "Paging DRX" "TS 38.304 and TS 36.304", .uses (word "NB-IoT Paging DRX" "256") "TS 36.304", .uses (word "Paging Priority" "PRIOLEVEL1") "TS 23.501", .holds (word "LP-WUS Disable Indication" "true"),
    .does "pages the UE in cells of the tracking areas listed" "TAI List for Paging", .does "takes the reception time of the message into account to determine when to page the UE" "NB-IoT Paging eDRX Information"] ++
  -- warnings
  inNode "gNB" 300 [.broadcasts (num "TAI" 5) [], .broadcasts (num "TAI" 6) []] ++ [toRanOn 300 "WRITE-REPLACE WARNING REQUEST" (warned 1 5 ([num "Number of Broadcasts Requested" 0, word "Warning Type" "earthquake", raw "Warning Security Information" [1]] ++ warningText))] ++
  inNode "gNB" 300 [.does "prioritises its resources to process the warning message", .broadcasts (num "TAI" 5) [(4370, 1)], .broadcasts (num "TAI" 6) [], .broadcastsPart "Primary Notification", .broadcastsPart "secondary notification" false] ++
  [toAmfOn 300 "WRITE-REPLACE WARNING RESPONSE" [num "Message Identifier" 4370, num "Serial Number" 1, group "Broadcast Completed Area List" []]] ++
  [toRanOn 300 "WRITE-REPLACE WARNING REQUEST" (warned 2 5 ([num "Number of Broadcasts Requested" 0, concurrentToo] ++ warningText))] ++ inNode "gNB" 300 [.broadcasts (num "TAI" 5) [(4370, 1), (4370, 2)], .broadcastsPart "indefinitely", .broadcastsPart "secondary notification"] ++
  [toAmfOn 300 "WRITE-REPLACE WARNING RESPONSE" [num "Message Identifier" 4370, num "Serial Number" 2]] ++ inNode "AMF1" 300 [.does "considers that the broadcast is unsuccessful in all the cells of the NG-RAN node"] ++
  inNode "gNB" 300 [.settled] ++ [toRanOn 300 "PWS CANCEL REQUEST" [num "Message Identifier" 4370, num "Serial Number" 1, group "Warning Area List" [group "TAIs for Warning" [list "TAI List for Warning" [[num "TAI" 5], [num "TAI" 6]]]]]] ++
  inNode "gNB" 300 [.broadcasts (num "TAI" 5) [(4370, 2)], .broadcasts (num "TAI" 6) [], .isSo "there is an area to report where an ongoing broadcast was stopped"] ++
  [toAmfOn 300 "PWS CANCEL RESPONSE" [num "Message Identifier" 4370, num "Serial Number" 1, group cancelledList [group "TAI Cancelled NR" [list "TAI Cancelled" [[num "TAI" 5, list "Cancelled Cell in TAI List" [[num "NR CGI" 1, num "Number of Broadcasts" 3]]]]]]]] ++
  inNode "AMF1" 300 [.considersNoBroadcast (num "TAI" 6)] ++ inNode "gNB" 300 [.isSo "PWS information for some or all cells may be reloaded", .isSo "the Emergency Area ID is available"] ++
  [toAmfOn 300 "PWS RESTART INDICATION" [group "NR" [list "NR Cell List for Restart" [[num "NR CGI" 1]]], ranNode 1, list "TAI List for Restart" [[num "TAI" 5]], list "Emergency Area ID List for Restart" [[num "Emergency Area ID" 1]]]] ++
  inNode "AMF1" 300 [.does "acts as defined in TS 23.527"] ++
  -- trace and location
  ran [.connection 5 70, .isSo "Dual Connectivity is activated"] ++ [toRan "DEACTIVATE TRACE" [num "NG-RAN Trace ID" 1]] ++ ran [.isSo handoverPrevents, .fits ["NG intra-system handover triggered"]] ++
  [toAmf "TRACE FAILURE INDICATION" [num "NG-RAN Trace ID" 1, word "Cause" "NG intra-system handover triggered"]] ++ ran [.settled] ++ amf [.does "takes appropriate action based on the failure reason" "Cause"] ++
  [toAmf "CELL TRAFFIC TRACE" [num "NG-RAN Trace ID" 1, num "NG-RAN CGI" 1, num "Trace Collection Entity IP Address" 4, word "Privacy Indicator" "Logged MDT", word "Trace Collection Entity URI" "https://tce"]] ++
  amf [.usesNot "Trace Collection Entity IP Address" "trace", .uses (word "Privacy Indicator" "Logged MDT") "anonymization of MDT data, as specified in TS 32.422"] ++
  [toRan locationControl [requestType "change of serving cell" [areas [1], word "Additional Location Information" "Include PSCell"]]] ++
  ran [.does "performs the requested location reporting control action" "Location Reporting Request Type", .does "responds with a LOCATION REPORT", .usesNot "Area of Interest List" "tracking of the presence of the UE in the area of interest, as specified in TS 23.502"] ++
  [toAmf "LOCATION REPORT" [locationWithPscell, requestType "change of serving cell"]] ++ ran [.isSo "the PSCell of the UE has changed"] ++ [toAmf "LOCATION REPORT" [locationWithPscell, requestType "change of serving cell"]] ++ ran [.settled] ++
  [toRan locationControl [requestType "UE presence in the area of interest" [areas [3, 3]]]] ++ ran [.fits ["Multiple Location Reporting Reference ID instances"]] ++ [toAmf "LOCATION REPORTING FAILURE INDICATION" [word "Cause" "Multiple Location Reporting Reference ID instances"]] ++ ran [.settled] ++
  [toRan locationControl [requestType "UE presence in the area of interest" [areas [1, 2]]]] ++ ran [.holds (areas [1, 2]), .uses (areas [1, 2]) "tracking of the presence of the UE in the area of interest, as specified in TS 23.502"] ++
  [toRan locationControl [requestType "stop UE presence in the area of interest" [num "Location Reporting Reference ID to be Cancelled" 1]], toAmf "LOCATION REPORT" [locationWithPscell, list "UE Presence in Area of Interest List" [[num "Location Reporting Reference ID" 2, word "UE Presence" "in"]], requestType "UE presence in the area of interest"]] ++
  -- NRPPa, radio capability, data usage, UE TNLA binding
  [toAmf "UPLINK UE ASSOCIATED NRPPA TRANSPORT" [num "Routing ID" 9, raw "NRPPa-PDU" [1]]] ++ amf [.isSo "the Routing ID is unknown for the UE", .does "ignores the message" "Routing ID"] ++
  [toRan "UE RADIO CAPABILITY CHECK REQUEST" [raw "UE Radio Capability" [1], num "UE Radio Capability ID" 6]] ++ ran [.does "checks whether the UE radio capabilities are compatible with the network configuration for IMS voice", .uses (raw "UE Radio Capability" [1]) "value of the IMS Voice Support Indicator"] ++
  [toAmf "UE RADIO CAPABILITY CHECK RESPONSE" [word "IMS Voice Support Indicator" "Supported"], toAmf capabilityInfo [raw "UE Radio Capability" [1], paging ["NR"], word "XR Device with 2Rx" "true"]] ++
  amf [.holds (raw "UE Radio Capability" [1]), .holds (word "XR Device with 2Rx" "true"), .uses (word "XR Device with 2Rx" "true") "the UE is a 2Rx XR UE"] ++
  [toAmfOn 310 "UE RADIO CAPABILITY ID MAPPING REQUEST" [num "UE Radio Capability ID" 6]] ++ inNode "AMF1" 310 [.mapsCapability (num "UE Radio Capability ID" 6) (raw "UE Radio Capability" [1])] ++
  [toRanOn 310 "UE RADIO CAPABILITY ID MAPPING RESPONSE" [num "UE Radio Capability ID" 6, raw "UE Radio Capability" [1]]] ++
  [toAmf "SECONDARY RAT DATA USAGE REPORT" [list "PDU Session Resource Secondary RAT Usage List" [[num "PDU Session ID" 5, group "Secondary RAT Data Usage Report Transfer" []]], word "Handover Flag" "handover_preparation", location]] ++
  amf [.does "buffers the Secondary RAT Data Usage Report Transfer for each PDU session" "Handover Flag"] ++ [toRan "UE TNLA BINDING RELEASE REQUEST" []] ++ ran [.does "releases the UE TNLA binding for the UE", .does "keeps the UE context information"])

/-! ## MBS sessions and timing synchronisation -/

def mbs : Ie := num "MBS Session ID" 40
def inArea (n : Nat) : Ie := num "MBS Area Session ID" n
def broadcastTransfer (others : List Ie) : Ie := group "MBS Session Setup or Modification Request Transfer" others
def unicast : Ie := num "Shared NG-U Unicast TNL Information" 50

/-- The number 200 is a broadcast session, 210 and 211 multicast sessions, 400 the reporting to a TSCTSF. -/
def mbsScenario : List Event := inOrder (
  theNodes ["Supported UE Type List"] [] [] ++ [fun n => nodeIs n "MBSMF1" "MB-SMF", fun n => nodeSupports n "MBSMF1" "TAI MBS Support List"] ++
  [toRanOn 200 "BROADCAST SESSION SETUP REQUEST" [mbs, slice1, num "MBS Service Area" 1, group "MBS Session Setup Request Transfer" [broadcastTransfer [num "MBS Session FSA ID List" 2, num "Supported UE Type List" 3]]]] ++
  inNode "gNB" 200 [.succeeds "BROADCAST SESSION SETUP REQUEST", .uses (num "MBS Service Area" 1) "TS 23.247", .uses (num "Supported UE Type List" 3) "configuration of the MBS session resources"] ++ [toAmfOn 200 "BROADCAST SESSION SETUP RESPONSE" [mbs]] ++
  [toAmfOn 200 "BROADCAST SESSION TRANSPORT REQUEST" [mbs, group "Broadcast Transport Request Transfer" [group "MBS Session TNL Information NG-RAN" [group "location independent" [unicast]]]]] ++
  inNode "MBSMF1" 200 [.uses unicast "downlink termination point for the shared NG-U transport"] ++ inNode "AMF1" 200 [.succeeds "BROADCAST SESSION TRANSPORT REQUEST" false, .fits ["unspecified"]] ++
  [toRanOn 200 "BROADCAST SESSION TRANSPORT FAILURE" [mbs, group "Broadcast Transport Failure Transfer" [], word "Cause" "unspecified"]] ++
  [toRanOn 200 broadcastChange [mbs, num "MBS Service Area" 2, group "MBS Session Modification Request Transfer" [broadcastTransfer [word "MBS NG-U Failure Indication" "NG-U path failure detected"]]]] ++
  inNode "gNB" 200 [.succeeds broadcastChange, .holds (group "MBS Session Modification Request Transfer" [broadcastTransfer [word "MBS NG-U Failure Indication" "NG-U path failure detected"]]), .does "updates the MBS service area as needed" "MBS Service Area",
    .does "switches the data delivery to another 5GC" "MBS NG-U Failure Indication"] ++ [toAmfOn 200 "BROADCAST SESSION MODIFICATION RESPONSE" [mbs]] ++
  inNode "gNB" 200 [.settled, .isSo "it lacks MBS session resources for the established broadcast session"] ++ [toAmfOn 200 "BROADCAST SESSION RELEASE REQUIRED" [mbs, word "Cause" "Radio resources not available"]] ++ inNode "AMF1" 200 [.does "initiates the release of the MBS session resources"] ++
  [toRanOn 200 "BROADCAST SESSION RELEASE REQUEST" [mbs, word "Cause" "unspecified"]] ++ inNode "gNB" 200 [.does "stops broadcasting", .does "releases all MBS session resources of the broadcast session"] ++
  [toAmfOn 200 "BROADCAST SESSION RELEASE RESPONSE" [mbs, group "MBS Session Release Response Transfer" [num "MBS Session TNL Information NG-RAN" 1]]] ++
  inNode "AMF1" 200 [.forwards (group "MBS Session Release Response Transfer" [num "MBS Session TNL Information NG-RAN" 1]) (group "MB-SMF" [])] ++
  -- a location dependent multicast session, over IP multicast
  inNode "gNB" 210 [.isSo "the multicast session is location dependent"] ++ [toAmfOn 210 "DISTRIBUTION SETUP REQUEST" [mbs, inArea 1, group "MBS Distribution Setup Request Transfer" [num "TAI MBS Support List" 1]]] ++
  inNode "MBSMF1" 210 [.does "considers that IP multicast is used for the shared NG-U transport", .uses (num "TAI MBS Support List" 1) "TS 23.247"] ++ inNode "AMF1" 210 [.succeeds "DISTRIBUTION SETUP REQUEST"] ++
  [toRanOn 210 "DISTRIBUTION SETUP RESPONSE" [mbs, inArea 1, group "MBS Distribution Setup Response Transfer" [num "Shared NG-U Multicast TNL Information" 51]]] ++
  [toRanOn 210 "MULTICAST SESSION ACTIVATION REQUEST" [mbs, group "Multicast Session Activation Request Transfer" []]] ++ inNode "gNB" 210 [.succeeds "MULTICAST SESSION ACTIVATION REQUEST", .does "activates the MBS session resources requested before"] ++ [toAmfOn 210 "MULTICAST SESSION ACTIVATION RESPONSE" [mbs]] ++
  [toRanOn 210 multicastUpdate [mbs, inArea 1, group "Multicast Session Update Request Transfer" [num "MBS Service Area" 5, num "MBS Session TNL Information 5GC" 6, word "MBS User Plane Failure Indication" "NG-U path failure detected"]]] ++
  inNode "gNB" 210 [.succeeds multicastUpdate, .holds (num "MBS Service Area" 5), .uses (num "MBS Session TNL Information 5GC" 6) "update of the related NG-U resources", .does "releases the failed NG-U transport via the Distribution Release procedure" "MBS User Plane Failure Indication"] ++
  [toAmfOn 210 "MULTICAST SESSION UPDATE RESPONSE" [mbs, inArea 1]] ++ [msg "AMF1" "gNB" groupPaging [mbs, num "MBS Service Area" 5, list "Multicast Group Paging Area List" [[num "Multicast Group Paging Area" 1]]] [] 210] ++
  inNode "gNB" 210 [.does "performs multicast group paging of the MBS session", .does "performs multicast group paging in all paging occasions within at least one default paging cycle", .uses (num "MBS Service Area" 5) "multicast group paging, as specified in TS 23.247"] ++
  -- one over unicast
  inNode "gNB" 211 [.isSo "unicast shared NG-U transport is used"] ++ [toAmfOn 211 "DISTRIBUTION RELEASE REQUEST" [mbs, group "MBS Distribution Release Request Transfer" [unicast], word "Cause" "unspecified"]] ++
  inNode "MBSMF1" 211 [.does "releases the shared NG-U transport as specified in TS 23.247" "Shared NG-U Unicast TNL Information"] ++ inNode "AMF1" 211 [.isSo "the NG-U resource of the MBS session is removed"] ++ [toRanOn 211 "DISTRIBUTION RELEASE RESPONSE" [mbs]] ++
  -- timing synchronisation
  [toRanOn 400 "TIMING SYNCHRONISATION STATUS REQUEST" [num "Routing ID" 9, word "RAN TSS Request Type" "start"]] ++ inNode "gNB" 400 [.succeeds "TIMING SYNCHRONISATION STATUS REQUEST", .does startsReporting "RAN TSS Request Type"] ++ [toAmfOn 400 "TIMING SYNCHRONISATION STATUS RESPONSE" [num "Routing ID" 9]] ++
  [toAmfOn 400 "TIMING SYNCHRONISATION STATUS REPORT" [num "Routing ID" 9, num "RAN Timing Synchronisation Status Information" 1, num "RAN TSS Scope" 1]])

end FiveG.Ngap
