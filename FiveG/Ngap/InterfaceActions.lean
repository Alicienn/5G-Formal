import FiveG.Ngap.InterfaceHandling
import FiveG.Ngap.Context

/-! What a node does because of a message of paging, interface management, configuration transfer, warnings, NRPPa, trace, location, UE TNLA binding, radio capability, data usage, MBS sessions, timing synchronisation and A-IoT (38.413 8.5 and 8.7 to 8.20), beyond the use of an IE. The TRACE START message is in Context, with what the other messages ask of the Trace Activation IE. -/
namespace FiveG.Ngap

def broadcastChange : String := "BROADCAST SESSION MODIFICATION REQUEST"
def startsReporting : String := "starts the RAN TSS reporting for the TSCTSF that the Routing ID indicates"
def stopsReporting_ : String := "stops the RAN TSS reporting for the TSCTSF that the Routing ID indicates"

def nodeActions : List ActionCase :=
  let ongoing := Occasion.given (.so "an overload action is ongoing")
  let group := ["Multicast Group Paging Area List", "UE Paging List"]; let tss := "TIMING SYNCHRONISATION STATUS REQUEST"; let binding := "UE TNLA BINDING RELEASE REQUEST"
  -- paging
  [⟨paging_, ["TAI List for Paging"], "pages the UE in cells of the tracking areas listed", [], []⟩, ⟨paging_, ["TAI List for Paging"], "generates one page for each cell of the tracking areas listed", [], []⟩,
    ⟨groupPaging, [], "performs multicast group paging of the MBS session", [], []⟩, ⟨groupPaging, [], "performs multicast group paging in all paging occasions within at least one default paging cycle", [.given (.lacks group)], []⟩,
  -- interface management
    ⟨ngSetUp, [], "clears the AMF overload state information", [], []⟩, ⟨amfStatus, ["Unavailable GUAMI List"], "considers that the GUAMIs indicated will be unavailable", [], []⟩, ⟨amfStatus, ["Unavailable GUAMI List"], "performs AMF reselection as defined in TS 23.501", [], []⟩,
    ⟨amfStatus, ["Unavailable GUAMI List"], "acts as specified in TS 23.501 for the presence or the absence of the Timer Approach for GUAMI Removal IE", [.supported], []⟩,
    ⟨"OVERLOAD START", [], "assumes that the AMF is overloaded", [], []⟩, ⟨"OVERLOAD START", [], "replaces the ongoing overload action with the new one", [ongoing, .given (.lacks ["GUAMI List"])], []⟩,
    ⟨"OVERLOAD START", ["GUAMI List"], "replaces the applicable ongoing actions according to TS 38.300", [ongoing], []⟩, ⟨"OVERLOAD START", [], "replaces the contents of the previous overload information", [.given (.so "an overload control is ongoing")], []⟩,
    ⟨"OVERLOAD STOP", [], "assumes that the overload situation at the AMF has ended", [], []⟩, ⟨"OVERLOAD STOP", [], "resumes normal operation for the applicable traffic towards the AMF", [], []⟩, ⟨"OVERLOAD STOP", ["GUAMI List"], "proceeds according to TS 38.300", [.supported], []⟩,
    ⟨"OVERLOAD STOP", ["GUAMI List"], "ignores the GUAMI values for which no overload action is ongoing", [.given (.so "no overload action is ongoing for one of the GUAMI values received")], []⟩,
    ⟨"NG REMOVAL RESPONSE", [], "initiates removal of the TNL association towards the AMF", [], []⟩,
  -- configuration transfer
    ⟨downlinkSon, reportingSystem, "ignores the message", [], ["No Reporting"]⟩, ⟨downlinkSon, inSon ["Xn TNL Configuration Info"], "routes the traffic to the peer NG-RAN node through its IPsec tunnel", [.given (.so "it uses one IPsec tunnel for all NG and Xn traffic")], []⟩,
    ⟨downlinkSon, inReply [], "routes the traffic to the peer NG-RAN node through its IPsec tunnel", [.given (.so "it uses one IPsec tunnel for all NG and Xn traffic")], []⟩,
  -- warnings, trace, location
    ⟨"WRITE-REPLACE WARNING REQUEST", [], "prioritises its resources to process the warning message", [], []⟩,
    ⟨"DEACTIVATE TRACE", ["NG-RAN Trace ID"], "stops the trace session for the trace reference", [.given (.notSo "it is not able to start or stop the trace session due to an ongoing handover")], []⟩,
    ⟨locationControl, ["Location Reporting Request Type"], "performs the requested location reporting control action", [], []⟩, ⟨locationControl, inLocationType ["Area of Interest List"], "proceeds with the location reporting", [.given (.isNot (inLocationType ["Event Type"]) presenceTypes)], []⟩,
    ⟨locationControl, inLocationType ["Additional Cancelled Location Reporting Reference ID List"], "stops reporting UE presence for all the Location Reporting Reference IDs received", [.supported, .given (.is (inLocationType ["Event Type"]) ["stop UE presence in the area of interest"])], []⟩] ++
  -- the UE
  ["releases the UE TNLA binding for the UE", "keeps the NG-U for the UE", "keeps the UE context information", "behaves according to TS 23.502"].map (⟨binding, [], ·, [], []⟩) ++
  [⟨"UE RADIO CAPABILITY CHECK REQUEST", [], "checks whether the UE radio capabilities are compatible with the network configuration for IMS voice", [], []⟩,
  -- MBS sessions
    ⟨broadcastChange, ["MBS Service Area"], "updates the MBS service area as needed", [.given .notRefused], []⟩, ⟨broadcastChange, ["MBS Service Area"], "updates the intended service area information as specified in TS 38.300", [.supported, .given (.so "it operates an NTN"), .given .notRefused], []⟩,
    ⟨broadcastChange, ["MBS Session Modification Request Transfer"], "updates the MBS session resources and area as requested", [.given .notRefused], []⟩,
    ⟨"BROADCAST SESSION RELEASE REQUEST", [], "stops broadcasting", [], []⟩, ⟨"BROADCAST SESSION RELEASE REQUEST", [], "releases all MBS session resources of the broadcast session", [], []⟩,
    ⟨"MULTICAST SESSION ACTIVATION REQUEST", [], "activates the MBS session resources requested before", [.given .notRefused], []⟩, ⟨"MULTICAST SESSION DEACTIVATION REQUEST", [], "deactivates the MBS session resources requested before", [.given (.so "the MBS session resources are active")], []⟩,
    ⟨multicastUpdate, inMulticastUpdate "MBS QoS Flows To Be Setup or Modified List", "sets up or modifies the MBS QoS profile", [.given .notRefused], []⟩, ⟨multicastUpdate, inMulticastUpdate "MBS QoS Flow To Release List", "releases the MBS QoS flows indicated", [.given .notRefused], []⟩,
  -- timing synchronisation
    ⟨tss, ["RAN TSS Request Type"], startsReporting, [.given .notRefused], ["start"]⟩, ⟨tss, ["RAN TSS Request Type"], stopsReporting_, [], ["stop"]⟩, ⟨tss, [], "considers the procedure as failed", [.given .refused], []⟩,
  -- A-IoT
    ⟨"INVENTORY REQUEST", ["Inventory Request Transfer", "Follow on Command Indication"], "considers that commands will be transmitted to the A-IoT devices", [], ["true"]⟩,
    ⟨"AIOT SESSION RELEASE COMMAND", [], "terminates all activities of the A-IoT session", [], []⟩, ⟨"AIOT SESSION RELEASE COMMAND", [], "releases the context and the resources of the A-IoT session", [], []⟩]

/-- What the NG-RAN node does because of one of these messages, or of an IE in it, in these circumstances. `given (so ...)`: this fact was said of the node; `given notRefused`: it did not say that it cannot do what is asked, in which case the text asks for a failure message instead. The start of the trace, or its end, is not asked of a node that a handover prevents from it.
An OVERLOAD START with the GUAMI List IE replaces the applicable actions, one without it the ongoing action. For A-IoT, the A-IoT session is the one that the AIOTF Identifier and the A-IoT Correlation Identifier of the message name. -/
abbrev actsOnInterfaceMessage : Rule Doing where
  sources := [⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.5.2.2"⟩, ⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.6.2"⟩, ⟨"38.413", "8.7.7.2"⟩, ⟨"38.413", "8.7.8.1"⟩, ⟨"38.413", "8.7.8.2"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.11.3.2"⟩,
    ⟨"38.413", "8.12.1.2"⟩, ⟨"38.413", "8.12.1.3"⟩, ⟨"38.413", "8.13.1.2"⟩, ⟨"38.413", "8.14.2.2"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.17.3.2"⟩, ⟨"38.413", "8.18.3.2"⟩, ⟨"38.413", "8.18.4.2"⟩, ⟨"38.413", "8.18.5.2"⟩, ⟨"38.413", "8.19.1.2"⟩, ⟨"38.413", "8.19.1.3"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ nodeActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨"OVERLOAD START", [], none, [], "assumes that the AMF is overloaded", true⟩
  broken := ⟨"TIMING SYNCHRONISATION STATUS REQUEST", ["RAN TSS Request Type"], some "stop", [], stopsReporting_, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnInterfaceMessage.watch : Watch actsOnInterfaceMessage where read := doingsOf nodeActions

def connectionList : List String := ["Part of NG interface", "UE-associated Logical NG-connection List"]
def resetActions : List ActionCase := ["releases the resources on NG and Uu of the UE associations indicated", "removes the UE contexts indicated, with their NGAP IDs", "releases the resources on NG of the UE associations indicated", "removes the NGAP IDs of the UE associations indicated", "releases all allocated NG resources",
    "aborts any other ongoing procedure related to the UE associations indicated"].map (⟨resetNg, [], ·, [], []⟩) ++
  [⟨resetNg, [], "releases all the related A-IoT radio resources", [.given (.so "A-IoT radio resources are allocated")], []⟩, ⟨resetNg, connectionList, "identifies the UE associations to be reset by the identifiers given", [], []⟩,
    ⟨resetNg, connectionList, "ignores the items without an identifier", [.given (.itemWithout connectionList ["AMF UE NGAP ID", "RAN UE NGAP ID"])], []⟩]

/-- What the receiver of an NG RESET does. The NG-RAN node releases the resources on NG and Uu, those for A-IoT if there are some, and removes the UE contexts; the AMF releases the resources on NG and removes the NGAP IDs; the AIOTF releases all NG resources. Any of them aborts the other ongoing procedures of the UE associations indicated, but for another NG Reset;
the NG-RAN node and the AMF find these by the AMF UE NGAP ID, the RAN UE NGAP ID, or both, and ignore an item with neither. -/
abbrev carriesOutReset : Rule Doing where
  sources := [⟨"38.413", "8.7.4.1"⟩, ⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩, ⟨"38.413", "8.7.4.4.1"⟩, ⟨"38.413", "8.7.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ c ∈ resetActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨resetNg, connectionList, none, [], "identifies the UE associations to be reset by the identifiers given", true⟩
  broken := ⟨resetNg, [], none, [], "removes the UE contexts indicated, with their NGAP IDs", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carriesOutReset.watch : Watch carriesOutReset where read := doingsOf resetActions

def coreActions : List ActionCase :=
  let required := "BROADCAST SESSION RELEASE REQUIRED"
  [⟨"UPLINK UE ASSOCIATED NRPPA TRANSPORT", ["Routing ID"], "ignores the message", [.given (.so "the Routing ID is unknown for the UE")], []⟩, ⟨"UPLINK NON UE ASSOCIATED NRPPA TRANSPORT", ["Routing ID"], "ignores the message", [.given (.so "the Routing ID is unknown or unreachable")], []⟩,
    ⟨"TRACE FAILURE INDICATION", ["Cause"], "takes appropriate action based on the failure reason", [], []⟩, ⟨"LOCATION REPORTING FAILURE INDICATION", ["Cause"], "takes appropriate action based on the failure reason", [], []⟩,
    ⟨"LOCATION REPORTING FAILURE INDICATION", ["Aerial UE Flight Information Ongoing Reporting Failed"], "takes appropriate action according to TS 23.501", [], []⟩,
    ⟨"PWS RESTART INDICATION", [], "acts as defined in TS 23.527", [], []⟩, ⟨"PWS FAILURE INDICATION", [], "acts as defined in TS 23.041", [], []⟩,
    ⟨"WRITE-REPLACE WARNING RESPONSE", [], "considers that the broadcast is unsuccessful in all the cells of the NG-RAN node", [.given (.lacks ["Broadcast Completed Area List"])], []⟩,
    ⟨"PWS CANCEL RESPONSE", [], "considers that the NG-RAN node had no ongoing broadcast to stop for the message", [.given (.lacks ["Broadcast Cancelled Area List"])], []⟩,
    ⟨required, [], "realises that the NG-RAN node lacks adequate MBS session resources", [], []⟩, ⟨required, [], "initiates the release of the MBS session resources", [], []⟩,
    ⟨"INVENTORY REPORT", ["Inventory Report Transfer", "Inventory Complete Indication"], "considers that the inventory of the A-IoT session is completed in the NG-RAN node", [], ["true"]⟩]

/-- What the AMF does because of one of these messages of the NG-RAN node, or of an IE in it, or of an IE that is missing; for an INVENTORY REPORT, the A-IoT CN node, which is the AIOTF or the AMF. -/
abbrev amfActsOnInterfaceMessage : Rule Doing where
  sources := [⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.2.2"⟩, ⟨"38.413", "8.9.3.2"⟩, ⟨"38.413", "8.9.4.2"⟩, ⟨"38.413", "8.10.4"⟩, ⟨"38.413", "8.11.2.2"⟩, ⟨"38.413", "8.12.2.2"⟩, ⟨"38.413", "8.17.4.2"⟩, ⟨"38.413", "8.20.2.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF"]
  applies x := ∃ c ∈ coreActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨"PWS RESTART INDICATION", [], none, [], "acts as defined in TS 23.527", true⟩
  broken := ⟨"UPLINK UE ASSOCIATED NRPPA TRANSPORT", ["Routing ID"], none, [.given (.so "the Routing ID is unknown for the UE")], "ignores the message", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfActsOnInterfaceMessage.watch : Watch amfActsOnInterfaceMessage where read := doingsOf coreActions

def mbSmfActions : List ActionCase := [⟨"DISTRIBUTION SETUP REQUEST", [], "considers that IP multicast is used for the shared NG-U transport", [.given (.lacks ["MBS Distribution Setup Request Transfer", "Shared NG-U Unicast TNL Information"])], []⟩,
  ⟨"DISTRIBUTION RELEASE REQUEST", ["MBS Distribution Release Request Transfer", "Shared NG-U Unicast TNL Information"], "releases the shared NG-U transport as specified in TS 23.247", [], []⟩]

/-- The MB-SMF considers that IP multicast is used if a DISTRIBUTION SETUP REQUEST gives no unicast endpoint, and releases the unicast shared NG-U transport that a DISTRIBUTION RELEASE REQUEST names. -/
abbrev mbSmfActs : Rule Doing where
  sources := [⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := ∃ c ∈ mbSmfActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨"DISTRIBUTION RELEASE REQUEST", ["MBS Distribution Release Request Transfer", "Shared NG-U Unicast TNL Information"], none, [], "releases the shared NG-U transport as specified in TS 23.247", true⟩
  broken := ⟨"DISTRIBUTION RELEASE REQUEST", ["MBS Distribution Release Request Transfer", "Shared NG-U Unicast TNL Information"], none, [], "releases the shared NG-U transport as specified in TS 23.247", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfActs.watch : Watch mbSmfActs where read := doingsOf mbSmfActions

def advisedOnInterface : List ActionCase := ["NB-IoT Paging eDRX Information", "E-UTRA Paging eDRX Information"].map (⟨paging_, [·], "takes the reception time of the message into account to determine when to page the UE", [], []⟩) ++
  [⟨"SECONDARY RAT DATA USAGE REPORT", ["Handover Flag"], "buffers the Secondary RAT Data Usage Report Transfer for each PDU session", [], []⟩]

/-- The NG-RAN node should determine when to page a UE with eDRX, for NB-IoT or E-UTRA, from the time at which it received the PAGING message; the AMF should buffer the reports of data usage that are sent due to a handover. -/
abbrev shouldActOnInterfaceMessage : Rule Doing where
  sources := [⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.15.1.2"⟩]
  strength := .should
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ advisedOnInterface, c.covers x = true
  demands x := x.done = true
  respected := ⟨"SECONDARY RAT DATA USAGE REPORT", ["Handover Flag"], some "handover_preparation", [], "buffers the Secondary RAT Data Usage Report Transfer for each PDU session", true⟩
  broken := ⟨"SECONDARY RAT DATA USAGE REPORT", ["Handover Flag"], some "handover_preparation", [], "buffers the Secondary RAT Data Usage Report Transfer for each PDU session", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldActOnInterfaceMessage.watch : Watch shouldActOnInterfaceMessage where read := doingsOf advisedOnInterface

def permittedOnInterface : List ActionCase :=
  let back := "transfers back the requested information by the Uplink RAN Configuration Transfer procedure"; let failed := ["NG-U path failure detected"]
  [⟨"NG REMOVAL RESPONSE", [], "removes all resources associated with the interface", [], []⟩, ⟨"NG REMOVAL RESPONSE", [], "removes all resources associated with the NG-RAN node", [], []⟩,
    ⟨downlinkSon, inSon ["SON Information", "SON Information Request"], back, [], []⟩, ⟨downlinkSon, ["EN-DC SON Configuration Transfer", "SON Information", "SON Information Request"], back, [], []⟩,
    ⟨locationControl, [], "responds with a LOCATION REPORT", [], []⟩,
    ⟨broadcastChange, inBroadcastChange "MBS NG-U Failure Indication", "provides new NG-U transport layer information to replace the failed one", [], failed⟩, ⟨broadcastChange, inBroadcastChange "MBS NG-U Failure Indication", "switches the data delivery to another 5GC", [], failed⟩,
    ⟨multicastUpdate, inMulticastUpdate "MBS User Plane Failure Indication", "provides new NG-U transport layer information via the Distribution Setup procedure", [], failed⟩,
    ⟨multicastUpdate, inMulticastUpdate "MBS User Plane Failure Indication", "releases the failed NG-U transport via the Distribution Release procedure", [], failed⟩]

/-- What a node may do because of one of these messages: after an NG REMOVAL RESPONSE, the NG-RAN node may remove all resources of the interface, and the AMF then those of the NG-RAN node; the NG-RAN node may send back SON information, towards the source NG-RAN node or the source eNB, answer a LOCATION REPORTING CONTROL with a LOCATION REPORT, and repair a failed NG-U path of an MBS session in two ways, as TS 23.527 specifies. -/
abbrev mayActOnInterfaceMessage : Rule Doing where
  sources := [⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.12.3.2"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.18.5.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ permittedOnInterface, c.covers x = true
  demands x := x.done = true
  respected := ⟨"NG REMOVAL RESPONSE", [], none, [], "removes all resources associated with the interface", true⟩
  broken := ⟨"NG REMOVAL RESPONSE", [], none, [], "removes all resources associated with the interface", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActOnInterfaceMessage.watch : Watch mayActOnInterfaceMessage where read := doingsOf permittedOnInterface

/-! Every action asked for is listed in the vocabulary, with its IE, and every action listed is asked for. -/
def allInterfaceActions : List ActionCase := nodeActions ++ resetActions ++ coreActions ++ mbSmfActions ++ advisedOnInterface ++ permittedOnInterface
example : (allInterfaceActions.all fun c => interfaceActions.any fun (_, a, l) => a == c.action && (c.path.isEmpty || l.contains (c.path.getLastD ""))) = true := by decide +kernel
example : (interfaceActions.all fun (_, a, _) => allInterfaceActions.any (·.action == a)) = true := by decide +kernel
example : (allInterfaceActions.all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (actionSupport c.path))) = true := by decide +kernel

end FiveG.Ngap
