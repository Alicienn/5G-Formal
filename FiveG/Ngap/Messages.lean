import FiveG.Ngap.State

/-! The messages of PDU session management, of UE context management, of UE mobility management and of the transport of NAS messages (38.413 9.2.1, 9.2.2, 9.2.3, 9.2.5), and who sends them. -/
namespace FiveG.Ngap

/-! ## The tables of 9.2.1, 9.2.2, 9.2.3 and 9.2.5 -/

/-- A row of the table of a message. `path`: the IE, or the list and then the IE in each of its items; a CHOICE by its name, and then what is in one of its alternatives by the alternative and the IE. `mandatory`: M, or a list with range 1. `criticality`: the Assigned Criticality, `none` when it is "-". `isList`: a list of PDU sessions, with 1 to 256 items.
From: 38.413 9.1 -/
structure IeRow where
  path : List String
  mandatory : Bool
  criticality : Option IeCriticality
  isList : Bool := false
deriving DecidableEq

/-- The table of a message, with its direction.
From: 38.413 9.2.1, 38.413 9.2.2, 38.413 9.2.3, 38.413 9.2.5 -/
structure MessageTable where
  name : String
  source : String
  target : String
  rows : List IeRow
deriving DecidableEq

def must_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], true, some c, false⟩
def may_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], false, some c, false⟩
/-- A list of PDU sessions whose items have a PDU Session ID and this transfer. -/
def sessions_ (name transfer : String) (mandatory : Bool) (c : IeCriticality) : List IeRow := [⟨[name], mandatory, some c, true⟩, ⟨[name, "PDU Session ID"], true, none, false⟩, ⟨[name, transfer], true, none, false⟩]
/-- The Message Type and the two identifiers of the UE. -/
def heads_ (type ids : IeCriticality) : List IeRow := [must_ "Message Type" type, must_ "AMF UE NGAP ID" ids, must_ "RAN UE NGAP ID" ids]

def setupRequestTable : MessageTable := ⟨"PDU SESSION RESOURCE SETUP REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore, may_ "NAS-PDU" .reject] ++ sessions_ "PDU Session Resource Setup Request List" "PDU Session Resource Setup Request Transfer" true .reject ++
  [⟨["PDU Session Resource Setup Request List", "PDU Session NAS-PDU"], false, none, false⟩, ⟨["PDU Session Resource Setup Request List", "S-NSSAI"], true, none, false⟩,
    ⟨["PDU Session Resource Setup Request List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩, may_ "UE Aggregate Maximum Bit Rate" .ignore, may_ "UE Slice Maximum Bit Rate List" .ignore]⟩
def setupResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE SETUP RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Setup Response List" "PDU Session Resource Setup Response Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Setup List" "PDU Session Resource Setup Unsuccessful Transfer" false .ignore ++ [may_ "Criticality Diagnostics" .ignore, may_ "User Location Information" .ignore]⟩
def releaseCommandTable : MessageTable := ⟨"PDU SESSION RESOURCE RELEASE COMMAND", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore, may_ "NAS-PDU" .ignore] ++ sessions_ "PDU Session Resource to Release List" "PDU Session Resource Release Command Transfer" true .reject⟩
def releaseResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE RELEASE RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Released List" "PDU Session Resource Release Response Transfer" true .ignore ++ [may_ "User Location Information" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def modifyRequestTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore] ++ sessions_ "PDU Session Resource Modify Request List" "PDU Session Resource Modify Request Transfer" true .reject ++
  [⟨["PDU Session Resource Modify Request List", "NAS-PDU"], false, none, false⟩, ⟨["PDU Session Resource Modify Request List", "S-NSSAI"], false, some .reject, false⟩,
    ⟨["PDU Session Resource Modify Request List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩]⟩
def modifyResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Modify Response List" "PDU Session Resource Modify Response Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Modify List" "PDU Session Resource Modify Unsuccessful Transfer" false .ignore ++ [may_ "User Location Information" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def notifyTable : MessageTable := ⟨"PDU SESSION RESOURCE NOTIFY", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ sessions_ "PDU Session Resource Notify List" "PDU Session Resource Notify Transfer" false .reject ++
  sessions_ "PDU Session Resource Released List" "PDU Session Resource Notify Released Transfer" false .ignore ++ [may_ "User Location Information" .ignore]⟩
def modifyIndicationTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY INDICATION", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ sessions_ "PDU Session Resource Modify Indication List" "PDU Session Resource Modify Indication Transfer" true .reject ++ [may_ "User Location Information" .ignore]⟩
def modifyConfirmTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY CONFIRM", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Modify Confirm List" "PDU Session Resource Modify Confirm Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Modify List" "PDU Session Resource Modify Indication Unsuccessful Transfer" false .ignore ++ [may_ "Criticality Diagnostics" .ignore]⟩
def initialUeTable : MessageTable := ⟨"INITIAL UE MESSAGE", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "RAN UE NGAP ID" .reject, must_ "NAS-PDU" .reject, must_ "User Location Information" .reject, must_ "RRC Establishment Cause" .ignore, may_ "5G-S-TMSI" .reject, may_ "AMF Set ID" .ignore,
    may_ "UE Context Request" .ignore, may_ "Allowed NSSAI" .reject, may_ "Source to Target AMF Information Reroute" .ignore, may_ "Selected PLMN Identity" .ignore, may_ "IAB Node Indication" .reject, may_ "CE-mode-B Support Indicator" .reject,
    may_ "LTE-M Indication" .ignore, may_ "EDT Session" .ignore, may_ "Authenticated Indication" .ignore, may_ "NPN Access Information" .reject, may_ "RedCap Indication" .ignore, may_ "Selected NID" .ignore, may_ "Mobile IAB Node Indication" .reject,
    may_ "Partially Allowed NSSAI" .ignore, may_ "eRedCap Indication" .ignore, may_ "AUN3 Device Access Information" .ignore, may_ "GUAMI" .ignore, may_ "GUAMI Type" .ignore, may_ "Requested NSSAI" .ignore]⟩
def downlinkNasTable : MessageTable := ⟨"DOWNLINK NAS TRANSPORT", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [may_ "Old AMF" .reject, may_ "RAN Paging Priority" .ignore, must_ "NAS-PDU" .reject, may_ "Mobility Restriction List" .ignore, may_ "Index to RAT/Frequency Selection Priority" .ignore, may_ "UE Aggregate Maximum Bit Rate" .ignore,
    may_ "Allowed NSSAI" .reject, may_ "SRVCC Operation Possible" .ignore, may_ "Enhanced Coverage Restriction" .ignore, may_ "Extended Connected Time" .ignore, may_ "UE Differentiation Information" .ignore, may_ "CE-mode-B Restricted" .ignore,
    may_ "UE Radio Capability" .ignore, may_ "UE Capability Info Request" .ignore, may_ "End Indication" .ignore, may_ "UE Radio Capability ID" .reject, may_ "Target NSSAI Information" .ignore, may_ "Masked IMEISV" .ignore,
    may_ "Partially Allowed NSSAI" .ignore, may_ "Mobile IAB Authorized" .ignore, may_ "Extended Old AMF" .ignore]⟩
def uplinkNasTable : MessageTable := ⟨"UPLINK NAS TRANSPORT", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "NAS-PDU" .reject, must_ "User Location Information" .ignore, may_ "W-AGF Identity Information" .reject, may_ "TNGF Identity Information" .reject, may_ "TWIF Identity Information" .reject]⟩
def nonDeliveryTable : MessageTable := ⟨"NAS NON DELIVERY INDICATION", "NG-RAN node", "AMF", heads_ .ignore .reject ++ [must_ "NAS-PDU" .ignore, must_ "Cause" .ignore]⟩
def rerouteTable : MessageTable := ⟨"REROUTE NAS REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "RAN UE NGAP ID" .reject, may_ "AMF UE NGAP ID" .ignore, must_ "NGAP Message" .reject, must_ "AMF Set ID" .reject, may_ "Allowed NSSAI" .reject, may_ "Source to Target AMF Information Reroute" .ignore, may_ "Partially Allowed NSSAI" .ignore]⟩

def contextSetupRequestTable : MessageTable := ⟨"INITIAL CONTEXT SETUP REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "Old AMF" .reject, may_ "UE Aggregate Maximum Bit Rate" .reject, may_ "Core Network Assistance Information for RRC INACTIVE" .ignore, must_ "GUAMI" .reject] ++
    sessions_ "PDU Session Resource Setup Request List" "PDU Session Resource Setup Request Transfer" false .reject ++ [⟨["PDU Session Resource Setup Request List", "PDU Session NAS-PDU"], false, none, false⟩,
    ⟨["PDU Session Resource Setup Request List", "S-NSSAI"], true, none, false⟩, ⟨["PDU Session Resource Setup Request List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩,
    must_ "Allowed NSSAI" .reject, must_ "UE Security Capabilities" .reject, must_ "Security Key" .reject, may_ "Trace Activation" .ignore, may_ "Mobility Restriction List" .ignore, may_ "UE Radio Capability" .ignore,
    may_ "Index to RAT/Frequency Selection Priority" .ignore, may_ "Masked IMEISV" .ignore, may_ "NAS-PDU" .ignore, may_ "Emergency Fallback Indicator" .reject, may_ "RRC Inactive Transition Report Request" .ignore,
    may_ "UE Radio Capability for Paging" .ignore, may_ "Redirection for Voice EPS Fallback" .ignore, may_ "Location Reporting Request Type" .ignore, may_ "CN Assisted RAN Parameters Tuning" .ignore,
    may_ "SRVCC Operation Possible" .ignore, may_ "IAB Authorized" .ignore, may_ "Enhanced Coverage Restriction" .ignore, may_ "Extended Connected Time" .ignore, may_ "UE Differentiation Information" .ignore,
    may_ "NR V2X Services Authorized" .ignore, may_ "LTE V2X Services Authorized" .ignore, may_ "NR UE Sidelink Aggregate Maximum Bit Rate" .ignore, may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" .ignore,
    may_ "PC5 QoS Parameters" .ignore, may_ "CE-mode-B Restricted" .ignore, may_ "UE User Plane CIoT Support Indicator" .ignore, may_ "RG Level Wireline Access Characteristics" .ignore,
    may_ "Management Based MDT PLMN List" .ignore, may_ "UE Radio Capability ID" .reject, may_ "Time Synchronisation Assistance Information" .ignore, may_ "QMC Configuration Information" .ignore,
    may_ "Target NSSAI Information" .ignore, may_ "UE Slice Maximum Bit Rate List" .ignore, may_ "5G ProSe Authorized" .ignore, may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" .ignore,
    may_ "5G ProSe PC5 QoS Parameters" .ignore, may_ "Network Controlled Repeater Authorized" .ignore, may_ "Aerial UE Subscription Information" .ignore, may_ "NR A2X Services Authorized" .ignore,
    may_ "LTE A2X Services Authorized" .ignore, may_ "NR A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "LTE A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "A2X PC5 QoS Parameters" .ignore,
    may_ "Mobile IAB Authorized" .ignore, may_ "Partially Allowed NSSAI" .ignore, may_ "Ranging and Sidelink Positioning Service Information" .ignore, may_ "Extended Old AMF" .ignore, may_ "AMF UE NGAP ID 2" .ignore]⟩
def contextSetupResponseTable : MessageTable := ⟨"INITIAL CONTEXT SETUP RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Setup Response List" "PDU Session Resource Setup Response Transfer" false .ignore ++
    sessions_ "PDU Session Resource Failed to Setup List" "PDU Session Resource Setup Unsuccessful Transfer" false .ignore ++ [may_ "Criticality Diagnostics" .ignore]⟩
def contextSetupFailureTable : MessageTable := ⟨"INITIAL CONTEXT SETUP FAILURE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Failed to Setup List" "PDU Session Resource Setup Unsuccessful Transfer" false .ignore ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def contextReleaseRequestTable : MessageTable := ⟨"UE CONTEXT RELEASE REQUEST", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [⟨["PDU Session Resource List"], false, some .reject, true⟩, ⟨["PDU Session Resource List", "PDU Session ID"], true, none, false⟩, must_ "Cause" .ignore,
    may_ "GW Context Release Indication" .reject]⟩
def contextReleaseCommandTable : MessageTable := ⟨"UE CONTEXT RELEASE COMMAND", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "UE NGAP IDs" .reject, ⟨["UE NGAP ID pair", "AMF UE NGAP ID"], true, none, false⟩, ⟨["UE NGAP ID pair", "RAN UE NGAP ID"], true, none, false⟩, must_ "Cause" .ignore]⟩
def contextReleaseCompleteTable : MessageTable := ⟨"UE CONTEXT RELEASE COMPLETE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ [may_ "User Location Information" .ignore, may_ "Information on Recommended Cells and RAN Nodes for Paging" .ignore, ⟨["PDU Session Resource List"], false, some .reject, true⟩,
    ⟨["PDU Session Resource List", "PDU Session ID"], true, none, false⟩, ⟨["PDU Session Resource List", "PDU Session Resource Release Response Transfer"], false, some .ignore, false⟩, may_ "Criticality Diagnostics" .ignore,
    may_ "Paging Assistance Data for CE Capable UE" .ignore]⟩
def contextModificationRequestTable : MessageTable := ⟨"UE CONTEXT MODIFICATION REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore, may_ "Security Key" .reject, may_ "Index to RAT/Frequency Selection Priority" .ignore, may_ "UE Aggregate Maximum Bit Rate" .ignore,
    may_ "UE Security Capabilities" .reject, may_ "Core Network Assistance Information for RRC INACTIVE" .ignore, may_ "Emergency Fallback Indicator" .reject, may_ "New AMF UE NGAP ID" .reject,
    may_ "RRC Inactive Transition Report Request" .ignore, may_ "New GUAMI" .reject, may_ "CN Assisted RAN Parameters Tuning" .ignore, may_ "SRVCC Operation Possible" .ignore, may_ "IAB Authorized" .ignore,
    may_ "NR V2X Services Authorized" .ignore, may_ "LTE V2X Services Authorized" .ignore, may_ "NR UE Sidelink Aggregate Maximum Bit Rate" .ignore, may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" .ignore,
    may_ "PC5 QoS Parameters" .ignore, may_ "UE Radio Capability ID" .reject, may_ "RG Level Wireline Access Characteristics" .ignore, may_ "Time Synchronisation Assistance Information" .ignore,
    may_ "QMC Configuration Information" .ignore, may_ "QMC Deactivation" .ignore, may_ "UE Slice Maximum Bit Rate List" .ignore, may_ "Management Based MDT PLMN Modification List" .ignore, may_ "5G ProSe Authorized" .ignore,
    may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "5G ProSe PC5 QoS Parameters" .ignore, may_ "Network Controlled Repeater Authorized" .ignore, may_ "Aerial UE Subscription Information" .ignore,
    may_ "NR A2X Services Authorized" .ignore, may_ "LTE A2X Services Authorized" .ignore, may_ "NR A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "LTE A2X UE PC5 Aggregate Maximum Bit Rate" .ignore,
    may_ "A2X PC5 QoS Parameters" .ignore, may_ "Mobile IAB Authorized" .ignore, may_ "Ranging and Sidelink Positioning Service Information" .ignore]⟩
def contextModificationResponseTable : MessageTable := ⟨"UE CONTEXT MODIFICATION RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ [may_ "RRC State" .ignore, may_ "User Location Information" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def contextModificationFailureTable : MessageTable := ⟨"UE CONTEXT MODIFICATION FAILURE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def inactiveTransitionReportTable : MessageTable := ⟨"RRC INACTIVE TRANSITION REPORT", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "RRC State" .ignore, must_ "User Location Information" .ignore]⟩
def connectionEstablishmentTable : MessageTable := ⟨"CONNECTION ESTABLISHMENT INDICATION", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "UE Radio Capability" .ignore, may_ "End Indication" .ignore, may_ "S-NSSAI" .ignore, may_ "Allowed NSSAI" .ignore, may_ "UE Differentiation Information" .ignore,
    may_ "DL CP Security Information" .ignore, may_ "NB-IoT UE Priority" .ignore, may_ "Enhanced Coverage Restriction" .ignore, may_ "CE-mode-B Restricted" .ignore, may_ "UE Radio Capability ID" .reject,
    may_ "Masked IMEISV" .ignore, may_ "Old AMF" .reject, may_ "Partially Allowed NSSAI" .ignore, may_ "Extended Old AMF" .ignore]⟩
def amfCpRelocationTable : MessageTable := ⟨"AMF CP RELOCATION INDICATION", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "S-NSSAI" .ignore, may_ "Allowed NSSAI" .ignore, may_ "Partially Allowed NSSAI" .ignore]⟩
def ranCpRelocationTable : MessageTable := ⟨"RAN CP RELOCATION INDICATION", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "RAN UE NGAP ID" .reject, must_ "5G-S-TMSI" .reject, must_ "E-UTRA CGI" .ignore, must_ "TAI" .ignore, must_ "UL CP Security Information" .reject]⟩
def retrieveUeInformationTable : MessageTable := ⟨"RETRIEVE UE INFORMATION", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "5G-S-TMSI" .reject]⟩
def ueInformationTransferTable : MessageTable := ⟨"UE INFORMATION TRANSFER", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "5G-S-TMSI" .reject, may_ "NB-IoT UE Priority" .ignore, may_ "UE Radio Capability" .ignore, may_ "S-NSSAI" .ignore, may_ "Allowed NSSAI" .ignore,
    may_ "UE Differentiation Information" .ignore, may_ "Masked IMEISV" .ignore, may_ "Partially Allowed NSSAI" .ignore]⟩
def contextSuspendRequestTable : MessageTable := ⟨"UE CONTEXT SUSPEND REQUEST", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ [may_ "Information on Recommended Cells and RAN Nodes for Paging" .ignore, may_ "Paging Assistance Data for CE Capable UE" .ignore] ++
    sessions_ "PDU Session Resource Suspend List" "UE Context Suspend Request Transfer" false .reject ++ [may_ "User Location Information" .ignore]⟩
def contextSuspendResponseTable : MessageTable := ⟨"UE CONTEXT SUSPEND RESPONSE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ [may_ "Security Context" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def contextSuspendFailureTable : MessageTable := ⟨"UE CONTEXT SUSPEND FAILURE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def contextResumeRequestTable : MessageTable := ⟨"UE CONTEXT RESUME REQUEST", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ [must_ "RRC Resume Cause" .ignore] ++ sessions_ "PDU Session Resource Resume List" "UE Context Resume Request Transfer" false .reject ++
    sessions_ "PDU Session Resource Failed to Resume List" "Cause" false .reject ++ [may_ "Suspend Request Indication" .ignore, may_ "Information on Recommended Cells and RAN Nodes for Paging" .ignore,
    may_ "Paging Assistance Data for CE Capable UE" .ignore, may_ "User Location Information" .ignore]⟩
def contextResumeResponseTable : MessageTable := ⟨"UE CONTEXT RESUME RESPONSE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Resume List" "UE Context Resume Response Transfer" false .reject ++ sessions_ "PDU Session Resource Failed to Resume List" "Cause" false .reject ++
    [may_ "Security Context" .reject, may_ "Suspend Response Indication" .ignore, may_ "Extended Connected Time" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def contextResumeFailureTable : MessageTable := ⟨"UE CONTEXT RESUME FAILURE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def mtHandlingRequestTable : MessageTable := ⟨"MT COMMUNICATION HANDLING REQUEST", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ [must_ "5GC Action" .reject, ⟨["HLCom Activate", "NR Paging Long eDRX Information for RRC INACTIVE"], true, none, false⟩, ⟨["HLCom Deactivate", "UE Reachability Indication"], true, none, false⟩,
    ⟨["PDU Session Resource List"], true, some .reject, true⟩, ⟨["PDU Session Resource List", "PDU Session ID"], true, none, false⟩]⟩
def mtHandlingResponseTable : MessageTable := ⟨"MT COMMUNICATION HANDLING RESPONSE", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "Criticality Diagnostics" .ignore]⟩
def mtHandlingFailureTable : MessageTable := ⟨"MT COMMUNICATION HANDLING FAILURE", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def ranPagingRequestTable : MessageTable := ⟨"RAN PAGING REQUEST", "AMF", "NG-RAN node",
  heads_ .ignore .ignore ++ [may_ "Paging Policy Differentiation" .ignore, may_ "DL Signalling" .ignore]⟩

def handoverRequiredTable : MessageTable := ⟨"HANDOVER REQUIRED", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ [must_ "Handover Type" .reject, must_ "Cause" .ignore, must_ "Target ID" .reject, may_ "Direct Forwarding Path Availability" .ignore] ++
    sessions_ "PDU Session Resource List" "Handover Required Transfer" true .reject ++ [must_ "Source to Target Transparent Container" .reject]⟩
def handoverCommandTable : MessageTable := ⟨"HANDOVER COMMAND", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [must_ "Handover Type" .reject, may_ "NAS Security Parameters from NG-RAN" .reject] ++ sessions_ "PDU Session Resource Handover List" "Handover Command Transfer" false .ignore ++
    sessions_ "PDU Session Resource to Release List" "Handover Preparation Unsuccessful Transfer" false .ignore ++ [must_ "Target to Source Transparent Container" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def handoverPreparationFailureTable : MessageTable := ⟨"HANDOVER PREPARATION FAILURE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ [must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore, may_ "Target to Source Failure Transparent Container" .ignore]⟩
def handoverRequestTable : MessageTable := ⟨"HANDOVER REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "AMF UE NGAP ID" .reject, must_ "Handover Type" .reject, must_ "Cause" .ignore, must_ "UE Aggregate Maximum Bit Rate" .reject, may_ "Core Network Assistance Information for RRC INACTIVE" .ignore,
    must_ "UE Security Capabilities" .reject, must_ "Security Context" .reject, may_ "New Security Context Indicator" .reject, may_ "NASC" .reject] ++ sessions_ "PDU Session Resource Setup List" "Handover Request Transfer" true .reject ++
    [⟨["PDU Session Resource Setup List", "S-NSSAI"], true, none, false⟩, ⟨["PDU Session Resource Setup List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩,
    must_ "Allowed NSSAI" .reject, may_ "Trace Activation" .ignore, may_ "Masked IMEISV" .ignore, must_ "Source to Target Transparent Container" .reject, may_ "Mobility Restriction List" .ignore,
    may_ "Location Reporting Request Type" .ignore, may_ "RRC Inactive Transition Report Request" .ignore, must_ "GUAMI" .reject, may_ "Redirection for Voice EPS Fallback" .ignore,
    may_ "CN Assisted RAN Parameters Tuning" .ignore, may_ "SRVCC Operation Possible" .ignore, may_ "IAB Authorized" .reject, may_ "Enhanced Coverage Restriction" .ignore,
    may_ "UE Differentiation Information" .ignore, may_ "NR V2X Services Authorized" .ignore, may_ "LTE V2X Services Authorized" .ignore, may_ "NR UE Sidelink Aggregate Maximum Bit Rate" .ignore,
    may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" .ignore, may_ "PC5 QoS Parameters" .ignore, may_ "CE-mode-B Restricted" .ignore, may_ "UE User Plane CIoT Support Indicator" .ignore,
    may_ "Management Based MDT PLMN List" .ignore, may_ "UE Radio Capability ID" .reject, may_ "Extended Connected Time" .ignore, may_ "Time Synchronisation Assistance Information" .ignore,
    may_ "UE Slice Maximum Bit Rate List" .ignore, may_ "5G ProSe Authorized" .ignore, may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "5G ProSe PC5 QoS Parameters" .ignore,
    may_ "Aerial UE Subscription Information" .ignore, may_ "NR A2X Services Authorized" .ignore, may_ "LTE A2X Services Authorized" .ignore, may_ "NR A2X UE PC5 Aggregate Maximum Bit Rate" .ignore,
    may_ "LTE A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "A2X PC5 QoS Parameters" .ignore, may_ "Mobile IAB Authorized" .ignore, may_ "No PDU Session Indication" .ignore,
    may_ "Partially Allowed NSSAI" .ignore, may_ "Ranging and Sidelink Positioning Service Information" .ignore, may_ "AMF UE NGAP ID 2" .ignore, may_ "Target RAN Node ID" .ignore]⟩
def handoverRequestAcknowledgeTable : MessageTable := ⟨"HANDOVER REQUEST ACKNOWLEDGE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Admitted List" "Handover Request Acknowledge Transfer" true .ignore ++
    sessions_ "PDU Session Resource Failed to Setup List" "Handover Resource Allocation Unsuccessful Transfer" false .ignore ++
    [must_ "Target to Source Transparent Container" .reject, may_ "Criticality Diagnostics" .ignore, may_ "NPN Access Information" .reject, may_ "RedCap Indication" .ignore, may_ "eRedCap Indication" .ignore]⟩
def handoverFailureTable : MessageTable := ⟨"HANDOVER FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "AMF UE NGAP ID" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore, may_ "Target to Source Failure Transparent Container" .ignore]⟩
def handoverNotifyTable : MessageTable := ⟨"HANDOVER NOTIFY", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "User Location Information" .ignore, may_ "Notify Source NG-RAN Node" .ignore]⟩
def pathSwitchRequestTable : MessageTable := ⟨"PATH SWITCH REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "RAN UE NGAP ID" .reject, must_ "Source AMF UE NGAP ID" .reject, must_ "User Location Information" .ignore, must_ "UE Security Capabilities" .ignore] ++
    sessions_ "PDU Session Resource to be Switched in Downlink List" "Path Switch Request Transfer" true .reject ++
    sessions_ "PDU Session Resource Failed to Setup List" "Path Switch Request Setup Failed Transfer" false .ignore ++
    [may_ "RRC Resume Cause" .ignore, may_ "RedCap Indication" .ignore, may_ "eRedCap Indication" .ignore, may_ "Source AMF GUAMI" .ignore]⟩
def pathSwitchAcknowledgeTable : MessageTable := ⟨"PATH SWITCH REQUEST ACKNOWLEDGE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ [may_ "UE Security Capabilities" .reject, must_ "Security Context" .reject, may_ "New Security Context Indicator" .reject] ++ sessions_ "PDU Session Resource Switched List" "Path Switch Request Acknowledge Transfer" true .ignore ++
    [⟨["PDU Session Resource Switched List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩] ++ sessions_ "PDU Session Resource Released List" "Path Switch Request Unsuccessful Transfer" false .ignore ++
    [must_ "Allowed NSSAI" .reject, may_ "Core Network Assistance Information for RRC INACTIVE" .ignore, may_ "RRC Inactive Transition Report Request" .ignore, may_ "Criticality Diagnostics" .ignore,
    may_ "Redirection for Voice EPS Fallback" .ignore, may_ "CN Assisted RAN Parameters Tuning" .ignore, may_ "SRVCC Operation Possible" .ignore, may_ "Enhanced Coverage Restriction" .ignore,
    may_ "Extended Connected Time" .ignore, may_ "UE Differentiation Information" .ignore, may_ "NR V2X Services Authorized" .ignore, may_ "LTE V2X Services Authorized" .ignore,
    may_ "NR UE Sidelink Aggregate Maximum Bit Rate" .ignore, may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" .ignore, may_ "PC5 QoS Parameters" .ignore, may_ "CE-mode-B Restricted" .ignore,
    may_ "UE User Plane CIoT Support Indicator" .ignore, may_ "UE Radio Capability ID" .reject, may_ "Management Based MDT PLMN List" .ignore, may_ "Time Synchronisation Assistance Information" .ignore,
    may_ "5G ProSe Authorized" .ignore, may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "5G ProSe PC5 QoS Parameters" .ignore, may_ "Management Based MDT PLMN Modification List" .ignore,
    may_ "IAB Authorized" .ignore, may_ "Aerial UE Subscription Information" .ignore, may_ "NR A2X Services Authorized" .ignore, may_ "LTE A2X Services Authorized" .ignore,
    may_ "NR A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "LTE A2X UE PC5 Aggregate Maximum Bit Rate" .ignore, may_ "A2X PC5 QoS Parameters" .ignore, may_ "Mobile IAB Authorized" .ignore,
    may_ "Partially Allowed NSSAI" .ignore, may_ "Ranging and Sidelink Positioning Service Information" .ignore, may_ "AMF UE NGAP ID 2" .ignore]⟩
def pathSwitchFailureTable : MessageTable := ⟨"PATH SWITCH REQUEST FAILURE", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Released List" "Path Switch Request Unsuccessful Transfer" true .ignore ++ [may_ "Criticality Diagnostics" .ignore]⟩
def handoverCancelTable : MessageTable := ⟨"HANDOVER CANCEL", "NG-RAN node", "AMF", heads_ .reject .reject ++ [must_ "Cause" .ignore]⟩
def handoverCancelAcknowledgeTable : MessageTable := ⟨"HANDOVER CANCEL ACKNOWLEDGE", "AMF", "NG-RAN node", heads_ .reject .ignore ++ [may_ "Criticality Diagnostics" .ignore]⟩
def uplinkStatusTable : MessageTable := ⟨"UPLINK RAN STATUS TRANSFER", "NG-RAN node", "AMF", heads_ .ignore .reject ++ [must_ "RAN Status Transfer Transparent Container" .reject]⟩
def downlinkStatusTable : MessageTable := ⟨"DOWNLINK RAN STATUS TRANSFER", "AMF", "NG-RAN node", heads_ .ignore .reject ++ [must_ "RAN Status Transfer Transparent Container" .reject]⟩
def handoverSuccessTable : MessageTable := ⟨"HANDOVER SUCCESS", "AMF", "NG-RAN node", heads_ .ignore .reject⟩
def uplinkEarlyStatusTable : MessageTable := ⟨"UPLINK RAN EARLY STATUS TRANSFER", "NG-RAN node", "AMF", heads_ .reject .reject ++ [must_ "Early Status Transfer Transparent Container" .reject]⟩
def downlinkEarlyStatusTable : MessageTable := ⟨"DOWNLINK RAN EARLY STATUS TRANSFER", "AMF", "NG-RAN node", heads_ .ignore .reject ++ [must_ "Early Status Transfer Transparent Container" .reject]⟩

/-- The CHOICEs of these messages, with their alternatives: one of them is written, without the CHOICE. -/
def choices : List (String × List String) := [("UE NGAP IDs", ["UE NGAP ID pair", "AMF UE NGAP ID"]), ("5GC Action", ["HLCom Activate", "HLCom Deactivate"])]

def messageTables : List MessageTable := [setupRequestTable, setupResponseTable, releaseCommandTable, releaseResponseTable, modifyRequestTable, modifyResponseTable, notifyTable, modifyIndicationTable, modifyConfirmTable,
  contextSetupRequestTable, contextSetupResponseTable, contextSetupFailureTable, contextReleaseRequestTable, contextReleaseCommandTable, contextReleaseCompleteTable, contextModificationRequestTable, contextModificationResponseTable, contextModificationFailureTable,
  inactiveTransitionReportTable, connectionEstablishmentTable, amfCpRelocationTable, ranCpRelocationTable, retrieveUeInformationTable, ueInformationTransferTable, contextSuspendRequestTable, contextSuspendResponseTable, contextSuspendFailureTable,
  contextResumeRequestTable, contextResumeResponseTable, contextResumeFailureTable, mtHandlingRequestTable, mtHandlingResponseTable, mtHandlingFailureTable, ranPagingRequestTable,
  handoverRequiredTable, handoverCommandTable, handoverPreparationFailureTable, handoverRequestTable, handoverRequestAcknowledgeTable, handoverFailureTable, handoverNotifyTable, pathSwitchRequestTable, pathSwitchAcknowledgeTable, pathSwitchFailureTable,
  handoverCancelTable, handoverCancelAcknowledgeTable, uplinkStatusTable, downlinkStatusTable, handoverSuccessTable, uplinkEarlyStatusTable, downlinkEarlyStatusTable, initialUeTable, downlinkNasTable, uplinkNasTable, nonDeliveryTable, rerouteTable]

/-- The names under which an IE can be there: those of the alternatives, for a CHOICE. -/
def writtenAs (name : String) : List String := (choices.lookup name).getD [name]
/-- What is in each item of a list, or in an alternative of a CHOICE that is there. -/
def inside (l : List Ie) (name : String) : List (List Ie) := if choices.any (·.2.contains name) then (l.filter (·.name == name)).map (·.parts) else itemsIn l name
/-- The IE is there: in the message, or in every item of the list. The Message Type is the name of the message. -/
def IeRow.isIn (r : IeRow) (l : List Ie) : Bool := match r.path with
  | ["Message Type"] => true
  | [x] => (writtenAs x).any (has l)
  | [x, y] => (inside l x).all (has · y)
  | _ => false
/-- How many times it is there, at most in one item. -/
def IeRow.times (r : IeRow) (l : List Ie) : Nat := match r.path with
  | [x] => l.countP fun i => (writtenAs x).contains i.name
  | [x, y] => ((inside l x).map fun i => i.countP (·.name == y)).foldl max 0
  | _ => 0

/-! ## Examples of messages -/

def ids : List Ie := [num "AMF UE NGAP ID" 70, num "RAN UE NGAP ID" 5]
def slice1 : Ie := raw "S-NSSAI" [1]
def slice2 : Ie := raw "S-NSSAI" [2, 0, 0, 1]
def location : Ie := group "User Location Information" [group "NR user location information" [num "NR CGI" 7, group "TAI" [num "PLMN Identity" 20895, num "TAC" 1]]]
def simpleRelease : Message := { name := release.request, ies := ids ++ [list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release"]]], criticality := [("Message Type", .reject), ("NAS-PDU", .ignore), ("PDU Session Resource to Release List", .reject)] }
def simpleInitial : Message := { name := initialUe, ies := [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [126, 0], location, word "RRC Establishment Cause" "mo-Signalling", word "UE Context Request" "requested"] }
def simpleReroute : Message := { name := rerouteNas, ies := [num "RAN UE NGAP ID" 5, group "NGAP Message" [group initialUe simpleInitial.ies], num "AMF Set ID" 9] }

/-! ## Who sends what -/

/-- A message on its way: its name, and what its sender and its receiver are.
From: 38.413 9.2 -/
structure Passage where
  message : String
  source : String
  target : String
deriving DecidableEq

def allMessageClauses : List Source := [⟨"38.413", "9.2.1.1"⟩, ⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩, ⟨"38.413", "9.2.1.9"⟩,
  ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.2"⟩, ⟨"38.413", "9.2.2.3"⟩, ⟨"38.413", "9.2.2.4"⟩, ⟨"38.413", "9.2.2.5"⟩, ⟨"38.413", "9.2.2.6"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "9.2.2.8"⟩, ⟨"38.413", "9.2.2.9"⟩, ⟨"38.413", "9.2.2.10"⟩, ⟨"38.413", "9.2.2.11"⟩, ⟨"38.413", "9.2.2.12"⟩,
  ⟨"38.413", "9.2.2.13"⟩, ⟨"38.413", "9.2.2.14"⟩, ⟨"38.413", "9.2.2.15"⟩, ⟨"38.413", "9.2.2.16"⟩, ⟨"38.413", "9.2.2.17"⟩, ⟨"38.413", "9.2.2.18"⟩, ⟨"38.413", "9.2.2.19"⟩, ⟨"38.413", "9.2.2.20"⟩, ⟨"38.413", "9.2.2.21"⟩, ⟨"38.413", "9.2.2.22"⟩, ⟨"38.413", "9.2.2.23"⟩, ⟨"38.413", "9.2.2.24"⟩, ⟨"38.413", "9.2.2.25"⟩,
  ⟨"38.413", "9.2.3.1"⟩, ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.3"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.6"⟩, ⟨"38.413", "9.2.3.7"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "9.2.3.11"⟩, ⟨"38.413", "9.2.3.12"⟩, ⟨"38.413", "9.2.3.13"⟩, ⟨"38.413", "9.2.3.14"⟩, ⟨"38.413", "9.2.3.15"⟩, ⟨"38.413", "9.2.3.16"⟩, ⟨"38.413", "9.2.3.17"⟩,
  ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.4"⟩, ⟨"38.413", "9.2.5.5"⟩]

/-- Each message goes in its direction: a node of the kind that initiates the procedure, or responds, sends it to a node of the other kind. -/
abbrev sentInItsDirection : Rule Passage where
  sources := allMessageClauses ++ [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.5.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.3.7.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.3.9.2"⟩, ⟨"38.413", "8.3.10.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.3.14.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.11.3"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.13.3"⟩,
    ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.3.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.4.5.2"⟩, ⟨"38.413", "8.4.6.2"⟩, ⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.4.8.2"⟩, ⟨"38.413", "8.4.9.2"⟩, ⟨"38.413", "8.4.10.2"⟩,
    ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.6.3.2"⟩, ⟨"38.413", "8.6.4.2"⟩, ⟨"38.413", "8.6.5.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.message
  demands x := ∀ t ∈ messageTables, t.name = x.message → x.source = t.source ∧ x.target = t.target
  respected := ⟨"PDU SESSION RESOURCE SETUP REQUEST", "AMF", "NG-RAN node"⟩
  broken := ⟨"PDU SESSION RESOURCE NOTIFY", "AMF", "NG-RAN node"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- An ng-eNB is an NG-RAN node. -/
def NodeView.side (n : NodeView) : String := if n.isRan then "NG-RAN node" else n.kind
def sentInItsDirection.watch : Watch sentInItsDirection where
  read := observe fun m => match m.anySending with
    | some s => let a := (m.node s.source).side; let b := (m.node s.target).side; if a == "" || b == "" then [] else [⟨s.message.name, a, b⟩]
    | none => []

/-! ## What a message is made of -/

def messageSent (m : Moment) : List Message := (m.anySending.map (·.message)).toList

/-- Every IE with presence M is there, in the message and in each item of its lists; so is every list with range 1. -/
abbrev hasMandatoryIes : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.mandatory = true → r.isIn x.ies = true
  respected := simpleRelease
  broken := { simpleRelease with ies := [num "AMF UE NGAP ID" 70, list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release"]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hasMandatoryIes.watch : Watch hasMandatoryIes where read := observe messageSent

/-- Each IE of the table comes at most once, in the message or in an item, and a list of PDU sessions that is there has 1 to 256 items. -/
abbrev listsWithinRange : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.times x.ies ≤ 1 ∧ (r.isList = true → r.isIn x.ies = true → 1 ≤ (r.path.flatMap (itemsIn x.ies)).length ∧ (r.path.flatMap (itemsIn x.ies)).length ≤ 256)
  respected := simpleRelease
  broken := { simpleRelease with ies := ids ++ [list release.list []] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsWithinRange.watch : Watch listsWithinRange where read := observe messageSent

/-- Where the message gives the criticality of an IE, it is the Assigned Criticality of the table. -/
abbrev criticalityAsAssigned : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.criticality ≠ [] ∧ ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ c ∈ x.criticality, ∀ r ∈ t.rows, r.path.getLast? = some c.1 → r.criticality ≠ none → r.criticality = some c.2
  respected := simpleRelease
  broken := { simpleRelease with criticality := [("PDU Session Resource to Release List", .ignore)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityAsAssigned.watch : Watch criticalityAsAssigned where read := observe messageSent

/-- The IEs that are ENUMERATED in the table of the message itself: the message, the path of the IE and its values. -/
def enumeratedIes : List (String × List String × List String) := [("INITIAL UE MESSAGE", ["UE Context Request"], ["requested"]), ("INITIAL UE MESSAGE", ["IAB Node Indication"], ["true"]), ("INITIAL UE MESSAGE", ["EDT Session"], ["true"]),
  ("INITIAL UE MESSAGE", ["Authenticated Indication"], ["true"]), ("INITIAL UE MESSAGE", ["Mobile IAB Node Indication"], ["true"]), ("INITIAL UE MESSAGE", ["eRedCap Indication"], ["true"]), ("INITIAL UE MESSAGE", ["GUAMI Type"], ["native", "mapped"]),
  ("MT COMMUNICATION HANDLING REQUEST", ["HLCom Deactivate", "UE Reachability Indication"], ["true"]), ("RAN PAGING REQUEST", ["DL Signalling"], ["true"]),
  ("HANDOVER REQUEST", ["No PDU Session Indication"], ["true"]), ("HANDOVER REQUEST ACKNOWLEDGE", ["eRedCap Indication"], ["true"]), ("HANDOVER NOTIFY", ["Notify Source NG-RAN Node"], ["NotifySource"]), ("PATH SWITCH REQUEST", ["eRedCap Indication"], ["true"])]

abbrev enumeratedValues : Rule Message where
  sources := [⟨"38.413", "9.2.2.22"⟩, ⟨"38.413", "9.2.2.25"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.7"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.5.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ e ∈ enumeratedIes, e.1 = x.name ∧ follow none none e.2.1 x.ies ≠ []
  demands x := ∀ e ∈ enumeratedIes, e.1 = x.name → ∀ i ∈ follow none none e.2.1 x.ies, ∃ w ∈ e.2.2, i.word? = some w
  respected := simpleInitial
  broken := { simpleInitial with ies := [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [126, 0], location, word "RRC Establishment Cause" "mo-Signalling", word "GUAMI Type" "requested"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enumeratedValues.watch : Watch enumeratedValues where read := observe messageSent

/-- An OCTET STRING of a message that contains something: the message, the list of PDU sessions if it is in one, the name of the row and what it contains.
From: 38.413 9.2.1, 38.413 9.2.2, 38.413 9.2.3, 38.413 9.2.5 -/
structure ContainerRow where
  message : String
  list : String
  name : String
  contains : String
deriving DecidableEq

def containerRows : List ContainerRow :=
  [setup, modify, indication, contextSetup].flatMap (fun p => [⟨p.request, p.list, p.transfer, p.transfer⟩, ⟨p.response, p.okList, p.okTransfer, p.okTransfer⟩, ⟨p.response, p.failedList, p.failedTransfer, p.failedTransfer⟩]) ++
  [⟨release.request, release.list, release.transfer, release.transfer⟩, ⟨release.response, release.okList, release.okTransfer, release.okTransfer⟩, ⟨notify.request, notify.list, notify.transfer, notify.transfer⟩,
    ⟨notify.request, notify.failedList, notify.failedTransfer, notify.failedTransfer⟩, ⟨"UPLINK NAS TRANSPORT", "", "W-AGF Identity Information", "WAgfInfo"⟩, ⟨"UPLINK NAS TRANSPORT", "", "TNGF Identity Information", "TngfInfo"⟩,
    ⟨"UPLINK NAS TRANSPORT", "", "TWIF Identity Information", "TwifInfo"⟩, ⟨"REROUTE NAS REQUEST", "", "NGAP Message", "INITIAL UE MESSAGE"⟩,
    ⟨"INITIAL CONTEXT SETUP FAILURE", setup.failedList, setup.failedTransfer, setup.failedTransfer⟩, ⟨"UE CONTEXT RELEASE COMPLETE", "PDU Session Resource List", release.okTransfer, release.okTransfer⟩,
    ⟨"UE CONTEXT SUSPEND REQUEST", "PDU Session Resource Suspend List", "UE Context Suspend Request Transfer", "UE Context Suspend Request Transfer"⟩,
    ⟨"UE CONTEXT RESUME REQUEST", "PDU Session Resource Resume List", "UE Context Resume Request Transfer", "UE Context Resume Request Transfer"⟩,
    ⟨"UE CONTEXT RESUME RESPONSE", "PDU Session Resource Resume List", "UE Context Resume Response Transfer", "UE Context Resume Response Transfer"⟩] ++
  [preparation, pathSwitch].flatMap (fun p => [⟨p.request, p.list, p.transfer, p.transfer⟩, ⟨p.response, p.okList, p.okTransfer, p.okTransfer⟩, ⟨p.response, p.failedList, p.failedTransfer, p.failedTransfer⟩]) ++
  [⟨handover.request, handover.list, handover.transfer, setup.transfer⟩, ⟨handover.response, handover.okList, handover.okTransfer, handover.okTransfer⟩, ⟨handover.response, handover.failedList, handover.failedTransfer, handover.failedTransfer⟩,
    ⟨pathSwitch.request, "PDU Session Resource Failed to Setup List", "Path Switch Request Setup Failed Transfer", "Path Switch Request Setup Failed Transfer"⟩, ⟨pathSwitchFailure, pathSwitch.failedList, pathSwitch.failedTransfer, pathSwitch.failedTransfer⟩]

/-- The IE holds what it has to contain: the IEs of the one with the same name, or one with that name. Octets that cannot be read as this are written `raw`. -/
def Ie.contains (i : Ie) (what : String) : Bool := i.value == .none_ && (i.name == what || i.parts.map (·.name) == [what])
def ContainerRow.found (r : ContainerRow) (m : Message) : List Ie := if m.name == r.message then follow none none [r.name] m.ies ++ (itemsIn m.ies r.list).flatMap (·.filter (·.name == r.name)) else []

/-- Each OCTET STRING contains the IE or the message that the table says. -/
abbrev containersHoldTheirContent : Rule Message where
  sources := [⟨"38.413", "9.2.1.1"⟩, ⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩, ⟨"38.413", "9.2.1.9"⟩,
    ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.2"⟩, ⟨"38.413", "9.2.2.3"⟩, ⟨"38.413", "9.2.2.6"⟩, ⟨"38.413", "9.2.2.16"⟩, ⟨"38.413", "9.2.2.19"⟩, ⟨"38.413", "9.2.2.20"⟩, ⟨"38.413", "9.2.3.1"⟩, ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.5"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ r ∈ containerRows, r.found x ≠ []
  demands x := ∀ r ∈ containerRows, ∀ i ∈ r.found x, i.contains r.contains = true
  respected := simpleReroute
  broken := { simpleReroute with ies := [num "RAN UE NGAP ID" 5, group "NGAP Message" [group downlinkNas []], num "AMF Set ID" 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containersHoldTheirContent.watch : Watch containersHoldTheirContent where read := observe messageSent

/-! ## What an IE stands for -/

/-- An IE that a node sends, and what the node knows of the thing that it stands for. `truth`: its true content, `none` if it does not hold.
From: 38.413 9.2.2, 38.413 9.2.5 -/
structure Indicated where
  message : String
  sent : Ie
  truth : Option Ie
deriving DecidableEq

/-- The IEs whose Semantics description says what they indicate: the selected PLMN and NID for the non-3GPP access, an IAB node, the FN-RG authenticated by the access network, a UE that is a mobile IAB-node,
the S-NSSAIs permitted, or partially permitted, by the network, those requested by the UE, the AMF UE NGAP ID assigned by the AMF, the source AMF, and the QoS information of a wireline access subscription. -/
def indicationRows : List (String × List String) := [
  ("INITIAL UE MESSAGE", ["Selected PLMN Identity", "Selected NID", "IAB Node Indication", "Authenticated Indication", "Mobile IAB Node Indication", "Partially Allowed NSSAI", "Requested NSSAI"]),
  ("INITIAL CONTEXT SETUP REQUEST", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2", "RG Level Wireline Access Characteristics"]), ("UE CONTEXT MODIFICATION REQUEST", ["RG Level Wireline Access Characteristics"]),
  ("CONNECTION ESTABLISHMENT INDICATION", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("AMF CP RELOCATION INDICATION", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("UE INFORMATION TRANSFER", ["Allowed NSSAI", "Partially Allowed NSSAI"]),
  ("DOWNLINK NAS TRANSPORT", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("REROUTE NAS REQUEST", ["Partially Allowed NSSAI"]),
  ("HANDOVER REQUEST", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"]), ("PATH SWITCH REQUEST ACKNOWLEDGE", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"]), ("PATH SWITCH REQUEST", ["Source AMF GUAMI"])]

abbrev indicationsAreTrue : Rule Indicated where
  sources := [⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "9.2.2.11"⟩, ⟨"38.413", "9.2.2.12"⟩, ⟨"38.413", "9.2.2.15"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.5"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ r ∈ indicationRows, r.1 = x.message ∧ x.sent.name ∈ r.2
  demands x := x.truth = some x.sent
  respected := ⟨"INITIAL UE MESSAGE", word "IAB Node Indication" "true", some (word "IAB Node Indication" "true")⟩
  broken := ⟨"INITIAL UE MESSAGE", word "Authenticated Indication" "true", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicationsAreTrue.watch : Watch indicationsAreTrue where
  read := observe fun m => match m.anySending with
    | some s => each s.message.ies fun i => (m.was.act "truth" none none i.name).map fun (_, a) => ⟨s.message.name, i, a.ies.head?⟩
    | none => []

/-! ## UE-associated signalling, requests and responses -/

/-- A message about a UE that has a UE-associated logical NG-connection: the RAN UE NGAP ID and the AMF UE NGAP ID in the message, and those of the connection. `former`: the AMF UE NGAP ID that the New AMF UE NGAP ID IE of the last UE CONTEXT MODIFICATION REQUEST replaced.
From: 38.413 8.1, 38.413 9.3.3.1, 38.413 9.3.3.2 -/
structure Identification where
  message : String
  given : Option Nat × Option Nat
  connection : Nat × Nat
  former : Option Nat := none
deriving DecidableEq

def sessionMessages : List String := [setup, release, modify, indication, notify].flatMap fun p => [p.request, p.response]
/-- Those of the UE context, but for the UE CONTEXT RELEASE COMMAND, which can have the AMF UE NGAP ID alone, and the RAN CP RELOCATION INDICATION, which comes before the AMF UE NGAP ID. -/
def contextMessages : List String := ["INITIAL CONTEXT SETUP REQUEST", "INITIAL CONTEXT SETUP RESPONSE", "INITIAL CONTEXT SETUP FAILURE", "UE CONTEXT RELEASE REQUEST", "UE CONTEXT RELEASE COMPLETE", "UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT MODIFICATION RESPONSE",
  "UE CONTEXT MODIFICATION FAILURE", "RRC INACTIVE TRANSITION REPORT", "CONNECTION ESTABLISHMENT INDICATION", "AMF CP RELOCATION INDICATION", "UE CONTEXT SUSPEND REQUEST", "UE CONTEXT SUSPEND RESPONSE", "UE CONTEXT SUSPEND FAILURE",
  "UE CONTEXT RESUME REQUEST", "UE CONTEXT RESUME RESPONSE", "UE CONTEXT RESUME FAILURE", "MT COMMUNICATION HANDLING REQUEST", "MT COMMUNICATION HANDLING RESPONSE", "MT COMMUNICATION HANDLING FAILURE", "RAN PAGING REQUEST"]

/-- Those of the mobility of the UE, but for those that come before the connection has its two identifiers: see `carriesTheIdentifier`. -/
def mobilityMessages : List String := ["HANDOVER REQUIRED", "HANDOVER COMMAND", "HANDOVER PREPARATION FAILURE", "HANDOVER NOTIFY", "HANDOVER CANCEL", "HANDOVER CANCEL ACKNOWLEDGE", "UPLINK RAN STATUS TRANSFER", "DOWNLINK RAN STATUS TRANSFER", "HANDOVER SUCCESS",
  "UPLINK RAN EARLY STATUS TRANSFER", "DOWNLINK RAN EARLY STATUS TRANSFER"]

/-- The procedures for PDU sessions, for the UE context and for the mobility of the UE use UE-associated signalling: their messages have the two identifiers of the connection of the UE. A New AMF UE NGAP ID counts from the UE CONTEXT MODIFICATION REQUEST on;
the UE CONTEXT MODIFICATION FAILURE that answers it may have the one before. -/
abbrev usesUeAssociatedSignalling : Rule Identification where
  sources := [⟨"38.413", "8.2.1.1"⟩, ⟨"38.413", "8.2.2.1"⟩, ⟨"38.413", "8.2.3.1"⟩, ⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.5.1"⟩,
    ⟨"38.413", "8.3.1.1"⟩, ⟨"38.413", "8.3.2.1"⟩, ⟨"38.413", "8.3.3.1"⟩, ⟨"38.413", "8.3.4.1"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.5.1"⟩, ⟨"38.413", "8.3.6.1"⟩, ⟨"38.413", "8.3.7.1"⟩, ⟨"38.413", "8.3.11.1"⟩, ⟨"38.413", "8.3.12.1"⟩, ⟨"38.413", "8.3.13.1"⟩, ⟨"38.413", "8.3.14.1"⟩,
    ⟨"38.413", "8.4.1.1"⟩, ⟨"38.413", "8.4.3.1"⟩, ⟨"38.413", "8.4.5.1"⟩, ⟨"38.413", "8.4.6.1"⟩, ⟨"38.413", "8.4.7.1"⟩, ⟨"38.413", "8.4.8.1"⟩, ⟨"38.413", "8.4.9.1"⟩, ⟨"38.413", "8.4.10.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ sessionMessages ∨ x.message ∈ contextMessages ∨ x.message ∈ mobilityMessages
  demands x := x.given = (some x.connection.1, some x.connection.2) ∨ (x.message = "UE CONTEXT MODIFICATION FAILURE" ∧ x.former ≠ none ∧ x.given = (some x.connection.1, x.former))
  respected := ⟨"PDU SESSION RESOURCE NOTIFY", (some 5, some 70), (5, 70), none⟩
  broken := ⟨"PDU SESSION RESOURCE NOTIFY", (some 5, some 71), (5, 70), none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesUeAssociatedSignalling.watch : Watch usesUeAssociatedSignalling where
  read := observe fun m => match m.anySending.bind fun s => (m.was.connectionBetween s.source s.target).map (s, ·) with
    | some (s, c) => [⟨s.message.name, (numberIn s.message.ies "RAN UE NGAP ID", numberIn s.message.ies "AMF UE NGAP ID"), c, ((m.was.sent modifyContext).filter fun q => has q.message.ies "New AMF UE NGAP ID").bind fun q => numberIn q.message.ies "AMF UE NGAP ID"⟩]
    | none => []

/-- A message of a procedure that gives a node its connection for the UE, one identifier in it, and what this identifier is already.
From: 38.413 9.3.3.1, 38.413 9.3.3.2 -/
structure CarriedIdentifier where
  message : String
  ie : String
  already : Nat
  given : Option Nat
deriving DecidableEq

/-- The messages that establish the connection of a node for the UE, or that refuse it, with the identifier that exists already: the AMF UE NGAP ID of the HANDOVER REQUEST that they answer, the one that the UE has at its AMF, or the RAN UE NGAP ID of the PATH SWITCH REQUEST. -/
def carriedIdentifiers : List (String × String) := [("HANDOVER REQUEST ACKNOWLEDGE", "AMF UE NGAP ID"), ("HANDOVER FAILURE", "AMF UE NGAP ID"), ("PATH SWITCH REQUEST", "Source AMF UE NGAP ID"),
  ("PATH SWITCH REQUEST ACKNOWLEDGE", "RAN UE NGAP ID"), ("PATH SWITCH REQUEST FAILURE", "RAN UE NGAP ID")]

/-- Handover Resource Allocation and Path Switch Request use UE-associated signalling: before the connection has its two identifiers, each message has the one that is known already. -/
abbrev carriesTheIdentifier : Rule CarriedIdentifier where
  sources := [⟨"38.413", "8.4.2.1"⟩, ⟨"38.413", "8.4.4.1"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.6"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := (x.message, x.ie) ∈ carriedIdentifiers
  demands x := x.given = some x.already
  respected := ⟨"HANDOVER REQUEST ACKNOWLEDGE", "AMF UE NGAP ID", 71, some 71⟩
  broken := ⟨"PATH SWITCH REQUEST", "Source AMF UE NGAP ID", 70, some 71⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The AMF UE NGAP ID 2 is meant for subsequent Xn handovers: a UE that was given one is not judged for them. -/
def carriesTheIdentifier.watch : Watch carriesTheIdentifier where
  read := observe fun m => each carriedIdentifiers fun (x, i) => (m.sending x).bind fun s =>
    let u := m.was; let second := [contextSetup.request, handoverRequest, pathSwitchAcknowledge].any fun q => (u.sent q).any fun q => has q.message.ies "AMF UE NGAP ID 2"
    let already := if x == handoverAcknowledge || x == handoverFailure then (u.sent handoverRequest).bind fun q => numberIn q.message.ies i
      else if x == pathSwitchRequest then (if second then none else u.connection.map (·.2)) else (u.sent pathSwitchRequest).bind fun q => numberIn q.message.ies i
    already.map fun a => ⟨x, i, a, numberIn s.message.ies i⟩

/-- A response, and whether a request of its procedure waits for it.
From: 38.413 8.1 -/
structure ResponseSent where
  message : String
  waiting : Bool
deriving DecidableEq

/-- These messages are sent as a response to the request, or to confirm its outcome: only when there is one that waits for it. -/
abbrev respondsToARequest : Rule ResponseSent where
  sources := [⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.9"⟩, ⟨"38.413", "9.2.2.2"⟩, ⟨"38.413", "9.2.2.3"⟩, ⟨"38.413", "9.2.2.6"⟩, ⟨"38.413", "9.2.2.8"⟩, ⟨"38.413", "9.2.2.9"⟩, ⟨"38.413", "9.2.2.17"⟩, ⟨"38.413", "9.2.2.18"⟩, ⟨"38.413", "9.2.2.20"⟩, ⟨"38.413", "9.2.2.21"⟩, ⟨"38.413", "9.2.2.23"⟩, ⟨"38.413", "9.2.2.24"⟩,
    ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.3"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.6"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "9.2.3.12"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE RELEASE RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM", "INITIAL CONTEXT SETUP RESPONSE", "INITIAL CONTEXT SETUP FAILURE",
    "UE CONTEXT RELEASE COMPLETE", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", "UE CONTEXT SUSPEND RESPONSE", "UE CONTEXT SUSPEND FAILURE", "UE CONTEXT RESUME RESPONSE", "UE CONTEXT RESUME FAILURE",
    "MT COMMUNICATION HANDLING RESPONSE", "MT COMMUNICATION HANDLING FAILURE", "HANDOVER COMMAND", "HANDOVER PREPARATION FAILURE", "HANDOVER REQUEST ACKNOWLEDGE", "HANDOVER FAILURE", "PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE", "HANDOVER CANCEL ACKNOWLEDGE"]
  demands x := x.waiting = true
  respected := ⟨"PDU SESSION RESOURCE SETUP RESPONSE", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY CONFIRM", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def respondsToARequest.watch : Watch respondsToARequest where
  read := observe fun m => each [setup, release, modify, indication] (fun p => (m.sending p.response).map fun _ => ⟨p.response, (m.was.pending p).isSome⟩) ++
    (contextProcedures ++ mobilityProcedures).flatMap fun (request, ok, failed) => each (ok :: failed.toList) fun r => (m.sending r).map fun _ => ⟨r, (m.was.waiting request (ok :: failed.toList)).isSome⟩

/-- The PDU sessions that a message is about, and those established for the UE.
From: 38.413 8.2.2.1, 38.413 8.2.3.1 -/
structure SessionsNamed where
  message : String
  listed : List Nat
  established : List Nat
deriving DecidableEq

/-- Release, modification, notification and modification indication are about PDU sessions that are already established. -/
abbrev concernsEstablishedSessions : Rule SessionsNamed where
  sources := [⟨"38.413", "8.2.2.1"⟩, ⟨"38.413", "8.2.3.1"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.5.1"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["PDU SESSION RESOURCE RELEASE COMMAND", "PDU SESSION RESOURCE MODIFY REQUEST", "PDU SESSION RESOURCE NOTIFY", "PDU SESSION RESOURCE MODIFY INDICATION"]
  demands x := ∀ s ∈ x.listed, s ∈ x.established
  respected := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", [5], [5, 6]⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", [5, 7], [5, 6]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def concernsEstablishedSessions.watch : Watch concernsEstablishedSessions where
  read := observe fun m => each [release, modify, notify, indication] fun p => (m.sending p.request).map fun s =>
    ⟨p.request, s.message.sessionsIn p.list ++ (if p.failedList == notify.failedList then s.message.sessionsIn p.failedList else []), m.was.sessions.toList.filterMap fun (i, v) => if v.established then some i else none⟩

/-- A request, once its receiver has had the time that it needs: whether its response came.
From: 38.413 8.1 -/
structure RequestSettled where
  request : String
  answered : Bool
deriving DecidableEq

/-- The request is answered: its receiver reports the result in a response of the procedure, for the UE context and the mobility of the UE the one that says that it succeeded or the one that says that it did not. -/
abbrev answersTheRequest : Rule RequestSettled where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩,
    ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.11.3"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.3.13.3"⟩,
    ⟨"38.413", "8.1"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.4.5.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.request ∈ ["PDU SESSION RESOURCE SETUP REQUEST", "PDU SESSION RESOURCE RELEASE COMMAND", "PDU SESSION RESOURCE MODIFY REQUEST", "PDU SESSION RESOURCE MODIFY INDICATION", "INITIAL CONTEXT SETUP REQUEST",
    "UE CONTEXT RELEASE COMMAND", "UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT SUSPEND REQUEST", "UE CONTEXT RESUME REQUEST", "MT COMMUNICATION HANDLING REQUEST", "HANDOVER REQUIRED", "HANDOVER REQUEST", "PATH SWITCH REQUEST", "HANDOVER CANCEL"]
  demands x := x.answered = true
  respected := ⟨"PDU SESSION RESOURCE SETUP REQUEST", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- A handover preparation that the source cancels before its response is not judged: the HANDOVER CANCEL is what is answered. -/
def answersTheRequest.watch : Watch answersTheRequest where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [setup, release, modify, indication] (fun p => ((m.was.sent p.request).filter (·.target == n)).map fun _ => ⟨p.request, (m.was.pending p).isNone⟩) ++
        each (contextProcedures ++ mobilityProcedures) fun (request, ok, failed) => ((m.was.sent request).filter fun q => q.target == n && !(request == handoverRequired && q.number < m.was.sentAt handoverCancel)).map fun _ => ⟨request, (m.was.waiting request (ok :: failed.toList)).isNone⟩
    | none => []

end FiveG.Ngap
