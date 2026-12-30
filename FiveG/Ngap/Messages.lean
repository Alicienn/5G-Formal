import FiveG.Ngap.InterfaceTables

/-! The messages of NGAP: the tables of PDU session management, of UE context management, of UE mobility management and of the transport of NAS messages (38.413 9.2.1, 9.2.2, 9.2.3, 9.2.5), and for all of them who sends what, and what a message is made of. -/
namespace FiveG.Ngap

/-! ## The tables of 9.2.1, 9.2.2, 9.2.3 and 9.2.5 -/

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

def messageTables : List MessageTable := [setupRequestTable, setupResponseTable, releaseCommandTable, releaseResponseTable, modifyRequestTable, modifyResponseTable, notifyTable, modifyIndicationTable, modifyConfirmTable,
  contextSetupRequestTable, contextSetupResponseTable, contextSetupFailureTable, contextReleaseRequestTable, contextReleaseCommandTable, contextReleaseCompleteTable, contextModificationRequestTable, contextModificationResponseTable, contextModificationFailureTable,
  inactiveTransitionReportTable, connectionEstablishmentTable, amfCpRelocationTable, ranCpRelocationTable, retrieveUeInformationTable, ueInformationTransferTable, contextSuspendRequestTable, contextSuspendResponseTable, contextSuspendFailureTable,
  contextResumeRequestTable, contextResumeResponseTable, contextResumeFailureTable, mtHandlingRequestTable, mtHandlingResponseTable, mtHandlingFailureTable, ranPagingRequestTable,
  handoverRequiredTable, handoverCommandTable, handoverPreparationFailureTable, handoverRequestTable, handoverRequestAcknowledgeTable, handoverFailureTable, handoverNotifyTable, pathSwitchRequestTable, pathSwitchAcknowledgeTable, pathSwitchFailureTable,
  handoverCancelTable, handoverCancelAcknowledgeTable, uplinkStatusTable, downlinkStatusTable, handoverSuccessTable, uplinkEarlyStatusTable, downlinkEarlyStatusTable, initialUeTable, downlinkNasTable, uplinkNasTable, nonDeliveryTable, rerouteTable] ++ interfaceTables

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
  ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.4"⟩, ⟨"38.413", "9.2.5.5"⟩,
  ⟨"38.413", "9.2.4.1"⟩, ⟨"38.413", "9.2.4.2"⟩, ⟨"38.413", "9.2.6.1"⟩, ⟨"38.413", "9.2.6.2"⟩, ⟨"38.413", "9.2.6.3"⟩, ⟨"38.413", "9.2.6.4"⟩, ⟨"38.413", "9.2.6.5"⟩, ⟨"38.413", "9.2.6.6"⟩, ⟨"38.413", "9.2.6.7"⟩,
  ⟨"38.413", "9.2.6.8"⟩, ⟨"38.413", "9.2.6.9"⟩, ⟨"38.413", "9.2.6.10"⟩, ⟨"38.413", "9.2.6.11"⟩, ⟨"38.413", "9.2.6.12"⟩, ⟨"38.413", "9.2.6.13"⟩, ⟨"38.413", "9.2.6.14"⟩, ⟨"38.413", "9.2.6.15"⟩, ⟨"38.413", "9.2.6.16"⟩,
  ⟨"38.413", "9.2.6.17"⟩, ⟨"38.413", "9.2.6.18"⟩, ⟨"38.413", "9.2.7.1"⟩, ⟨"38.413", "9.2.7.2"⟩, ⟨"38.413", "9.2.8.1"⟩, ⟨"38.413", "9.2.8.2"⟩, ⟨"38.413", "9.2.8.3"⟩, ⟨"38.413", "9.2.8.4"⟩, ⟨"38.413", "9.2.8.5"⟩,
  ⟨"38.413", "9.2.8.6"⟩, ⟨"38.413", "9.2.9.1"⟩, ⟨"38.413", "9.2.9.2"⟩, ⟨"38.413", "9.2.9.3"⟩, ⟨"38.413", "9.2.9.4"⟩, ⟨"38.413", "9.2.10.1"⟩, ⟨"38.413", "9.2.10.2"⟩, ⟨"38.413", "9.2.10.3"⟩, ⟨"38.413", "9.2.10.4"⟩,
  ⟨"38.413", "9.2.11.1"⟩, ⟨"38.413", "9.2.11.2"⟩, ⟨"38.413", "9.2.11.3"⟩, ⟨"38.413", "9.2.12.1"⟩, ⟨"38.413", "9.2.13.1"⟩, ⟨"38.413", "9.2.13.2"⟩, ⟨"38.413", "9.2.13.3"⟩, ⟨"38.413", "9.2.13.4"⟩, ⟨"38.413", "9.2.13.5"⟩,
  ⟨"38.413", "9.2.14.1"⟩, ⟨"38.413", "9.2.15.1"⟩, ⟨"38.413", "9.2.15.2"⟩, ⟨"38.413", "9.2.16.1"⟩, ⟨"38.413", "9.2.16.2"⟩, ⟨"38.413", "9.2.16.3"⟩, ⟨"38.413", "9.2.16.4"⟩, ⟨"38.413", "9.2.16.5"⟩, ⟨"38.413", "9.2.16.6"⟩,
  ⟨"38.413", "9.2.16.7"⟩, ⟨"38.413", "9.2.16.8"⟩, ⟨"38.413", "9.2.16.9"⟩, ⟨"38.413", "9.2.16.10"⟩, ⟨"38.413", "9.2.16.11"⟩, ⟨"38.413", "9.2.16.12"⟩, ⟨"38.413", "9.2.17.1"⟩, ⟨"38.413", "9.2.17.2"⟩, ⟨"38.413", "9.2.17.3"⟩,
  ⟨"38.413", "9.2.17.4"⟩, ⟨"38.413", "9.2.17.5"⟩, ⟨"38.413", "9.2.17.6"⟩, ⟨"38.413", "9.2.17.7"⟩, ⟨"38.413", "9.2.17.8"⟩, ⟨"38.413", "9.2.17.9"⟩, ⟨"38.413", "9.2.17.10"⟩, ⟨"38.413", "9.2.17.11"⟩, ⟨"38.413", "9.2.17.12"⟩,
  ⟨"38.413", "9.2.17.13"⟩, ⟨"38.413", "9.2.18.1"⟩, ⟨"38.413", "9.2.18.2"⟩, ⟨"38.413", "9.2.18.3"⟩, ⟨"38.413", "9.2.18.4"⟩,
  ⟨"38.413", "9.2.19.1"⟩, ⟨"38.413", "9.2.19.2"⟩, ⟨"38.413", "9.2.19.3"⟩, ⟨"38.413", "9.2.19.4"⟩, ⟨"38.413", "9.2.19.5"⟩, ⟨"38.413", "9.2.19.6"⟩, ⟨"38.413", "9.2.19.7"⟩, ⟨"38.413", "9.2.19.8"⟩, ⟨"38.413", "9.2.19.9"⟩, ⟨"38.413", "9.2.19.10"⟩]

/-- The messages that pass between an NG-RAN node and the AIOTF, for A-IoT, as they do between an NG-RAN node and the AMF; the messages of A-IoT pass between the NG-RAN node and the A-IoT CN node, the AIOTF or the AMF. -/
def alsoWithAiotf : List String := ["NG SETUP REQUEST", "NG SETUP RESPONSE", "NG SETUP FAILURE", "RAN CONFIGURATION UPDATE", "RAN CONFIGURATION UPDATE ACKNOWLEDGE", "RAN CONFIGURATION UPDATE FAILURE", "NG RESET", "NG RESET ACKNOWLEDGE", "ERROR INDICATION"] ++ aiotTables.map (·.name)
/-- Who can send this message to whom. -/
def MessageTable.directions (t : MessageTable) : List (String × String) :=
  let ways := (t.source, t.target) :: if sentByBoth.contains t.name then [(t.target, t.source)] else []
  let aiotf (x : String) := if x == "AMF" then "AIOTF" else x
  ways ++ if alsoWithAiotf.contains t.name then ways.map fun (a, b) => (aiotf a, aiotf b) else []

/-- Each message goes in its direction: a node of the kind that initiates the procedure, or responds, sends it to a node of the other kind. NG RESET, its acknowledgement and ERROR INDICATION go both ways. NG Setup, RAN Configuration Update, NG Reset and Error Indication are also executed between an NG-RAN node that supports A-IoT and the AIOTF. The messages of A-IoT go between the NG-RAN node and the A-IoT CN node, which is the AIOTF or the AMF. -/
abbrev sentInItsDirection : Rule Passage where
  sources := allMessageClauses ++ [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.5.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.3.7.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.3.9.2"⟩, ⟨"38.413", "8.3.10.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.3.14.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.11.3"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.13.3"⟩,
    ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.3.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.4.5.2"⟩, ⟨"38.413", "8.4.6.2"⟩, ⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.4.8.2"⟩, ⟨"38.413", "8.4.9.2"⟩, ⟨"38.413", "8.4.10.2"⟩,
    ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.6.3.2"⟩, ⟨"38.413", "8.6.4.2"⟩, ⟨"38.413", "8.6.5.2"⟩, ⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.2.1"⟩, ⟨"38.413", "8.7.4.1"⟩, ⟨"38.413", "8.7.5.1"⟩, ⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.5.2.2"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.1.3"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.2.3"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.3.3"⟩, ⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩, ⟨"38.413", "8.7.5.2"⟩, ⟨"38.413", "8.7.6.2"⟩, ⟨"38.413", "8.7.7.2"⟩, ⟨"38.413", "8.7.8.2"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.7.9.3"⟩, ⟨"38.413", "8.8.1.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.2.2"⟩, ⟨"38.413", "8.9.3.2"⟩, ⟨"38.413", "8.9.4.2"⟩, ⟨"38.413", "8.10.2.1"⟩, ⟨"38.413", "8.10.2.2"⟩, ⟨"38.413", "8.10.2.3"⟩, ⟨"38.413", "8.10.2.4"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.11.2.2"⟩, ⟨"38.413", "8.11.3.2"⟩, ⟨"38.413", "8.11.4.2"⟩, ⟨"38.413", "8.12.1.2"⟩, ⟨"38.413", "8.12.2.2"⟩, ⟨"38.413", "8.12.3.2"⟩, ⟨"38.413", "8.13.1.2"⟩, ⟨"38.413", "8.14.1.2"⟩, ⟨"38.413", "8.14.2.2"⟩, ⟨"38.413", "8.14.3.2"⟩, ⟨"38.413", "8.15.1.2"⟩, ⟨"38.413", "8.16.1.2"⟩, ⟨"38.413", "8.16.2.2"⟩, ⟨"38.413", "8.17.1.2"⟩, ⟨"38.413", "8.17.1.3"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.17.2.3"⟩, ⟨"38.413", "8.17.3.2"⟩, ⟨"38.413", "8.17.4.2"⟩, ⟨"38.413", "8.17.5.2"⟩, ⟨"38.413", "8.17.5.3"⟩, ⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.1.3"⟩, ⟨"38.413", "8.18.2.2"⟩, ⟨"38.413", "8.18.3.2"⟩, ⟨"38.413", "8.18.3.3"⟩, ⟨"38.413", "8.18.4.2"⟩, ⟨"38.413", "8.18.5.2"⟩, ⟨"38.413", "8.18.5.3"⟩, ⟨"38.413", "8.19.1.2"⟩, ⟨"38.413", "8.19.1.3"⟩, ⟨"38.413", "8.19.2.2"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.1.3"⟩, ⟨"38.413", "8.20.2.2"⟩, ⟨"38.413", "8.20.3.2"⟩, ⟨"38.413", "8.20.3.3"⟩, ⟨"38.413", "8.20.4.2"⟩, ⟨"38.413", "8.20.5.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.message
  demands x := ∀ t ∈ messageTables, t.name = x.message → (x.source, x.target) ∈ t.directions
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
  sources := allMessageClauses ++ [⟨"38.413", "9.1.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.mandatory = true → r.isIn x.ies = true
  respected := simpleRelease
  broken := { simpleRelease with ies := [num "AMF UE NGAP ID" 70, list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release"]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hasMandatoryIes.watch : Watch hasMandatoryIes where read := observe messageSent

/-- How many items this list has, in each place where it is. -/
def IeRow.sizes (r : IeRow) (l : List Ie) : List Nat := (places r.path.dropLast l).filterMap fun k => (get k r.name).map (·.parts.length)
/-- The least number of items: the range of a list starts at 1, but for one, that starts at 0. -/
def leastItems (list : String) : Nat := if list = "Emergency Area ID List for Restart" then 0 else 1

/-- Each IE of the table comes at most once, in the message or in an item, and a list that is there has as many items as its range allows: 1 to 256 for a list of PDU sessions, and for the others up to the number of `mostItems`. -/
abbrev listsWithinRange : Rule Message where
  sources := allMessageClauses ++ [⟨"38.413", "9.1.3"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.times x.ies ≤ 1 ∧ (r.isList = true → ∀ n ∈ r.sizes x.ies, leastItems r.name ≤ n ∧ n ≤ (mostItems.lookup r.name).getD 256)
  respected := simpleRelease
  broken := { simpleRelease with ies := ids ++ [list release.list []] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsWithinRange.watch : Watch listsWithinRange where read := observe messageSent

/-- Where the message gives the criticality of an IE, it is the Assigned Criticality of the table. -/
abbrev criticalityAsAssigned : Rule Message where
  sources := allMessageClauses ++ [⟨"38.413", "9.1.2"⟩, ⟨"38.413", "9.1.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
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
  ("HANDOVER REQUEST", ["No PDU Session Indication"], ["true"]), ("HANDOVER REQUEST ACKNOWLEDGE", ["eRedCap Indication"], ["true"]), ("HANDOVER NOTIFY", ["Notify Source NG-RAN Node"], ["NotifySource"]), ("PATH SWITCH REQUEST", ["eRedCap Indication"], ["true"]),
  ("PAGING", ["Paging Cause"], ["voice"]), ("PAGING", ["LP-WUS Disable Indication"], ["true"]), ("NG SETUP RESPONSE", ["Served GUAMI List", "GUAMI Type"], ["native", "mapped"]),
  ("NG SETUP RESPONSE", ["PLMN Support List", "Onboarding Support"], ["true"]), ("NG SETUP RESPONSE", ["IAB Supported"], ["true"]), ("NG SETUP RESPONSE", ["Mobile IAB Supported"], ["true"]),
  ("AMF CONFIGURATION UPDATE", ["Served GUAMI List", "GUAMI Type"], ["native", "mapped"]), ("AMF CONFIGURATION UPDATE", ["PLMN Support List", "Onboarding Support"], ["true"]),
  ("AMF STATUS INDICATION", ["Unavailable GUAMI List", "Timer Approach for GUAMI Removal"], ["apply timer"]), ("NG RESET", ["NG interface", "Reset All"], ["Reset all"]),
  ("CELL TRAFFIC TRACE", ["Privacy Indicator"], ["Immediate MDT", "Logged MDT"]), ("LOCATION REPORTING FAILURE INDICATION", ["Aerial UE Flight Information Ongoing Reporting Failed"], ["true"]),
  ("UE RADIO CAPABILITY INFO INDICATION", ["XR Device with 2Rx"], ["true"]), ("SECONDARY RAT DATA USAGE REPORT", ["Handover Flag"], ["handover_preparation"]),
  ("TIMING SYNCHRONISATION STATUS REQUEST", ["RAN TSS Request Type"], ["start", "stop"])]

abbrev enumeratedValues : Rule Message where
  sources := [⟨"38.413", "9.2.2.22"⟩, ⟨"38.413", "9.2.2.25"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.7"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.4.1"⟩, ⟨"38.413", "9.2.6.2"⟩, ⟨"38.413", "9.2.6.7"⟩, ⟨"38.413", "9.2.6.10"⟩, ⟨"38.413", "9.2.6.11"⟩, ⟨"38.413", "9.2.10.4"⟩, ⟨"38.413", "9.2.11.2"⟩, ⟨"38.413", "9.2.13.1"⟩, ⟨"38.413", "9.2.14.1"⟩, ⟨"38.413", "9.2.18.1"⟩]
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
    ⟨pathSwitch.request, "PDU Session Resource Failed to Setup List", "Path Switch Request Setup Failed Transfer", "Path Switch Request Setup Failed Transfer"⟩, ⟨pathSwitchFailure, pathSwitch.failedList, pathSwitch.failedTransfer, pathSwitch.failedTransfer⟩] ++
  [⟨"UPLINK RAN CONFIGURATION TRANSFER", "", "EN-DC SON Configuration Transfer", "EN-DC SON Configuration Transfer"⟩,
    ⟨"DOWNLINK RAN CONFIGURATION TRANSFER", "", "EN-DC SON Configuration Transfer", "EN-DC SON Configuration Transfer"⟩,
    ⟨"SECONDARY RAT DATA USAGE REPORT", "PDU Session Resource Secondary RAT Usage List", "Secondary RAT Data Usage Report Transfer", "Secondary RAT Data Usage Report Transfer"⟩,
    ⟨"BROADCAST SESSION SETUP REQUEST", "", "MBS Session Setup Request Transfer", "MBS Session Setup or Modification Request Transfer"⟩,
    ⟨"BROADCAST SESSION SETUP RESPONSE", "", "MBS Session Setup Response Transfer", "MBS Session Setup or Modification Response Transfer"⟩,
    ⟨"BROADCAST SESSION SETUP FAILURE", "", "MBS Session Setup Failure Transfer", "MBS Session Setup or Modification Failure Transfer"⟩,
    ⟨"BROADCAST SESSION MODIFICATION REQUEST", "", "MBS Session Modification Request Transfer", "MBS Session Setup or Modification Request Transfer"⟩,
    ⟨"BROADCAST SESSION MODIFICATION RESPONSE", "", "MBS Session Modification Response Transfer", "MBS Session Setup or Modification Response Transfer"⟩,
    ⟨"BROADCAST SESSION MODIFICATION FAILURE", "", "MBS Session Modification Failure Transfer", "MBS Session Setup or Modification Failure Transfer"⟩,
    ⟨"BROADCAST SESSION RELEASE RESPONSE", "", "MBS Session Release Response Transfer", "MBS Session Release Response Transfer"⟩,
    ⟨"BROADCAST SESSION TRANSPORT REQUEST", "", "Broadcast Transport Request Transfer", "Broadcast Transport Request Transfer"⟩,
    ⟨"BROADCAST SESSION TRANSPORT RESPONSE", "", "Broadcast Transport Response Transfer", "Broadcast Transport Response Transfer"⟩,
    ⟨"BROADCAST SESSION TRANSPORT FAILURE", "", "Broadcast Transport Failure Transfer", "Broadcast Transport Failure Transfer"⟩,
    ⟨"DISTRIBUTION SETUP REQUEST", "", "MBS Distribution Setup Request Transfer", "MBS Distribution Setup Request Transfer"⟩,
    ⟨"DISTRIBUTION SETUP RESPONSE", "", "MBS Distribution Setup Response Transfer", "MBS Distribution Setup Response Transfer"⟩,
    ⟨"DISTRIBUTION SETUP FAILURE", "", "MBS Distribution Setup Unsuccessful Transfer", "MBS Distribution Setup Unsuccessful Transfer"⟩,
    ⟨"DISTRIBUTION RELEASE REQUEST", "", "MBS Distribution Release Request Transfer", "MBS Distribution Release Request Transfer"⟩,
    ⟨"MULTICAST SESSION ACTIVATION REQUEST", "", "Multicast Session Activation Request Transfer", "Multicast Session Activation Request Transfer"⟩,
    ⟨"MULTICAST SESSION DEACTIVATION REQUEST", "", "Multicast Session Deactivation Request Transfer", "Multicast Session Deactivation Request Transfer"⟩,
    ⟨"MULTICAST SESSION UPDATE REQUEST", "", "Multicast Session Update Request Transfer", "Multicast Session Update Request Transfer"⟩] ++
  ([("INVENTORY REQUEST", "Inventory Request Transfer"), ("INVENTORY RESPONSE", "Inventory Response Transfer"), ("INVENTORY FAILURE", "Inventory Failure Transfer"), ("INVENTORY REPORT", "Inventory Report Transfer"),
    ("COMMAND REQUEST", "Command Request Transfer"), ("COMMAND RESPONSE", "Command Response Transfer"), ("COMMAND FAILURE", "Command Failure Transfer"),
    ("AIOT SESSION RELEASE COMMAND", "AIOT Session Release Command Transfer"), ("AIOT SESSION RELEASE COMPLETE", "AIOT Session Release Complete Transfer"),
    ("AIOT SESSION RELEASE REQUEST", "AIOT Session Release Request Transfer")].map fun (m, t) => ⟨m, "", t, t⟩)

/-- The IE holds what it has to contain: the IEs of the one with the same name, or one with that name. Octets that cannot be read as this are written `raw`. -/
def Ie.contains (i : Ie) (what : String) : Bool := i.value == .none_ && (i.name == what || i.parts.map (·.name) == [what])
def ContainerRow.found (r : ContainerRow) (m : Message) : List Ie := if m.name == r.message then follow none none [r.name] m.ies ++ (itemsIn m.ies r.list).flatMap (·.filter (·.name == r.name)) else []

/-- Each OCTET STRING contains the IE or the message that the table says. -/
abbrev containersHoldTheirContent : Rule Message where
  sources := [⟨"38.413", "9.2.1.1"⟩, ⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩, ⟨"38.413", "9.2.1.9"⟩,
    ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.2"⟩, ⟨"38.413", "9.2.2.3"⟩, ⟨"38.413", "9.2.2.6"⟩, ⟨"38.413", "9.2.2.16"⟩, ⟨"38.413", "9.2.2.19"⟩, ⟨"38.413", "9.2.2.20"⟩, ⟨"38.413", "9.2.3.1"⟩, ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.5"⟩, ⟨"38.413", "9.2.7.1"⟩, ⟨"38.413", "9.2.7.2"⟩, ⟨"38.413", "9.2.14.1"⟩, ⟨"38.413", "9.2.16.1"⟩, ⟨"38.413", "9.2.16.2"⟩, ⟨"38.413", "9.2.16.3"⟩, ⟨"38.413", "9.2.16.4"⟩, ⟨"38.413", "9.2.16.5"⟩, ⟨"38.413", "9.2.16.6"⟩, ⟨"38.413", "9.2.16.8"⟩, ⟨"38.413", "9.2.16.10"⟩, ⟨"38.413", "9.2.16.11"⟩, ⟨"38.413", "9.2.16.12"⟩, ⟨"38.413", "9.2.17.1"⟩, ⟨"38.413", "9.2.17.2"⟩, ⟨"38.413", "9.2.17.3"⟩, ⟨"38.413", "9.2.17.4"⟩, ⟨"38.413", "9.2.17.6"⟩, ⟨"38.413", "9.2.17.9"⟩, ⟨"38.413", "9.2.17.11"⟩, ⟨"38.413", "9.2.19.1"⟩, ⟨"38.413", "9.2.19.2"⟩, ⟨"38.413", "9.2.19.3"⟩, ⟨"38.413", "9.2.19.4"⟩, ⟨"38.413", "9.2.19.5"⟩, ⟨"38.413", "9.2.19.6"⟩, ⟨"38.413", "9.2.19.7"⟩, ⟨"38.413", "9.2.19.8"⟩, ⟨"38.413", "9.2.19.9"⟩, ⟨"38.413", "9.2.19.10"⟩]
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
the S-NSSAIs permitted, or partially permitted, by the network, those requested by the UE, the AMF UE NGAP ID assigned by the AMF, the source AMF, and the QoS information of a wireline access subscription;
the GUAMIs configured to be unavailable at the AMF; the TAs that the NG-RAN node supports, with their S-NSSAIs, and the S-NSSAIs that the AMF supports for each PLMN or SNPN; the support of IAB, and of mobile IAB; the NG-RAN Trace ID of the Trace Activation IE; the request to which a location report refers; a 2Rx XR UE;
whether the radio capability of the UE is compatible with the network configuration for IMS voice; the radio capability mapped to the UE Radio Capability ID of the request; a report due to a handover; the TSCTSF. -/
def indicationRows : List (String × List String) := [
  ("INITIAL UE MESSAGE", ["Selected PLMN Identity", "Selected NID", "IAB Node Indication", "Authenticated Indication", "Mobile IAB Node Indication", "Partially Allowed NSSAI", "Requested NSSAI"]),
  ("INITIAL CONTEXT SETUP REQUEST", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2", "RG Level Wireline Access Characteristics"]), ("UE CONTEXT MODIFICATION REQUEST", ["RG Level Wireline Access Characteristics"]),
  ("CONNECTION ESTABLISHMENT INDICATION", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("AMF CP RELOCATION INDICATION", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("UE INFORMATION TRANSFER", ["Allowed NSSAI", "Partially Allowed NSSAI"]),
  ("DOWNLINK NAS TRANSPORT", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("REROUTE NAS REQUEST", ["Partially Allowed NSSAI"]),
  ("HANDOVER REQUEST", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"]), ("PATH SWITCH REQUEST ACKNOWLEDGE", ["Allowed NSSAI", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"]), ("PATH SWITCH REQUEST", ["Source AMF GUAMI"]),
  ("AMF STATUS INDICATION", ["Unavailable GUAMI List"]), ("NG SETUP REQUEST", ["Supported TA List"]), ("RAN CONFIGURATION UPDATE", ["Supported TA List"]),
  ("NG SETUP RESPONSE", ["PLMN Support List", "IAB Supported", "Mobile IAB Supported"]), ("AMF CONFIGURATION UPDATE", ["PLMN Support List"]), ("TRACE FAILURE INDICATION", ["NG-RAN Trace ID"]),
  ("DEACTIVATE TRACE", ["NG-RAN Trace ID"]), ("CELL TRAFFIC TRACE", ["NG-RAN Trace ID"]), ("LOCATION REPORT", ["Location Reporting Request Type"]), ("UE RADIO CAPABILITY INFO INDICATION", ["XR Device with 2Rx"]),
  ("UE RADIO CAPABILITY CHECK RESPONSE", ["IMS Voice Support Indicator"]), ("UE RADIO CAPABILITY ID MAPPING RESPONSE", ["UE Radio Capability"]), ("SECONDARY RAT DATA USAGE REPORT", ["Handover Flag"]),
  ("TIMING SYNCHRONISATION STATUS REQUEST", ["Routing ID"]), ("TIMING SYNCHRONISATION STATUS RESPONSE", ["Routing ID"]), ("TIMING SYNCHRONISATION STATUS FAILURE", ["Routing ID"]),
  ("TIMING SYNCHRONISATION STATUS REPORT", ["Routing ID"])]

abbrev indicationsAreTrue : Rule Indicated where
  sources := [⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "9.2.2.11"⟩, ⟨"38.413", "9.2.2.12"⟩, ⟨"38.413", "9.2.2.15"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.8"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.5"⟩, ⟨"38.413", "8.14.2.2"⟩, ⟨"38.413", "8.14.3.2"⟩, ⟨"38.413", "8.15.1.2"⟩, ⟨"38.413", "8.19.1.2"⟩, ⟨"38.413", "8.19.2.2"⟩, ⟨"38.413", "9.2.6.1"⟩, ⟨"38.413", "9.2.6.2"⟩, ⟨"38.413", "9.2.6.4"⟩, ⟨"38.413", "9.2.6.7"⟩, ⟨"38.413", "9.2.6.10"⟩, ⟨"38.413", "9.2.10.2"⟩, ⟨"38.413", "9.2.10.3"⟩, ⟨"38.413", "9.2.10.4"⟩, ⟨"38.413", "9.2.11.3"⟩, ⟨"38.413", "9.2.13.1"⟩, ⟨"38.413", "9.2.13.3"⟩, ⟨"38.413", "9.2.13.5"⟩, ⟨"38.413", "9.2.14.1"⟩, ⟨"38.413", "9.2.18.1"⟩, ⟨"38.413", "9.2.18.2"⟩, ⟨"38.413", "9.2.18.3"⟩, ⟨"38.413", "9.2.18.4"⟩]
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

/-- Those of NRPPa transport, trace, location reporting, UE TNLA binding, UE radio capability and data usage. -/
def connectionMessages : List String := ["DOWNLINK UE ASSOCIATED NRPPA TRANSPORT", "UPLINK UE ASSOCIATED NRPPA TRANSPORT", "TRACE START", "TRACE FAILURE INDICATION", "DEACTIVATE TRACE", "CELL TRAFFIC TRACE", "LOCATION REPORTING CONTROL",
  "LOCATION REPORTING FAILURE INDICATION", "LOCATION REPORT", "UE TNLA BINDING RELEASE REQUEST", "UE RADIO CAPABILITY INFO INDICATION", "UE RADIO CAPABILITY CHECK REQUEST", "UE RADIO CAPABILITY CHECK RESPONSE",
  "SECONDARY RAT DATA USAGE REPORT"]

/-- The procedures for PDU sessions, for the UE context and for the mobility of the UE, and those of `connectionMessages`, use UE-associated signalling: their messages have the two identifiers of the connection of the UE. A New AMF UE NGAP ID counts from the UE CONTEXT MODIFICATION REQUEST on;
the UE CONTEXT MODIFICATION FAILURE that answers it may have the one before. -/
abbrev usesUeAssociatedSignalling : Rule Identification where
  sources := [⟨"38.413", "8.2.1.1"⟩, ⟨"38.413", "8.2.2.1"⟩, ⟨"38.413", "8.2.3.1"⟩, ⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.5.1"⟩,
    ⟨"38.413", "8.3.1.1"⟩, ⟨"38.413", "8.3.2.1"⟩, ⟨"38.413", "8.3.3.1"⟩, ⟨"38.413", "8.3.4.1"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.5.1"⟩, ⟨"38.413", "8.3.6.1"⟩, ⟨"38.413", "8.3.7.1"⟩, ⟨"38.413", "8.3.11.1"⟩, ⟨"38.413", "8.3.12.1"⟩, ⟨"38.413", "8.3.13.1"⟩, ⟨"38.413", "8.3.14.1"⟩,
    ⟨"38.413", "8.4.1.1"⟩, ⟨"38.413", "8.4.3.1"⟩, ⟨"38.413", "8.4.5.1"⟩, ⟨"38.413", "8.4.6.1"⟩, ⟨"38.413", "8.4.7.1"⟩, ⟨"38.413", "8.4.8.1"⟩, ⟨"38.413", "8.4.9.1"⟩, ⟨"38.413", "8.4.10.1"⟩, ⟨"38.413", "8.10.1"⟩, ⟨"38.413", "8.11.1.1"⟩, ⟨"38.413", "8.11.2.1"⟩, ⟨"38.413", "8.11.3.1"⟩, ⟨"38.413", "8.11.4.1"⟩, ⟨"38.413", "8.12.1.1"⟩, ⟨"38.413", "8.12.2.1"⟩, ⟨"38.413", "8.12.3.1"⟩, ⟨"38.413", "8.13.1.1"⟩, ⟨"38.413", "8.14.1.1"⟩, ⟨"38.413", "8.14.2.1"⟩, ⟨"38.413", "8.15.1.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ sessionMessages ∨ x.message ∈ contextMessages ∨ x.message ∈ mobilityMessages ∨ x.message ∈ connectionMessages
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
    ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.3"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.6"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "9.2.3.12"⟩, ⟨"38.413", "9.2.6.2"⟩, ⟨"38.413", "9.2.6.3"⟩, ⟨"38.413", "9.2.6.5"⟩, ⟨"38.413", "9.2.6.6"⟩, ⟨"38.413", "9.2.6.8"⟩, ⟨"38.413", "9.2.6.9"⟩, ⟨"38.413", "9.2.6.12"⟩, ⟨"38.413", "9.2.6.17"⟩, ⟨"38.413", "9.2.6.18"⟩, ⟨"38.413", "9.2.8.2"⟩, ⟨"38.413", "9.2.8.4"⟩, ⟨"38.413", "9.2.13.3"⟩, ⟨"38.413", "9.2.13.5"⟩, ⟨"38.413", "9.2.16.2"⟩, ⟨"38.413", "9.2.16.3"⟩, ⟨"38.413", "9.2.16.5"⟩, ⟨"38.413", "9.2.16.6"⟩, ⟨"38.413", "9.2.16.8"⟩, ⟨"38.413", "9.2.16.11"⟩, ⟨"38.413", "9.2.16.12"⟩, ⟨"38.413", "9.2.17.2"⟩, ⟨"38.413", "9.2.17.3"⟩, ⟨"38.413", "9.2.17.5"⟩, ⟨"38.413", "9.2.17.7"⟩, ⟨"38.413", "9.2.17.8"⟩, ⟨"38.413", "9.2.17.10"⟩, ⟨"38.413", "9.2.17.12"⟩, ⟨"38.413", "9.2.17.13"⟩, ⟨"38.413", "9.2.18.2"⟩, ⟨"38.413", "9.2.18.3"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.1.3"⟩, ⟨"38.413", "8.20.3.2"⟩, ⟨"38.413", "8.20.3.3"⟩, ⟨"38.413", "8.20.4.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.message ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE RELEASE RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM", "INITIAL CONTEXT SETUP RESPONSE", "INITIAL CONTEXT SETUP FAILURE",
    "UE CONTEXT RELEASE COMPLETE", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", "UE CONTEXT SUSPEND RESPONSE", "UE CONTEXT SUSPEND FAILURE", "UE CONTEXT RESUME RESPONSE", "UE CONTEXT RESUME FAILURE",
    "MT COMMUNICATION HANDLING RESPONSE", "MT COMMUNICATION HANDLING FAILURE", "HANDOVER COMMAND", "HANDOVER PREPARATION FAILURE", "HANDOVER REQUEST ACKNOWLEDGE", "HANDOVER FAILURE", "PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE", "HANDOVER CANCEL ACKNOWLEDGE",
    "NG SETUP RESPONSE", "NG SETUP FAILURE", "RAN CONFIGURATION UPDATE ACKNOWLEDGE", "RAN CONFIGURATION UPDATE FAILURE", "AMF CONFIGURATION UPDATE ACKNOWLEDGE", "AMF CONFIGURATION UPDATE FAILURE", "NG RESET ACKNOWLEDGE",
    "NG REMOVAL RESPONSE", "NG REMOVAL FAILURE", "WRITE-REPLACE WARNING RESPONSE", "PWS CANCEL RESPONSE", "UE RADIO CAPABILITY CHECK RESPONSE", "UE RADIO CAPABILITY ID MAPPING RESPONSE", "BROADCAST SESSION SETUP RESPONSE",
    "BROADCAST SESSION SETUP FAILURE", "BROADCAST SESSION MODIFICATION RESPONSE", "BROADCAST SESSION MODIFICATION FAILURE", "BROADCAST SESSION RELEASE RESPONSE", "BROADCAST SESSION TRANSPORT RESPONSE",
    "BROADCAST SESSION TRANSPORT FAILURE", "DISTRIBUTION SETUP RESPONSE", "DISTRIBUTION SETUP FAILURE", "DISTRIBUTION RELEASE RESPONSE", "MULTICAST SESSION ACTIVATION RESPONSE", "MULTICAST SESSION ACTIVATION FAILURE",
    "MULTICAST SESSION DEACTIVATION RESPONSE", "MULTICAST SESSION UPDATE RESPONSE", "MULTICAST SESSION UPDATE FAILURE", "TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE",
    "INVENTORY RESPONSE", "INVENTORY FAILURE", "COMMAND RESPONSE", "COMMAND FAILURE", "AIOT SESSION RELEASE COMPLETE"]
  demands x := x.waiting = true
  respected := ⟨"PDU SESSION RESOURCE SETUP RESPONSE", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY CONFIRM", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def respondsToARequest.watch : Watch respondsToARequest where
  read := observe fun m => each [setup, release, modify, indication] (fun p => (m.sending p.response).map fun _ => ⟨p.response, (m.was.pending p).isSome⟩) ++
    answeredProcedures.flatMap fun (request, ok, failed) => each (ok :: failed.toList) fun r => (m.sending r).map fun _ => ⟨r, (m.was.waiting request (ok :: failed.toList)).isSome⟩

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

/-- The request is answered: its receiver reports the result in a response of the procedure, for the procedures that have two, the one that says that it succeeded or the one that says that it did not. This holds for every Class 1 procedure of 38.413 8.1, the NG Setup included; which of its two messages answers an NG SETUP REQUEST is in `answersNgSetup`. -/
abbrev answersTheRequest : Rule RequestSettled where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩,
    ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.11.3"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.3.13.3"⟩,
    ⟨"38.413", "8.1"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.4.5.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.2.3"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.3.3"⟩, ⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩, ⟨"38.413", "8.7.4.4.3"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.7.9.3"⟩, ⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.2.2"⟩, ⟨"38.413", "8.14.2.2"⟩, ⟨"38.413", "8.14.3.2"⟩, ⟨"38.413", "8.17.1.2"⟩, ⟨"38.413", "8.17.1.3"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.17.2.3"⟩, ⟨"38.413", "8.17.3.2"⟩, ⟨"38.413", "8.17.5.2"⟩, ⟨"38.413", "8.17.5.3"⟩, ⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.1.3"⟩, ⟨"38.413", "8.18.2.2"⟩, ⟨"38.413", "8.18.3.2"⟩, ⟨"38.413", "8.18.3.3"⟩, ⟨"38.413", "8.18.4.2"⟩, ⟨"38.413", "8.18.5.2"⟩, ⟨"38.413", "8.18.5.3"⟩, ⟨"38.413", "8.19.1.3"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.1.3"⟩, ⟨"38.413", "8.20.3.2"⟩, ⟨"38.413", "8.20.3.3"⟩, ⟨"38.413", "8.20.4.2"⟩, ⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.request ∈ ["PDU SESSION RESOURCE SETUP REQUEST", "PDU SESSION RESOURCE RELEASE COMMAND", "PDU SESSION RESOURCE MODIFY REQUEST", "PDU SESSION RESOURCE MODIFY INDICATION", "INITIAL CONTEXT SETUP REQUEST",
    "UE CONTEXT RELEASE COMMAND", "UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT SUSPEND REQUEST", "UE CONTEXT RESUME REQUEST", "MT COMMUNICATION HANDLING REQUEST", "HANDOVER REQUIRED", "HANDOVER REQUEST", "PATH SWITCH REQUEST", "HANDOVER CANCEL",
    "NG SETUP REQUEST", "RAN CONFIGURATION UPDATE", "AMF CONFIGURATION UPDATE", "NG RESET", "NG REMOVAL REQUEST", "WRITE-REPLACE WARNING REQUEST", "PWS CANCEL REQUEST", "UE RADIO CAPABILITY CHECK REQUEST", "UE RADIO CAPABILITY ID MAPPING REQUEST",
    "BROADCAST SESSION SETUP REQUEST", "BROADCAST SESSION MODIFICATION REQUEST", "BROADCAST SESSION RELEASE REQUEST", "BROADCAST SESSION TRANSPORT REQUEST", "DISTRIBUTION SETUP REQUEST", "DISTRIBUTION RELEASE REQUEST",
    "MULTICAST SESSION ACTIVATION REQUEST", "MULTICAST SESSION DEACTIVATION REQUEST", "MULTICAST SESSION UPDATE REQUEST", "TIMING SYNCHRONISATION STATUS REQUEST", "INVENTORY REQUEST", "COMMAND REQUEST",
    "AIOT SESSION RELEASE COMMAND"]
  demands x := x.answered = true
  respected := ⟨"PDU SESSION RESOURCE SETUP REQUEST", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- A handover preparation that the source cancels before its response is not judged: the HANDOVER CANCEL is what is answered. -/
def answersTheRequest.watch : Watch answersTheRequest where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [setup, release, modify, indication] (fun p => ((m.was.sent p.request).filter (·.target == n)).map fun _ => ⟨p.request, (m.was.pending p).isNone⟩) ++
        each answeredProcedures fun (request, ok, failed) => ((m.was.sent request).filter fun q => q.target == n && !(request == handoverRequired && q.number < m.was.sentAt handoverCancel)).map fun _ => ⟨request, (m.was.waiting request (ok :: failed.toList)).isNone⟩
    | none => []

end FiveG.Ngap
