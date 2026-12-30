import FiveG.Ngap.Tables

/-! The tables of the messages of paging, interface management, configuration transfer, warnings, NRPPa, trace, location, UE TNLA binding, UE radio capability, data usage, RIM, MBS sessions, the timing synchronisation status and A-IoT (38.413 9.2.4 and 9.2.6 to 9.2.19). The A-IoT CN node is written "AMF": `alsoWithAiotf` lets the AIOTF be it too. -/
namespace FiveG.Ngap

/-! ## Paging (9.2.4) -/

def pagingTable : MessageTable := ⟨"PAGING", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, must_ "UE Paging Identity" .ignore, may_ "Paging DRX" .ignore] ++ list_ "TAI List for Paging" true (some .ignore) [plain_ "TAI" true] ++ [may_ "Paging Priority" .ignore,
    may_ "UE Radio Capability for Paging" .ignore, may_ "Paging Origin" .ignore, may_ "Assistance Data for Paging" .ignore, may_ "NB-IoT Paging eDRX Information" .ignore, may_ "NB-IoT Paging DRX" .ignore,
    may_ "Enhanced Coverage Restriction" .ignore, may_ "WUS Assistance Information" .ignore, may_ "E-UTRA Paging eDRX Information" .ignore, may_ "CE-mode-B Restricted" .ignore, may_ "NR Paging eDRX Information" .ignore,
    may_ "Paging Cause" .ignore, may_ "PEIPS Assistance Information" .ignore, may_ "LP-WUSPS Assistance Information" .ignore, may_ "LP-WUS Disable Indication" .ignore]⟩
def multicastGroupPagingTable : MessageTable := ⟨"MULTICAST GROUP PAGING", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, must_ "MBS Session ID" .ignore, may_ "MBS Service Area" .ignore] ++ list_ "Multicast Group Paging Area List" true (some .ignore) ([plain_ "Multicast Group Paging Area" true] ++
    list_ "UE Paging List" false none [plain_ "UE Identity Index Value" true, plain_ "Paging DRX" false])⟩

/-! ## Interface management (9.2.6) -/

def ngSetupRequestTable : MessageTable := ⟨"NG SETUP REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Global RAN Node ID" .reject, may_ "RAN Node Name" .ignore] ++ list_ "Supported TA List" true (some .reject) ([plain_ "TAC" true] ++
    list_ "Broadcast PLMN List" true none [plain_ "PLMN Identity" true, plain_ "TAI Slice Support List" true, may_ "NPN Support" .reject, may_ "Extended TAI Slice Support List" .reject, may_ "TAI NSAG Support List" .ignore] ++
    [may_ "Configured TAC Indication" .ignore, may_ "RAT Information" .reject]) ++ [must_ "Default Paging DRX" .ignore, may_ "UE Retention Information" .ignore, may_ "NB-IoT Default Paging DRX" .ignore,
    may_ "Extended RAN Node Name" .ignore, may_ "A-IoT Support" .reject, may_ "Additional ULI" .ignore]⟩
def ngSetupResponseTable : MessageTable := ⟨"NG SETUP RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "AMF Name" .reject] ++ list_ "Served GUAMI List" true (some .reject) [plain_ "GUAMI" true, plain_ "Backup AMF Name" false, may_ "GUAMI Type" .ignore,
    may_ "Extended Backup AMF Name" .ignore] ++ [must_ "Relative AMF Capacity" .ignore] ++ list_ "PLMN Support List" true (some .reject) [plain_ "PLMN Identity" true, plain_ "Slice Support List" true,
    may_ "NPN Support" .reject, may_ "Extended Slice Support List" .reject, may_ "Onboarding Support" .ignore] ++ [may_ "Criticality Diagnostics" .ignore, may_ "UE Retention Information" .ignore, may_ "IAB Supported" .ignore,
    may_ "Extended AMF Name" .ignore, may_ "Mobile IAB Supported" .ignore, may_ "AIOTF Identifier" .reject, may_ "AIOTF Name" .reject]⟩
def ngSetupFailureTable : MessageTable := ⟨"NG SETUP FAILURE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Cause" .ignore, may_ "Time to Wait" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def ranConfigurationUpdateTable : MessageTable := ⟨"RAN CONFIGURATION UPDATE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, may_ "RAN Node Name" .ignore] ++ list_ "Supported TA List" false (some .reject) ([plain_ "TAC" true] ++
    list_ "Broadcast PLMN List" true none [plain_ "PLMN Identity" true, plain_ "TAI Slice Support List" true, may_ "NPN Support" .reject, may_ "Extended TAI Slice Support List" .reject, may_ "TAI NSAG Support List" .ignore] ++
    [may_ "Configured TAC Indication" .ignore, may_ "RAT Information" .reject]) ++ [may_ "Default Paging DRX" .ignore, may_ "Global RAN Node ID" .ignore] ++
    list_ "NG-RAN TNL Association to Remove List" false (some .reject) [plain_ "TNL Association Transport Layer Address" true, plain_ "TNL Association Transport Layer Address at AMF" false] ++
    [may_ "NB-IoT Default Paging DRX" .ignore, may_ "Extended RAN Node Name" .ignore, may_ "Additional ULI" .ignore, may_ "A-IoT Support" .reject]⟩
def ranConfigurationUpdateAcknowledgeTable : MessageTable := ⟨"RAN CONFIGURATION UPDATE ACKNOWLEDGE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def ranConfigurationUpdateFailureTable : MessageTable := ⟨"RAN CONFIGURATION UPDATE FAILURE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Cause" .ignore, may_ "Time to Wait" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def amfConfigurationUpdateTable : MessageTable := ⟨"AMF CONFIGURATION UPDATE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, may_ "AMF Name" .reject] ++ list_ "Served GUAMI List" false (some .reject) [plain_ "GUAMI" true, plain_ "Backup AMF Name" false, may_ "GUAMI Type" .ignore,
    may_ "Extended Backup AMF Name" .ignore] ++ [may_ "Relative AMF Capacity" .ignore] ++ list_ "PLMN Support List" false (some .reject) [plain_ "PLMN Identity" true, plain_ "Slice Support List" true,
    may_ "NPN Support" .reject, may_ "Extended Slice Support List" .reject, may_ "Onboarding Support" .ignore] ++
    list_ "AMF TNL Association to Add List" false (some .ignore) [plain_ "AMF TNL Association Address" true, plain_ "TNL Association Usage" false, plain_ "TNL Address Weight Factor" true] ++
    list_ "AMF TNL Association to Remove List" false (some .ignore) [plain_ "AMF TNL Association Address" true, may_ "TNL Association Transport Layer Address NG-RAN" .reject] ++
    list_ "AMF TNL Association to Update List" false (some .ignore) [plain_ "AMF TNL Association Address" true, plain_ "TNL Association Usage" false, plain_ "TNL Address Weight Factor" false] ++ [may_ "Extended AMF Name" .ignore]⟩
def amfConfigurationUpdateAcknowledgeTable : MessageTable := ⟨"AMF CONFIGURATION UPDATE ACKNOWLEDGE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject] ++ list_ "AMF TNL Association Setup List" false (some .ignore) [plain_ "AMF TNL Association Address" true] ++ [may_ "AMF TNL Association Failed to Setup List" .ignore,
    may_ "Criticality Diagnostics" .ignore]⟩
def amfConfigurationUpdateFailureTable : MessageTable := ⟨"AMF CONFIGURATION UPDATE FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Cause" .ignore, may_ "Time to Wait" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def amfStatusIndicationTable : MessageTable := ⟨"AMF STATUS INDICATION", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore] ++ list_ "Unavailable GUAMI List" true (some .reject) [plain_ "GUAMI" true, plain_ "Timer Approach for GUAMI Removal" false, plain_ "Backup AMF Name" false,
    may_ "Extended Backup AMF Name" .ignore]⟩
def ngResetTable : MessageTable := ⟨"NG RESET", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Cause" .ignore, must_ "Reset Type" .reject] ++ alt_ "NG interface" [plain_ "Reset All" true] ++ alt_ "Part of NG interface" [plain_ "UE-associated Logical NG-connection List" true]⟩
def ngResetAcknowledgeTable : MessageTable := ⟨"NG RESET ACKNOWLEDGE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, may_ "UE-associated Logical NG-connection List" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def errorIndicationTable : MessageTable := ⟨"ERROR INDICATION", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, may_ "AMF UE NGAP ID" .ignore, may_ "RAN UE NGAP ID" .ignore, may_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore, may_ "5G-S-TMSI" .ignore]⟩
def overloadStartTable : MessageTable := ⟨"OVERLOAD START", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, may_ "AMF Overload Response" .reject, may_ "AMF Traffic Load Reduction Indication" .ignore] ++
    list_ "Overload Start NSSAI List" false (some .ignore) [plain_ "Slice Overload List" true, plain_ "Slice Overload Response" false, plain_ "Slice Traffic Load Reduction Indication" false] ++
    list_ "GUAMI List" false (some .ignore) [plain_ "GUAMI" true]⟩
def overloadStopTable : MessageTable := ⟨"OVERLOAD STOP", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject] ++ list_ "GUAMI List" false (some .ignore) [plain_ "GUAMI" true]⟩
def ngRemovalRequestTable : MessageTable := ⟨"NG REMOVAL REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Global RAN Node ID" .reject]⟩
def ngRemovalResponseTable : MessageTable := ⟨"NG REMOVAL RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "AMF Name" .reject, may_ "Criticality Diagnostics" .ignore, may_ "Extended AMF Name" .ignore]⟩
def ngRemovalFailureTable : MessageTable := ⟨"NG REMOVAL FAILURE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩

/-! ## Configuration transfer (9.2.7) -/

def uplinkRanConfigurationTransferTable : MessageTable := ⟨"UPLINK RAN CONFIGURATION TRANSFER", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, may_ "SON Configuration Transfer" .ignore, may_ "EN-DC SON Configuration Transfer" .ignore, may_ "Inter-system SON Configuration Transfer" .ignore]⟩
def downlinkRanConfigurationTransferTable : MessageTable := ⟨"DOWNLINK RAN CONFIGURATION TRANSFER", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, may_ "SON Configuration Transfer" .ignore, may_ "EN-DC SON Configuration Transfer" .ignore, may_ "Inter-system SON Configuration Transfer" .ignore]⟩

/-! ## Warning messages (9.2.8) -/

def writeReplaceWarningRequestTable : MessageTable := ⟨"WRITE-REPLACE WARNING REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Message Identifier" .reject, must_ "Serial Number" .reject, may_ "Warning Area List" .ignore, must_ "Repetition Period" .reject, must_ "Number of Broadcasts Requested" .reject,
    may_ "Warning Type" .ignore, may_ "Warning Security Information" .ignore, may_ "Data Coding Scheme" .ignore, may_ "Warning Message Contents" .ignore, may_ "Concurrent Warning Message Indicator" .reject,
    may_ "Warning Area Coordinates" .ignore]⟩
def writeReplaceWarningResponseTable : MessageTable := ⟨"WRITE-REPLACE WARNING RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Message Identifier" .reject, must_ "Serial Number" .reject, may_ "Broadcast Completed Area List" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def pwsCancelRequestTable : MessageTable := ⟨"PWS CANCEL REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Message Identifier" .reject, must_ "Serial Number" .reject, may_ "Warning Area List" .ignore, may_ "Cancel-All Warning Messages Indicator" .reject]⟩
def pwsCancelResponseTable : MessageTable := ⟨"PWS CANCEL RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Message Identifier" .reject, must_ "Serial Number" .reject, may_ "Broadcast Cancelled Area List" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def pwsRestartIndicationTable : MessageTable := ⟨"PWS RESTART INDICATION", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "Cell List for Restart" .reject] ++ alt_ "E-UTRA" (list_ "E-UTRA Cell List for Restart" true none [plain_ "E-UTRA CGI" true]) ++
    alt_ "NR" (list_ "NR Cell List for Restart" true none [plain_ "NR CGI" true]) ++ [must_ "Global RAN Node ID" .reject] ++ list_ "TAI List for Restart" true (some .reject) [plain_ "TAI" true] ++
    list_ "Emergency Area ID List for Restart" false (some .reject) [plain_ "Emergency Area ID" true]⟩
def pwsFailureIndicationTable : MessageTable := ⟨"PWS FAILURE INDICATION", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "PWS Failed Cell List" .reject] ++ alt_ "E-UTRA" (list_ "PWS Failed E-UTRA Cell List" true none [plain_ "E-UTRA CGI" true]) ++
    alt_ "NR" (list_ "PWS Failed NR Cell List" true none [plain_ "NR CGI" true]) ++ [must_ "Global RAN Node ID" .reject]⟩

/-! ## NRPPa transport (9.2.9) -/

def downlinkUeAssociatedNrppaTransportTable : MessageTable := ⟨"DOWNLINK UE ASSOCIATED NRPPA TRANSPORT", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [must_ "Routing ID" .reject, must_ "NRPPa-PDU" .reject]⟩
def uplinkUeAssociatedNrppaTransportTable : MessageTable := ⟨"UPLINK UE ASSOCIATED NRPPA TRANSPORT", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "Routing ID" .reject, must_ "NRPPa-PDU" .reject]⟩
def downlinkNonUeAssociatedNrppaTransportTable : MessageTable := ⟨"DOWNLINK NON UE ASSOCIATED NRPPA TRANSPORT", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, must_ "Routing ID" .reject, must_ "NRPPa-PDU" .reject]⟩
def uplinkNonUeAssociatedNrppaTransportTable : MessageTable := ⟨"UPLINK NON UE ASSOCIATED NRPPA TRANSPORT", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "Routing ID" .reject, must_ "NRPPa-PDU" .reject]⟩

/-! ## Trace (9.2.10) -/

def traceStartTable : MessageTable := ⟨"TRACE START", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [must_ "Trace Activation" .ignore]⟩
def traceFailureIndicationTable : MessageTable := ⟨"TRACE FAILURE INDICATION", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "NG-RAN Trace ID" .ignore, must_ "Cause" .ignore]⟩
def deactivateTraceTable : MessageTable := ⟨"DEACTIVATE TRACE", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [must_ "NG-RAN Trace ID" .ignore]⟩
def cellTrafficTraceTable : MessageTable := ⟨"CELL TRAFFIC TRACE", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "NG-RAN Trace ID" .ignore, must_ "NG-RAN CGI" .ignore, must_ "Trace Collection Entity IP Address" .ignore, may_ "Privacy Indicator" .ignore, may_ "Trace Collection Entity URI" .ignore]⟩

/-! ## Location reporting (9.2.11) -/

def locationReportingControlTable : MessageTable := ⟨"LOCATION REPORTING CONTROL", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [must_ "Location Reporting Request Type" .ignore]⟩
def locationReportingFailureIndicationTable : MessageTable := ⟨"LOCATION REPORTING FAILURE INDICATION", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "Cause" .ignore, may_ "Aerial UE Flight Information Ongoing Reporting Failed" .ignore]⟩
def locationReportTable : MessageTable := ⟨"LOCATION REPORT", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "User Location Information" .ignore, may_ "UE Presence in Area of Interest List" .ignore, must_ "Location Reporting Request Type" .ignore]⟩

/-! ## UE TNLA binding (9.2.12) -/

def ueTnlaBindingReleaseRequestTable : MessageTable := ⟨"UE TNLA BINDING RELEASE REQUEST", "AMF", "NG-RAN node",
  heads_ .ignore .reject⟩

/-! ## UE radio capability (9.2.13) -/

def ueRadioCapabilityInfoIndicationTable : MessageTable := ⟨"UE RADIO CAPABILITY INFO INDICATION", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "UE Radio Capability" .ignore, may_ "UE Radio Capability for Paging" .ignore, may_ "UE Radio Capability – E-UTRA Format" .ignore, may_ "XR Device with 2Rx" .ignore]⟩
def ueRadioCapabilityCheckRequestTable : MessageTable := ⟨"UE RADIO CAPABILITY CHECK REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "UE Radio Capability" .ignore, may_ "UE Radio Capability ID" .reject]⟩
def ueRadioCapabilityCheckResponseTable : MessageTable := ⟨"UE RADIO CAPABILITY CHECK RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ [must_ "IMS Voice Support Indicator" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def ueRadioCapabilityIdMappingRequestTable : MessageTable := ⟨"UE RADIO CAPABILITY ID MAPPING REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "UE Radio Capability ID" .reject]⟩
def ueRadioCapabilityIdMappingResponseTable : MessageTable := ⟨"UE RADIO CAPABILITY ID MAPPING RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "UE Radio Capability ID" .reject, must_ "UE Radio Capability" .ignore, may_ "Criticality Diagnostics" .ignore]⟩

/-! ## Data usage (9.2.14) -/

def secondaryRatDataUsageReportTable : MessageTable := ⟨"SECONDARY RAT DATA USAGE REPORT", "NG-RAN node", "AMF",
  heads_ .ignore .ignore ++ list_ "PDU Session Resource Secondary RAT Usage List" true (some .ignore) [plain_ "PDU Session ID" true, plain_ "Secondary RAT Data Usage Report Transfer" true] ++ [may_ "Handover Flag" .ignore,
    may_ "User Location Information" .ignore]⟩

/-! ## RIM information (9.2.15) -/

def uplinkRimInformationTransferTable : MessageTable := ⟨"UPLINK RIM INFORMATION TRANSFER", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, may_ "RIM Information Transfer" .ignore]⟩
def downlinkRimInformationTransferTable : MessageTable := ⟨"DOWNLINK RIM INFORMATION TRANSFER", "AMF", "NG-RAN node",
  [must_ "Message Type" .ignore, may_ "RIM Information Transfer" .ignore]⟩

/-! ## Broadcast sessions (9.2.16) -/

def broadcastSessionSetupRequestTable : MessageTable := ⟨"BROADCAST SESSION SETUP REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "S-NSSAI" .reject, must_ "MBS Service Area" .reject, must_ "MBS Session Setup Request Transfer" .reject, may_ "Associated Session ID" .ignore]⟩
def broadcastSessionSetupResponseTable : MessageTable := ⟨"BROADCAST SESSION SETUP RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Session Setup Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionSetupFailureTable : MessageTable := ⟨"BROADCAST SESSION SETUP FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Session Setup Failure Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionModificationRequestTable : MessageTable := ⟨"BROADCAST SESSION MODIFICATION REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Service Area" .reject, may_ "MBS Session Modification Request Transfer" .reject]⟩
def broadcastSessionModificationResponseTable : MessageTable := ⟨"BROADCAST SESSION MODIFICATION RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Session Modification Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionModificationFailureTable : MessageTable := ⟨"BROADCAST SESSION MODIFICATION FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Session Modification Failure Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionReleaseRequestTable : MessageTable := ⟨"BROADCAST SESSION RELEASE REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Cause" .ignore]⟩
def broadcastSessionReleaseResponseTable : MessageTable := ⟨"BROADCAST SESSION RELEASE RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Session Release Response Transfer" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionReleaseRequiredTable : MessageTable := ⟨"BROADCAST SESSION RELEASE REQUIRED", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Cause" .ignore]⟩
def broadcastSessionTransportRequestTable : MessageTable := ⟨"BROADCAST SESSION TRANSPORT REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Broadcast Transport Request Transfer" .reject]⟩
def broadcastSessionTransportResponseTable : MessageTable := ⟨"BROADCAST SESSION TRANSPORT RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Broadcast Transport Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def broadcastSessionTransportFailureTable : MessageTable := ⟨"BROADCAST SESSION TRANSPORT FAILURE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Broadcast Transport Failure Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩

/-! ## Multicast sessions (9.2.17) -/

def distributionSetupRequestTable : MessageTable := ⟨"DISTRIBUTION SETUP REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "MBS Distribution Setup Request Transfer" .reject]⟩
def distributionSetupResponseTable : MessageTable := ⟨"DISTRIBUTION SETUP RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "MBS Distribution Setup Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def distributionSetupFailureTable : MessageTable := ⟨"DISTRIBUTION SETUP FAILURE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "MBS Distribution Setup Unsuccessful Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def distributionReleaseRequestTable : MessageTable := ⟨"DISTRIBUTION RELEASE REQUEST", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "MBS Distribution Release Request Transfer" .reject, must_ "Cause" .ignore]⟩
def distributionReleaseResponseTable : MessageTable := ⟨"DISTRIBUTION RELEASE RESPONSE", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def multicastSessionActivationRequestTable : MessageTable := ⟨"MULTICAST SESSION ACTIVATION REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Multicast Session Activation Request Transfer" .reject]⟩
def multicastSessionActivationResponseTable : MessageTable := ⟨"MULTICAST SESSION ACTIVATION RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def multicastSessionActivationFailureTable : MessageTable := ⟨"MULTICAST SESSION ACTIVATION FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def multicastSessionDeactivationRequestTable : MessageTable := ⟨"MULTICAST SESSION DEACTIVATION REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, must_ "Multicast Session Deactivation Request Transfer" .reject]⟩
def multicastSessionDeactivationResponseTable : MessageTable := ⟨"MULTICAST SESSION DEACTIVATION RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def multicastSessionUpdateRequestTable : MessageTable := ⟨"MULTICAST SESSION UPDATE REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "Multicast Session Update Request Transfer" .reject]⟩
def multicastSessionUpdateResponseTable : MessageTable := ⟨"MULTICAST SESSION UPDATE RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def multicastSessionUpdateFailureTable : MessageTable := ⟨"MULTICAST SESSION UPDATE FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "MBS Session ID" .reject, may_ "MBS Area Session ID" .reject, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩

/-! ## Timing synchronisation status (9.2.18) -/

def timingSynchronisationStatusRequestTable : MessageTable := ⟨"TIMING SYNCHRONISATION STATUS REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "Routing ID" .reject, must_ "RAN TSS Request Type" .reject]⟩
def timingSynchronisationStatusResponseTable : MessageTable := ⟨"TIMING SYNCHRONISATION STATUS RESPONSE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Routing ID" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def timingSynchronisationStatusFailureTable : MessageTable := ⟨"TIMING SYNCHRONISATION STATUS FAILURE", "NG-RAN node", "AMF",
  [must_ "Message Type" .reject, must_ "Routing ID" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def timingSynchronisationStatusReportTable : MessageTable := ⟨"TIMING SYNCHRONISATION STATUS REPORT", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "Routing ID" .ignore, must_ "RAN Timing Synchronisation Status Information" .ignore, must_ "RAN TSS Scope" .ignore]⟩

/-! ## A-IoT (9.2.19) -/

/-- The AIOTF Identifier and the A-IoT Correlation Identifier, with this criticality. -/
def aiotHeads_ (c : IeCriticality) : List IeRow := [must_ "Message Type" .reject, must_ "AIOTF Identifier" c, must_ "A-IoT Correlation Identifier" c]
def inventoryRequestTable : MessageTable := ⟨"INVENTORY REQUEST", "AMF", "NG-RAN node", aiotHeads_ .reject ++ [must_ "Inventory Request Transfer" .reject]⟩
def inventoryResponseTable : MessageTable := ⟨"INVENTORY RESPONSE", "NG-RAN node", "AMF", aiotHeads_ .reject ++ [must_ "Inventory Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def inventoryFailureTable : MessageTable := ⟨"INVENTORY FAILURE", "NG-RAN node", "AMF",
  aiotHeads_ .ignore ++ [must_ "Inventory Failure Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def inventoryReportTable : MessageTable := ⟨"INVENTORY REPORT", "NG-RAN node", "AMF", aiotHeads_ .reject ++ [must_ "Inventory Report Transfer" .reject]⟩
def commandRequestTable : MessageTable := ⟨"COMMAND REQUEST", "AMF", "NG-RAN node", aiotHeads_ .reject ++ [must_ "RAN A-IoT Device NGAP ID" .reject, must_ "Command Request Transfer" .reject]⟩
def commandResponseTable : MessageTable := ⟨"COMMAND RESPONSE", "NG-RAN node", "AMF",
  aiotHeads_ .reject ++ [must_ "RAN A-IoT Device NGAP ID" .reject, must_ "Command Response Transfer" .reject, may_ "Criticality Diagnostics" .ignore]⟩
def commandFailureTable : MessageTable := ⟨"COMMAND FAILURE", "NG-RAN node", "AMF",
  aiotHeads_ .ignore ++ [must_ "RAN A-IoT Device NGAP ID" .ignore, must_ "Command Failure Transfer" .ignore, must_ "Cause" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def aiotSessionReleaseCommandTable : MessageTable := ⟨"AIOT SESSION RELEASE COMMAND", "AMF", "NG-RAN node", aiotHeads_ .reject ++ [must_ "AIOT Session Release Command Transfer" .reject]⟩
def aiotSessionReleaseCompleteTable : MessageTable := ⟨"AIOT SESSION RELEASE COMPLETE", "NG-RAN node", "AMF",
  aiotHeads_ .ignore ++ [must_ "AIOT Session Release Complete Transfer" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def aiotSessionReleaseRequestTable : MessageTable := ⟨"AIOT SESSION RELEASE REQUEST", "NG-RAN node", "AMF", aiotHeads_ .reject ++ [must_ "AIOT Session Release Request Transfer" .reject]⟩
def aiotTables : List MessageTable := [inventoryRequestTable, inventoryResponseTable, inventoryFailureTable, inventoryReportTable, commandRequestTable, commandResponseTable, commandFailureTable,
  aiotSessionReleaseCommandTable, aiotSessionReleaseCompleteTable, aiotSessionReleaseRequestTable]

def interfaceTables : List MessageTable := [pagingTable, multicastGroupPagingTable, ngSetupRequestTable, ngSetupResponseTable, ngSetupFailureTable, ranConfigurationUpdateTable, ranConfigurationUpdateAcknowledgeTable,
  ranConfigurationUpdateFailureTable, amfConfigurationUpdateTable, amfConfigurationUpdateAcknowledgeTable, amfConfigurationUpdateFailureTable, amfStatusIndicationTable, ngResetTable,
  ngResetAcknowledgeTable, errorIndicationTable, overloadStartTable, overloadStopTable, ngRemovalRequestTable, ngRemovalResponseTable, ngRemovalFailureTable, uplinkRanConfigurationTransferTable,
  downlinkRanConfigurationTransferTable, writeReplaceWarningRequestTable, writeReplaceWarningResponseTable, pwsCancelRequestTable, pwsCancelResponseTable, pwsRestartIndicationTable,
  pwsFailureIndicationTable, downlinkUeAssociatedNrppaTransportTable, uplinkUeAssociatedNrppaTransportTable, downlinkNonUeAssociatedNrppaTransportTable, uplinkNonUeAssociatedNrppaTransportTable,
  traceStartTable, traceFailureIndicationTable, deactivateTraceTable, cellTrafficTraceTable, locationReportingControlTable, locationReportingFailureIndicationTable, locationReportTable,
  ueTnlaBindingReleaseRequestTable, ueRadioCapabilityInfoIndicationTable, ueRadioCapabilityCheckRequestTable, ueRadioCapabilityCheckResponseTable, ueRadioCapabilityIdMappingRequestTable,
  ueRadioCapabilityIdMappingResponseTable, secondaryRatDataUsageReportTable, uplinkRimInformationTransferTable, downlinkRimInformationTransferTable, broadcastSessionSetupRequestTable,
  broadcastSessionSetupResponseTable, broadcastSessionSetupFailureTable, broadcastSessionModificationRequestTable, broadcastSessionModificationResponseTable, broadcastSessionModificationFailureTable,
  broadcastSessionReleaseRequestTable, broadcastSessionReleaseResponseTable, broadcastSessionReleaseRequiredTable, broadcastSessionTransportRequestTable, broadcastSessionTransportResponseTable,
  broadcastSessionTransportFailureTable, distributionSetupRequestTable, distributionSetupResponseTable, distributionSetupFailureTable, distributionReleaseRequestTable, distributionReleaseResponseTable,
  multicastSessionActivationRequestTable, multicastSessionActivationResponseTable, multicastSessionActivationFailureTable, multicastSessionDeactivationRequestTable,
  multicastSessionDeactivationResponseTable, multicastSessionUpdateRequestTable, multicastSessionUpdateResponseTable, multicastSessionUpdateFailureTable, timingSynchronisationStatusRequestTable,
  timingSynchronisationStatusResponseTable, timingSynchronisationStatusFailureTable, timingSynchronisationStatusReportTable] ++ aiotTables

/-- The messages that both sides send. -/
def sentByBoth : List String := ["NG RESET", "NG RESET ACKNOWLEDGE", "ERROR INDICATION"]

/-- The most items that a list of these messages can have, by its name: the range bounds. -/
def mostItems : List (String × Nat) := [("TAI List for Paging", 16), ("Multicast Group Paging Area List", 64), ("UE Paging List", 4096), ("Supported TA List", 256), ("Broadcast PLMN List", 12), ("Served GUAMI List", 256),
  ("PLMN Support List", 12), ("NG-RAN TNL Association to Remove List", 32), ("AMF TNL Association to Add List", 32), ("AMF TNL Association to Remove List", 32),
  ("AMF TNL Association to Update List", 32), ("AMF TNL Association Setup List", 32), ("Unavailable GUAMI List", 256), ("Overload Start NSSAI List", 1024), ("GUAMI List", 1024),
  ("E-UTRA Cell List for Restart", 256), ("NR Cell List for Restart", 16384), ("TAI List for Restart", 2048), ("Emergency Area ID List for Restart", 256), ("PWS Failed E-UTRA Cell List", 256),
  ("PWS Failed NR Cell List", 16384), ("PDU Session Resource Secondary RAT Usage List", 256)]

end FiveG.Ngap
