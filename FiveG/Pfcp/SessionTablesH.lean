import FiveG.Pfcp.SessionTablesG

/-! The tables of the PFCP Session Modification Response, Deletion Request, Deletion Response, Report Request and Report Response, with their grouped elements (29.244 7.5.5 to 7.5.9), in the form of `NodeTables.lean`.
The bits of the Report Type (8.2.21): DLDR, USAR, ERIR, UPIR, TMIR, SESR, UISR are bits 1 to 7. Those of the Usage Report Trigger (8.2.41) that the tables name: START and STOPT are bits 5 and 6 of its first octet, MACAR bit 7 of its second. -/
namespace FiveG.Pfcp

def usageReportsAsked : String := "the modification request asked for usage reports by a Query URR or the QAURR flag"
def moreUsageReports : String := "usage reports are to follow in PFCP Session Report Requests, as 5.2.2.3.1 says"
def applicationDetected : String := "the start or stop of an application is detected and its detection information is reported"
def additionalReport : String := "the report request is one of those that follow a response announcing more usage reports"

/-- Start Time and End Time are there except for these triggers. -/
def notTrafficOrMac : List (List Condition) := [[.unless (.flagAt 63 1 5)], [.unless (.flagAt 63 1 6)], [.unless (.flagAt 63 2 7)]]

/-- The rows that a Usage Report has in each message: Tables 7.5.5.2-1, 7.5.7.2-1 and 7.5.8.3-1, up to the Usage Information. -/
def usageReportRows : List ElementRow := [
    { name := "URR ID", type := 81, need := .mandatory, on := allInterfaces,
      says := "the URR whose usage is reported" },
    { name := "UR-SEQN", type := 104, need := .mandatory, on := allInterfaces,
      says := "the number that identifies the report among those of the URR" },
    { name := "Usage Report Trigger", type := 63, need := .mandatory, on := allInterfaces,
      says := "what triggered the report" },
    { name := "Start Time", type := 75, need := .conditional, on := allInterfaces, when := notTrafficOrMac, only := notTrafficOrMac,
      says := "when the collection of the information of the report started" },
    { name := "End Time", type := 76, need := .conditional, on := allInterfaces, when := notTrafficOrMac, only := notTrafficOrMac,
      says := "when the information of the report was generated" },
    { name := "Volume Measurement", type := 66, need := .conditional, on := allInterfaces,
      when := [[.holds "a volume measurement is to be reported"]], only := [[.holds "a volume measurement is to be reported"]],
      says := "the measured volume, which may be zero" },
    { name := "Duration Measurement", type := 67, need := .conditional, on := [.sxa, .sxb, .sxc, .n4],
      when := [[.holds "a duration measurement is to be reported"]], only := [[.holds "a duration measurement is to be reported"]],
      says := "the measured duration, which may be zero" },
    { name := "Time of First Packet", type := 69, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb],
      when := [[.holds "the time of the first packet of the URR is available"]], only := [[.holds "the time of the first packet of the URR is available"]],
      says := "when the first packet came" },
    { name := "Time of Last Packet", type := 70, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb],
      when := [[.holds "the time of the last packet of the URR is available"]], only := [[.holds "the time of the last packet of the URR is available"]],
      says := "when the last packet came" },
    { name := "Usage Information", type := 90, need := .conditional, on := [.sxa, .sxb, .sxc, .n4],
      when := [[.holds "the UP function reports the usage before and after a monitoring time or a QoS enforcement"]], only := [[.holds "the UP function reports the usage before and after a monitoring time or a QoS enforcement"]],
      says := "whether the usage is of the period before or after" }]

/-- The Query URR Reference of a Usage Report: Tables 7.5.5.2-1 and 7.5.8.3-1. -/
def queryReferenceRow : ElementRow :=
  { name := "Query URR Reference", type := 125, need := .conditional, on := allInterfaces,
    when := [[.holds "the report answers a Query URR of a modification request that had a Query URR Reference"]],
    only := [[.holds "the report answers a Query URR of a modification request that had a Query URR Reference"]],
    says := "the Query URR Reference of that request" }
/-- The Ethernet Traffic Information of a Usage Report: Tables 7.5.5.2-1, 7.5.7.2-1 and 7.5.8.3-1. -/
def ethernetTrafficRow : ElementRow :=
  { name := "Ethernet Traffic Information", type := 143, need := .conditional, on := [.n4],
    when := [[.holds "Ethernet traffic information is to be reported"]], only := [[.holds "Ethernet traffic information is to be reported"]],
    says := "the MAC addresses detected or removed" }

/-- The rows of a TSC Management Information sent by the UPF: Tables 7.5.5.3-1 and 7.5.8.5-1, the same. -/
def tscReportRows : List ElementRow := [
    { name := "Port Management Information Container", type := 202, need := .optional, on := [.n4],
      says := "a port management information container" },
    { name := "User Plane Node Management Information Container", type := 266, need := .optional, on := [.n4],
      says := "a user plane node management information container" },
    { name := "NW-TT Port Number", type := 197, need := .conditional, on := [.n4],
      when := [[.alongside 202]], only := [[.alongside 202]],
      says := "the NW-TT port of the port management information container" }]

/-- The rows of a Packet Rate Status Report: Tables 7.5.5.4-1 and 7.5.7.1-2, the same. -/
def packetRateReportRows : List ElementRow := [
    { name := "QER ID", type := 109, need := .mandatory, on := [.sxb, .n4],
      says := "the QER of the session" },
    { name := "Packet Rate Status", type := 193, need := .mandatory, on := [.sxb, .n4],
      says := "how long the status stays valid and how many uplink and downlink packets can still be sent" }]

/-- The Offending IE of a response: Tables 7.5.5.1-1, 7.5.7.1-1 and 7.5.9.1-1. -/
def offendingRow : ElementRow :=
  { name := "Offending IE", type := 40, need := .conditional, on := allInterfaces,
    when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
    says := "an IE that is missing or faulty" }
/-- The Cause of a response: Tables 7.5.5.1-1, 7.5.7.1-1 and 7.5.9.1-1. -/
def causeRow : ElementRow :=
  { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
    says := "whether the request is accepted, partially accepted or rejected" }
/-- A TL-Container: Tables 7.5.5.1-1, 7.5.6-1 and 7.5.7.1-1; `fromCp`: in the request. -/
def tlContainerRow (fromCp : Bool) : ElementRow :=
  let w := if fromCp then "the SMF or CUC has a TL-Container to send to the UPF or CN-TL" else "the UPF or CN-TL answers by a TL-Container the one of the request"
  { name := "TL-Container", type := 336, need := .conditional, on := [.n4], several := true,
    when := [[.holds w]], only := [[.holds w]],
    says := "a TL-Container, one element for each" }
/-- The MBS Session N4 Information of a response: Tables 7.5.5.1-1 and 7.5.7.1-1. -/
def mbsN4InformationRow : ElementRow :=
  { name := "MBS Session N4 Information", type := 311, need := .conditional, on := [.n4], several := true,
    when := [[.holds "an element of the MBS Session N4 Information is to be sent, as 5.34.1 says"]], only := [[.holds "an element of the MBS Session N4 Information is to be sent, as 5.34.1 says"]],
    says := "the N4 information of one MBS session, one element for each" }

/-- The rows of the tables of 29.244 7.5.5 to 7.5.9. -/
def Container.reportRows : Container → List ElementRow
  -- Table 7.5.5.1-1: PFCP Session Modification Response
  | .message .sessionModificationResponse => [
    causeRow,
    offendingRow,
    { name := "Created PDR", type := 8, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      when := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID or a UE IP address or prefix for a new PDR"]],
      only := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID or a UE IP address or prefix for a new PDR"]],
      says := "what the UP function allocated for one PDR, one element for each" },
    loadControlRow,
    overloadControlRow,
    { name := "Usage Report", type := 78, need := .conditional, on := allInterfaces, several := true,
      when := [[.holds "the UP function returns here usage reports that were asked for and are available", .holds "the UP function returns here non-null usage of a URR removed, or whose last PDR was removed"]],
      only := [[.holds "the UP function returns here usage reports that were asked for and are available", .holds "the UP function returns here non-null usage of a URR removed, or whose last PDR was removed"]],
      says := "the usage of one URR, one element for each" },
    { name := "Failed Rule ID", type := 114, need := .conditional, on := allInterfaces,
      when := [[.causeIs 73]], only := [[.causeIs 73]],
      says := "the rule whose creation or modification failed" },
    { name := "Additional Usage Reports Information", type := 126, need := .conditional, on := allInterfaces,
      when := [[.holds usageReportsAsked], [.holds moreUsageReports]], only := [[.holds usageReportsAsked], [.holds moreUsageReports]],
      says := "that more usage reports follow, or how many" },
    { name := "Created/Updated Traffic Endpoint", type := 128, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      when := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID or a UE IP address or prefix for a created or updated traffic endpoint"]],
      only := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID or a UE IP address or prefix for a created or updated traffic endpoint"]],
      says := "what the UP function allocated for one traffic endpoint, with all the UE IP addresses of the session if it allocated more, one element for each" },
    { name := "TSC Management Information", type := 200, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the UPF has TSC management information to send to the SMF"]], only := [[.holds "the UPF has TSC management information to send to the SMF"]],
      says := "TSC management information, one element for each NW-TT port, and at most one with a user plane node management information container" },
    { name := "ATSSS Control Parameters", type := 221, need := .conditional, on := [.n4],
      when := [[.asked 220], [.holds "the UPF allocated the resources and parameters of the ATSSS functionality asked for"]], only := [[.asked 220], [.holds "the UPF allocated the resources and parameters of the ATSSS functionality asked for"]],
      says := "the ATSSS parameters that the UPF allocated" },
    { name := "Updated PDR", type := 256, need := .conditional, on := [.sxb, .n4], several := true,
      when := [[.asked 9], [.holds "the request asked the UP function to allocate a new F-TEID or more UE IP addresses or prefixes for a PDR"]],
      only := [[.asked 9], [.holds "the request asked the UP function to allocate a new F-TEID or more UE IP addresses or prefixes for a PDR"]],
      says := "what the UP function allocated for one updated PDR, one element for each" },
    { name := "Packet Rate Status Report", type := 264, need := .conditional, on := [.sxb, .n4], several := true,
      when := [[.asked 263], [.upAnnounces .ciot]], only := [[.asked 263], [.upAnnounces .ciot]],
      says := "the packet rate status of one QER, one element for each" },
    { name := "Partial Failure Information", type := 272, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], several := true,
      when := [[.partiallyAccepted]], only := [[.partiallyAccepted]],
      says := "the failure to apply one rule, one element for each" },
    mbsN4InformationRow,
    tlContainerRow false,
    { name := "MoQ Information", type := 386, need := .conditional, on := [.n4],
      when := [[.holds "an element of the MoQ Information is to be sent"]], only := [[.holds "an element of the MoQ Information is to be sent"]],
      says := "the MoQ information" }]
  -- Table 7.5.5.2-1: Usage Report in a PFCP Session Modification Response
  | .group 78 => usageReportRows ++ [queryReferenceRow, ethernetTrafficRow]
  -- Table 7.5.5.3-1: TSC Management Information in a PFCP Session Modification Response
  | .group 200 => tscReportRows
  -- Table 7.5.5.4-1: Packet Rate Status Report in a PFCP Session Modification Response
  | .group 264 => packetRateReportRows
  -- Table 7.5.5.5-1: Updated PDR
  | .group 256 => [
    { name := "PDR ID", type := 56, need := .mandatory, on := [.n4],
      says := "the PDR" },
    { name := "Local F-TEID for Redundant Transmission", type := 21, need := .conditional, on := [.n4],
      when := [[.holds "the UP function allocated an F-TEID for the redundant uplink packets of the PDR"]], only := [[.holds "the UP function allocated an F-TEID for the redundant uplink packets of the PDR"]],
      says := "the local F-TEID at which the PDR receives the redundant uplink packets over N3 or N9" },
    { name := "Local F-TEID", type := 21, need := .conditional, on := [.sxb],
      when := [[.holds "the UP function allocated the F-TEID of the PDR"]], only := [[.holds "the UP function allocated the F-TEID of the PDR"]],
      says := "the local F-TEID of the PDR" },
    { name := "UE IP Address", type := 93, need := .conditional, on := [.sxb, .n4], several := true, severalWhen := [[.upAnnounces .prefixLengths]],
      when := [[.holds "the UP function allocated more UE IP addresses or prefixes for an Update PDR"]], only := [[.holds "the UP function allocated more UE IP addresses or prefixes for an Update PDR"]],
      says := "all the UE IP addresses or prefixes that the UP function assigned for the session; several with IP6PL in 5GC" }]
  -- Table 7.5.6-1: PFCP Session Deletion Request
  | .message .sessionDeletionRequest => [
    tlContainerRow true,
    { name := "Node ID", type := 60, need := .conditional, on := [.n4, .n4mb],
      when := [[.holds "a new SMF of an SMF set, with one association for each SMF and UPF, takes over the control of the session"]],
      only := [[.holds "a new SMF of an SMF set, with one association for each SMF and UPF, takes over the control of the session"]],
      says := "the unique identifier of the new SMF" },
    { name := "CP F-SEID", type := 57, need := .conditional, on := [.n4, .n4mb],
      when := [[.alongside 60], [.holds "the new SMF changes the CP F-SEID of the session"]], only := [[.alongside 60], [.holds "the new SMF changes the CP F-SEID of the session"]],
      says := "the identifier that the CP function gives to the session" }]
  -- Table 7.5.7.1-1: PFCP Session Deletion Response
  | .message .sessionDeletionResponse => [
    { causeRow with says := "whether the request is accepted or rejected" },
    offendingRow,
    loadControlRow,
    overloadControlRow,
    { name := "Usage Report", type := 79, need := .conditional, on := allInterfaces, several := true,
      when := [[.holds "a URR was provisioned for the session and its usage measurements are available"]], only := [[.holds "a URR was provisioned for the session and its usage measurements are available"]],
      says := "the usage of one URR, one element for each" },
    { name := "Additional Usage Reports Information", type := 126, need := .conditional, on := allInterfaces,
      when := [[.holds moreUsageReports]], only := [[.holds moreUsageReports]],
      says := "that more usage reports follow, or how many" },
    { name := "Packet Rate Status Report", type := 252, need := .conditional, on := [.sxb, .n4],
      when := [[.holds "a QER of the session asked for the packet rate status at the release of the session"], [.upAnnounces .ciot]],
      only := [[.holds "a QER of the session asked for the packet rate status at the release of the session"], [.upAnnounces .ciot]],
      says := "the packet rate status of the QER" },
    mbsN4InformationRow,
    { name := "PFCPSDRsp-Flags", type := 318, need := .conditional, on := [.sxa, .sxb, .sxc, .n4],
      when := [[.someBitSet 318]], only := [[.someBitSet 318]],
      says := "the flags of the response, at least one of them at 1" },
    tlContainerRow false,
    { name := "Session Report", type := 214, need := .optional, on := [.n4], several := true,
      only := [[.holds "some session reports are not yet reported to the SMF"]],
      says := "a session report not yet reported, one element for each" }]
  -- Table 7.5.7.1-2: Packet Rate Status Report in a PFCP Session Deletion Response
  | .group 252 => packetRateReportRows
  -- Table 7.5.7.2-1: Usage Report in a PFCP Session Deletion Response
  | .group 79 => usageReportRows ++ [ethernetTrafficRow]
  -- Table 7.5.7.3-1: Session Report in a PFCP Session Deletion Response
  | .groupOf .sessionDeletionResponse 214 => [
    { name := "SRR ID", type := 215, need := .mandatory, on := [.n4],
      says := "the SRR whose report it is" },
    { name := "QoS Monitoring Report", type := 247, need := .conditional, on := [.n4], several := true,
      when := [[.holds "a QoS monitoring report is to be reported"]], only := [[.holds "a QoS monitoring report is to be reported"]],
      says := "a QoS monitoring report, such as of one QoS flow, one element for each" }]
  -- Table 7.5.8.1-1: PFCP Session Report Request
  | .message .sessionReportRequest => [
    { name := "Report Type", type := 39, need := .mandatory, on := allInterfaces,
      says := "the types of the report" },
    { name := "Downlink Data Report", type := 83, need := .conditional, on := [.sxa, .n4, .n4mb],
      when := [[.flag 39 1]], only := [[.flag 39 1]],
      says := "the downlink data report" },
    { name := "Usage Report", type := 80, need := .conditional, on := allInterfaces, several := true,
      when := [[.flag 39 2]], only := [[.flag 39 2]],
      says := "the usage of one URR, one element for each" },
    { name := "Error Indication Report", type := 99, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb],
      when := [[.flag 39 3]], only := [[.flag 39 3]],
      says := "the error indication report" },
    loadControlRow,
    overloadControlRow,
    { name := "Additional Usage Reports Information", type := 126, need := .conditional, on := allInterfaces,
      when := [[.holds "the UP function sends the one additional report request that gives the total number of usage reports to follow"]], only := [[.holds additionalReport]],
      says := "the total number of usage reports of all the additional report requests" },
    { name := "Additional Usage Reports Information", type := 126, need := .optional, on := allInterfaces,
      only := [[.holds additionalReport], [.holds "the report request is not the last of those"]],
      says := "the AURI flag at 1: more usage reports follow" },
    { name := "PFCPSRReq-Flags", type := 161, need := .conditional, on := allInterfaces,
      when := [[.someBitSet 161]], only := [[.someBitSet 161]],
      says := "the flags of the request, at least one of them at 1" },
    { name := "Old CP F-SEID", type := 57, need := .conditional, on := [.n4, .n4mb],
      when := [[.holds "the UPF sends the report request to another SMF of the SMF set"]], only := [[.holds "the UPF sends the report request to another SMF of the SMF set"]],
      says := "the CP F-SEID that the previous SMF gave to the session, as 5.22.2 and 5.22.3 say" },
    { name := "SMF Change Reason", type := 382, need := .optional, on := [.n4, .n4mb],
      when := [[.alongside 57]], only := [[.alongside 57]],
      says := "why the report request moves the session to an alternative SMF" },
    { name := "Packet Rate Status Report", type := 252, need := .conditional, on := [.sxb, .n4],
      when := [[.holds "the UP function releases the session by EPFAR, as 5.18 says, and a QER asked for the packet rate status at the release"]],
      only := [[.holds "the UP function releases the session by EPFAR, as 5.18 says, and a QER asked for the packet rate status at the release"]],
      says := "the packet rate status of the QER" },
    { name := "TSC Management Information", type := 201, need := .conditional, on := [.n4], several := true,
      when := [[.flag 39 5]], only := [[.flag 39 5]],
      says := "TSC management information, one element for each NW-TT port, and at most one with a user plane node management information container" },
    { name := "Session Report", type := 214, need := .conditional, on := [.n4], several := true,
      when := [[.flag 39 6]], only := [[.flag 39 6]],
      says := "a session report, one element for each" },
    { name := "Cause", type := 19, need := .optional, on := [.sxb, .n4],
      says := "a further reason of the report request, such as the end of the L2TP session" }]
  -- Table 7.5.8.2-1: Downlink Data Report
  | .group 83 => [
    { name := "PDR ID", type := 56, need := .mandatory, on := [.sxa, .n4, .n4mb], several := true,
      says := "a PDR that received or discarded downlink packets, one element for each" },
    { name := "Downlink Data Service Information", type := 45, need := .conditional, on := [.sxa, .n4], several := true,
      when := [[.holds "the session is of IP PDN type and the UP function supports the Paging Policy Differentiation, or over N4 the QFI of the downlink packet is available"]],
      only := [[.holds "the session is of IP PDN type and the UP function supports the Paging Policy Differentiation, or over N4 the QFI of the downlink packet is available"]],
      says := "for each PDR and packet that triggers a notification, its paging policy indication or QFI" },
    { name := "DL Data Packets Size", type := 250, need := .optional, on := [.sxa],
      when := [[.upAnnounces .earlyData], [.holds "the SGW-U is asked to report the total size of the downlink data packets"]],
      only := [[.upAnnounces .earlyData], [.holds "the SGW-U is asked to report the total size of the downlink data packets"]],
      says := "the total size of the downlink data packets" },
    { name := "DL Data Status", type := 260, need := .optional, on := [.n4],
      when := [[.holds "the first downlink packet was buffered or discarded, for the notification of the delivery status"]], only := [[.holds "the first downlink packet was buffered or discarded, for the notification of the delivery status"]],
      says := "the delivery status of the first downlink packet" }]
  -- Table 7.5.8.3-1: Usage Report in a PFCP Session Report Request
  | .group 80 => usageReportRows.take 7 ++ [
    { name := "Application Detection Information", type := 68, need := .conditional, on := [.sxb, .sxc, .n4],
      when := [[.holds applicationDetected]], only := [[.holds applicationDetected]],
      says := "the application that started or stopped, as 5.4.11 says" },
    { name := "UE IP address", type := 93, need := .conditional, on := [.sxc, .n4],
      when := [[.holds applicationDetected], [.holds "no UE IP address was provisioned in the PDI"]], only := [[.holds applicationDetected], [.holds "no UE IP address was provisioned in the PDI"]],
      says := "the UE IP address of the traffic" },
    { name := "Network Instance", type := 22, need := .conditional, on := [.sxc, .n4],
      when := [[.holds applicationDetected], [.holds "no UE IP address was provisioned in the PDI"], [.holds "the UP function uses several PDNs with overlapping IP addresses"]],
      only := [[.holds applicationDetected], [.holds "no UE IP address was provisioned in the PDI"], [.holds "the UP function uses several PDNs with overlapping IP addresses"]],
      says := "the network instance of the traffic" }] ++ usageReportRows.drop 7 ++ [
    queryReferenceRow,
    { name := "Event Time Stamp", type := 156, need := .conditional, on := [.sxb, .sxc, .n4], several := true,
      when := [[.holds "the report is about an event"]], only := [[.holds "the report is about an event"]],
      says := "when the event occurred, one element for each time" },
    ethernetTrafficRow,
    { name := "Join IP Muticast Information", type := 189, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the UPF added the PDU session to the downlink replication tree of a new IP multicast flow"]], only := [[.holds "the UPF added the PDU session to the downlink replication tree of a new IP multicast flow"]],
      says := "an IP multicast flow added, one element for each" },
    { name := "Leave IP Muticast Information", type := 190, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the UPF removed the PDU session from the downlink replication tree of an IP multicast flow"]], only := [[.holds "the UPF removed the PDU session from the downlink replication tree of an IP multicast flow"]],
      says := "an IP multicast flow removed, one element for each" },
    { name := "Predefined Rules Name", type := 299, need := .optional, on := [.sxb, .n4], several := true,
      only := [[.holds "the report is of a predefined URR activated by an Activate Predefined Rules of a Create PDR or Update PDR"]],
      says := "a predefined rule with which the URR is associated, one element for each" }]
  -- Table 7.5.8.3-2: Application Detection Information
  | .group 68 => [
    { name := "Application ID", type := 24, need := .mandatory, on := [.sxb, .sxc, .n4],
      says := "the application whose traffic started or stopped" },
    { name := "Application Instance ID", type := 91, need := .conditional, on := [.sxb, .sxc, .n4],
      when := [[.holds "the Reduced Application Detection Information flag is not set, and the start is reported with flow information deducible, or the stop of an application whose start had it"]],
      only := [[.holds "the Reduced Application Detection Information flag is not set, and the start is reported with flow information deducible, or the stop of an application whose start had it"]],
      says := "the application instance" },
    { name := "Flow Information", type := 92, need := .conditional, on := [.sxb, .sxc, .n4],
      when := [[.holds "the Reduced Application Detection Information flag is not set, and the start is reported with flow information deducible"]],
      says := "the flow information of the application" },
    { name := "PDR ID", type := 56, need := .optional, on := [.sxb, .sxc, .n4],
      says := "the PDR that the traffic of the application matches" }]
  -- Table 7.5.8.3-3: Ethernet Traffic Information
  | .group 143 => [
    { name := "MAC Addresses Detected", type := 144, need := .conditional, on := [.n4], several := true,
      when := [[.holds "new MAC addresses are detected as source of uplink frames of the UE"]], only := [[.holds "new MAC addresses are detected as source of uplink frames of the UE"]],
      says := "a list of MAC addresses newly detected, one element for each list, such as for each VLAN tag" },
    { name := "MAC Addresses Removed", type := 145, need := .conditional, on := [.n4], several := true,
      when := [[.holds "MAC addresses are inactive for longer than the Ethernet inactivity timer"]], only := [[.holds "MAC addresses are inactive for longer than the Ethernet inactivity timer"]],
      says := "a list of MAC addresses removed, one element for each list, such as for each VLAN tag" }]
  -- Tables 7.5.8.3-4 and 7.5.8.3-5: Join and Leave IP Multicast Information
  | .group 189 => [
    { name := "IP Multicast Address", type := 191, need := .mandatory, on := [.n4],
      says := "the IP multicast address of the flow added" },
    { name := "Source IP Address", type := 192, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the source specific address of the flow is available"]], only := [[.holds "the source specific address of the flow is available"]],
      says := "a source specific address of the flow, one element for each" }]
  | .group 190 => [
    { name := "IP Multicast Address", type := 191, need := .mandatory, on := [.n4],
      says := "the IP multicast address of the flow removed" },
    { name := "Source IP Address", type := 192, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the source specific address of the flow is available"]], only := [[.holds "the source specific address of the flow is available"]],
      says := "a source specific address of the flow, one element for each" }]
  -- Table 7.5.8.4-1: Error Indication Report
  | .group 99 => [
    { name := "Remote F-TEID", type := 21, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      says := "the remote F-TEID of a bearer for which an Error Indication came, one element for each" }]
  -- Table 7.5.8.5-1: TSC Management Information in a PFCP Session Report Request
  | .group 201 => tscReportRows
  -- Table 7.5.8.6-1: Session Report in a PFCP Session Report Request
  | .group 214 => [
    { name := "SRR ID", type := 215, need := .mandatory, on := [.n4],
      says := "the SRR whose report it is" },
    { name := "Access Availability Report", type := 218, need := .conditional, on := [.n4],
      when := [[.holds "a change of access availability is to be reported"]], only := [[.holds "a change of access availability is to be reported"]],
      says := "an access type and whether it became available or unavailable" },
    { name := "QoS Monitoring Report", type := 247, need := .conditional, on := [.n4], several := true,
      when := [[.holds "a QoS monitoring report is to be reported"]], only := [[.holds "a QoS monitoring report is to be reported"]],
      says := "a QoS monitoring report, such as of one QoS flow or one GTP-U path, one element for each" },
    { name := "Traffic Parameter Measurement Report", type := 324, need := .conditional, on := [.n4], several := true,
      when := [[.holds "a traffic parameter measurement report is to be reported"]], only := [[.holds "a traffic parameter measurement report is to be reported"]],
      says := "a traffic parameter measurement report, such as of one QoS flow, one element for each" }]
  -- Table 7.5.8.6-2: Access Availability Report
  | .group 218 => [
    { name := "Access Availability Information", type := 219, need := .mandatory, on := [.n4], several := true, most := some 2,
      says := "an access type and whether it became available or not, one element for each of the 3GPP and non-3GPP accesses" }]
  -- Table 7.5.8.6-3: QoS Monitoring Report
  | .group 247 => [
    { name := "QFI", type := 124, need := .mandatory, on := [.n4],
      says := "the QoS flow whose monitoring is reported" },
    { name := "QoS Monitoring Measurement", type := 248, need := .mandatory, on := [.n4],
      says := "the measured packet delays, or that their measurement failed" },
    { name := "Redundant N3/N9 Transmission Information", type := 399, need := .conditional, on := [.n4],
      when := [[.holds "redundant N3/N9 transmission applies to the PDU session"]], only := [[.holds "redundant N3/N9 transmission applies to the PDU session"]],
      says := "the N3 or N9 path of the transmission" },
    { name := "Time Stamp", type := 156, need := .mandatory, on := [.n4],
      says := "when the information of the report was generated" },
    { name := "Start Time", type := 75, need := .optional, on := [.n4],
      says := "when the collection of the information of the report started" }]
  -- Table 7.5.8.6-4: Traffic Parameter Measurement Report
  | .group 324 => [
    { name := "QFI", type := 124, need := .mandatory, on := [.n4],
      says := "the QoS flow whose traffic parameters are reported" },
    { name := "N6 Jitter Measurement", type := 327, need := .conditional, on := [.n4],
      when := [[.holds "an N6 jitter measurement is available"]], only := [[.holds "an N6 jitter measurement is available"]],
      says := "the N6 jitter, with the downlink periodicity" },
    { name := "UL Periodicity", type := 329, need := .conditional, on := [.n4],
      when := [[.holds "the SMF asked to measure the uplink periodicity and it is available"]], only := [[.holds "the SMF asked to measure the uplink periodicity and it is available"]],
      says := "the uplink periodicity" },
    { name := "Time Stamp", type := 156, need := .mandatory, on := [.n4],
      says := "when the information of the report was generated" },
    { name := "Start Time", type := 75, need := .optional, on := [.n4],
      says := "when the collection of the information of the report started" }]
  -- Tables 7.5.8.6-5 to 7.5.8.6-7: Redundant N3/N9 Transmission Information, Local and Remote N3/N9 Tunnel Information
  | .group 399 => [
    { name := "Local N3/N9 Tunnel Information", type := 400, need := .mandatory, on := [.n4],
      says := "the local tunnel" },
    { name := "Remote N3/N9 Tunnel Information", type := 401, need := .mandatory, on := [.n4],
      says := "the tunnel of the remote GTP-U peer" }]
  | .group 400 => [
    { name := "F-TEID", type := 21, need := .mandatory, on := [.n4],
      says := "the local F-TEID that receives the uplink packets" },
    { name := "Network Instance", type := 22, need := .optional, on := [.n4],
      only := [[.holds "the PDR that receives the uplink packets has a network instance"]],
      says := "the network instance of that PDR" }]
  | .group 401 => [
    { name := "F-TEID", type := 21, need := .mandatory, on := [.n4],
      says := "the F-TEID of the remote GTP-U entity" },
    { name := "Network Instance", type := 22, need := .optional, on := [.n4],
      only := [[.holds "the FAR that reaches the remote GTP-U entity has a network instance"]],
      says := "the network instance of that FAR" }]
  -- Table 7.5.9.1-1: PFCP Session Report Response
  | .message .sessionReportResponse => [
    { causeRow with says := "whether the request is accepted or rejected" },
    offendingRow,
    { name := "Update BAR", type := 12, need := .conditional, on := [.sxa, .n4],
      when := [[.holds "the BAR created before for the session is to change"]], only := [[.holds "the BAR created before for the session is to change"]],
      says := "the BAR that changes; one that does not change has none" },
    { name := "PFCPSRRsp-Flags", type := 50, need := .conditional, on := [.sxa, .n4],
      when := [[.someBitSet 50]], only := [[.someBitSet 50]],
      says := "the flags of the response, at least one of them at 1" },
    { name := "CP F-SEID", type := 57, need := .optional, on := [.n4, .n4mb],
      when := [[.upAnnounces .smfSetSessions], [.causeIs 1]], only := [[.upAnnounces .smfSetSessions], [.causeIs 1]],
      says := "the new F-SEID that the UPF uses in the later messages of the session, as 5.22 says" },
    { name := "N4-u F-TEID", type := 21, need := .optional, on := [.n4],
      when := [[.upAnnounces .smfSetSessions], [.causeIs 1]], only := [[.upAnnounces .smfSetSessions], [.causeIs 1]],
      says := "the new N4-u F-TEID to which the UPF forwards data towards the SMF" },
    { name := "Alternative SMF IP Address", type := 178, need := .optional, on := [.n4, .n4mb], several := true,
      when := [[.upAnnounces .smfSetSessions], [.causeIs 78]], only := [[.upAnnounces .smfSetSessions], [.causeIs 78]],
      says := "the IP address of the new SMF to contact, as 5.22 says" },
    { name := "PGW-C/SMF FQ-CSID", type := 65, need := .optional, on := [.sxb, .n4], nodeType := some 2,
      when := [[.holds "the alternative SMF or PGW-C restores the sessions of PGW-C or SMF FQ-CSIDs, as 5.22.4 says"], [.causeIs 1]],
      only := [[.holds "the alternative SMF or PGW-C restores the sessions of PGW-C or SMF FQ-CSIDs, as 5.22.4 says"], [.causeIs 1]],
      says := "a new PGW-C or SMF FQ-CSID of the session, in place of the earlier one" },
    { name := "Group Id", type := 291, need := .optional, on := [.sxb, .n4],
      when := [[.holds "the alternative SMF or PGW-C restores the sessions of Group Ids, as 5.22.4 says"], [.causeIs 1]],
      only := [[.holds "the alternative SMF or PGW-C restores the sessions of Group Ids, as 5.22.4 says"], [.causeIs 1]],
      says := "a new Group Id of the session, in place of the earlier one" },
    { name := "Node ID", type := 60, need := .recommended, on := [.n4, .n4mb],
      when := [[.alongside 57]], only := [[.alongside 57]],
      says := "the Node ID of the SMF or MB-SMF that took over the session and gave the CP F-SEID" },
    { name := "Alternative SMF IP Address", type := 178, need := .optional, on := [.n4],
      says := "an alternative SMF IP address" }]
  -- Table 7.5.9.2-1: Update BAR in a PFCP Session Report Response
  | .group 12 => [
    { name := "BAR ID", type := 88, need := .mandatory, on := [.sxa, .n4],
      says := "the BAR to change" },
    { name := "Downlink Data Notification Delay", type := 46, need := .conditional, on := [.sxa],
      when := [[.upAnnounces .notificationDelay], [.changes]],
      says := "the delay between a buffered downlink packet and the notification of the CP function" },
    { name := "DL Buffering Duration", type := 47, need := .conditional, on := [.sxa, .n4],
      when := [[.upAnnounces .bufferingDuration], [.holds extendedBuffering]], only := [[.upAnnounces .bufferingDuration], [.holds extendedBuffering]],
      says := "how long the UP function buffers downlink packets, without notifying the CP function again unless the EDBN flag is there" },
    { name := "DL Buffering Suggested Packet Count", type := 48, need := .optional, on := [.sxa, .n4],
      when := [[.holds extendedBuffering]], only := [[.holds extendedBuffering]],
      says := "how many downlink packets the UP function should buffer at most" },
    { name := "Suggested Buffering Packets Count", type := 140, need := .optional, on := [.sxb, .sxc, .n4],
      when := [[.upAnnounces .packetBuffering]], only := [[.upAnnounces .packetBuffering]],
      says := "how many packets to buffer at most; the UP function discards those beyond" },
    { name := "Extended DL Buffering Notification Policy", type := 346, need := .optional, on := [.n4],
      when := [[.alongside 47]], only := [[.alongside 47]],
      says := "the EDBN flag of the notification policy during the extended buffering" }]
  | _ => []

end FiveG.Pfcp
