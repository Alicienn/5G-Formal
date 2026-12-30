import FiveG.Pfcp.SessionTablesF

/-! The tables of the grouped elements of the PFCP Session Modification Request from the Update URR on (29.244 7.5.4.4 to 7.5.4.22), in the form of `NodeTables.lean`. -/
namespace FiveG.Pfcp

def extendedBuffering : String := "the UP function is to buffer downlink data for an extended time"

/-- The rows of an Update of the forwarding over one access of a MAR: Tables 7.5.4.16-2 and 7.5.4.16-3, the same. -/
def accessUpdateRows : List ElementRow := [
    { name := "FAR ID", type := 108, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the FAR for this access" },
    { name := "Weight", type := 173, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the new weight of the FAR" },
    { name := "Priority", type := 174, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the new priority of the FAR" },
    { name := "URR ID", type := 81, need := .conditional, on := [.n4], several := true, when := [[.changes]],
      says := "all the URRs of this access, one element for each" },
    { name := "RAT Type", type := 275, need := .optional, on := [.n4], when := [[.changes]],
      says := "the new RAT type" }]

/-- The rows of the tables of 29.244 7.5.4.4 to 7.5.4.22. -/
def Container.updateRows : Container → List ElementRow
  -- Table 7.5.4.4-1: Update URR
  | .group 13 => [
    { name := "URR ID", type := 81, need := .mandatory, on := [.sxa, .sxb, .sxc, .n4],
      says := "the URR to change" },
    { name := "Measurement Method", type := 62, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], when := [[.changes]],
      says := "whether volume, duration, both or events are measured" },
    { name := "Reporting Triggers", type := 37, need := .conditional, on := allInterfaces, when := [[.changes]],
      says := "what makes the UP function report the usage" },
    { name := "Measurement Period", type := 64, need := .conditional, on := allInterfaces, when := [[.changes]],
      says := "the period of the usage reports" },
    { name := "Volume Threshold", type := 31, need := .conditional, on := allInterfaces, when := [[.changes]],
      says := "the volume after which the usage is reported" },
    { name := "Volume Quota", type := 73, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the volume quota" },
    { name := "Time Threshold", type := 32, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], when := [[.changes]],
      says := "the time of use after which the usage is reported" },
    { name := "Time Quota", type := 74, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the time quota" },
    { name := "Event Threshold", type := 149, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the number of events after which the UP function reports" },
    { name := "Event Quota", type := 148, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the event quota" },
    { name := "Quota Holding Time", type := 71, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the quota holding time" },
    { name := "Dropped DL Traffic Threshold", type := 72, need := .conditional, on := [.sxa, .n4], when := [[.changes]],
      says := "the threshold of dropped downlink traffic" },
    { name := "Quota Validity Time", type := 181, need := .conditional, on := [.sxb, .n4],
      when := [[.holds "no quota validity time was sent before for the URR", .changes]],
      says := "the quota validity time" },
    { name := "Monitoring Time", type := 33, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], when := [[.changes]],
      says := "when the UP function applies the volume or time threshold again" },
    { name := "Subsequent Volume Threshold", type := 34, need := .conditional, on := [.sxa, .sxb, .sxc, .n4],
      when := [[.changes], [.holds "the URR measures volume"]],
      says := "the volume threshold after the monitoring time" },
    { name := "Subsequent Time Threshold", type := 35, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], when := [[.changes]],
      says := "the time threshold after the monitoring time" },
    { name := "Subsequent Volume Quota", type := 121, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the volume quota after the monitoring time" },
    { name := "Subsequent Time Quota", type := 122, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the time quota after the monitoring time" },
    { name := "Subsequent Event Threshold", type := 151, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the event threshold after the monitoring time" },
    { name := "Subsequent Event Quota", type := 150, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the event quota after the monitoring time" },
    { name := "Inactivity Detection Time", type := 36, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the inactivity period after which the time measurement is suspended" },
    { name := "Linked URR ID", type := 82, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], several := true,
      when := [[.flag 37 8]], only := [[.flag 37 8]],
      says := "a URR linked to this one, as 5.2.2.4 says, one element for each" },
    { name := "Measurement Information", type := 100, need := .conditional, on := [.sxa, .sxb, .sxc, .n4],
      when := [[.someBitSet 100, .changes]], only := [[.someBitSet 100, .changes]],
      says := "the flags of the measurement: at least one at 1, or all at 0 when the last ones go from 1 to 0" },
    { name := "Time Quota Mechanism", type := 115, need := .conditional, on := [.sxb], when := [[.changes]],
      says := "whether the time is measured by CTP or DTP" },
    { name := "Aggregated URRs", type := 118, need := .conditional, on := [.sxb], several := true, when := [[.changes]],
      says := "an aggregated URR of the complete list, one element for each" },
    { name := "FAR ID for Quota Action", type := 108, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.changes]],
      says := "the FAR that the UP function applies instead when a quota is exhausted" },
    { name := "FAR ID for Quota Action", type := 108, need := .optional, on := [.sxb, .sxc, .n4],
      when := [[.holds "a volume, time or event quota is newly provisioned in the URR"], [.upAnnounces .quotaAction]],
      says := "the FAR that the UP function applies instead when a quota is exhausted" },
    { name := "Ethernet Inactivity Timer", type := 146, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the Ethernet inactivity period" },
    { name := "Additional Monitoring Time", type := 147, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], several := true, when := [[.changes]],
      says := "one of the full set of additional monitoring times, which replaces the set provisioned before, one element for each" },
    { name := "Number of Reports", type := 182, need := .optional, on := [.sxa, .sxb, .sxc, .n4], when := [[.changes]],
      says := "how many usage reports the URR generates" },
    { name := "Exempted Application ID for Quota Action", type := 24, need := .conditional, on := [.sxb, .sxc, .n4], several := true, when := [[.changes]],
      says := "an application of the complete list that escapes the FAR for quota action, one element for each" },
    { name := "Exempted SDF Filter for Quota Action", type := 23, need := .conditional, on := [.sxb, .sxc, .n4], several := true, when := [[.changes]],
      says := "an SDF filter of the complete list that escapes the FAR for quota action, one element for each" },
    { name := "User Plane Inactivity Timer", type := 117, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the user plane inactivity timer of the URR" }]
  -- Table 7.5.4.5-1: Update QER
  | .group 14 => [
    { name := "QER ID", type := 109, need := .mandatory, on := [.sxb, .sxc, .n4, .n4mb],
      says := "the QER to change" },
    { name := "QER Correlation ID", type := 28, need := .conditional, on := [.sxb, .n4], when := [[.changes]],
      says := "the QER correlation ID" },
    { name := "Gate Status", type := 25, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], when := [[.changes]],
      says := "whether packets pass or are discarded, uplink and downlink" },
    { name := "Maximum Bitrate", type := 26, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], when := [[.changes]],
      says := "the uplink or downlink MBR to enforce" },
    { name := "Guaranteed Bitrate", type := 27, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], when := [[.changes]],
      says := "the authorized uplink or downlink GBR" },
    { name := "Packet Rate", type := 94, need := .conditional, on := [.sxb, .n4], when := [[.changes]],
      says := "the maximum packet rate" },
    { name := "DL Flow Level Marking", type := 97, need := .conditional, on := [.sxb, .sxc], when := [[.changes]],
      says := "the marking of downlink flows" },
    { name := "QoS flow identifier", type := 124, need := .conditional, on := [.n4, .n4mb], when := [[.changes]],
      says := "the QFI" },
    { name := "Reflective QoS", type := 123, need := .conditional, on := [.n4], when := [[.changes]],
      says := "whether reflective QoS is activated or deactivated" },
    { name := "Paging Policy Indicator", type := 158, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the PPI value to set" },
    { name := "Averaging Window", type := 157, need := .optional, on := [.n4], when := [[.changes]],
      says := "the averaging window to use" },
    { name := "QER Control Indications", type := 251, need := .conditional, on := [.sxb, .n4],
      when := [[.holds "the CP function gives new QoS enforcement control information"]], only := [[.holds "the CP function gives new QoS enforcement control information"]],
      says := "the QoS enforcement control flags" },
    { name := "QER Indications", type := 319, need := .conditional, on := [.n4],
      when := [[.holds "the CP function gives new QER indications"]], only := [[.holds "the CP function gives new QER indications"]],
      says := "the flags of the QER; one at 0 that was at 1 stops its marking" },
    { name := "PDU Set Importance for N6-unmarked PDUs", type := 403, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the PDU set importance of the N6 PDUs outside a PDU set, which the UPF uses in place of its configured value" }]
  -- Tables 7.5.4.6-1 to 7.5.4.10-1: Remove PDR, Remove FAR, Remove URR, Remove QER, Query URR
  | .group 15 => [{ name := "PDR ID", type := 56, need := .mandatory, on := allInterfaces, says := "the PDR to delete" }]
  | .group 16 => [{ name := "FAR ID", type := 108, need := .mandatory, on := allInterfaces, says := "the FAR to delete" }]
  | .group 17 => [{ name := "URR ID", type := 81, need := .mandatory, on := allInterfaces, says := "the URR to delete" }]
  | .group 18 => [{ name := "QER ID", type := 109, need := .mandatory, on := [.sxb, .sxc, .n4, .n4mb], says := "the QER to delete" }]
  | .group 77 => [{ name := "URR ID", type := 81, need := .mandatory, on := allInterfaces, says := "the URR whose usage is asked for" }]
  -- Table 7.5.4.11-1: Update BAR in a PFCP Session Modification Request
  | .group 86 => [
    { name := "BAR ID", type := 88, need := .mandatory, on := [.sxa, .n4],
      says := "the BAR to change" },
    { name := "Downlink Data Notification Delay", type := 46, need := .conditional, on := [.sxa],
      when := [[.upAnnounces .notificationDelay], [.changes]],
      says := "the delay between a buffered downlink packet and the notification of the CP function" },
    { name := "Suggested Buffering Packets Count", type := 140, need := .optional, on := [.sxb, .sxc, .n4],
      when := [[.upAnnounces .packetBuffering]], only := [[.upAnnounces .packetBuffering]],
      says := "how many packets to buffer at most; the UP function discards those beyond" },
    { name := "DL Buffering Duration", type := 47, need := .conditional, on := [.sxa, .n4],
      when := [[.upAnnounces .bufferingInModification], [.holds extendedBuffering]], only := [[.upAnnounces .bufferingInModification], [.holds extendedBuffering]],
      says := "how long the UP function buffers downlink packets, without notifying the CP function again unless the EDBN flag is there" },
    { name := "DL Buffering Suggested Packet Count", type := 48, need := .optional, on := [.sxa, .n4],
      when := [[.upAnnounces .bufferingInModification], [.holds extendedBuffering]], only := [[.upAnnounces .bufferingInModification], [.holds extendedBuffering]],
      says := "how many downlink packets the UP function should buffer at most" },
    { name := "MT-EDT Control Information", type := 249, need := .optional, on := [.sxa],
      says := "that the SGW-U reports the total size of the downlink data packets" },
    { name := "MT-SDT Control Information", type := 347, need := .optional, on := [.n4],
      says := "that the UPF reports the total size of the downlink data packets of each QoS flow" },
    { name := "Extended DL Buffering Notification Policy", type := 346, need := .optional, on := [.n4],
      when := [[.alongside 47]], only := [[.alongside 47]],
      says := "the EDBN flag of the notification policy during the extended buffering" }]
  -- Table 7.5.4.12-1: Remove BAR
  | .group 87 => [{ name := "BAR ID", type := 88, need := .mandatory, on := [.sxa, .n4], says := "the BAR to delete" }]
  -- Table 7.5.4.13-1: Update Traffic Endpoint
  | .group 129 => [
    { name := "Traffic Endpoint ID", type := 131, need := .mandatory, on := allInterfaces,
      says := "the traffic endpoint to change" },
    { name := "Local F-TEID", type := 21, need := .conditional, on := [.sxa, .n4], when := [[.changes]],
      says := "the new local F-TEID" },
    { name := "Network Instance", type := 22, need := .optional, on := allInterfaces,
      says := "the network instance that the packet is to match" },
    { name := "Redundant Transmission Detection Parameters", type := 255, need := .conditional, on := [.n4], when := [[.changes]],
      says := "what the UP function needs to receive redundant uplink packets" },
    { name := "UE IP address", type := 93, need := .conditional, on := [.sxb, .sxc, .n4], several := true, severalWhen := [[.upAnnounces .prefixLengths]],
      when := [[.changes]],
      says := "the UE IP addresses, in place of those stored for the traffic endpoint; several with IP6PL in 5GC" },
    { name := "Framed-Route", type := 153, need := .conditional, on := [.sxb, .n4], several := true,
      when := [[.upAnnounces .framedRouting], [.changes]], only := [[.upAnnounces .framedRouting]],
      says := "a framed route" },
    { name := "Framed-Routing", type := 154, need := .conditional, on := [.sxb, .n4],
      when := [[.upAnnounces .framedRouting], [.holds endpointOfDownlinkPdr], [.changes]], only := [[.upAnnounces .framedRouting], [.holds endpointOfDownlinkPdr]],
      says := "how the UP function routes the framed routes" },
    { name := "Framed-IPv6-Route", type := 155, need := .conditional, on := [.sxb, .n4], several := true,
      when := [[.upAnnounces .framedRouting], [.changes]], only := [[.upAnnounces .framedRouting]],
      says := "a framed IPv6 route" },
    { name := "QFI", type := 124, need := .conditional, on := [.n4], several := true,
      when := [[.changes], [.upAnnounces .severalEndpoints]], only := [[.upAnnounces .severalEndpoints]],
      says := "a QFI of the full set that packets from the traffic endpoint are to match" },
    { name := "Source Interface Type", type := 160, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], when := [[.changes]],
      says := "the 3GPP interface type of the traffic endpoint" },
    { name := "RAT Type", type := 275, need := .optional, on := [.n4],
      when := [[.holds maSession], [.holds "the RAT of the uplink PDRs changes"]], only := [[.holds maSession], [.holds "the RAT of the uplink PDRs changes"]],
      says := "the new RAT type of the uplink PDRs" }]
  -- Tables 7.5.4.14-1, 7.5.4.15-1: Remove Traffic Endpoint, Remove MAR
  | .group 130 => [{ name := "Traffic Endpoint ID", type := 131, need := .mandatory, on := allInterfaces, says := "the traffic endpoint to delete" }]
  | .group 168 => [{ name := "MAR ID", type := 170, need := .mandatory, on := [.n4], says := "the MAR to delete" }]
  -- Table 7.5.4.16-1: Update MAR
  | .group 169 => [
    { name := "MAR ID", type := 170, need := .mandatory, on := [.n4],
      says := "the MAR to change" },
    { name := "Steering Functionality", type := 171, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the steering functionality" },
    { name := "Steering Mode", type := 172, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the steering mode" },
    { name := "Update 3GPP Access Forwarding Action Information", type := 175, need := .conditional, on := [.n4],
      when := [[.holds "the forwarding over 3GPP access was provisioned before"], [.changes]],
      says := "the changes of the forwarding over 3GPP access" },
    { name := "Update 3GPP Access Forwarding Action Information", type := 175, need := .conditional, on := [.n4],
      when := [[.holds "the UE deregisters from 3GPP access whose forwarding was provisioned before"]],
      says := "a null length, which removes the forwarding over 3GPP access" },
    { name := "Update Non-3GPP Access Forwarding Action Information", type := 176, need := .conditional, on := [.n4],
      when := [[.holds "the forwarding over non-3GPP access was provisioned before"], [.changes]],
      says := "the changes of the forwarding over non-3GPP access" },
    { name := "Update Non-3GPP Access Forwarding Action Information", type := 176, need := .conditional, on := [.n4],
      when := [[.holds "the UE deregisters from non-3GPP access whose forwarding was provisioned before"]],
      says := "a null length, which removes the forwarding over non-3GPP access" },
    { name := "3GPP Access Forwarding Action Information", type := 166, need := .conditional, on := [.n4],
      when := [[.holds "the UE registers to 3GPP access, which is added"]], only := [[.holds "the UE registers to 3GPP access, which is added"]],
      says := "the forwarding over 3GPP access" },
    { name := "Non-3GPP Access Forwarding Action Information", type := 167, need := .conditional, on := [.n4],
      when := [[.holds "the UE registers to non-3GPP access, which is added"]], only := [[.holds "the UE registers to non-3GPP access, which is added"]],
      says := "the forwarding over non-3GPP access" },
    { name := "Threshold values", type := 288, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the threshold values" },
    { name := "Steering Mode Indicator", type := 289, need := .conditional, on := [.n4],
      when := [[.someBitSet 289, .changes]], only := [[.someBitSet 289, .changes]],
      says := "the flags of the steering mode: at least one at 1, or all at 0 when the last ones go from 1 to 0" },
    { name := "Transport Mode", type := 333, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the transport mode of the MPQUIC functionality" }]
  -- Tables 7.5.4.16-2 and 7.5.4.16-3
  | .group 175 => accessUpdateRows
  | .group 176 => accessUpdateRows
  -- Table 7.5.4.18-1: TSC Management Information in a PFCP Session Modification Request
  | .group 199 => [
    { name := "Port Management Information Container", type := 202, need := .optional, on := [.n4],
      says := "a port management information container" },
    { name := "User Plane Node Management Information Container", type := 266, need := .optional, on := [.n4],
      says := "a user plane node management information container" },
    { name := "NW-TT Port Number", type := 197, need := .conditional, on := [.n4],
      when := [[.alongside 202]], only := [[.alongside 202]],
      says := "the NW-TT port of the port management information container" },
    { name := "Direct Reporting Information", type := 295, need := .conditional, on := [.n4],
      when := [[.upAnnounces .directTscReporting], [.holds "the UPF reports TSC management information events directly to a TSN AF or TSCTSF"]],
      only := [[.upAnnounces .directTscReporting], [.holds "the UPF reports TSC management information events directly to a TSN AF or TSCTSF"]],
      says := "how the UPF reports directly, as 5.26.3.2 says" }]
  -- Table 7.5.4.18-2: Direct Reporting Information in a TSC Management Information
  | .groupIn 199 295 => [
    { name := "Event Notification URI", type := 296, need := .mandatory, on := [.n4],
      says := "the URI to which the UPF sends its event notifications" },
    { name := "Notification Correlation ID", type := 297, need := .conditional, on := [.n4],
      when := [[.holds "the notification correlation ID is available"]], only := [[.holds "the notification correlation ID is available"]],
      says := "the correlation ID that the UPF puts in its event notifications" },
    { name := "Notification Binding Indication", type := 402, need := .conditional, on := [.n4],
      when := [[.holds "the binding indication of the notification URI is available"]], only := [[.holds "the binding indication of the notification URI is available"]],
      says := "the binding indication of the notification URI" }]
  -- Table 7.5.4.19-1: Remove SRR
  | .group 211 => [{ name := "SRR ID", type := 215, need := .mandatory, on := [.n4], says := "the SRR to delete" }]
  -- Table 7.5.4.20-1: Update SRR
  | .group 213 => [
    { name := "SRR ID", type := 215, need := .mandatory, on := [.n4],
      says := "the SRR to change" },
    { name := "Access Availability Control Information", type := 216, need := .conditional, on := [.n4], when := [[.changes]],
      says := "the full access availability control information, which replaces the one provisioned before" },
    { name := "QoS Monitoring per QoS flow Control Information", type := 242, need := .conditional, on := [.n4], several := true, when := [[.changes]],
      says := "one of the full set of QoS monitoring control information, which replaces the set provisioned before, one element for each" },
    { name := "Direct Reporting Information", type := 295, need := .conditional, on := [.n4], when := [[.changes]],
      says := "how the UPF reports directly to the consumer" },
    { name := "Traffic Parameter Measurement Control Information", type := 323, need := .conditional, on := [.n4], several := true, when := [[.changes]],
      says := "one of the full set of traffic parameter measurement control information, which replaces the set provisioned before, one element for each" }]
  -- Table 7.5.4.21-1: Ethernet Context Information
  | .group 254 => [
    { name := "MAC Addresses Detected", type := 144, need := .mandatory, on := [.n4], several := true,
      says := "a list of MAC addresses to associate with the PDU session, one element for each list, such as for each VLAN tag" }]
  -- Table 7.5.4.22-1: Query Packet Rate Status
  | .group 263 => [{ name := "QER ID", type := 109, need := .mandatory, on := [.sxb, .n4], says := "the QER whose packet rate status is asked for" }]
  | _ => []

end FiveG.Pfcp
