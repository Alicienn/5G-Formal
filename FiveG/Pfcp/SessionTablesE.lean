import FiveG.Pfcp.NodeTables

/-! The tables of the Create MAR, Create SRR, Provide ATSSS Control Information and Provide RDS Configuration Information (29.244 7.5.2.8 to 7.5.2.11), and those of the PFCP Session Establishment Response (7.5.3), in the form of `NodeTables.lean`.
Values read in the elements beside (8.2.124, 8.2.125, 8.2.167, 8.2.168): the Steering Functionality, type 171, is 0 for ATSSS-LL, 1 MPTCP, 2 MPQUIC-UDP, 3 MPQUIC-IP, 4 MPQUIC-E; the Steering Mode, type 172, 0 for Active-Standby, 1 Smallest Delay, 2 Load Balancing, 3 Priority-based, 4 Redundant. Requested QoS Monitoring, type 243: DLPD, ULPD, RPPD, GTPUPM, DLCI, ULCI, DLDR, ULDR are bits 1 to 8. Reporting Frequency, type 244: EVETT bit 1, PERIO bit 2. -/
namespace FiveG.Pfcp

def packetDelay : List Condition := [.flag 243 1, .flag 243 2, .flag 243 3]
def maSession : String := "the session is for an MA PDU session"

/-- The row of the Load Control Information in a session related message of the UP function. -/
def loadControlRow : ElementRow :=
  { name := "Load Control Information", type := 51, need := .optional, on := allInterfaces,
    when := [[.holds "the UP function supports load control and the network activated it"]], only := [[.holds "the UP function supports load control and the network activated it"]],
    says := "the load of the UP function, as Table 7.5.3.3-1 says" }
/-- The row of the Overload Control Information in a session related message of the UP function. -/
def overloadControlRow : ElementRow :=
  { name := "Overload Control Information", type := 54, need := .optional, on := allInterfaces,
    when := [[.holds "the UP function supports overload control and the network activated it"], [.holds "the UP function is in overload"]],
    only := [[.holds "the UP function supports overload control and the network activated it"], [.holds "the UP function is in overload"]],
    says := "the overload of the UP function, as Table 7.5.3.4-1 says" }

/-- The rows of one access of a MAR: Tables 7.5.2.8-2 and 7.5.2.8-3, the same. -/
def accessForwardingRows : List ElementRow := [
    { name := "FAR ID", type := 108, need := .mandatory, on := [.n4],
      says := "the FAR for this access, unique among the FARs of the session" },
    { name := "Weight", type := 173, need := .conditional, on := [.n4],
      when := [[.holds "the steering mode of the MAR is load balancing"]], only := [[.holds "the steering mode of the MAR is load balancing"]],
      says := "the weight of the FAR; the weights of the FARs of both accesses add up to 100, and are the default shares when autonomous load balancing is allowed" },
    { name := "Priority", type := 174, need := .conditional, on := [.n4],
      when := [[.holds "the steering mode of the MAR is active-standby", .holds "the steering mode of the MAR is priority-based"]],
      says := "Active, Standby or No Standby in active-standby mode, High or Low in priority-based mode, Primary or Secondary in redundant mode; the two accesses have different values" },
    { name := "Priority", type := 174, need := .optional, on := [.n4],
      when := [[.holds "the steering mode of the MAR is redundant"]],
      says := "Primary or Secondary; the two accesses have different values" },
    { name := "URR ID", type := 81, need := .optional, on := [.n4], several := true,
      says := "a URR of the FAR, other than those of the PDR, for separate usage reports of each access, one element for each" },
    { name := "RAT Type", type := 275, need := .optional, on := [.n4],
      when := [[.holds "the FAR is for the downlink"]], only := [[.holds "the FAR is for the downlink"]],
      says := "the RAT type that the downlink FAR uses now, for statistics" }]

/-- The rows of the tables of 29.244 7.5.2.8 to 7.5.3.7. -/
def Container.establishedRows : Container → List ElementRow
  -- Table 7.5.2.8-1: Create MAR
  | .group 165 => [
    { name := "MAR ID", type := 170, need := .mandatory, on := [.n4],
      says := "an identifier of the MAR, unique among the MARs of the session" },
    { name := "Steering Functionality", type := 171, need := .mandatory, on := [.n4],
      says := "the steering functionality that applies" },
    { name := "Steering Mode", type := 172, need := .mandatory, on := [.n4],
      says := "the steering mode" },
    { name := "3GPP Access Forwarding Action Information", type := 166, need := .conditional, on := [.n4],
      when := [[.holds "the UE is registered for 3GPP access"], [.notHolds "the steering mode is active-standby, non-3GPP access is the active one and 3GPP access is not the standby"]],
      says := "the forwarding over 3GPP access" },
    { name := "3GPP Access Forwarding Action Information", type := 166, need := .optional, on := [.n4],
      when := [[.holds "the steering mode is active-standby, non-3GPP access is the active one and 3GPP access is not the standby"]],
      says := "the forwarding over 3GPP access" },
    { name := "Non-3GPP Access Forwarding Action Information", type := 167, need := .conditional, on := [.n4],
      when := [[.holds "the UE is registered for non-3GPP access"], [.notHolds "the steering mode is active-standby, 3GPP access is the active one and non-3GPP access is not the standby"]],
      says := "the forwarding over non-3GPP access" },
    { name := "Non-3GPP Access Forwarding Action Information", type := 167, need := .optional, on := [.n4],
      when := [[.holds "the steering mode is active-standby, 3GPP access is the active one and non-3GPP access is not the standby"]],
      says := "the forwarding over non-3GPP access" },
    { name := "Threshold Values", type := 288, need := .conditional, on := [.n4],
      when := [[.holds "the steering mode is load balancing with fixed split percentages", .valueIs 172 3], [.holds "threshold values are available"]], only := [[.without 289]],
      says := "an RTT, a packet loss rate or both; in redundant mode one of them, not both" },
    { name := "Threshold Values", type := 288, need := .optional, on := [.n4],
      when := [[.valueIs 172 4]], only := [[.without 289]],
      says := "a maximum RTT or a maximum packet loss rate, not both" },
    { name := "Steering Mode Indicator", type := 289, need := .conditional, on := [.n4],
      when := [[.someBitSet 289]], only := [[.someBitSet 289], [.without 288]],
      says := "the flags of the steering mode, at least one of them at 1" },
    { name := "Transport Mode", type := 333, need := .conditional, on := [.n4],
      when := [[.valueIs 171 2, .valueIs 171 3, .valueIs 171 4]], only := [[.valueIs 171 2, .valueIs 171 3, .valueIs 171 4]],
      says := "the transport mode of the MPQUIC functionality" }]
  -- Tables 7.5.2.8-2 and 7.5.2.8-3
  | .group 166 => accessForwardingRows
  | .group 167 => accessForwardingRows
  -- Table 7.5.2.9-1: Create SRR
  | .group 212 => [
    { name := "SRR ID", type := 215, need := .mandatory, on := [.n4],
      says := "an identifier of the SRR, unique among the SRRs of the session" },
    { name := "Access Availability Control Information", type := 216, need := .conditional, on := [.n4],
      when := [[.holds "the UPF is to report when an access type becomes available or unavailable"]], only := [[.holds "the UPF is to report when an access type becomes available or unavailable"]],
      says := "what to report of the availability of the accesses, as 5.20.4.2 says" },
    { name := "QoS Monitoring per QoS flow Control Information", type := 242, need := .conditional, on := [.n4], several := true,
      when := [[.holds "QoS monitoring reporting per QoS flow is triggered"]], only := [[.holds "QoS monitoring reporting per QoS flow is triggered"]],
      says := "the QoS monitoring of one QoS flow or of some of its QoS parameters, one element for each, as 5.39.2 says" },
    { name := "Direct Reporting Information", type := 295, need := .conditional, on := [.n4],
      when := [[.upAnnounces .directReporting], [.holds "the UPF reports QoS monitoring events directly to the consumer, alone or besides the SMF"]],
      only := [[.upAnnounces .directReporting], [.holds "the UPF reports QoS monitoring events directly to the consumer, alone or besides the SMF"]],
      says := "how the UPF reports directly to the consumer, as 5.33.5 says" },
    { name := "Traffic Parameter Measurement Control Information", type := 323, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the SMF asks the UPF to measure traffic parameters of QoS flows"]], only := [[.holds "the SMF asks the UPF to measure traffic parameters of QoS flows"]],
      says := "the measurement of traffic parameters for some QoS flows, one element for each, as 5.37 and 5.38.4 say" },
    { name := "Reporting Control Information", type := 389, need := .conditional, on := [.n4],
      when := [[.holds "a specific reporting control applies to the SRR"]], only := [[.holds "a specific reporting control applies to the SRR"]],
      says := "the reporting control of the SRR" }]
  -- Table 7.5.2.9-2: Access Availability Control Information
  | .group 216 => [
    { name := "Requested Access Availability Information", type := 217, need := .mandatory, on := [.n4],
      says := "what is to be reported" }]
  -- Table 7.5.2.9-3: QoS Monitoring per QoS flow Control Information
  | .group 242 => [
    { name := "QFI", type := 124, need := .mandatory, on := [.n4], several := true,
      says := "a QoS flow to monitor, one element for each" },
    { name := "Requested QoS Monitoring", type := 243, need := .mandatory, on := [.n4],
      says := "the QoS parameters to measure: packet delays and whether by GTP-U path monitoring, congestion, data rate or available bitrate, in each direction" },
    { name := "Reporting Frequency", type := 244, need := .mandatory, on := [.n4],
      says := "whether the reports are triggered by events or periodic" },
    { name := "Packet Delay Thresholds", type := 245, need := .conditional, on := [.n4],
      when := [packetDelay, [.flag 244 1], [.holds "reports are due when a delay threshold is reached"]], only := [packetDelay, [.flag 244 1], [.holds "reports are due when a delay threshold is reached"]],
      says := "the packet delays after which the UP function reports for this SRR" },
    { name := "Minimum Wait Time", type := 246, need := .conditional, on := [.n4],
      when := [[.flag 244 1]], only := [[.flag 244 1]],
      says := "the least time between two reports of this SRR" },
    { name := "Measurement Period", type := 64, need := .conditional, on := [.n4],
      when := [[.flag 244 2, .flag 243 1, .flag 243 2, .flag 243 3], [.flag 244 2, .flag 244 1]], only := [[.flag 244 2, .flag 243 1, .flag 243 2, .flag 243 3], [.flag 244 2, .flag 244 1]],
      says := "the period of the reports, and for packet delays the period after which a failure of the measurement is reported" },
    { name := "Reporting Suggestion Info", type := 335, need := .recommended, on := [.n4],
      when := [[.holds "the SMF received it in a subscription of the consumer to QoS monitoring events of the UPF"]],
      says := "whether the event report may be delayed" },
    { name := "Measurement Indication", type := 337, need := .conditional, on := [.n4],
      when := [[.someBitSet 337]], only := [[.someBitSet 337]],
      says := "the flags of the measurement, at least one of them at 1" },
    { name := "Reporting Thresholds", type := 348, need := .conditional, on := [.n4],
      when := [[.flag 244 1], [.flag 243 5, .flag 243 6, .flag 243 7, .flag 243 8]], only := [[.flag 244 1], [.flag 243 5, .flag 243 6, .flag 243 7, .flag 243 8]],
      says := "the thresholds of the event reports" },
    { name := "Remaining Data Reporting Indication", type := 394, need := .optional, on := [.n4],
      says := "what to do with results not yet reported when the N4 session is released" }]
  -- Table 7.5.2.9-4: Direct Reporting Information, in a Create SRR
  | .group 295 => [
    { name := "Event Notification URI", type := 296, need := .mandatory, on := [.n4],
      says := "the URI to which the UPF sends its event notifications" },
    { name := "Notification Correlation ID", type := 297, need := .conditional, on := [.n4],
      when := [[.holds "the notification correlation ID is available"]], only := [[.holds "the notification correlation ID is available"]],
      says := "the correlation ID that the UPF puts in its event notifications" },
    { name := "Notification Binding Indication", type := 402, need := .conditional, on := [.n4],
      when := [[.holds "the binding indication of the notification URI is available"]], only := [[.holds "the binding indication of the notification URI is available"]],
      says := "the binding indication of the notification URI" },
    { name := "Reporting Flags", type := 298, need := .conditional, on := [.n4],
      when := [[.someBitSet 298]], only := [[.someBitSet 298]],
      says := "the flags of the reporting, at least one of them at 1" }]
  -- Table 7.5.2.9-5: Traffic Parameter Measurement Control Information
  | .group 323 => [
    { name := "QFI", type := 124, need := .mandatory, on := [.n4], several := true,
      says := "a QoS flow whose traffic parameters are measured, one element for each" },
    { name := "Traffic Parameter Measurement Indication", type := 328, need := .mandatory, on := [.n4],
      says := "the traffic parameters to measure" },
    { name := "Measurement Period", type := 64, need := .conditional, on := [.n4],
      when := [[.holds "periodic reports of the traffic parameters are required", .without 325]],
      says := "the period of the reports of the traffic parameters" },
    { name := "DL Periodicity", type := 326, need := .conditional, on := [.n4],
      when := [[.flag 328 3], [.holds "the DL periodicity is available"]], only := [[.flag 328 3], [.holds "the DL periodicity is available"]],
      says := "the DL periodicity for the measurement of the jitter" },
    { name := "Traffic Parameter Threshold", type := 325, need := .conditional, on := [.n4],
      when := [[.holds "the traffic parameters are reported only when a threshold is reached", .without 64]],
      says := "with N6 jitter measured, the downlink N6 jitter after which the UP function reports it" }]
  -- Table 7.5.2.10-1: Provide ATSSS Control Information
  | .group 220 => [
    { name := "MPTCP Control Information", type := 222, need := .conditional, on := [.n4],
      when := [[.holds maSession], [.holds "the MPTCP functionality is required"]], only := [[.holds maSession], [.holds "the MPTCP functionality is required"]],
      says := "the control of MPTCP" },
    { name := "ATSSS-LL Control Information", type := 223, need := .conditional, on := [.n4],
      when := [[.holds maSession], [.holds "the ATSSS-LL functionality is required"]], only := [[.holds maSession], [.holds "the ATSSS-LL functionality is required"]],
      says := "the control of ATSSS-LL" },
    { name := "PMF Control Information", type := 224, need := .conditional, on := [.n4],
      when := [[.holds maSession], [.holds "the PMF functionality is required"]], only := [[.holds maSession], [.holds "the PMF functionality is required"]],
      says := "the control of PMF" },
    { name := "MPQUIC Control Information", type := 330, need := .conditional, on := [.n4],
      when := [[.holds maSession], [.holds "an MPQUIC functionality is required"]], only := [[.holds maSession], [.holds "an MPQUIC functionality is required"]],
      says := "the control of the MPQUIC functionalities" }]
  -- Table 7.5.2.11-1: Provide RDS Configuration Information
  | .group 261 => [
    { name := "RDS Configuration Information", type := 262, need := .optional, on := [.sxb, .n4],
      says := "whether the RDS mechanism is supported" }]
  -- Table 7.5.3.1-1: PFCP Session Establishment Response
  | .message .sessionEstablishmentResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
      says := "whether the request is accepted, partially accepted or rejected" },
    { name := "Offending IE", type := 40, need := .conditional, on := allInterfaces,
      when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
      says := "an IE that is missing or faulty" },
    { name := "UP F-SEID", type := 57, need := .conditional, on := allInterfaces,
      when := [[.causeIs 1]], only := [[.causeIs 1]],
      says := "the identifier that the UP function gives to the session" },
    { name := "Created PDR", type := 8, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      when := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID, a UE IP address or prefix or a mapped N6 IP address for a PDR"]],
      only := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID, a UE IP address or prefix or a mapped N6 IP address for a PDR"]],
      says := "what the UP function allocated for one PDR, one element for each" },
    loadControlRow,
    overloadControlRow,
    { name := "PGW-U/SGW-U/UPF FQ-CSID", type := 65, need := .conditional, on := [.sxa, .sxb, .n4], when := [[.told .csidOfUpf]], nodeType := some 5,
      says := "the FQ-CSID of the UP function, as 23.007 clause 23 and 23.527 clause 4.6 want it" },
    { name := "Failed Rule ID", type := 114, need := .conditional, on := allInterfaces,
      when := [[.causeIs 73]], only := [[.causeIs 73]],
      says := "the rule whose creation or modification failed" },
    { name := "Created Traffic Endpoint", type := 128, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      when := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID, a UE IP address or prefix or a mapped N6 IP address in a Create Traffic Endpoint"]],
      only := [[.causeIs 1], [.holds "the request asked the UP function to allocate a local F-TEID, a UE IP address or prefix or a mapped N6 IP address in a Create Traffic Endpoint"]],
      says := "what the UP function allocated for one traffic endpoint, one element for each" },
    { name := "Created Bridge/Router Info", type := 195, need := .conditional, on := [.n4],
      when := [[.asked 194]], only := [[.asked 194]],
      says := "the bridge or router information of the session for TSN, TSCTS or DetNet" },
    { name := "ATSSS Control Parameters", type := 221, need := .conditional, on := [.n4],
      when := [[.asked 220], [.holds "the UPF allocated the resources and parameters of the ATSSS functionality asked for"]], only := [[.asked 220], [.holds "the UPF allocated the resources and parameters of the ATSSS functionality asked for"]],
      says := "the ATSSS parameters that the UPF allocated" },
    { name := "RDS configuration information", type := 262, need := .optional, on := [.sxb, .n4],
      says := "the RDS configuration that the UP function supports for the session" },
    { name := "Partial Failure Information", type := 272, need := .conditional, on := [.sxb, .sxc, .n4, .n4mb], several := true,
      when := [[.partiallyAccepted]], only := [[.partiallyAccepted]],
      says := "the failure to apply one rule, one element for each" },
    { name := "Created L2TP Session", type := 279, need := .optional, on := [.sxb, .n4],
      when := [[.causeIs 1]], only := [[.causeIs 1]],
      says := "what the UP function learnt in setting up the L2TP session" },
    { name := "MBS Session N4mb Information", type := 303, need := .conditional, on := [.n4mb],
      when := [[.holds "an element of the MBS Session N4mb Information is to be sent"]], only := [[.holds "an element of the MBS Session N4mb Information is to be sent"]],
      says := "the N4mb information of the MBS session" },
    { name := "MBS Session N4 Information", type := 311, need := .conditional, on := [.n4], several := true,
      when := [[.holds "an element of the MBS Session N4 Information is to be sent, as 5.34.1 says"]], only := [[.holds "an element of the MBS Session N4 Information is to be sent, as 5.34.1 says"]],
      says := "the N4 information of one MBS session, one element for each" },
    { name := "TL-Container", type := 336, need := .conditional, on := [.n4],
      when := [[.holds "the UPF or CN-TL answers by a TL-Container the one of the request"]], only := [[.holds "the UPF or CN-TL answers by a TL-Container the one of the request"]],
      says := "the TL-Container for the SMF or CUC" },
    { name := "MoQ Information", type := 386, need := .conditional, on := [.n4],
      when := [[.holds "an element of the MoQ Information is to be sent"]], only := [[.holds "an element of the MoQ Information is to be sent"]],
      says := "the MoQ information" }]
  -- Table 7.5.3.1-2: Partial Failure Information
  | .group 272 => [
    { name := "Failed Rule ID", type := 114, need := .mandatory, on := [.sxb, .sxc, .n4, .n4mb],
      says := "the rule that could not be applied" },
    { name := "Failure Cause", type := 19, need := .mandatory, on := [.sxb, .sxc, .n4, .n4mb],
      says := "why the rule could not be applied" },
    { name := "Offending IE Information", type := 274, need := .mandatory, on := [.sxb, .sxc, .n4, .n4mb], several := true,
      says := "an IE that made the activation of the rule fail, such as an unknown predefined rule name or Application ID, one element for each" }]
  -- Table 7.5.3.1-3: Created L2TP Session
  | .group 279 => [
    { name := "DNS Server Address", type := 285, need := .optional, on := [.sxb, .n4], several := true,
      says := "a DNS server address, the primary first and the secondary second" },
    { name := "NBNS Server Address", type := 286, need := .optional, on := [.sxb, .n4], several := true,
      says := "an NBNS server address, the primary first and the secondary second" },
    { name := "LNS Address", type := 280, need := .optional, on := [.sxb, .n4],
      says := "the IP address of the LNS used for the session" }]
  -- Table 7.5.3.1-4: MBS Session N4mb Information
  | .group 303 => [
    { name := "Multicast Transport Information", type := 306, need := .conditional, on := [.n4mb],
      when := [[.holds "the CP function asked to allocate the low layer SSM and C-TEID for multicast over N3mb or N19mb"]], only := [[.holds "the CP function asked to allocate the low layer SSM and C-TEID for multicast over N3mb or N19mb"]],
      says := "the low layer SSM and the C-TEID allocated" }]
  -- Table 7.5.3.1-5: MBS Session N4 Information
  | .group 311 => [
    { name := "MBS Session Identifier", type := 305, need := .mandatory, on := [.n4],
      says := "the MBS session" },
    { name := "Area Session ID", type := 314, need := .conditional, on := [.n4],
      when := [[.holds "the MBS service is location dependent"]], only := [[.holds "the MBS service is location dependent"]],
      says := "the Area Session ID that, with the MBS Session Identifier, names one service area part of the content" },
    { name := "N19mb DL Tunnel ID", type := 21, need := .conditional, on := [.n4],
      when := [[.holds "the SMF asked the UPF to allocate a Local F-TEID in the PDI or in a Create Traffic Endpoint"]], only := [[.holds "the SMF asked the UPF to allocate a Local F-TEID in the PDI or in a Create Traffic Endpoint"]],
      says := "the N19mb downlink TEID, which needs no Created PDR or Created Traffic Endpoint" },
    { name := "MBSN4Resp-Flags", type := 312, need := .conditional, on := [.n4],
      when := [[.someBitSet 312]], only := [[.someBitSet 312]],
      says := "the flags of the response, at least one of them at 1; their absence means what 5.34.3.2 says" }]
  -- Table 7.5.3.1-6: MoQ Information
  | .group 386 => [
    { name := "MoQ Relay Address", type := 387, need := .conditional, on := [.n4],
      when := [[.upAnnounces .moqRelay], [.holds "the request set MQRAI"]], only := [[.upAnnounces .moqRelay], [.holds "the request set MQRAI"]],
      says := "the address of the MoQ relay" }]
  -- Table 7.5.3.2-1: Created PDR
  | .group 8 => [
    { name := "PDR ID", type := 56, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb],
      says := "the PDR" },
    { name := "Local F-TEID", type := 21, need := .conditional, on := [.sxa, .sxb, .n4],
      when := [[.holds "the UP function allocates the F-TEID"]], only := [[.holds "the UP function allocates the F-TEID"]],
      says := "the local F-TEID of the PDR" },
    { name := "Local F-TEID for Redundant Transmission", type := 21, need := .conditional, on := [.n4],
      when := [[.holds "the CP function asked for a local F-TEID for redundant transmission"]], only := [[.holds "the CP function asked for a local F-TEID for redundant transmission"]],
      says := "the local F-TEID of the PDR for redundant uplink packets on N3 or N9" },
    { name := "UE IP Address", type := 93, need := .conditional, on := [.sxb, .n4], several := true, severalWhen := [[.upAnnounces .prefixLengths]],
      when := [[.holds "the UP function allocates the UE IP address or prefix"]], only := [[.holds "the UP function allocates the UE IP address or prefix"]],
      says := "the UE IP address or prefix that the UP function assigned; several with IP6PL in 5GC" },
    { name := "Mapped N6 IP Address", type := 350, need := .conditional, on := [.n4],
      when := [[.holds "the UP function in the VPLMN is asked to allocate the mapped N6 IP address of an HR-SBO PDU session"]], only := [[.holds "the UP function in the VPLMN is asked to allocate the mapped N6 IP address of an HR-SBO PDU session"]],
      says := "the mapped N6 IP address that the UP function assigned" },
    { name := "Local Ingress Tunnel", type := 308, need := .conditional, on := [.n4mb],
      when := [[.holds "the UP function allocates the local ingress tunnel"]], only := [[.holds "the UP function allocates the local ingress tunnel"]],
      says := "the local ingress tunnel of the PDR" }]
  -- Table 7.5.3.5-1: Created Traffic Endpoint
  | .group 128 => [
    { name := "Traffic Endpoint ID", type := 131, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb],
      says := "the traffic endpoint" },
    { name := "Local F-TEID", type := 21, need := .conditional, on := [.sxa, .sxb, .n4],
      when := [[.holds "the UP function allocates the F-TEID"]], only := [[.holds "the UP function allocates the F-TEID"]],
      says := "the local F-TEID of the traffic endpoint" },
    { name := "Local F-TEID for Redundant Transmission", type := 21, need := .conditional, on := [.n4],
      when := [[.holds "the CP function asked for a local F-TEID for redundant transmission"]], only := [[.holds "the CP function asked for a local F-TEID for redundant transmission"]],
      says := "the local F-TEID for redundant uplink packets on N3 or N9" },
    { name := "UE IP Address", type := 93, need := .conditional, on := [.sxb, .n4], several := true, severalWhen := [[.upAnnounces .prefixLengths]],
      when := [[.holds "the UP function allocates the UE IP address or prefix"]], only := [[.holds "the UP function allocates the UE IP address or prefix"]],
      says := "the UE IP address or prefix that the UP function assigned; several with IP6PL in 5GC" },
    { name := "Mapped N6 IP Address", type := 350, need := .conditional, on := [.n4],
      when := [[.holds "the UP function in the VPLMN is asked to allocate the mapped N6 IP address of an HR-SBO PDU session"]], only := [[.holds "the UP function in the VPLMN is asked to allocate the mapped N6 IP address of an HR-SBO PDU session"]],
      says := "the mapped N6 IP address that the UP function assigned" },
    { name := "Local Ingress Tunnel", type := 308, need := .conditional, on := [.n4mb],
      when := [[.holds "the UP function allocates the local ingress tunnel"]], only := [[.holds "the UP function allocates the local ingress tunnel"]],
      says := "the local ingress tunnel" }]
  -- Table 7.5.3.6-1: Created Bridge/Router Info
  | .group 195 => [
    { name := "Port Number", type := 196, need := .conditional, on := [.n4],
      when := [[.holds "the request set BII or RII in the Create Bridge/Router Info"]], only := [[.holds "the request set BII or RII in the Create Bridge/Router Info"]],
      says := "the port number that the UP function assigned to the PDU session" },
    { name := "5GS User Plane Node ID", type := 198, need := .conditional, on := [.n4],
      when := [[.holds "the request set BII or RII in the Create Bridge/Router Info"]], only := [[.holds "the request set BII or RII in the Create Bridge/Router Info"]],
      says := "the 5GS user plane node ID that the UP function assigned" }]
  -- Table 7.5.3.7-1: ATSSS Control Parameters
  | .group 221 => [
    { name := "MPTCP Parameters", type := 225, need := .conditional, on := [.n4],
      when := [[.holds "the request set TCI in the MPTCP Control Information"], [.holds "the UPF allocated resources for MPTCP"]], only := [[.holds "the request set TCI in the MPTCP Control Information"], [.holds "the UPF allocated resources for MPTCP"]],
      says := "the MPTCP parameters" },
    { name := "ATSSS-LL Parameters", type := 226, need := .conditional, on := [.n4],
      when := [[.holds "the request set LLI in the ATSSS-LL Control Information"], [.holds "the UPF allocated resources for ATSSS-LL"]], only := [[.holds "the request set LLI in the ATSSS-LL Control Information"], [.holds "the UPF allocated resources for ATSSS-LL"]],
      says := "the ATSSS-LL parameters" },
    { name := "PMF Parameters", type := 227, need := .conditional, on := [.n4], several := true,
      when := [[.holds "the request set PMFI in the PMF Control Information"], [.holds "the UPF allocated resources for PMF"]], only := [[.holds "the request set PMFI in the PMF Control Information"], [.holds "the UPF allocated resources for PMF"]],
      says := "PMF parameters, one element for each set" },
    { name := "MPQUIC Parameters", type := 331, need := .conditional, on := [.n4],
      when := [[.holds "the request set a flag in the MPQUIC Control Information"], [.holds "the UPF allocated resources for the MPQUIC functionalities"]], only := [[.holds "the request set a flag in the MPQUIC Control Information"], [.holds "the UPF allocated resources for the MPQUIC functionalities"]],
      says := "the MPQUIC parameters" }]
  -- Table 7.5.3.7-2: MPTCP Parameters
  | .group 225 => [
    { name := "MPTCP Address Information", type := 228, need := .mandatory, on := [.n4],
      says := "the MPTCP address allocated" },
    { name := "MPTCP Link-Specific IP Address", type := 229, need := .mandatory, on := [.n4],
      says := "the link-specific multipath IP address allocated for MPTCP" }]
  -- Table 7.5.3.7-3: ATSSS-LL Parameters
  | .group 226 => [
    { name := "ATSSS-LL Information", type := 231, need := .mandatory, on := [.n4],
      says := "that resources are allocated to the ATSSS-LL functionality" }]
  -- Table 7.5.3.7-4: PMF Parameters
  | .group 227 => [
    { name := "PMF Address Information", type := 230, need := .mandatory, on := [.n4],
      says := "the PMF address" },
    { name := "QoS flow identifier", type := 124, need := .optional, on := [.n4],
      says := "the QoS flow of the PMF address" }]
  -- Table 7.5.3.7-5: MPQUIC Parameters
  | .group 331 => [
    { name := "MPQUIC Address Information", type := 332, need := .mandatory, on := [.n4],
      several := true, most := some 2, severalWhen := [[.holds "MPQUIC-IP and MPQUIC-UDP were both asked for and the UP function gives each its own address"]],
      says := "the MPQUIC address allocated, as 5.20.2A.2 says; two when MPQUIC-IP and MPQUIC-UDP have different ones" },
    { name := "MPQUIC Link-Specific IP Address", type := 229, need := .mandatory, on := [.n4],
      says := "the link-specific multipath IP address allocated for MPQUIC" }]
  | _ => []

end FiveG.Pfcp
