import FiveG.Pfcp.InformationElements

/-! How the information elements of 29.244 clause 8 are laid out: the table of types of 8.1.2, and the figures of 8.2 as data, with a reader for them.
A figure is a list of fields, read one after the other from octet 5; a field is there when its test holds on the fields read before it.
The rules that use these tables are in `ElementCoding.lean`; what the values mean is in `ElementMeanings.lean`. The figures of 8.2.76 to 8.2.282 follow those of 8.2.1 to 8.2.75 in the same list. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 8.1.2 Types -/

/-- What the third column of Table 8.1.2-1 says of a type: a fixed set of fields in a fixed number of octets, a fixed set of fields in a variable number, a variable set of fields, or nothing (a reserved value).
From: 29.244 8.1.2
Also: Fixed Length, Variable Length, Extendable -/
inductive IeKind where
  | fixed
  | varying
  | extendable
  | none
deriving DecidableEq

/-- One row of Table 8.1.2-1: the type value, the name, the kind, the clause or table that defines it as the table writes it, and the number of fixed octets, the least length of the element when it was first defined.
From: 29.244 8.1.2 -/
structure IeTypeRow where
  type : Nat
  name : String
  kind : IeKind
  reference : String
  fixedOctets : Option Nat
deriving DecidableEq

/-- Table 8.1.2-1, from the value 0 to 403. -/
def ieTypes : List IeTypeRow := [
  ⟨0, "Reserved", .none, "", none⟩,
  ⟨1, "Create PDR", .extendable, "Table 7.5.2.2-1", none⟩,
  ⟨2, "PDI", .extendable, "Table 7.5.2.2-2", none⟩,
  ⟨3, "Create FAR", .extendable, "Table 7.5.2.3-1", none⟩,
  ⟨4, "Forwarding Parameters", .extendable, "Table 7.5.2.3-2", none⟩,
  ⟨5, "Duplicating Parameters", .extendable, "Table 7.5.2.3-3", none⟩,
  ⟨6, "Create URR", .extendable, "Table 7.5.2.4-1", none⟩,
  ⟨7, "Create QER", .extendable, "Table 7.5.2.5-1", none⟩,
  ⟨8, "Created PDR", .extendable, "Table 7.5.3.2-1", none⟩,
  ⟨9, "Update PDR", .extendable, "Table 7.5.4.2-1", none⟩,
  ⟨10, "Update FAR", .extendable, "Table 7.5.4.3-1", none⟩,
  ⟨11, "Update Forwarding Parameters", .extendable, "Table 7.5.4.3-2", none⟩,
  ⟨12, "Update BAR (PFCP Session Report Response)", .extendable, "Table 7.5.9.2-1", none⟩,
  ⟨13, "Update URR", .extendable, "Table 7.5.4.4", none⟩,
  ⟨14, "Update QER", .extendable, "Table 7.5.4.5", none⟩,
  ⟨15, "Remove PDR", .extendable, "Table 7.5.4.6", none⟩,
  ⟨16, "Remove FAR", .extendable, "Table 7.5.4.7", none⟩,
  ⟨17, "Remove URR", .extendable, "Table 7.5.4.8", none⟩,
  ⟨18, "Remove QER", .extendable, "Table 7.5.4.9", none⟩,
  ⟨19, "Cause", .fixed, "Clause 8.2.1", some 1⟩,
  ⟨20, "Source Interface", .extendable, "Clause 8.2.2", some 1⟩,
  ⟨21, "F-TEID", .extendable, "Clause 8.2.3", some 1⟩,
  ⟨22, "Network Instance", .varying, "Clause 8.2.4", none⟩,
  ⟨23, "SDF Filter", .extendable, "Clause 8.2.5", some 2⟩,
  ⟨24, "Application ID", .varying, "Clause 8.2.6", none⟩,
  ⟨25, "Gate Status", .extendable, "Clause 8.2.7", some 1⟩,
  ⟨26, "MBR", .extendable, "Clause 8.2.8", some 10⟩,
  ⟨27, "GBR", .extendable, "Clause 8.2.9", some 10⟩,
  ⟨28, "QER Correlation ID", .extendable, "Clause 8.2.10", some 4⟩,
  ⟨29, "Precedence", .extendable, "Clause 8.2.11", some 4⟩,
  ⟨30, "Transport Level Marking", .extendable, "Clause 8.2.12", some 2⟩,
  ⟨31, "Volume Threshold", .extendable, "Clause 8.2.13", some 1⟩,
  ⟨32, "Time Threshold", .extendable, "Clause 8.2.14", some 4⟩,
  ⟨33, "Monitoring Time", .extendable, "Clause 8.2.15", some 4⟩,
  ⟨34, "Subsequent Volume Threshold", .extendable, "Clause 8.2.16", some 1⟩,
  ⟨35, "Subsequent Time Threshold", .extendable, "Clause 8.2.17", some 4⟩,
  ⟨36, "Inactivity Detection Time", .extendable, "Clause 8.2.18", some 4⟩,
  ⟨37, "Reporting Triggers", .extendable, "Clause 8.2.19", some 2⟩,
  ⟨38, "Redirect Information", .extendable, "Clause 8.2.20", some 3⟩,
  ⟨39, "Report Type", .extendable, "Clause 8.2.21", some 1⟩,
  ⟨40, "Offending IE", .fixed, "Clause 8.2.22", some 2⟩,
  ⟨41, "Forwarding Policy", .extendable, "Clause 8.2.23", some 1⟩,
  ⟨42, "Destination Interface", .extendable, "Clause 8.2.24", some 1⟩,
  ⟨43, "UP Function Features", .extendable, "Clause 8.2.25", some 1⟩,
  ⟨44, "Apply Action", .extendable, "Clause 8.2.26", some 1⟩,
  ⟨45, "Downlink Data Service Information", .extendable, "Clause 8.2.27", some 1⟩,
  ⟨46, "Downlink Data Notification Delay", .extendable, "Clause 8.2.28", some 1⟩,
  ⟨47, "DL Buffering Duration", .extendable, "Clause 8.2.29", some 1⟩,
  ⟨48, "DL Buffering Suggested Packet Count", .varying, "Clause 8.2.30", none⟩,
  ⟨49, "PFCPSMReq-Flags", .extendable, "Clause 8.2.31", some 1⟩,
  ⟨50, "PFCPSRRsp-Flags", .extendable, "Clause 8.2.32", some 1⟩,
  ⟨51, "Load Control Information", .extendable, "Table 7.5.3.3-1", none⟩,
  ⟨52, "Sequence Number", .fixed, "Clause 8.2.33", some 4⟩,
  ⟨53, "Metric", .fixed, "Clause 8.2.34", some 1⟩,
  ⟨54, "Overload Control Information", .extendable, "Table 7.5.3.4-1", none⟩,
  ⟨55, "Timer", .extendable, "Clause 8.2 35", some 1⟩,
  ⟨56, "PDR ID", .extendable, "Clause 8.2 36", some 2⟩,
  ⟨57, "F-SEID", .extendable, "Clause 8.2 37", some 9⟩,
  ⟨58, "Application ID's PFDs", .extendable, "Table 7.4.3.1-2", none⟩,
  ⟨59, "PFD context", .extendable, "Table 7.4.3.1-3", none⟩,
  ⟨60, "Node ID", .extendable, "Clause 8.2.38", some 1⟩,
  ⟨61, "PFD contents", .extendable, "Clause 8.2.39", some 2⟩,
  ⟨62, "Measurement Method", .extendable, "Clause 8.2.40", some 1⟩,
  ⟨63, "Usage Report Trigger", .extendable, "Clause 8.2.41", some 2⟩,
  ⟨64, "Measurement Period", .extendable, "Clause 8.2.42", some 4⟩,
  ⟨65, "FQ-CSID", .extendable, "Clause 8.2.43", some 1⟩,
  ⟨66, "Volume Measurement", .extendable, "Clause 8.2.44", some 1⟩,
  ⟨67, "Duration Measurement", .extendable, "Clause 8.2.45", some 4⟩,
  ⟨68, "Application Detection Information", .extendable, "Table 7.5.8.3-2", none⟩,
  ⟨69, "Time of First Packet", .extendable, "Clause 8.2.46", some 4⟩,
  ⟨70, "Time of Last Packet", .extendable, "Clause 8.2.47", some 4⟩,
  ⟨71, "Quota Holding Time", .extendable, "Clause 8.2.48", some 4⟩,
  ⟨72, "Dropped DL Traffic Threshold", .extendable, "Clause 8.2.49", some 1⟩,
  ⟨73, "Volume Quota", .extendable, "Clause 8.2.50", some 1⟩,
  ⟨74, "Time Quota", .extendable, "Clause 8.2.51", some 4⟩,
  ⟨75, "Start Time", .extendable, "Clause 8.2.52", some 4⟩,
  ⟨76, "End Time", .extendable, "Clause 8.2.53", some 4⟩,
  ⟨77, "Query URR", .extendable, "Table 7.5.4.10-1", none⟩,
  ⟨78, "Usage Report (Session Modification Response)", .extendable, "Table 7.5.5.2-1", none⟩,
  ⟨79, "Usage Report (Session Deletion Response)", .extendable, "Table 7.5.7.2-1", none⟩,
  ⟨80, "Usage Report (Session Report Request)", .extendable, "Table 7.5.8.3-1", none⟩,
  ⟨81, "URR ID", .extendable, "Clause 8.2.54", some 4⟩,
  ⟨82, "Linked URR ID", .extendable, "Clause 8.2.55", some 4⟩,
  ⟨83, "Downlink Data Report", .extendable, "Table 7.5.8.2-1", none⟩,
  ⟨84, "Outer Header Creation", .extendable, "Clause 8.2.56", some 2⟩,
  ⟨85, "Create BAR", .extendable, "Table 7.5.2.6-1", none⟩,
  ⟨86, "Update BAR (Session Modification Request)", .extendable, "Table 7.5.4.11-1", none⟩,
  ⟨87, "Remove BAR", .extendable, "Table 7.5.4.12-1", none⟩,
  ⟨88, "BAR ID", .extendable, "Clause 8.2.57", some 1⟩,
  ⟨89, "CP Function Features", .extendable, "Clause 8.2.58", some 1⟩,
  ⟨90, "Usage Information", .extendable, "Clause 8.2.59", some 1⟩,
  ⟨91, "Application Instance ID", .varying, "Clause 8.2.60", none⟩,
  ⟨92, "Flow Information", .extendable, "Clause 8.2.61", some 3⟩,
  ⟨93, "UE IP Address", .extendable, "Clause 8.2.62", some 1⟩,
  ⟨94, "Packet Rate", .extendable, "Clause 8.2.63", some 1⟩,
  ⟨95, "Outer Header Removal", .extendable, "Clause 8.2.64", some 1⟩,
  ⟨96, "Recovery Time Stamp", .extendable, "Clause 8.2.65", some 4⟩,
  ⟨97, "DL Flow Level Marking", .extendable, "Clause 8.2.66", some 1⟩,
  ⟨98, "Header Enrichment", .extendable, "Clause 8.2.67", some 1⟩,
  ⟨99, "Error Indication Report", .extendable, "Table 7.5.8.4-1", none⟩,
  ⟨100, "Measurement Information", .extendable, "Clause 8.2.68", some 1⟩,
  ⟨101, "Node Report Type", .extendable, "Clause 8.2.69", some 1⟩,
  ⟨102, "User Plane Path Failure Report", .extendable, "Table 7.4.5.1.2-1", none⟩,
  ⟨103, "Remote GTP-U Peer", .extendable, "Clause 8.2.70", some 1⟩,
  ⟨104, "UR-SEQN", .fixed, "Clause 8.2.71", some 4⟩,
  ⟨105, "Update Duplicating Parameters", .extendable, "Table 7.5.4.3-3", none⟩,
  ⟨106, "Activate Predefined Rules", .varying, "Clause 8.2.72", none⟩,
  ⟨107, "Deactivate Predefined Rules", .varying, "Clause 8.2.73", none⟩,
  ⟨108, "FAR ID", .extendable, "Clause 8.2.74", some 4⟩,
  ⟨109, "QER ID", .extendable, "Clause 8.2.75", some 4⟩,
  ⟨110, "OCI Flags", .extendable, "Clause 8.2.76", some 1⟩,
  ⟨111, "PFCP Association Release Request", .extendable, "Clause 8.2.77", some 1⟩,
  ⟨112, "Graceful Release Period", .extendable, "Clause 8.2.78", some 1⟩,
  ⟨113, "PDN Type", .extendable, "Clause 8.2.79", some 1⟩,
  ⟨114, "Failed Rule ID", .extendable, "Clause 8.2.80", some 1⟩,
  ⟨115, "Time Quota Mechanism", .extendable, "Clause 8.2.81", some 1⟩,
  ⟨116, "Reserved", .none, "", none⟩,
  ⟨117, "User Plane Inactivity Timer", .extendable, "Clause 8.2.83", some 4⟩,
  ⟨118, "Aggregated URRs", .extendable, "Table 7.5.2.4-2", none⟩,
  ⟨119, "Multiplier", .fixed, "Clause 8.2.84", some 12⟩,
  ⟨120, "Aggregated URR ID", .fixed, "Clause 8.2.85", some 4⟩,
  ⟨121, "Subsequent Volume Quota", .extendable, "Clause 8.2.86", some 1⟩,
  ⟨122, "Subsequent Time Quota", .extendable, "Clause 8.2.87", some 4⟩,
  ⟨123, "RQI", .extendable, "Clause 8.2.88", some 1⟩,
  ⟨124, "QFI", .extendable, "Clause 8.2.89", some 1⟩,
  ⟨125, "Query URR Reference", .extendable, "Clause 8.2.90", some 4⟩,
  ⟨126, "Additional Usage Reports Information", .extendable, "Clause 8.2.91", some 2⟩,
  ⟨127, "Create Traffic Endpoint", .extendable, "Table 7.5.2.7", none⟩,
  ⟨128, "Created Traffic Endpoint", .extendable, "Table 7.5.3.5", none⟩,
  ⟨129, "Update Traffic Endpoint", .extendable, "Table 7.5.4.13", none⟩,
  ⟨130, "Remove Traffic Endpoint", .extendable, "Table 7.5.4.14", none⟩,
  ⟨131, "Traffic Endpoint ID", .extendable, "Clause 8.2.92", some 1⟩,
  ⟨132, "Ethernet Packet Filter", .extendable, "Table 7.5.2.2-3", none⟩,
  ⟨133, "MAC address", .extendable, "Clause 8.2.93", some 1⟩,
  ⟨134, "C-TAG", .extendable, "Clause 8.2.94", some 3⟩,
  ⟨135, "S-TAG", .extendable, "Clause 8.2.95", some 3⟩,
  ⟨136, "Ethertype", .extendable, "Clause 8.2.96", some 2⟩,
  ⟨137, "Proxying", .extendable, "Clause 8.2.97", some 1⟩,
  ⟨138, "Ethernet Filter ID", .extendable, "Clause 8.2.98", some 4⟩,
  ⟨139, "Ethernet Filter Properties", .extendable, "Clause 8.2.99", some 1⟩,
  ⟨140, "Suggested Buffering Packets Count", .extendable, "Clause 8.2.100", some 1⟩,
  ⟨141, "User ID", .extendable, "Clause 8.2.101", some 1⟩,
  ⟨142, "Ethernet PDU Session Information", .extendable, "Clause 8.2.102", some 1⟩,
  ⟨143, "Ethernet Traffic Information", .extendable, "Table 7.5.8.3-3", none⟩,
  ⟨144, "MAC Addresses Detected", .extendable, "Clause 8.2.103", some 7⟩,
  ⟨145, "MAC Addresses Removed", .extendable, "Clause 8.2.104", some 7⟩,
  ⟨146, "Ethernet Inactivity Timer", .extendable, "Clause 8.2.105", some 4⟩,
  ⟨147, "Additional Monitoring Time", .extendable, "Table 7.5.2.4-3", none⟩,
  ⟨148, "Event Quota", .extendable, "Clause 8.2.112", some 4⟩,
  ⟨149, "Event Threshold", .extendable, "Clause 8.2.113", some 4⟩,
  ⟨150, "Subsequent Event Quota", .extendable, "Clause 8.2.106", some 4⟩,
  ⟨151, "Subsequent Event Threshold", .extendable, "Clause 8.2.107", some 4⟩,
  ⟨152, "Trace Information", .extendable, "Clause 8.2.108", some 7⟩,
  ⟨153, "Framed-Route", .varying, "Clause 8.2.109", none⟩,
  ⟨154, "Framed-Routing", .fixed, "Clause 8.2.110", some 4⟩,
  ⟨155, "Framed-IPv6-Route", .varying, "Clause 8.2.111", none⟩,
  ⟨156, "Time Stamp", .extendable, "Clause 8.2.114", some 4⟩,
  ⟨157, "Averaging Window", .extendable, "Clause 8.2.115", some 4⟩,
  ⟨158, "Paging Policy Indicator", .extendable, "Clause 8.2.116", some 1⟩,
  ⟨159, "APN/DNN", .varying, "Clause 8.2.117", none⟩,
  ⟨160, "3GPP Interface Type", .extendable, "Clause 8.2.118", some 1⟩,
  ⟨161, "PFCPSRReq-Flags", .extendable, "Clause 8.2.119", some 1⟩,
  ⟨162, "PFCPAUReq-Flags", .extendable, "Clause 8.2.120", some 1⟩,
  ⟨163, "Activation Time", .extendable, "Clause 8.2.121", some 4⟩,
  ⟨164, "Deactivation Time", .extendable, "Clause 8.2.122", some 4⟩,
  ⟨165, "Create MAR", .extendable, "Table 7.5.2.8-1", none⟩,
  ⟨166, "3GPP Access Forwarding Action Information", .extendable, "Table 7.5.2.8-2", none⟩,
  ⟨167, "Non-3GPP Access Forwarding Action Information", .extendable, "Table 7.5.2.8-3", none⟩,
  ⟨168, "Remove MAR", .extendable, "Table 7.5.4.15-1", none⟩,
  ⟨169, "Update MAR", .extendable, "Table 7.5.4.16-1", none⟩,
  ⟨170, "MAR ID", .extendable, "Clause 8.2.123", some 2⟩,
  ⟨171, "Steering Functionality", .extendable, "Clause 8.2.124", some 1⟩,
  ⟨172, "Steering Mode", .extendable, "Clause 8.2.125", some 1⟩,
  ⟨173, "Weight", .fixed, "Clause 8.2.126", some 1⟩,
  ⟨174, "Priority", .extendable, "Clause 8.2.127", some 1⟩,
  ⟨175, "Update 3GPP Access Forwarding Action Information", .extendable, "Table 7.5.4.16-2", none⟩,
  ⟨176, "Update Non 3GPP Access Forwarding Action Information", .extendable, "Table 7.5.4.16-3", none⟩,
  ⟨177, "UE IP address Pool Identity", .extendable, "Clause 8.2.128", some 2⟩,
  ⟨178, "Alternative SMF IP Address", .extendable, "Clause 8.2.129", some 1⟩,
  ⟨179, "Packet Replication and Detection Carry-On Information", .extendable, "Clause 8.2.130", some 1⟩,
  ⟨180, "SMF Set ID", .extendable, "Clause 8.2.131", some 1⟩,
  ⟨181, "Quota Validity Time", .extendable, "Clause 8.2.132", some 4⟩,
  ⟨182, "Number of Reports", .fixed, "Clause 8.2.133", some 2⟩,
  ⟨183, "PFCP Session Retention Information (within PFCP Association Setup Request)", .extendable, "Table 7.4.4.1-2", some 1⟩,
  ⟨184, "PFCPASRsp-Flags", .extendable, "Clause 8.2.134", some 1⟩,
  ⟨185, "CP PFCP Entity IP Address", .extendable, "Clause 8.2.135", some 1⟩,
  ⟨186, "PFCPSEReq-Flags", .extendable, "Clause 8.2.136", some 1⟩,
  ⟨187, "User Plane Path Recovery Report", .extendable, "Table 7.4.5.1.3-1", none⟩,
  ⟨188, "IP Multicast Addressing Info within PFCP Session Establishment Request", .extendable, "Clause 7.5.2.2-4", none⟩,
  ⟨189, "Join IP Multicast Information IE within Usage Report", .extendable, "Table 7.5.8.3-4", none⟩,
  ⟨190, "Leave IP Multicast Information IE within Usage Report", .extendable, "Table 7.5.8.3-5", none⟩,
  ⟨191, "IP Multicast Address", .extendable, "Clause 8.2.137", some 1⟩,
  ⟨192, "Source IP Address", .extendable, "Clause 8.2.138", some 1⟩,
  ⟨193, "Packet Rate Status", .extendable, "Clause 8.2.139", some 1⟩,
  ⟨194, "Create Bridge/Router Info", .extendable, "Clause 8.2.140", some 1⟩,
  ⟨195, "Created Bridge/Router Info", .extendable, "Table 7.5.3.6-1", none⟩,
  ⟨196, "Port Number", .fixed, "Clause 8.2.141", some 4⟩,
  ⟨197, "NW-TT Port Number", .fixed, "Clause 8.2.142", some 4⟩,
  ⟨198, "5GS User Plane Node ID", .extendable, "Clause 8.2.143", none⟩,
  ⟨199, "TSC Management Information IE within PFCP Session Modification Request", .extendable, "Table 7.5.4.18-1", none⟩,
  ⟨200, "TSC Management Information IE within PFCP Session Modification Response", .extendable, "Table 7.5.5.3-1", none⟩,
  ⟨201, "TSC Management Information IE within PFCP Session Report Request", .extendable, "Table 7.5.8.5-1", none⟩,
  ⟨202, "Port Management Information Container", .varying, "Clause 8.2.144", none⟩,
  ⟨203, "Clock Drift Control Information", .extendable, "Table 7.4.4.1.2-1", none⟩,
  ⟨204, "Requested Clock Drift Information", .extendable, "Clause 8.2.145", some 1⟩,
  ⟨205, "Clock Drift Report", .extendable, "Table 7.4.5.1.4-1", none⟩,
  ⟨206, "Time Domain Number", .extendable, "Clause 8.2.146", some 1⟩,
  ⟨207, "Time Offset Threshold", .extendable, "Clause 8.2.147", some 8⟩,
  ⟨208, "Cumulative rateRatio Threshold", .extendable, "Clause 8.2.148", some 4⟩,
  ⟨209, "Time Offset Measurement", .extendable, "Clause 8.2.149", some 8⟩,
  ⟨210, "Cumulative rateRatio Measurement", .extendable, "Clause 8.2.150", some 4⟩,
  ⟨211, "Remove SRR", .extendable, "Table 7.5.4.19-1", none⟩,
  ⟨212, "Create SRR", .extendable, "Table 7.5.2.9-1", none⟩,
  ⟨213, "Update SRR", .extendable, "Table 7.5.4.21-1", none⟩,
  ⟨214, "Session Report", .extendable, "Table 7.5.8.7-1", none⟩,
  ⟨215, "SRR ID", .extendable, "Clause 8.2.151", some 1⟩,
  ⟨216, "Access Availability Control Information", .extendable, "Table 7.5.2.9-2", none⟩,
  ⟨217, "Requested Access Availability Information", .extendable, "Clause 8.2.152", some 1⟩,
  ⟨218, "Access Availability Report", .extendable, "Table 7.5.8.6-2", none⟩,
  ⟨219, "Access Availability Information", .extendable, "Clause 8.2.153", some 1⟩,
  ⟨220, "Provide ATSSS Control Information", .extendable, "Table 7.5.2.10-1", none⟩,
  ⟨221, "ATSSS Control Parameters", .extendable, "Table 7.5.3.7-1", none⟩,
  ⟨222, "MPTCP Control Information", .extendable, "Clause 8.2.154", some 1⟩,
  ⟨223, "ATSSS-LL Control Information", .extendable, "Clause 8.2.155", some 1⟩,
  ⟨224, "PMF Control Information", .extendable, "Clause 8.2.156", some 1⟩,
  ⟨225, "MPTCP Parameters", .extendable, "Table 7.5.3.7-2", none⟩,
  ⟨226, "ATSSS-LL Parameters", .extendable, "Table 7.5.3.7-3", none⟩,
  ⟨227, "PMF Parameters", .extendable, "Table 7.5.3.7-4", none⟩,
  ⟨228, "MPTCP Address Information", .extendable, "Clause 8.2.157", some 4⟩,
  ⟨229, "Link-Specific Multipath IP Address", .extendable, "Clause 8.2.158", some 1⟩,
  ⟨230, "PMF Address Information", .extendable, "Clause 8.2.159", some 1⟩,
  ⟨231, "ATSSS-LL Information", .extendable, "Clause 8.2.160", some 1⟩,
  ⟨232, "Data Network Access Identifier", .varying, "Clause 8.2.161", none⟩,
  ⟨233, "UE IP address Pool Information", .extendable, "Table 7.4.4.1-3", none⟩,
  ⟨234, "Average Packet Delay", .extendable, "Clause 8.2.162", some 4⟩,
  ⟨235, "Minimum Packet Delay", .extendable, "Clause 8.2.163", some 4⟩,
  ⟨236, "Maximum Packet Delay", .extendable, "Clause 8.2.164", some 4⟩,
  ⟨237, "QoS Report Trigger", .extendable, "Clause 8.2.165", some 1⟩,
  ⟨238, "GTP-U Path QoS Control Information", .extendable, "Table 7.4.4.1.3-1", none⟩,
  ⟨239, "GTP-U Path QoS Report (PFCP Node Report Request)", .extendable, "Table 7.4.5.1.5-1", none⟩,
  ⟨240, "QoS Information in GTP-U Path QoS Report", .extendable, "Table 7.4.5.1.6-1", none⟩,
  ⟨241, "GTP-U Path Interface Type", .extendable, "Clause 8.2.166", some 1⟩,
  ⟨242, "QoS Monitoring per QoS flow Control Information", .extendable, "Table 7.5.2.9-3", none⟩,
  ⟨243, "Requested QoS Monitoring", .extendable, "Clause 8.2.167", some 1⟩,
  ⟨244, "Reporting Frequency", .extendable, "Clause 8.2.168", some 1⟩,
  ⟨245, "Packet Delay Thresholds", .extendable, "Clause 8.2.169", some 1⟩,
  ⟨246, "Minimum Wait Time", .extendable, "Clause 8.2.170", some 4⟩,
  ⟨247, "QoS Monitoring Report", .extendable, "Table 7.5.8.6-3", none⟩,
  ⟨248, "QoS Monitoring Measurement", .extendable, "Clause 8.2.171", some 1⟩,
  ⟨249, "MT-EDT Control Information", .extendable, "Clause 8.2.172", some 1⟩,
  ⟨250, "DL Data Packets Size", .extendable, "Clause 8.2.173", some 2⟩,
  ⟨251, "QER Control Indications", .extendable, "Clause 8.2.174", some 1⟩,
  ⟨252, "Packet Rate Status Report", .extendable, "Table 7.5.7.1-2", none⟩,
  ⟨253, "NF Instance ID", .fixed, "Clause 8.2.175", some 16⟩,
  ⟨254, "Ethernet Context Information", .extendable, "Table 7.5.4.21-1", none⟩,
  ⟨255, "Redundant Transmission Parameters", .extendable, "Table 7.5.2.2-5, Table 7.5.2.3-4", none⟩,
  ⟨256, "Updated PDR", .extendable, "Table 7.5.5.5-1", none⟩,
  ⟨257, "S-NSSAI", .fixed, "Clause 8.2.176", some 4⟩,
  ⟨258, "IP version", .extendable, "Clause 8.2.177", some 1⟩,
  ⟨259, "PFCPASReq-Flags", .extendable, "Clause 8.2.178", some 1⟩,
  ⟨260, "Data Status", .extendable, "Clause 8.2.179", some 1⟩,
  ⟨261, "Provide RDS configuration information", .extendable, "Table 7.5.2.11-1", none⟩,
  ⟨262, "RDS configuration information", .extendable, "Clause 8.2.180", some 1⟩,
  ⟨263, "Query Packet Rate Status IE within PFCP Session Modification Request", .extendable, "Table 7.5.4.22-1", none⟩,
  ⟨264, "Packet Rate Status Report IE within PFCP Session Modification Response", .extendable, "Table 7.5.5.4-1", none⟩,
  ⟨265, "Multipath Applicable Indication", .extendable, "Clause 8.2.181", some 1⟩,
  ⟨266, "User Plane Node Management Information Container", .varying, "Clause 8.2.182", none⟩,
  ⟨267, "UE IP Address Usage Information", .extendable, "Table 7.4.4.3.1-1", none⟩,
  ⟨268, "Number of UE IP Addresses", .extendable, "Clause 8.2.183", some 1⟩,
  ⟨269, "Validity Timer", .extendable, "Clause 8.2.184", some 2⟩,
  ⟨270, "Redundant Transmission Forwarding Parameters", .extendable, "Table 7.5.2.3-4", none⟩,
  ⟨271, "Transport Delay Reporting", .extendable, "Table 7.5.2.2-6", none⟩,
  ⟨272, "Partial Failure Information", .extendable, "Table 7.5.3.1-2", none⟩,
  ⟨273, "Spare", .none, "", none⟩,
  ⟨274, "Offending IE Information", .varying, "Clause 8.2.185", none⟩,
  ⟨275, "RAT Type", .extendable, "Table 8.2.186", some 1⟩,
  ⟨276, "L2TP Tunnel Information", .extendable, "Table 7.5.2.1-2", none⟩,
  ⟨277, "L2TP Session Information", .extendable, "Table 7.5.2.1-3", none⟩,
  ⟨278, "L2TP User Authentication", .extendable, "Clause 8.2.187", some 1⟩,
  ⟨279, "Created L2TP Session", .extendable, "Table 7.5.3.1-3", none⟩,
  ⟨280, "LNS Address", .extendable, "Clause 8.2.188", some 4⟩,
  ⟨281, "Tunnel Preference", .fixed, "Clause 8.2.189", some 3⟩,
  ⟨282, "Calling Number", .varying, "Clause 8.2.190", none⟩,
  ⟨283, "Called Number", .varying, "Clause 8.2.191", none⟩,
  ⟨284, "L2TP Session Indications", .extendable, "Clause 8.2.192", some 1⟩,
  ⟨285, "DNS Server Address", .extendable, "Clause 8.2.193", some 4⟩,
  ⟨286, "NBNS Server Address", .extendable, "Clause 8.2.194", some 4⟩,
  ⟨287, "Maximum Receive Unit", .fixed, "Clause 8.2.195", some 2⟩,
  ⟨288, "Thresholds", .extendable, "Clause 8.2.196", some 1⟩,
  ⟨289, "Steering Mode Indicator", .extendable, "Clause 8.2.197", some 1⟩,
  ⟨290, "PFCP Session Change Info", .extendable, "Table 7.4.7.1-2", none⟩,
  ⟨291, "Group ID", .varying, "Clause 8.2.198", none⟩,
  ⟨292, "CP IP Address", .varying, "Clause 8.2.199", none⟩,
  ⟨293, "IP Address and Port number Replacement", .extendable, "Clause 8.2.200", some 2⟩,
  ⟨294, "DNS Query/Response Filter", .extendable, "Clause 8.2.201", some 2⟩,
  ⟨295, "Direct Reporting Information", .extendable, "Table 7.5.2.9-4", none⟩,
  ⟨296, "Event Notification URI", .varying, "Clause 8.2.202", none⟩,
  ⟨297, "Notification Correlation ID", .varying, "Clause 8.2.203", none⟩,
  ⟨298, "Reporting Flags", .extendable, "Clause 8.2.204", some 1⟩,
  ⟨299, "Predefined Rules Name", .varying, "Clause 8.205", none⟩,
  ⟨300, "MBS Session N4mb Control Information", .extendable, "Table 7.5.2.1-4", none⟩,
  ⟨301, "MBS Multicast Parameters", .extendable, "Table 7.5.2.3-5", none⟩,
  ⟨302, "Add MBS Unicast Parameters", .extendable, "Table 7.5.2.3-6", none⟩,
  ⟨303, "MBS Session N4mb Information", .extendable, "Table 7.5.3.1-4", none⟩,
  ⟨304, "Remove MBS Unicast Parameters", .extendable, "Table 7.5.4.3-4", none⟩,
  ⟨305, "MBS Session Identifier", .extendable, "Clause 8.2.206", some 1⟩,
  ⟨306, "Multicast Transport Information", .extendable, "Clause 8.2.207", some 5⟩,
  ⟨307, "MBSN4mbReq-Flags", .extendable, "Clause 8.2.208", some 1⟩,
  ⟨308, "Local Ingress Tunnel", .extendable, "Clause 8.2.209", some 1⟩,
  ⟨309, "MBS Unicast Parameters ID", .extendable, "Clause 8.2.210", some 2⟩,
  ⟨310, "MBS Session N4 Control Information", .extendable, "Table 7.5.2.1-5", none⟩,
  ⟨311, "MBS Session N4 Information", .extendable, "Table 7.5.3.1-5", none⟩,
  ⟨312, "MBSN4Resp-Flags", .extendable, "Clause 8.2.211", some 1⟩,
  ⟨313, "Tunnel Password", .varying, "Clause 8.2.212", none⟩,
  ⟨314, "Area Session ID", .fixed, "Clause 8.2.213", some 2⟩,
  ⟨315, "Peer UP Restart Report", .extendable, "Clause 7.4.5.1.7", none⟩,
  ⟨316, "DSCP to PPI Control Information", .extendable, "Table 7.5.2.1-6", none⟩,
  ⟨317, "DSCP to PPI Mapping Information", .extendable, "Clause 8.2.214", some 2⟩,
  ⟨318, "PFCPSDRsp-Flags", .extendable, "Clause 8.2.215", some 1⟩,
  ⟨319, "QER Indications", .extendable, "Clause 8.2.216", some 1⟩,
  ⟨320, "Vendor-Specific Node Report Type", .extendable, "Clause 8.2.217", some 3⟩,
  ⟨321, "Configured Time Domain", .extendable, "Clause 8.2.218", some 1⟩,
  ⟨322, "Metadata", .varying, "Clause 8.2.219", none⟩,
  ⟨323, "Traffic Parameter Measurement Control Information", .extendable, "Table 7.5.2.9-5", none⟩,
  ⟨324, "Traffic Parameter Measurement Report", .extendable, "Table 7.5.8.6-4", none⟩,
  ⟨325, "Traffic Parameter Threshold", .extendable, "Clause 8.2.220", some 1⟩,
  ⟨326, "DL Periodicity", .extendable, "Clause 8.2.221", some 5⟩,
  ⟨327, "N6 Jitter Measurement", .extendable, "Clause 8.2.222", some 1⟩,
  ⟨328, "Traffic Parameter Measurement Indication", .extendable, "Clause 8.2.223", some 1⟩,
  ⟨329, "UL Periodicity", .extendable, "Clause 8.2.224", some 5⟩,
  ⟨330, "MPQUIC Control Information", .extendable, "Clause 8.2.225", some 1⟩,
  ⟨331, "MPQUIC Parameters", .extendable, "Table 7.5.3.7-5", none⟩,
  ⟨332, "MPQUIC Address Information", .extendable, "Clause 8.2.226", some 4⟩,
  ⟨333, "Transport Mode", .extendable, "Clause 8.2.227", some 1⟩,
  ⟨334, "Protocol Description", .extendable, "Table 7.5.2.2-7", none⟩,
  ⟨335, "Reporting Suggestion Info", .extendable, "Clause 8.2.229", some 1⟩,
  ⟨336, "TL-Container", .varying, "Clause 8.2.230", none⟩,
  ⟨337, "Measurement Indication", .extendable, "Clause 8.2.231", some 1⟩,
  ⟨338, "HPLMN S-NSSAI", .fixed, "Clause 8.2.232", some 4⟩,
  ⟨339, "Media Transport Protocol", .extendable, "Clause 8.2.233", some 1⟩,
  ⟨340, "RTP Header Extension Information", .extendable, "Table 7.5.2.2-8", none⟩,
  ⟨341, "RTP Payload Information", .extendable, "Table 7.5.2.2-9", none⟩,
  ⟨342, "RTP Header Extension Type", .fixed, "Clause 8.2.234", some 1⟩,
  ⟨343, "RTP Header Extension ID", .fixed, "Clause 8.2.235", some 1⟩,
  ⟨344, "RTP Payload Type", .fixed, "Clause 8.2.236", some 1⟩,
  ⟨345, "RTP Payload Format", .fixed, "Clause 8.2.237", some 1⟩,
  ⟨346, "Extended DL Buffering Notification Policy", .extendable, "Clause 8.2.238", some 1⟩,
  ⟨347, "MT-SDT Control Information", .extendable, "Clause 8.2.239", some 1⟩,
  ⟨348, "Reporting Thresholds", .extendable, "Clause 8.2.240", some 1⟩,
  ⟨349, "RTP Header Extension Additional Information", .extendable, "Clause 8.2.241", some 2⟩,
  ⟨350, "Mapped N6 IP Address", .extendable, "Clause 8.2.242", some 1⟩,
  ⟨351, "N6 Routing Information", .extendable, "Clause 8.2.243", some 1⟩,
  ⟨352, "URI", .varying, "Clause 8.2.244", none⟩,
  ⟨353, "UE Level Measurements Configuration", .extendable, "Clause 8.2.245", some 2⟩,
  ⟨354, "N6 Delay Measurement Protocols", .extendable, "Clause 8.2.246", some 1⟩,
  ⟨355, "N6 Delay Measurement Control Information", .extendable, "Table 7.4.4.1.4-1", none⟩,
  ⟨356, "N6 Delay Measurement Report (PFCP Node Report Request)", .extendable, "Table 7.4.5.1.8-1", none⟩,
  ⟨357, "N6 Delay Measurement Information", .extendable, "Clause 8.2.247", some 1⟩,
  ⟨358, "Measurement Endpoint Address", .extendable, "Clause 8.2.248", some 1⟩,
  ⟨359, "Operator Configurable UPF Capability", .varying, "Clause 8.2.249", none⟩,
  ⟨360, "Packet Inspection functionality", .extendable, "Clause 8.2.250", some 1⟩,
  ⟨361, "Header Handling Control Rule", .extendable, "Table 7.5.2.3-7", none⟩,
  ⟨362, "Header Handling Reporting Control Info", .extendable, "Table 7.5.2.3-8", none⟩,
  ⟨363, "Header Handling Control information", .extendable, "Table 7.5.2.3-9", none⟩,
  ⟨364, "Header Detection Reference", .varying, "Clause 8.2.251", none⟩,
  ⟨365, "Header Detection Support Information", .varying, "Clause 8.2.252", none⟩,
  ⟨366, "Reporting Endpoint ID", .fixed, "Clause 8.2.253", some 1⟩,
  ⟨367, "Header Handling Control Reference", .varying, "Clause 8.2.254", none⟩,
  ⟨368, "Header Handling Action", .fixed, "Clause 8.2.255", some 1⟩,
  ⟨369, "Header Information", .varying, "Clause 8.2.256", none⟩,
  ⟨370, "Header Value", .varying, "Clause 8.2.257", none⟩,
  ⟨371, "Header Handling Condition", .fixed, "Clause 8.2.258", some 1⟩,
  ⟨372, "Header Handling Control ID", .fixed, "Clause 8.2.259", some 1⟩,
  ⟨373, "Header Handling Control Rule ID", .fixed, "Clause 8.2.260", some 1⟩,
  ⟨374, "On-path N6 Connection Information", .extendable, "Clause 8.2.261", some 1⟩,
  ⟨375, "Measurement Reporting Type", .extendable, "Clause 8.2.262", some 1⟩,
  ⟨376, "N6 Delay Measurement Failure Information", .extendable, "Clause 8.2.263", some 1⟩,
  ⟨377, "N6 Delay Measurement Control Information ID", .fixed, "Clause 8.2.264", some 2⟩,
  ⟨378, "Protocol Specific Configuration Parameters", .extendable, "Table 7.4.4.1.4-2", some 1⟩,
  ⟨379, "Measurement Endpoint Port Number", .fixed, "Clause 8.2.265", some 2⟩,
  ⟨380, "Header Handling Reporting Indication", .extendable, "Clause 8.2.266", some 1⟩,
  ⟨381, "Can be used", .none, "", none⟩,
  ⟨382, "SMF Change Reason", .extendable, "Clause 8.2.267", some 1⟩,
  ⟨383, "Extended Transport Level Marking", .extendable, "Table 7.5.2.3-10", none⟩,
  ⟨384, "PDU Set Importance", .fixed, "Clause 8.2.268", some 2⟩,
  ⟨385, "MoQ Control Information", .extendable, "Clause 8.2.269", some 1⟩,
  ⟨386, "MoQ Information", .extendable, "Table 7.3.5.1-6", none⟩,
  ⟨387, "MoQ Relay IP Address", .extendable, "Clause 8.2.270", some 1⟩,
  ⟨388, "Media Related Information Transfer Info", .extendable, "Clause 8.2.271", some 1⟩,
  ⟨389, "Reporting Control Information", .extendable, "Clause 8.2.272", some 1⟩,
  ⟨390, "Security Mode (STAMP)", .fixed, "Clause 8.2.273", some 1⟩,
  ⟨391, "HMAC Key (STAMP)", .varying, "Clause 8.2.274", none⟩,
  ⟨392, "Security Mode (OWAMP or TWAMP)", .fixed, "Clause 8.2.275", some 4⟩,
  ⟨393, "Key ID and Shared Secret (OWAMP or TWAMP)", .extendable, "Clause 8.2.276", some 1⟩,
  ⟨394, "Remaining Data Reporting Indication", .extendable, "Clause 8.2.277", some 1⟩,
  ⟨395, "Expedited Transfer Indication", .fixed, "Clause 8.2.278", some 1⟩,
  ⟨396, "Session Reflector Mode (STAMP)", .fixed, "Clause 8.2.279", some 1⟩,
  ⟨397, "PFD Partial Failure Information", .extendable, "Table 7.4.3.2-2", none⟩,
  ⟨398, "Transport Level Marking Indications", .fixed, "Clause 8.2.280", some 1⟩,
  ⟨399, "Redundant N3/N9 Transmission Information", .extendable, "Table 7.5.8.6-5", none⟩,
  ⟨400, "Local N3/N9 Tunnel Information", .extendable, "Table 7.5.8.6-6", none⟩,
  ⟨401, "Remote N3/N9 Tunnel Information", .extendable, "Table 7.5.8.6-7", none⟩,
  ⟨402, "Binding Indication", .varying, "Clause 8.2.281", none⟩,
  ⟨403, "PDU Set Importance for N6-unmarked PDUs", .fixed, "Clause 8.2.282", some 1⟩
]
def ieTypeOf (type : Nat) : Option IeTypeRow := ieTypes.find? (·.type == type)

/-! ## 8.2 Figures -/

/-- How the octets of one field are found.
* `octets n`: `n` octets, read as a binary number.
* `bits parts`: one octet cut into named parts, from bit 8 down, each with its width in bits; a part named "spare" is spare.
* `counted n`: a length on `n` octets, then as many octets.
* `rest`: all the octets that are left.
* `sizedBy f sizes`: as many octets as `sizes` gives for the value of the field `f` read before; for another value, all that are left.
* `repeated f k`: as many times `k` octets as the value of the field `f`.
* `list n`: until the end, octets each preceded by their length on `n` octets.
* `instances f n`: as many times as the value of the field `f`, octets preceded by their length on `n` octets.
From: 29.244 8.2.1
Differs: FiveG.NrRlc.Fields, fields of RLC headers -/
inductive IePiece where
  | octets (n : Nat)
  | bits (parts : List (String × Nat))
  | counted (n : Nat)
  | rest
  | sizedBy (field : String) (sizes : List (Nat × Nat))
  | repeated (field : String) (k : Nat)
  | list (n : Nat)
  | instances (field : String) (n : Nat)
deriving DecidableEq

/-- A test on what an element has, and where it is.
* `yes`: always. `more`: octets are left after the fields read so far.
* `set f`: the field `f` is there with a value other than 0. `is f v`, `among f vs`, `atMost f v`, `atLeast f v`: its value (0 when it is not there). `present f`: it is there.
* `setCount fs lo hi`: the number of the fields `fs` that are set is between `lo` and `hi`.
* `size lo hi`: the element has between `lo` and `hi` octets after its length. `labels f`: the field is a sequence of labels, each of 1 to 63 octets after its length octet, with no zero length at the end.
* `inside ts`: the element is directly in a grouped element of one of these types. `inMessage ms`: it is in a message of one of these types. `sentBy s`: the sender is a function of this side.
* `bit f o b`: bit `b` of octet `o` of the field `f` is 1.
* `upHas o b`: the UP function that is the sender or the receiver has announced bit `b` of octet `o + 4` of its UP Function Features.
* `has f v`: one of the fields named `f`, which may be repeated, has the value `v`. `eachAtMost f v`: every octet of every field named `f` is at most `v`.
* `base64 f`: every octet of the field is a character of the base64 alphabet, or `=`. `lastNonZero f`: the field does not end with an octet 0.
From: 29.244 8.2.1 -/
inductive IeTest where
  | yes
  | more
  | set (f : String)
  | is (f : String) (v : Nat)
  | among (f : String) (vs : List Nat)
  | atMost (f : String) (v : Nat)
  | atLeast (f : String) (v : Nat)
  | present (f : String)
  | setCount (fs : List String) (lo hi : Nat)
  | size (lo hi : Nat)
  | labels (f : String)
  | inside (ts : List Nat)
  | inMessage (ms : List Nat)
  | sentBy (s : Side)
  | upHas (o b : Nat)
  | bit (f : String) (o b : Nat)
  | has (f : String) (v : Nat)
  | eachAtMost (f : String) (v : Nat)
  | base64 (f : String)
  | lastNonZero (f : String)
  | not (t : IeTest)
  | and (a b : IeTest)
  | or (a b : IeTest)
deriving DecidableEq

/-- One field of a figure: its name, how it is read, when it is there, and the figure that gives the layout of its content, if another one does.
From: 29.244 8.2.1 -/
structure IeField where
  name : String
  piece : IePiece
  when : IeTest := .yes
  figure : String := ""
deriving DecidableEq

/-- The figure of an element, in the clause that gives it. `figure` names a figure for a field inside the element; "" for the element itself.
From: 29.244 8.2.1
Differs: FiveG.Ngap.ElementTable, the tables of NGAP elements -/
structure IeLayout where
  clause : String
  type : Nat
  figure : String := ""
  fields : List IeField
deriving DecidableEq

/-- A field read in an element: its name, its value, and its octets. The value of bits is their number; of a run of octets read as a number, that number; of a length and the octets after it, the length.
From: none, it is what the reader gives -/
structure IeGot where
  name : String
  value : Nat
  data : Octets
deriving DecidableEq

/-- An element in a message that passes, or the content of a field of it that has a figure of its own. `side`: of the sender, if known. `message`: the type of the message. `path`: the grouped elements around it, the outermost first. `up`, `cp`: the features that the UP and the CP function have announced to each other, if known.
From: 29.244 8.1.1, 29.244 8.2.1 -/
structure IeSeen where
  side : Option Side := none
  message : Nat := 50
  path : List Nat := []
  type : Nat
  figure : String := ""
  content : Octets
  up : Option Octets := none
  cp : Option Octets := none
deriving DecidableEq

def valueIn (g : List IeGot) (f : String) : Nat := ((g.find? (·.name == f)).map (·.value)).getD 0
def dataIn (g : List IeGot) (f : String) : Octets := ((g.find? (·.name == f)).map (·.data)).getD []
/-- A sequence of labels, each with its length first, of 1 to 63 octets. -/
def isLabels : Nat → Octets → Bool
  | 0, _ => false
  | _, [] => true
  | fuel + 1, k :: r => 1 ≤ k.toNat && k.toNat ≤ 63 && k.toNat ≤ r.length && isLabels fuel (r.drop k.toNat)

/-- A character of the base64 alphabet of RFC 4648, or the padding `=`. -/
def isBase64Octet (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 43 || c == 47 || c == 61

def IeTest.holds (x : IeSeen) (g : List IeGot) (more : Bool) : IeTest → Bool
  | .yes => true
  | .more => more
  | .set f => valueIn g f != 0
  | .is f v => valueIn g f == v
  | .among f vs => vs.contains (valueIn g f)
  | .atMost f v => valueIn g f ≤ v
  | .atLeast f v => v ≤ valueIn g f
  | .present f => g.any (·.name == f)
  | .setCount fs lo hi => let n := (fs.filter fun f => valueIn g f != 0).length; lo ≤ n && n ≤ hi
  | .size lo hi => lo ≤ x.content.length && x.content.length ≤ hi
  | .labels f => let d := dataIn g f; !d.isEmpty && isLabels (d.length + 1) d
  | .inside ts => x.path.getLast?.any ts.contains
  | .inMessage ms => ms.contains x.message
  | .sentBy s => x.side == some s
  | .upHas o b => x.up.any (bitOf · o b)
  | .bit f o b => bitOf (dataIn g f) o b
  | .has f v => g.any fun e => e.name == f && e.value == v
  | .eachAtMost f v => g.all fun e => e.name != f || e.data.all (·.toNat ≤ v)
  | .base64 f => (dataIn g f).all fun o => isBase64Octet o.toNat
  | .lastNonZero f => (dataIn g f).getLast?.all (·.toNat != 0)
  | .not t => !t.holds x g more
  | .and a b => a.holds x g more && b.holds x g more
  | .or a b => a.holds x g more || b.holds x g more

def IeTest.all : List IeTest → IeTest
  | [] => .yes
  | [t] => t
  | t :: l => .and t (IeTest.all l)
def IeTest.any : List IeTest → IeTest
  | [] => .not .yes
  | [t] => t
  | t :: l => .or t (IeTest.any l)
def IeTest.implies (a b : IeTest) : IeTest := .or (.not a) b

/-! ### The reader -/

/-- The parts of one octet, from bit 8 down. -/
def cutOctet (v : Nat) : List (String × Nat) → Nat → List IeGot
  | [], _ => []
  | (n, w) :: l, shift => ⟨n, v / 2 ^ (shift - w) % 2 ^ w, []⟩ :: cutOctet v l (shift - w)
def readOctets (name : String) (n : Nat) (os : Octets) : Option (List IeGot × Octets) :=
  if os.length < n then none else some ([⟨name, number (os.take n), os.take n⟩], os.drop n)
def readCounted (name : String) (n : Nat) (os : Octets) : Option (IeGot × Octets) :=
  if os.length < n then none else
    let k := number (os.take n)
    let r := os.drop n
    if r.length < k then none else some (⟨name, k, r.take k⟩, r.drop k)
def readTimes (name : String) (k : Nat) : Nat → Octets → Option (List IeGot × Octets)
  | 0, os => some ([], os)
  | t + 1, os => match readOctets name k os with
    | none => none
    | some (g, r) => (readTimes name k t r).map fun (h, r) => (g ++ h, r)
def readInstances (name : String) (n : Nat) : Nat → Octets → Option (List IeGot × Octets)
  | 0, os => some ([], os)
  | t + 1, os => match readCounted name n os with
    | none => none
    | some (g, r) => (readInstances name n t r).map fun (h, r) => (g :: h, r)
/-- Instances until the end; `fuel` is at least their number. -/
def readList (name : String) (n : Nat) : Nat → Octets → Option (List IeGot × Octets)
  | _, [] => some ([], [])
  | 0, _ => none
  | fuel + 1, os => match readCounted name n os with
    | none => none
    | some (g, r) => (readList name n fuel r).map fun (h, r) => (g :: h, r)

def IePiece.read (got : List IeGot) (name : String) (os : Octets) : IePiece → Option (List IeGot × Octets)
  | .octets n => readOctets name n os
  | .bits parts => match os with
    | [] => none
    | o :: r => some (cutOctet o.toNat parts 8, r)
  | .counted n => (readCounted name n os).map fun (g, r) => ([g], r)
  | .rest => some ([⟨name, os.length, os⟩], [])
  | .sizedBy f sizes => match sizes.lookup (valueIn got f) with
    | some k => readOctets name k os
    | none => some ([⟨name, os.length, os⟩], [])
  | .repeated f k => readTimes name k (valueIn got f) os
  | .list n => readList name n os.length os
  | .instances f n => readInstances name n (valueIn got f) os

/-- The fields of a figure, read in order; what is left after them. -/
def readFields (x : IeSeen) : List IeField → List IeGot → Octets → Option (List IeGot × Octets)
  | [], got, os => some (got, os)
  | f :: l, got, os =>
    if f.when.holds x got !os.isEmpty then match f.piece.read got f.name os with
      | none => none
      | some (g, r) => readFields x l (got ++ g) r
    else readFields x l got os

/-! ### The figures -/

def fd (name : String) (piece : IePiece) (when : IeTest := .yes) (figure : String := "") : IeField := ⟨name, piece, when, figure⟩
def flags (parts : List (String × Nat)) (when : IeTest := .yes) : IeField := ⟨"octet", .bits parts, when, ""⟩
def one (names : List String) : List (String × Nat) := names.map (·, 1)
def sp (w : Nat) : String × Nat := ("spare", w)
def plain (clause : String) (type : Nat) (name : String) (n : Nat) : IeLayout := ⟨clause, type, "", [fd name (.octets n)]⟩
def whole (clause : String) (type : Nat) (name : String) : IeLayout := ⟨clause, type, "", [fd name .rest]⟩
/-- Three volumes of 8 octets, each there when its flag is set. -/
def volumes (clause : String) (type : Nat) : IeLayout := ⟨clause, type, "", [flags (sp 5 :: one ["DLVOL", "ULVOL", "TOVOL"]),
  fd "Total Volume" (.octets 8) (.set "TOVOL"), fd "Uplink Volume" (.octets 8) (.set "ULVOL"), fd "Downlink Volume" (.octets 8) (.set "DLVOL")]⟩
def interface (clause : String) (type : Nat) : IeLayout := ⟨clause, type, "", [flags [sp 4, ("Interface value", 4)]]⟩
def timer (clause : String) (type : Nat) : IeLayout := ⟨clause, type, "", [flags [("Timer unit", 3), ("Timer value", 5)]]⟩
/-- A ToS or Traffic Class value with its mask, on two octets. -/
def tos (when : IeTest) : List IeField := [fd "ToS/Traffic Class" (.octets 1) when, fd "ToS/Traffic Class mask" (.octets 1) when]
def notCh : IeTest := .not (.set "CH")
/-- A bit of the description of an Outer Header Creation, written octet/bit. -/
def ohc (bits : List String) : IeTest := .any (bits.map .set)

/-- An IPv4 address when V4 is set, then an IPv6 address when V6 is. -/
def v4v6 (a4 a6 : String) : List IeField := [fd a4 (.octets 4) (.set "V4"), fd a6 (.octets 16) (.set "V6")]
/-- The octets of a C-TAG or S-TAG after its length (8.2.94, 8.2.95): the flags, then the first bits of the VID with DEI and PCP, then the last octet of the VID.
With a `figure`, the same octets as a field of another element. -/
def vlanTag (clause : String) (type : Nat) (figure : String) : IeLayout :=
  ⟨clause, type, figure, [flags (sp 5 :: one ["VID", "DEI", "PCP"]), flags [("VID first bits", 4), ("DEI Flag", 1), ("PCP value", 3)], fd "VID last octet" (.octets 1)]⟩
/-- A number of MAC addresses, the addresses, then a C-TAG and an S-TAG each after its length, which later releases added. -/
def macList (clause : String) (type : Nat) : IeLayout :=
  ⟨clause, type, "", [fd "Number of MAC addresses" (.octets 1), fd "MAC address value" (.repeated "Number of MAC addresses" 6), fd "C-TAG" (.counted 1) .more "C-TAG", fd "S-TAG" (.counted 1) .more "S-TAG"]⟩
/-- The MCC and the MNC, a digit in each half octet. -/
def plmn : List IeField := [flags [("MCC digit 2", 4), ("MCC digit 1", 4)], flags [("MNC digit 3", 4), ("MCC digit 3", 4)], flags [("MNC digit 2", 4), ("MNC digit 1", 4)]]
/-- As many octets as the field `f` says, up to 63. -/
def byLength (f : String) : IePiece := .sizedBy f ((List.range 64).map fun n => (n, n))
/-- Two addresses, each after an octet with its type and its length, as in the Multicast Transport Information. -/
def ssmAddresses (d s : String) (when : IeTest) : List IeField :=
  [flags [(d ++ " Address Type", 2), (d ++ " Address Length", 6)] when, fd ("IP " ++ d ++ " Address") (byLength (d ++ " Address Length")) when,
   flags [(s ++ " Address Type", 2), (s ++ " Address Length", 6)] when, fd ("IP " ++ s ++ " Address") (byLength (s ++ " Address Length")) when]

def ieLayouts : List IeLayout := [
  plain "8.2.1" 19 "Cause value" 1,
  interface "8.2.2" 20,
  ⟨"8.2.3", 21, "", [flags (sp 4 :: one ["CHID", "CH", "V6", "V4"]), fd "TEID" (.octets 4) notCh,
    fd "IPv4 address" (.octets 4) (.and (.set "V4") notCh), fd "IPv6 address" (.octets 16) (.and (.set "V6") notCh), fd "CHOOSE ID" (.octets 1) (.set "CHID")]⟩,
  whole "8.2.4" 22 "Network Instance",
  ⟨"8.2.5", 23, "", [flags (sp 2 :: one ["SMMII", "BID", "FL", "SPI", "TTC", "FD"]), flags [sp 8], fd "Flow Description" (.counted 2) (.set "FD")] ++ tos (.set "TTC") ++
    [fd "Security Parameter Index" (.octets 4) (.set "SPI"), flags [sp 4, ("Flow Label first bits", 4)] (.set "FL"), fd "Flow Label last octets" (.octets 2) (.set "FL"),
     fd "SDF Filter ID" (.octets 4) (.set "BID"), fd "Number of instances" (.octets 1) (.set "SMMII"),
     fd "(S)RTP Multiplexed Media Identification Information" (.instances "Number of instances" 2) (.set "SMMII") "8.2.5-2"]⟩,
  ⟨"8.2.5", 23, "8.2.5-2", [flags (sp 3 :: one ["RPTPI", "RHIDMPI", "MIDPI", "PTPI", "SSRCPI"]), fd "SSRC" (.octets 4) (.set "SSRCPI"), fd "Payload Type" (.octets 1) (.set "PTPI"),
    fd "Media Identification Tag" (.counted 1) (.set "MIDPI"), fd "RTP SDES Header Extension ID for MID" (.octets 1) (.set "RHIDMPI"), fd "RTCP Packet Type" (.octets 1) (.set "RPTPI")]⟩,
  whole "8.2.6" 24 "Application Identifier",
  ⟨"8.2.7", 25, "", [flags [sp 4, ("UL Gate", 2), ("DL Gate", 2)]]⟩,
  ⟨"8.2.8", 26, "", [fd "UL MBR" (.octets 5), fd "DL MBR" (.octets 5)]⟩,
  ⟨"8.2.9", 27, "", [fd "UL GBR" (.octets 5), fd "DL GBR" (.octets 5)]⟩,
  plain "8.2.10" 28 "QER Correlation ID value" 4,
  plain "8.2.11" 29 "Precedence value" 4,
  ⟨"8.2.12", 30, "", tos .yes⟩,
  volumes "8.2.13" 31,
  plain "8.2.14" 32 "Time Threshold" 4,
  plain "8.2.15" 33 "Monitoring Time" 4,
  volumes "8.2.16" 34,
  plain "8.2.17" 35 "Subsequent Time Threshold" 4,
  plain "8.2.18" 36 "Inactivity Detection Time" 4,
  ⟨"8.2.19", 37, "", [flags (one ["LIUSA", "DROTH", "STOPT", "START", "QUHTI", "TIMTH", "VOLTH", "PERIO"]), flags (one ["QUVTI", "IPMJL", "EVEQU", "EVETH", "MACAR", "ENVCL", "TIMQU", "VOLQU"]),
    flags (sp 6 :: one ["UPINT", "REEMR"]) .more]⟩,
  ⟨"8.2.20", 38, "", [flags [sp 4, ("Redirect Address Type", 4)], fd "Redirect Server Address" (.counted 2),
    fd "Other Redirect Server Address" (.counted 2) (.among "Redirect Address Type" [4, 8]), fd "Redirect Port" (.octets 2) (.among "Redirect Address Type" [5, 6, 7, 8])]⟩,
  ⟨"8.2.21", 39, "", [flags (sp 1 :: one ["UISR", "SESR", "TMIR", "UPIR", "ERIR", "USAR", "DLDR"])]⟩,
  plain "8.2.22" 40 "Type of the offending IE" 2,
  ⟨"8.2.23", 41, "", [fd "Forwarding Policy Identifier" (.counted 1)]⟩,
  interface "8.2.24" 42,
  whole "8.2.25" 43 "Supported-Features",
  ⟨"8.2.26", 44, "", [flags (one ["DFRT", "IPMD", "IPMA", "DUPL", "NOCP", "BUFF", "FORW", "DROP"]), flags (sp 3 :: one ["MBSU", "FSSM", "DDPN", "BDPN", "EDRT"]) .more]⟩,
  ⟨"8.2.27", 45, "", [flags (sp 5 :: one ["DLPSI", "QFII", "PPI"]), flags [sp 2, ("Paging Policy Indication value", 6)] (.set "PPI"), flags [sp 2, ("QFI", 6)] (.set "QFII"),
    fd "DL Data Packets Size" (.octets 2) (.set "DLPSI")]⟩,
  plain "8.2.28" 46 "Delay Value" 1,
  timer "8.2.29" 47,
  whole "8.2.30" 48 "Packet Count Value",
  ⟨"8.2.31", 49, "", [flags (sp 1 :: one ["HRSBOM", "DETEID", "RUMUC", "SUMPC", "QAURR", "SNDEM", "DROBU"])]⟩,
  ⟨"8.2.32", 50, "", [flags [sp 7, ("DROBU", 1)]]⟩,
  plain "8.2.33" 52 "Sequence Number" 4,
  plain "8.2.34" 53 "Metric" 1,
  timer "8.2.35" 55,
  plain "8.2.36" 56 "Rule ID" 2,
  ⟨"8.2.37", 57, "", [flags (sp 6 :: one ["V4", "V6"]), fd "SEID" (.octets 8), fd "IPv4 address" (.octets 4) (.set "V4"), fd "IPv6 address" (.octets 16) (.set "V6")]⟩,
  ⟨"8.2.38", 60, "", [flags [sp 4, ("Node ID Type", 4)], fd "Node ID value" (.sizedBy "Node ID Type" [(0, 4), (1, 16)])]⟩,
  ⟨"8.2.39", 61, "", [flags (one ["ADNP", "AURL", "AFD", "DNP", "CP", "DN", "URL", "FD"]), flags [sp 8], fd "Flow Description" (.counted 2) (.set "FD"), fd "URL field" (.counted 2) (.set "URL"),
    fd "Domain Name" (.counted 2) (.set "DN"), fd "Custom PFD Content" (.counted 2) (.set "CP"), fd "Domain Name Protocol" (.counted 2) (.set "DNP"),
    fd "Additional Flow Description" (.counted 2) (.set "AFD") "8.2.39-2", fd "Additional URL" (.counted 2) (.set "AURL") "8.2.39-3",
    fd "Additional Domain Name and Domain Name Protocol" (.counted 2) (.set "ADNP") "8.2.39-4"]⟩,
  ⟨"8.2.39", 61, "8.2.39-2", [fd "Flow Description" (.list 2)]⟩,
  ⟨"8.2.39", 61, "8.2.39-3", [fd "URL field" (.list 2)]⟩,
  ⟨"8.2.39", 61, "8.2.39-4", [fd "Domain Name or Protocol" (.list 2)]⟩,
  ⟨"8.2.40", 62, "", [flags (sp 5 :: one ["EVENT", "VOLUM", "DURAT"])]⟩,
  ⟨"8.2.41", 63, "", [flags (one ["IMMER", "DROTH", "STOPT", "START", "QUHTI", "TIMTH", "VOLTH", "PERIO"]), flags (one ["EVETH", "MACAR", "ENVCL", "MONIT", "TERMR", "LIUSA", "TIMQU", "VOLQU"]),
    flags (sp 2 :: one ["UPINT", "EMRRE", "QUVTI", "IPMJL", "TEBUR", "EVEQU"]) .more]⟩,
  plain "8.2.42" 64 "Measurement Period" 4,
  ⟨"8.2.43", 65, "", [flags [("FQ-CSID Node-ID Type", 4), ("Number of CSIDs", 4)], fd "Node-Address" (.sizedBy "FQ-CSID Node-ID Type" [(0, 4), (1, 16), (2, 4)]),
    fd "CSID" (.repeated "Number of CSIDs" 2), flags [sp 4, ("Node Type", 4)]]⟩,
  ⟨"8.2.44", 66, "", [flags (sp 2 :: one ["DLNOP", "ULNOP", "TONOP", "DLVOL", "ULVOL", "TOVOL"]), fd "Total Volume" (.octets 8) (.set "TOVOL"), fd "Uplink Volume" (.octets 8) (.set "ULVOL"),
    fd "Downlink Volume" (.octets 8) (.set "DLVOL"), fd "Total Number of Packets" (.octets 8) (.set "TONOP"), fd "Uplink Number of Packets" (.octets 8) (.set "ULNOP"),
    fd "Downlink Number of Packets" (.octets 8) (.set "DLNOP")]⟩,
  plain "8.2.45" 67 "Duration value" 4,
  plain "8.2.46" 69 "Time of First Packet" 4,
  plain "8.2.47" 70 "Time of Last Packet" 4,
  plain "8.2.48" 71 "Quota Holding Time value" 4,
  ⟨"8.2.49", 72, "", [flags (sp 6 :: one ["DLBY", "DLPA"]), fd "Downlink Packets" (.octets 8) (.set "DLPA"), fd "Number of Bytes of Downlink Data" (.octets 8) (.set "DLBY")]⟩,
  volumes "8.2.50" 73,
  plain "8.2.51" 74 "Time Quota value" 4,
  plain "8.2.52" 75 "Start Time" 4,
  plain "8.2.53" 76 "End Time" 4,
  plain "8.2.54" 81 "URR ID value" 4,
  plain "8.2.55" 82 "Linked URR ID value" 4,
  ⟨"8.2.56", 84, "", [flags (one ["5/8", "5/7", "5/6", "5/5", "5/4", "5/3", "5/2", "5/1"]), flags (sp 5 :: one ["6/3", "6/2", "6/1"]),
    fd "TEID" (.octets 4) (ohc ["5/1", "5/2"]), fd "IPv4 Address" (.octets 4) (ohc ["5/1", "5/3", "5/5"]), fd "IPv6 Address" (.octets 16) (ohc ["5/2", "5/4", "5/6"]),
    fd "Port Number" (.octets 2) (ohc ["5/3", "5/4"]), fd "C-TAG" (.octets 3) (.set "5/7"), fd "S-TAG" (.octets 3) (.set "5/8")]⟩,
  plain "8.2.57" 88 "BAR ID value" 1,
  whole "8.2.58" 89 "Supported-Features",
  ⟨"8.2.59", 90, "", [flags (sp 4 :: one ["UBE", "UAE", "AFT", "BEF"])]⟩,
  whole "8.2.60" 91 "Application Instance Identifier",
  ⟨"8.2.61", 92, "", [flags [sp 5, ("Flow Direction", 3)], fd "Flow Description" (.counted 2)]⟩,
  ⟨"8.2.62", 93, "", [flags (sp 1 :: one ["IP6PL", "CHV6", "CHV4", "IPv6D", "S/D", "V4", "V6"]), fd "IPv4 address" (.octets 4) (.set "V4"), fd "IPv6 address" (.octets 16) (.set "V6"),
    fd "IPv6 Prefix Delegation Bits" (.octets 1) (.set "IPv6D"), fd "IPv6 Prefix Length" (.octets 1) (.set "IP6PL")]⟩,
  ⟨"8.2.63", 94, "", [flags (sp 5 :: one ["APRC", "DLPR", "ULPR"]),
    flags [sp 5, ("Uplink Time Unit", 3)] (.set "ULPR"), fd "Maximum Uplink Packet Rate" (.octets 2) (.set "ULPR"),
    flags [sp 5, ("Downlink Time Unit", 3)] (.set "DLPR"), fd "Maximum Downlink Packet Rate" (.octets 2) (.set "DLPR"),
    flags [sp 5, ("Additional Uplink Time Unit", 3)] (.and (.set "APRC") (.set "ULPR")), fd "Additional Maximum Uplink Packet Rate" (.octets 2) (.and (.set "APRC") (.set "ULPR")),
    flags [sp 5, ("Additional Downlink Time Unit", 3)] (.and (.set "APRC") (.set "DLPR")), fd "Additional Maximum Downlink Packet Rate" (.octets 2) (.and (.set "APRC") (.set "DLPR"))]⟩,
  ⟨"8.2.64", 95, "", [fd "Outer Header Removal Description" (.octets 1), fd "GTP-U Extension Header Deletion" (.bits [sp 7, ("PDU Session Container", 1)]) .more]⟩,
  plain "8.2.65" 96 "Recovery Time Stamp value" 4,
  ⟨"8.2.66", 97, "", [flags (sp 6 :: one ["SCI", "TTC"])] ++ tos (.set "TTC") ++ [fd "Service Class Indicator" (.octets 2) (.set "SCI")]⟩,
  ⟨"8.2.67", 98, "", [flags [sp 3, ("Header Type", 5)], fd "Header Field Name" (.counted 1), fd "Header Field Value" (.counted 1)]⟩,
  ⟨"8.2.68", 100, "", [flags (one ["CIAM", "ASPOC", "SSPOC", "MNOP", "ISTM", "RADI", "INAM", "MBQE"])]⟩,
  ⟨"8.2.69", 101, "", [flags (sp 1 :: one ["N6DR", "VSR", "PURR", "GPQR", "CKDR", "UPRR", "UPFR"])]⟩,
  ⟨"8.2.70", 103, "", [flags (sp 3 :: one ["RTS", "NI", "DI", "V4", "V6"]), fd "IPv4 address" (.octets 4) (.set "V4"), fd "IPv6 address" (.octets 16) (.set "V6"),
    fd "Destination Interface field" (.counted 2) (.set "DI"), fd "Network Instance field" (.counted 2) (.set "NI"), fd "Recovery Timestamp" (.octets 4) (.set "RTS")]⟩,
  plain "8.2.71" 104 "UR-SEQN" 4,
  whole "8.2.72" 106 "Predefined Rules Name",
  whole "8.2.73" 107 "Predefined Rules Name",
  plain "8.2.74" 108 "FAR ID value" 4,
  plain "8.2.75" 109 "QER ID value" 4,
  ⟨"8.2.76", 110, "", [flags (sp 7 :: one ["AOCI"])]⟩,
  ⟨"8.2.77", 111, "", [flags (sp 6 :: one ["URSS", "SARR"])]⟩,
  timer "8.2.78" 112,
  ⟨"8.2.79", 113, "", [flags [sp 5, ("PDN Type", 3)]]⟩,
  ⟨"8.2.80", 114, "", [flags [sp 3, ("Rule ID Type", 5)], fd "Rule ID value" (.sizedBy "Rule ID Type" [(0, 2), (1, 4), (2, 4), (3, 4), (4, 1), (5, 2), (6, 1)])]⟩,
  ⟨"8.2.81", 115, "", [flags [sp 6, ("BTIT", 2)], fd "Base Time Interval" (.octets 4)]⟩,
  plain "8.2.83" 117 "User Plane Inactivity Timer" 4,
  ⟨"8.2.84", 119, "", [fd "Value-Digits" (.octets 8), fd "Exponent" (.octets 4)]⟩,
  plain "8.2.85" 120 "URR ID value" 4,
  volumes "8.2.86" 121,
  plain "8.2.87" 122 "Time Quota value" 4,
  ⟨"8.2.88", 123, "", [flags (sp 7 :: one ["RQI"])]⟩,
  ⟨"8.2.89", 124, "", [flags [sp 2, ("QFI value", 6)]]⟩,
  plain "8.2.90" 125 "Query URR Reference value" 4,
  ⟨"8.2.91", 126, "", [flags [("AURI", 1), ("Number of Additional Usage Reports high bits", 7)], fd "Number of Additional Usage Reports low octet" (.octets 1)]⟩,
  plain "8.2.92" 131 "Traffic Endpoint ID value" 1,
  ⟨"8.2.93", 133, "", [flags (sp 4 :: one ["UDES", "USOU", "DEST", "SOUR"]), fd "Source MAC address value" (.octets 6) (.set "SOUR"), fd "Destination MAC address value" (.octets 6) (.set "DEST"),
    fd "Upper Source MAC address value" (.octets 6) (.set "USOU"), fd "Upper Destination MAC address value" (.octets 6) (.set "UDES")]⟩,
  vlanTag "8.2.94" 134 "",
  vlanTag "8.2.95" 135 "",
  plain "8.2.96" 136 "Ethertype" 2,
  ⟨"8.2.97", 137, "", [flags (sp 6 :: one ["INS", "ARP"])]⟩,
  plain "8.2.98" 138 "Ethernet Filter ID value" 4,
  ⟨"8.2.99", 139, "", [flags (sp 7 :: one ["BIDE"])]⟩,
  plain "8.2.100" 140 "Packet Count value" 1,
  ⟨"8.2.101", 141, "", [flags (sp 1 :: one ["PEIF", "GPSIF", "SUPIF", "NAIF", "MSISDNF", "IMEIF", "IMSIF"]), fd "IMSI" (.counted 1) (.set "IMSIF"), fd "IMEI" (.counted 1) (.set "IMEIF"),
    fd "MSISDN" (.counted 1) (.set "MSISDNF"), fd "NAI" (.counted 1) (.set "NAIF"), fd "SUPI" (.counted 1) (.set "SUPIF"), fd "GPSI" (.counted 1) (.set "GPSIF"), fd "PEI" (.counted 1) (.set "PEIF")]⟩,
  ⟨"8.2.102", 142, "", [flags (sp 7 :: one ["ETHI"])]⟩,
  macList "8.2.103" 144, vlanTag "8.2.103" 144 "C-TAG", vlanTag "8.2.103" 144 "S-TAG",
  macList "8.2.104" 145, vlanTag "8.2.104" 145 "C-TAG", vlanTag "8.2.104" 145 "S-TAG",
  plain "8.2.105" 146 "Ethernet Inactivity Timer" 4,
  plain "8.2.106" 150 "Subsequent Event Quota" 4,
  plain "8.2.107" 151 "Subsequent Event Threshold" 4,
  ⟨"8.2.108", 152, "", plmn ++ [fd "Trace ID" (.octets 3), fd "Triggering Events" (.counted 1), fd "Session Trace Depth" (.octets 1), fd "List of Interfaces" (.counted 1),
    fd "IP Address of Trace Collection Entity" (.counted 1)]⟩,
  whole "8.2.109" 153 "Framed-Route",
  plain "8.2.110" 154 "Framed-Routing" 4,
  whole "8.2.111" 155 "Framed-IPv6-Route",
  plain "8.2.112" 148 "Event Quota" 4,
  plain "8.2.113" 149 "Event Threshold" 4,
  plain "8.2.114" 156 "Time Stamp" 4,
  plain "8.2.115" 157 "Averaging Window" 4,
  ⟨"8.2.116", 158, "", [flags [sp 5, ("PPI value", 3)]]⟩,
  whole "8.2.117" 159 "APN/DNN",
  ⟨"8.2.118", 160, "", [flags [sp 2, ("Interface Type value", 6)]]⟩,
  ⟨"8.2.119", 161, "", [flags (sp 6 :: one ["PPPCP", "PSDBU"])]⟩,
  ⟨"8.2.120", 162, "", [flags (sp 7 :: one ["PARPS"])]⟩,
  plain "8.2.121" 163 "Activation Time" 4,
  plain "8.2.122" 164 "Deactivation Time" 4,
  plain "8.2.123" 170 "MAR ID value" 2,
  ⟨"8.2.124", 171, "", [flags [sp 4, ("Steering Functionality Value", 4)]]⟩,
  ⟨"8.2.125", 172, "", [flags [sp 4, ("Steering Mode Value", 4)]]⟩,
  plain "8.2.126" 173 "Weight Value" 1,
  ⟨"8.2.127", 174, "", [flags [sp 4, ("Priority Value", 4)]]⟩,
  ⟨"8.2.128", 177, "", [fd "UE IP address Pool Identity" (.counted 2)]⟩,
  ⟨"8.2.129", 178, "", flags (sp 5 :: one ["PPE", "V4", "V6"]) :: v4v6 "IPv4 Address" "IPv6 Address"⟩,
  ⟨"8.2.130", 179, "", [flags (sp 4 :: one ["DCARONI", "PRIN6I", "PRIN19I", "PRIUEAI"])]⟩,
  ⟨"8.2.131", 180, "", [flags [sp 8], fd "FQDN" .rest]⟩,
  plain "8.2.132" 181 "Validity Time value" 4,
  plain "8.2.133" 182 "Number of Reports" 2,
  ⟨"8.2.134", 184, "", [flags (sp 6 :: one ["UUPSI", "PSREI"])]⟩,
  ⟨"8.2.135", 185, "", flags (sp 6 :: one ["V4", "V6"]) :: v4v6 "IPv4 Address" "IPv6 Address"⟩,
  ⟨"8.2.136", 186, "", [flags (sp 4 :: one ["EPRI", "HRSBOM", "SUMPC", "RESTI"])]⟩,
  ⟨"8.2.137", 191, "", [flags (sp 4 :: one ["A", "R", "V4", "V6"]), fd "(start) IPv4 address" (.octets 4) (.set "V4"), fd "(start) IPv6 address" (.octets 16) (.set "V6"),
    fd "(end) IPv4 address" (.octets 4) (.and (.set "R") (.set "V4")), fd "(end) IPv6 address" (.octets 16) (.and (.set "R") (.set "V6"))]⟩,
  ⟨"8.2.138", 192, "", flags (sp 5 :: one ["MPL", "V4", "V6"]) :: v4v6 "IPv4 address" "IPv6 address" ++ [fd "mask/prefix length" (.octets 1) (.set "MPL")]⟩,
  ⟨"8.2.139", 193, "", [flags (sp 5 :: one ["APR", "DL", "UL"]), fd "Number of Remaining Uplink Packets Allowed" (.octets 2) (.set "UL"),
    fd "Number of Remaining Additional Uplink Packets Allowed" (.octets 2) (.and (.set "APR") (.set "UL")), fd "Number of Remaining Downlink Packets Allowed" (.octets 2) (.set "DL"),
    fd "Number of Remaining Additional Downlink Packets Allowed" (.octets 2) (.and (.set "APR") (.set "DL")), fd "Rate Control Status Validity Time" (.octets 8) (.or (.set "UL") (.set "DL"))]⟩,
  ⟨"8.2.140", 194, "", [flags (sp 6 :: one ["RII", "BII"])]⟩,
  plain "8.2.141" 196 "Port Number value" 4,
  plain "8.2.142" 197 "Port Number value" 4,
  ⟨"8.2.143", 198, "", [flags (sp 7 :: one ["BID"]), fd "User Plane Node ID value" (.octets 8) (.set "BID")]⟩,
  whole "8.2.144" 202 "Port Management Information",
  ⟨"8.2.145", 204, "", [flags (sp 6 :: one ["RRCR", "RRTO"])]⟩,
  plain "8.2.146" 206 "Time Domain Number value" 1,
  plain "8.2.147" 207 "Time Offset Threshold" 8,
  plain "8.2.148" 208 "Cumulative rateRatio Threshold" 4,
  plain "8.2.149" 209 "Time Offset Measurement" 8,
  plain "8.2.150" 210 "Cumulative rateRatio Measurement" 4,
  plain "8.2.151" 215 "SRR ID value" 1,
  ⟨"8.2.152", 217, "", [flags (sp 7 :: one ["RRCA"])]⟩,
  ⟨"8.2.153", 219, "", [flags [sp 4, ("Availability Status", 2), ("Access Type", 2)]]⟩,
  ⟨"8.2.154", 222, "", [flags (sp 7 :: one ["TCI"])]⟩,
  ⟨"8.2.155", 223, "", [flags (sp 7 :: one ["LLI"])]⟩,
  ⟨"8.2.156", 224, "", [flags (sp 5 :: one ["PQPM", "DRTTI", "PMFI"]), fd "Number of QFI" (.octets 1) (.or (.set "PQPM") .more), fd "value of QFI" (.repeated "Number of QFI" 1)]⟩,
  ⟨"8.2.157", 228, "", [flags (sp 6 :: one ["V6", "V4"]), fd "MPTCP Proxy Type" (.octets 1), fd "MPTCP Proxy Port" (.octets 2)] ++ v4v6 "MPTCP Proxy IPv4 Address" "MPTCP Proxy IPv6 Address"⟩,
  ⟨"8.2.158", 229, "", [flags (sp 4 :: one ["NV6", "NV4", "V6", "V4"]), fd "IPv4 Address for 3GPP Access" (.octets 4) (.set "V4"), fd "IPv6 Address for 3GPP Access" (.octets 16) (.set "V6"),
    fd "IPv4 Address for Non-3GPP Access" (.octets 4) (.set "NV4"), fd "IPv6 Address for Non-3GPP Access" (.octets 16) (.set "NV6")]⟩,
  ⟨"8.2.159", 230, "", [flags (sp 5 :: one ["MAC", "V6", "V4"])] ++ v4v6 "PMF IPv4 Address" "PMF IPv6 Address" ++
    [fd "PMF Port for 3GPP Access" (.octets 2) (.or (.set "V4") (.set "V6")), fd "PMF Port for Non-3GPP Access" (.octets 2) (.or (.set "V4") (.set "V6")),
     fd "PMF MAC Address for 3GPP Access" (.octets 6) (.set "MAC"), fd "PMF MAC Address for Non-3GPP Access" (.octets 6) (.set "MAC")]⟩,
  ⟨"8.2.160", 231, "", [flags (sp 7 :: one ["LLI"])]⟩,
  whole "8.2.161" 232 "Data Network Access Identifier",
  plain "8.2.162" 234 "Delay Value" 4,
  plain "8.2.163" 235 "Delay Value" 4,
  plain "8.2.164" 236 "Delay Value" 4,
  ⟨"8.2.165", 237, "", [flags (sp 5 :: one ["IRE", "THR", "PER"])]⟩,
  ⟨"8.2.166", 241, "", [flags (sp 6 :: one ["N3", "N9"])]⟩,
  ⟨"8.2.167", 243, "", [flags (one ["ULDR", "DLDR", "ULCI", "DLCI", "GTPUPM", "RPPD", "ULPD", "DLPD"]), flags (sp 6 :: one ["ULAB", "DLAB"]) .more]⟩,
  ⟨"8.2.168", 244, "", [flags (sp 5 :: one ["Reserved", "PERIO", "EVETT"])]⟩,
  ⟨"8.2.169", 245, "", [flags (sp 5 :: one ["RP", "UL", "DL"]), fd "Downlink packet delay threshold" (.octets 4) (.set "DL"), fd "Uplink packet delay threshold" (.octets 4) (.set "UL"),
    fd "Round trip packet delay threshold" (.octets 4) (.set "RP")]⟩,
  plain "8.2.170" 246 "Minimum Wait Time" 4,
  ⟨"8.2.171", 248, "", [flags (one ["ULDR", "DLDR", "ULCI", "DLCI", "PLMF", "RPPD", "ULPD", "DLPD"]), fd "Downlink packet delay" (.octets 4) (.set "DLPD"), fd "Uplink packet delay" (.octets 4) (.set "ULPD"),
    fd "Round trip packet delay" (.octets 4) (.set "RPPD"), fd "Downlink Congestion information" (.octets 2) (.set "DLCI"), fd "Uplink Congestion information" (.octets 2) (.set "ULCI"),
    fd "Average downlink data rate" (.octets 5) (.set "DLDR"), fd "Average uplink data rate" (.octets 5) (.set "ULDR")]⟩,
  ⟨"8.2.172", 249, "", [flags (sp 7 :: one ["RDSI"])]⟩,
  plain "8.2.173" 250 "DL Data Packets Size" 2,
  ⟨"8.2.174", 251, "", [flags (sp 7 :: one ["RCSR"])]⟩,
  plain "8.2.175" 253 "NF Instance ID" 16,
  ⟨"8.2.176", 257, "", [fd "SST" (.octets 1), fd "SD" (.octets 3)]⟩,
  ⟨"8.2.177", 258, "", [flags (sp 6 :: one ["V6", "V4"])]⟩,
  ⟨"8.2.178", 259, "", [flags (sp 7 :: one ["UUPSI"])]⟩,
  ⟨"8.2.179", 260, "", [flags (sp 6 :: one ["BUFF", "DROP"])]⟩,
  ⟨"8.2.180", 262, "", [flags (sp 7 :: one ["RDS"])]⟩,
  ⟨"8.2.181", 265, "", [flags (sp 6 :: one ["MQAI", "MTAI"])]⟩,
  whole "8.2.182" 266 "User Plane Node Management Information",
  ⟨"8.2.183", 268, "", [flags (sp 6 :: one ["IPv6", "IPv4"]), fd "Number of UE IPv4 Addresses" (.octets 4) (.set "IPv4"), fd "Number of UE IPv6 Addresses" (.octets 4) (.set "IPv6")]⟩,
  plain "8.2.184" 269 "Validity Timer" 2,
  ⟨"8.2.185", 274, "", [fd "Type of the offending IE" (.octets 2), fd "Value of the offending IE" .rest]⟩,
  plain "8.2.186" 275 "RAT Type" 1,
  ⟨"8.2.187", 278, "", [fd "Proxy Authen Type Value" (.octets 2), flags (sp 4 :: one ["PAI", "PAR", "PAC", "PAN"]), fd "Proxy Authen Name Value" (.counted 1) (.set "PAN"),
    fd "Proxy Authen Challenge Value" (.counted 1) (.set "PAC"), fd "Proxy Authen Response Value" (.counted 1) (.set "PAR"), fd "Proxy Authen ID" (.octets 1) (.set "PAI")]⟩,
  whole "8.2.188" 280 "LNS Address value",
  plain "8.2.189" 281 "Tunnel Preference value" 3,
  whole "8.2.190" 282 "Calling Number value",
  whole "8.2.191" 283 "Called Number value",
  ⟨"8.2.192", 284, "", [flags (sp 5 :: one ["RENSA", "REDSA", "REUIA"])]⟩,
  plain "8.2.193" 285 "DNS Server Address value" 4,
  plain "8.2.194" 286 "NBNS Server Address value" 4,
  plain "8.2.195" 287 "Maximum Receive Unit value" 2,
  ⟨"8.2.196", 288, "", [flags (sp 6 :: one ["PLR", "RTT"]), fd "RTT value" (.octets 2) (.set "RTT"), fd "Packet Loss Rate value" (.octets 1) (.set "PLR")]⟩,
  ⟨"8.2.197", 289, "", [flags (sp 6 :: one ["UEAI", "ALBI"])]⟩,
  whole "8.2.198" 291 "Group Id",
  ⟨"8.2.199", 292, "", flags (sp 6 :: one ["V4", "V6"]) :: v4v6 "IPv4 Address" "IPv6 Address"⟩,
  ⟨"8.2.200", 293, "", [flags (sp 1 :: one ["UMN6RS", "SPN", "SIPV6", "SIPV4", "DPN", "DIPV6", "DIPV4"]), fd "Destination IPv4 Address" (.octets 4) (.set "DIPV4"),
    fd "Destination IPv6 Address" (.octets 16) (.set "DIPV6"), fd "Destination Port Number" (.octets 2) (.set "DPN"), fd "Source IPv4 Address" (.octets 4) (.set "SIPV4"),
    fd "Source IPv6 Address" (.octets 16) (.set "SIPV6"), fd "Source Port Number" (.octets 2) (.set "SPN")]⟩,
  ⟨"8.2.201", 294, "", [fd "Domain Name Pattern" (.counted 2)]⟩,
  whole "8.2.202" 296 "Event Notification URI",
  whole "8.2.203" 297 "Notification Correlation ID",
  ⟨"8.2.204", 298, "", [flags (sp 7 :: one ["DUPL"])]⟩,
  whole "8.2.205" 299 "Predefined Rules Name",
  ⟨"8.2.206", 305, "", [flags (sp 5 :: one ["NIDI", "SSMI", "TMGI"]), fd "TMGI" (.octets 6) (.set "TMGI")] ++ ssmAddresses "Distribution" "Source" (.set "SSMI") ++ [fd "NID" (.octets 6) (.set "NIDI")]⟩,
  ⟨"8.2.207", 306, "", [flags [sp 8], fd "Common Tunnel Endpoint Identifier" (.octets 4)] ++ ssmAddresses "Distribution" "Source" .yes⟩,
  ⟨"8.2.208", 307, "", [flags (sp 5 :: one ["MBS RESTI", "JMBSSM", "PLLSSM"])]⟩,
  ⟨"8.2.209", 308, "", [flags (sp 5 :: one ["CH", "V6", "V4"]), fd "UDP Port" (.octets 2) notCh, fd "IPv4 address" (.octets 4) (.and (.set "V4") notCh),
    fd "IPv6 address" (.octets 16) (.and (.set "V6") notCh)]⟩,
  plain "8.2.210" 309 "MBS Unicast Parameters ID value" 2,
  ⟨"8.2.211", 312, "", [flags (sp 5 :: one ["N19DTR", "JMTI", "NN19DT"])]⟩,
  whole "8.2.212" 313 "Tunnel Password value",
  plain "8.2.213" 314 "Area Session ID value" 2,
  ⟨"8.2.214", 317, "", [flags [sp 5, ("PPI Value", 3)], fd "DSCP Values" .rest]⟩,
  ⟨"8.2.215", 318, "", [flags (sp 7 :: one ["PURU"])]⟩,
  ⟨"8.2.216", 319, "", [flags (sp 2 :: one ["TNBMI", "DBSMI", "PDUSM", "EML4S", "EDBMI", "IQFISN"])]⟩,
  ⟨"8.2.217", 320, "", [fd "Enterprise ID" (.octets 2), fd "Report Types of octet 7" (.octets 1), fd "Report Types of the next octets" .rest]⟩,
  ⟨"8.2.218", 321, "", [flags (sp 7 :: one ["CTDI"])]⟩,
  whole "8.2.219" 322 "Metadata",
  ⟨"8.2.219", 325, "", [flags (sp 7 :: one ["DL"]), fd "Downlink N6 Jitter threshold" (.octets 4) (.set "DL")]⟩,
  ⟨"8.2.219", 326, "", [flags [sp 8], fd "DL Periodicity" (.octets 4)]⟩,
  ⟨"8.2.219", 327, "", [flags (sp 7 :: one ["DL"]), fd "DL Periodicity" (.octets 4) (.set "DL"), fd "Lower DL Jitter Measurement" (.octets 4) (.set "DL"),
    fd "Higher DL Jitter Measurement" (.octets 4) (.set "DL")]⟩,
  ⟨"8.2.223", 328, "", [flags (sp 5 :: one ["N6JMI", "DLPMI", "ULPMI"])]⟩,
  ⟨"8.2.223", 329, "", [flags [sp 8], fd "UL Periodicity" (.octets 4)]⟩,
  ⟨"8.2.225", 330, "", [flags (sp 5 :: one ["CETH", "CIP", "CUDP"])]⟩,
  ⟨"8.2.226", 332, "", [flags (sp 6 :: one ["V6", "V4"]), fd "MPQUIC Proxy Type" (.octets 1), fd "MPQUIC Proxy Port" (.octets 2)] ++ v4v6 "MPQUIC Proxy IPv4 Address" "MPQUIC Proxy IPv6 Address"⟩,
  ⟨"8.2.227", 333, "", [flags [sp 4, ("Transport Mode Value", 4)]]⟩,
  ⟨"8.2.229", 335, "", [flags [sp 4, ("Reporting Urgency value", 4)], fd "Reporting Time Info" (.octets 4) (.or (.is "Reporting Urgency value" 0) .more)]⟩,
  whole "8.2.230" 336 "TL-Container Information",
  ⟨"8.2.231", 337, "", [flags (sp 7 :: one ["DQFI"])]⟩,
  ⟨"8.2.232", 338, "", [fd "SST" (.octets 1), fd "SD" (.octets 3)]⟩,
  ⟨"8.2.233", 339, "", [flags [sp 4, ("Media Transport Protocol", 4)]]⟩,
  plain "8.2.234" 342 "RTP Header Extension Type" 1,
  plain "8.2.235" 343 "RTP Header Extension ID" 1,
  plain "8.2.236" 344 "Payload Type" 1,
  plain "8.2.237" 345 "Payload Format" 1,
  ⟨"8.2.238", 346, "", [flags (sp 7 :: one ["EDBN"])]⟩,
  ⟨"8.2.239", 347, "", [flags (sp 7 :: one ["RDSI"])]⟩,
  ⟨"8.2.240", 348, "", [flags (sp 4 :: one ["ULDR", "DLDR", "ULCI", "DLCI"]), fd "DL Congestion information threshold" (.octets 2) (.set "DLCI"),
    fd "UL Congestion information threshold" (.octets 2) (.set "ULCI"), fd "DL Data Rate threshold" (.octets 5) (.set "DLDR"), fd "UL Data Rate threshold" (.octets 5) (.set "ULDR")]⟩,
  ⟨"8.2.241", 349, "", [flags (sp 5 :: one ["NPDSI", "PSSAI", "FI"]), flags [sp 4, ("NPDS", 1), ("PSSA", 1), ("Format", 2)]]⟩,
  ⟨"8.2.242", 350, "", [flags (sp 6 :: one ["V4", "CHV4"]), fd "IPv4 address" (.octets 4) (.set "V4")]⟩,
  ⟨"8.2.243", 351, "", [flags (sp 2 :: one ["DPO", "DIPV6", "DIPV4", "SPO", "SIPV6", "SIPV4"]), fd "Source IPv4 address" (.octets 4) (.set "SIPV4"),
    fd "Source IPv6 address" (.octets 16) (.set "SIPV6"), fd "Source Port Number" (.octets 2) (.set "SPO"), fd "Destination IPv4 address" (.octets 4) (.set "DIPV4"),
    fd "Destination IPv6 address" (.octets 16) (.set "DIPV6"), fd "Destination Port Number" (.octets 2) (.set "DPO")]⟩,
  whole "8.2.244" 352 "URI",
  ⟨"8.2.245", 353, "", [fd "Job Type" (.octets 1), fd "Number of Measurement Types" (.octets 1), fd "Measurement Type value" (.repeated "Number of Measurement Types" 1), fd "Time Period" (.octets 3)]⟩,
  ⟨"8.2.246", 354, "", [flags (sp 4 :: one ["OTHER", "STAMP", "OWAMP", "TWAMP"])]⟩,
  ⟨"8.2.247", 357, "", [flags (sp 6 :: one ["MAXD", "MIND"]), fd "Average Packet Delay" (.octets 4), fd "Minimum Packet Delay" (.octets 4) (.set "MIND"), fd "Maximum Packet Delay" (.octets 4) (.set "MAXD")]⟩,
  ⟨"8.2.248", 358, "", flags (sp 6 :: one ["V6", "V4"]) :: v4v6 "IPv4 Address" "IPv6 Address"⟩,
  whole "8.2.249" 359 "Operator-Configurable-UPF-Capability",
  ⟨"8.2.250", 360, "", [flags (sp 5 :: one ["DPID", "MACD", "IPBD"])]⟩,
  whole "8.2.251" 364 "Header Detection Reference",
  whole "8.2.252" 365 "Header Detection Support Information",
  plain "8.2.253" 366 "Reporting Endpoint ID" 1,
  whole "8.2.254" 367 "Header Handling Control Reference",
  ⟨"8.2.255", 368, "", [flags [sp 4, ("Action value", 4)]]⟩,
  whole "8.2.256" 369 "Header Information",
  whole "8.2.257" 370 "Header Value",
  ⟨"8.2.258", 371, "", [flags [sp 4, ("Condition value", 4)]]⟩,
  plain "8.2.259" 372 "Header Handling Control ID" 1,
  plain "8.2.260" 373 "Header Handling Control Rule ID" 1,
  ⟨"8.2.261", 374, "", [flags [sp 2, ("PN", 1), ("V6", 1), ("V4", 1), ("Signaling method", 3)], fd "Destination IPv4 (Connection) Address" (.octets 4) (.set "V4"),
    fd "Destination IPv6 (Connection) Address" (.octets 16) (.set "V6"), fd "Port Number" (.octets 2) (.set "PN")]⟩,
  ⟨"8.2.262", 375, "", [flags (sp 5 :: one ["IRE", "EVT", "PER"])]⟩,
  plain "8.2.263" 376 "Failure cause" 1,
  plain "8.2.264" 377 "N6 Delay Measurement Control Information ID" 2,
  plain "8.2.265" 379 "Port Number value" 2,
  ⟨"8.2.266", 380, "", [flags (sp 7 :: one ["OTRI"])]⟩,
  ⟨"8.2.267", 382, "", [flags (sp 5 :: one ["MPSAI", "MPSSF", "MPSNR"])]⟩,
  ⟨"8.2.268", 384, "", [flags (one ["PSI7", "PSI6", "PSI5", "PSI4", "PSI3", "PSI2", "PSI1", "PSI0"]), flags (one ["PSI15", "PSI14", "PSI13", "PSI12", "PSI11", "PSI10", "PSI9", "PSI8"])]⟩,
  ⟨"8.2.269", 385, "", [flags (sp 6 :: one ["MQRAI", "MQREI"])]⟩,
  ⟨"8.2.270", 387, "", flags (sp 6 :: one ["V4", "V6"]) :: v4v6 "IPv4 Address" "IPv6 Address"⟩,
  ⟨"8.2.271", 388, "", [flags [sp 4, ("Transferring method", 4)]]⟩,
  ⟨"8.2.272", 389, "", [flags (sp 7 :: one ["UELM"])]⟩,
  ⟨"8.2.273", 390, "", [flags (sp 6 :: one ["CONP", "INTP"])]⟩,
  whole "8.2.274" 391 "HMAC Key",
  plain "8.2.275" 392 "Mode" 4,
  ⟨"8.2.276", 393, "", [fd "Key ID" (.counted 1), fd "Shared Secret" (.counted 1)]⟩,
  ⟨"8.2.277", 394, "", [flags [sp 4, ("Remaining Data Reporting Indication value", 4)]]⟩,
  ⟨"8.2.278", 395, "", [flags (sp 6 :: one ["FALSE", "TRUE"])]⟩,
  ⟨"8.2.279", 396, "", [flags (sp 7 :: one ["SRM"])]⟩,
  ⟨"8.2.280", 398, "", [flags (sp 7 :: one ["TLMIP"])]⟩,
  whole "8.2.281" 402 "Binding Indication",
  ⟨"8.2.282", 403, "", [flags [sp 4, ("PSI value", 4)]]⟩]

def layoutOf (type : Nat) (figure : String) : Option IeLayout := ieLayouts.find? fun l => l.type == type && l.figure == figure
/-- The fields of an element as its figure lays them out, and the octets left after them; `none` when the octets do not follow the figure, or there is no figure. -/
def IeSeen.read (x : IeSeen) : Option (List IeGot × Octets) := (layoutOf x.type x.figure).bind fun l => readFields x l.fields [] x.content
def IeSeen.got (x : IeSeen) : List IeGot := ((x.read).map (·.1)).getD []
/-- The clauses of the figures, each once. -/
def layoutClauses : List String := ieLayouts.foldl (fun l x => if l.contains x.clause then l else l ++ [x.clause]) []

/-! ### Elements in messages -/

/-- The contents of the fields that have a figure of their own, as elements of their own. -/
def IeSeen.inner (x : IeSeen) : List IeSeen := match layoutOf x.type x.figure with
  | none => []
  | some l => l.fields.flatMap fun f => if f.figure == "" then [] else (x.got.filter (·.name == f.name)).map fun g => { x with figure := f.figure, content := g.data }

/-- Each element of the list and, inside the grouped ones, each element that they contain; `fuel` bounds the depth. -/
def seenIn (x : IeSeen) : Nat → List Nat → Elements → List IeSeen
  | 0, _, _ => []
  | fuel + 1, path, l => l.flatMap fun e =>
    let here := { x with path := path, type := e.1, content := e.2 }
    if groupedTypes.contains e.1 then here :: seenIn x fuel (path ++ [e.1]) (elementsOf e.2) else here :: here.inner

/-- The elements of the message that passes, with what is known of its sender and of the features. -/
def elementsSeen (s : PfcpStep) : List IeSeen := match s.happens with
  | .passes x _ =>
    let base : IeSeen := { side := s.before.side x.source x.target, message := x.message.typeValue, type := 0, content := [], up := s.before.featuresOf .up x.source x.target, cp := s.before.featuresOf .cp x.source x.target }
    seenIn base 5 [] x.message.all
  | _ => []
/-- The elements of the last message that the node sent. -/
def elementsLastSentBy (s : PfcpStep) (node : String) : List IeSeen := match (s.before.node node).lastSent with
  | none => []
  | some x =>
    let base : IeSeen := { side := s.before.side x.source x.target, message := x.message.typeValue, type := 0, content := [], up := s.before.featuresOf .up x.source x.target, cp := s.before.featuresOf .cp x.source x.target }
    seenIn base 5 [] x.message.all

end FiveG.Pfcp
