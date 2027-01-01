import FiveG.F1ap.Statements

/-! F1AP, setup and release of the UE context: the tables of 38.473 9.2.2.1 to 9.2.2.6, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.1 UE CONTEXT SETUP REQUEST -/

/-- The table of 9.2.2.1. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/23, 38.473/24 in problems.json. -/
def ueContextSetupRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .ignore),
  must_ "SpCell ID" (.elsewhere "38.473 9.3.1.12") (some .reject),
  must_ "ServCellIndex" (.integer [(0, 31)]) (some .reject),
  may_ "SpCell UL Configured" (.elsewhere "38.473 9.3.1.33") (some .ignore),
  must_ "CU to DU RRC Information" (.elsewhere "38.473 9.3.1.25") (some .reject),
  .list "Candidate SpCell List" .optional (some .ignore) "Candidate SpCell Item IEs" (some .ignore) 1 64 [
    must_ "Candidate SpCell ID" (.elsewhere "38.473 9.3.1.12")],
  may_ "DRX Cycle" (.elsewhere "38.473 9.3.1.24") (some .ignore),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  .list "SCell To Be Setup List" .optional (some .ignore) "SCell to Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "SCell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "SCellIndex" (.integer [(1, 31)]),
    may_ "SCell UL Configured" (.elsewhere "38.473 9.3.1.33"),
    may_ "servingCellMO" (.integer [(1, 64)]) (some .ignore),
    may_ "servingCellMO-On-demand" (.integer [(1, 64)]) (some .ignore)],
  .list "SRB to Be Setup List" .optional (some .reject) "SRB to Be Setup Item IEs" (some .reject) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    may_ "Duplication Indication" (.words ["true", "false"]),
    may_ "Additional Duplication Indication" (.words ["three", "four"]) (some .ignore),
    may_ "SDT RLC Bearer Configuration" (.octets none) (some .ignore),
    may_ "SRB Mapping Info" (.elsewhere "38.473 9.3.1.266") (some .ignore)],
  .list "DRB to Be Setup List" .optional (some .reject) "DRB to Be Setup Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    .choice "QoS Information" .mandatory none [
      or_ "E-UTRAN QoS" (.elsewhere "38.473 9.3.1.19"),
      .group "DRB Information" .alternative (some .ignore) [
        must_ "DRB QoS" (.elsewhere "38.473 9.3.1.45"),
        must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38"),
        may_ "Notification Control" (.elsewhere "38.473 9.3.1.56"),
        .list "Flows Mapped to DRB Item" .mandatory none "" none 1 64 [
          must_ "QoS Flow Identifier" (.elsewhere "38.473 9.3.1.63"),
          must_ "QoS Flow Level QoS Parameters" (.elsewhere "38.473 9.3.1.45"),
          may_ "QoS Flow Mapping Indication" (.elsewhere "38.473 9.3.1.72") (some .ignore),
          may_ "TSC Traffic Characteristics" (.elsewhere "38.473 9.3.1.141") (some .ignore)],
        may_ "ECN Marking or Congestion Information Reporting Request" (.elsewhere "38.473 9.3.1.321") (some .ignore),
        may_ "PSI based SDU Discard UL" (.words ["start", "stop"]) (some .ignore),
        may_ "PSI based SDU Discard DL" (.words ["configured", "not-configured"]) (some .ignore),
        may_ "UE Performance Delay Monitoring" (.elsewhere "38.473 9.3.1.370") (some .ignore)]],
    .list "UL UP TNL Information to be setup List" .mandatory none "UL UP TNL Information to Be Setup Item IEs" none 1 2 [
      must_ "UL UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore),
      may_ "DRB Mapping Info" (.elsewhere "38.473 9.3.1.266") (some .ignore)],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "UL Configuration" (.elsewhere "38.473 9.3.1.31"),
    may_ "Duplication Activation" (.elsewhere "38.473 9.3.1.36"),
    may_ "DC Based Duplication Configured" (.words ["true", "false"]) (some .reject),
    may_ "DC Based Duplication Activation" (.elsewhere "38.473 9.3.1.36") (some .reject),
    must_ "DL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    may_ "UL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)],
    may_ "RLC Duplication Information" (.elsewhere "38.473 9.3.1.146") (some .ignore),
    may_ "SDT RLC Bearer Configuration" (.octets none) (some .ignore)],
  may_ "Inactivity Monitoring Request" (.words ["true"]) (some .reject),
  may_ "RAT-Frequency Priority Information" (.elsewhere "38.473 9.3.1.34") (some .reject),
  may_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .ignore),
  may_ "Masked IMEISV" (.elsewhere "38.473 9.3.1.55") (some .ignore),
  may_ "Serving PLMN" (.elsewhere "38.473 9.3.1.14") (some .ignore),
  if_ "gNB-DU UE Aggregate Maximum Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  may_ "RRC Delivery Status Request" (.words ["true"]) (some .ignore),
  may_ "Resource Coordination Transfer Information" (.elsewhere "38.473 9.3.1.73") (some .ignore),
  may_ "servingCellMO" (.integer [(1, 64)]) (some .ignore),
  may_ "New gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  may_ "RAN UE ID" (.octets (some (8, 8))) (some .ignore),
  may_ "Trace Activation" (.elsewhere "38.473 9.3.1.88") (some .ignore),
  may_ "Additional RRM Policy Index" (.elsewhere "38.473 9.3.1.90") (some .ignore),
  .list "BH RLC Channel to be Setup List" .optional (some .reject) "BH RLC Channel to be Setup Item IEs" (some .reject) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    .choice "BH QoS Information" .mandatory none [
      or_ "BH RLC CH QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "E-UTRAN BH RLC CH QoS" (.elsewhere "38.473 9.3.1.19"),
      or_ "Control Plane Traffic Type" (.elsewhere "38.473 9.3.1.115")],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "BAP Control PDU Channel" (.words ["true"]),
    may_ "Traffic Mapping Information" (.elsewhere "38.473 9.3.1.95")],
  may_ "Configured BAP Address" (.elsewhere "38.473 9.3.1.111") (some .reject),
  may_ "NR V2X Services Authorized" (.elsewhere "38.473 9.3.1.116") (some .ignore),
  may_ "LTE V2X Services Authorized" (.elsewhere "38.473 9.3.1.117") (some .ignore),
  may_ "NR UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.119") (some .ignore),
  may_ "LTE UE Sidelink Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.118") (some .ignore),
  may_ "PC5 Link Aggregate Bit Rate" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  .list "SL DRB to Be Setup List" .optional (some .reject) "SL DRB to Be Setup Item IEs" (some .reject) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120"),
    .group "SL DRB Information" .mandatory none [
      must_ "SL DRB QoS" (.elsewhere "38.473 9.3.1.122"),
      .list "Flows Mapped to SL DRB Item" .mandatory none "" none 1 2048 [
        must_ "PC5 QoS Flow Identifier" (.elsewhere "38.473 9.3.1.121")]],
    must_ "RLC mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Duplication Indication" (.words ["true", "false"]) (some .ignore)],
  .group "Conditional Inter-DU Mobility Information" .optional (some .reject) [
    must_ "CHO Trigger" (.words ["CHO-initiation", "CHO-replace"]),
    if_ "Target gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5"),
    may_ "Estimated Arrival Probability" (.integer [(1, 100)]) (some .ignore),
    may_ "S-CPAC Request" (.words ["initiation"]) (some .reject),
    may_ "S-CPAC Lower Layer Reference Config Request" (.words ["true"]) (some .reject)],
  may_ "Management Based MDT PLMN List" (.elsewhere "38.473 9.3.1.151") (some .ignore),
  may_ "Serving NID" (.elsewhere "38.473 9.3.1.155") (some .reject),
  may_ "F1-C Transfer Path" (.elsewhere "38.473 9.3.1.207") (some .reject),
  may_ "F1-C Transfer Path NRDC" (.elsewhere "38.473 9.3.1.228") (some .reject),
  may_ "MDT Polluted Measurement Indicator" (.words ["IDC", "no-IDC"]) (some .ignore),
  may_ "SCG Activation Request" (.elsewhere "38.473 9.3.1.233") (some .ignore),
  may_ "Old CG-SDT Session Info" (.elsewhere "38.473 9.3.1.261") (some .ignore),
  may_ "5G ProSe Authorized" (.elsewhere "38.473 9.3.1.268") (some .ignore),
  may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.119") (some .ignore),
  may_ "5G ProSe PC5 Link Aggregate Bit Rate" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  .list "Uu RLC Channel to Be Setup List" .optional (some .reject) "Uu RLC Channel to be Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266"),
    .choice "Uu RLC Channel QoS Information" .mandatory none [
      or_ "Uu RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "Uu Control Plane Traffic Type" (.words ["SRB0", "SRB1", "SRB2"])],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27")],
  .list "PC5 RLC Channel to Be Setup List" .optional (some .reject) "PC5 RLC Channel to be Setup Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    .choice "PC5 RLC Channel QoS Information" .mandatory none [
      or_ "PC5 RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "PC5 Control Plane Traffic Type" (.words ["SRB1", "SRB2", "SRB0"]),
      or_ "U2U RLC Channel QoS" (.elsewhere "38.473 9.3.1.122") (some .reject)],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  may_ "Path Switch Configuration" (.elsewhere "38.473 9.3.1.263") (some .ignore),
  may_ "gNB-DU UE Slice Maximum Bit Rate List" (.elsewhere "38.473 9.3.1.271") (some .ignore),
  may_ "Multicast MBS Session Setup List" (.elsewhere "38.473 9.3.1.272") (some .reject),
  .list "UE Multicast MRB to Be Setup List" .optional (some .reject) "UE Multicast MRB to Be Setup Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MBS PTP Retransmission Tunnel Required" (.elsewhere "38.473 9.3.2.10"),
    may_ "MBS PTP Forwarding Tunnel Required Information" (.elsewhere "38.473 9.3.2.12"),
    may_ "Source MRB ID" (.elsewhere "38.473 9.3.1.224") (some .ignore)],
  .list "ServingCellMO List" .optional (some .ignore) "ServingCellMO Item IEs" (some .reject) 1 16 [
    must_ "servingCellMO" (.integer [(1, 64)]),
    must_ "SSB frequency" (.integer [(0, 3279165)])],
  may_ "Network Controlled Repeater Authorized" (.elsewhere "38.473 9.3.1.288") (some .ignore),
  may_ "SDT Volume Threshold" (.integer [(1, 192000)]) (some .ignore),
  .group "LTM Information Setup" .optional (some .reject) [
    must_ "LTM Indicator" (.words ["true", "C-LTM"]),
    may_ "Reference Configuration" (.elsewhere "38.473 9.3.1.292"),
    may_ "CSI Resource Configuration" (.elsewhere "38.473 9.3.1.330"),
    may_ "Request for CSI-RS Resource Configuration for L1 measurements" (.words ["true"]) (some .reject),
    may_ "Request for L1 Execution Condition" (.elsewhere "38.473 9.3.1.361") (some .reject)],
  may_ "LTM Configuration ID Mapping List" (.elsewhere "38.473 9.3.1.294") (some .reject),
  .group "Early Sync Information Request" .optional (some .ignore) [
    must_ "Request for RACH Configuration" (.words ["true"]),
    .list "LTM gNB-DUs List" .mandatory none "LTM gNB-DUs Item IEs" none 1 8 [
      must_ "LTM gNB-DU ID" (.elsewhere "38.473 9.3.1.9"),
      may_ "LTM gNB ID" (.elsewhere "38.473 9.3.1.305") (some .reject)]],
  may_ "Path Addition Information" (.elsewhere "38.473 9.3.1.296") (some .reject),
  may_ "NR A2X Services Authorized" (.elsewhere "38.473 9.3.1.323") (some .ignore),
  may_ "LTE A2X Services Authorized" (.elsewhere "38.473 9.3.1.324") (some .ignore),
  may_ "NR UE Sidelink Aggregate Maximum Bit Rate for A2X" (.elsewhere "38.473 9.3.1.119") (some .ignore),
  may_ "LTE UE Sidelink Aggregate Maximum Bit Rate for A2X" (.elsewhere "38.473 9.3.1.118") (some .ignore),
  may_ "DL LBT Failure Information Request" (.words ["inquiry"]) (some .ignore),
  may_ "Ranging and Sidelink Positioning Service Information" (.elsewhere "38.473 9.3.1.331") (some .ignore),
  may_ "Non-Integer DRX Cycle" (.elsewhere "38.473 9.3.1.344") (some .ignore),
  .group "LTM Information SN Addition" .optional (some .reject) [
    must_ "LTM with SCG Indicator" (.words ["true"])]]⟩

/-- When these IEs of 9.2.2.1 are there. -/
def ueContextSetupRequestConditions : List PresenceCondition := [
    { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], when := (.fact "this is the EN-DC case") },
    { ie := ["DRB to Be Setup List", "DRB Information"], when := (.fact "this is an NG-RAN case") },
    { ie := ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"], when := (.has "DRB to Be Setup List"), whenever := false },
    { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS"], when := (.fact "this is the SA case") },
    { ie := ["BH RLC Channel to be Setup List", "E-UTRAN BH RLC CH QoS"], when := (.fact "this is the EN-DC case") },
    { ie := ["Conditional Inter-DU Mobility Information", "Target gNB-DU UE F1AP ID"], when := (.is "CHO Trigger" ["CHO-replace"]) },
    { ie := ["PC5 RLC Channel to Be Setup List", "Peer UE ID"], when := (.fact "the F1AP IDs of the gNB-CU, of the gNB-DU or of both are associated with an L2 U2U Remote UE or an L2 U2U Relay UE") }]

/-- What these IEs of 9.2.2.1 have in them. -/
def ueContextSetupRequestContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MeNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["SRB to Be Setup List", "SDT RLC Bearer Configuration"], held := (.holds ["RLC-BearerConfig"]) },
    { ie := ["DRB to Be Setup List", "SDT RLC Bearer Configuration"], held := (.holds ["RLC-BearerConfig"]) },
    { ie := ["DRB to Be Setup List", "DRB Information", "UE Performance Delay Monitoring"], held := (.oneOf [.word "UL and DL"]) },
    { ie := ["RRC-Container"], held := (.holds ["DL-DCCH-Message"]) },
    { ie := ["PC5 RLC Channel to Be Setup List", "PC5 Control Plane Traffic Type"], held := (.noneOf [.word "SRB0"]) }]

/-- The values that the sender of 9.2.2.1 should take. -/
def ueContextSetupRequestAdvised : List Content := [
    { ie := ["SRB to Be Setup List", "Duplication Indication"], held := (.oneOf [.word "true"]) },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], held := (.oneOf [.word "true"]) },
    { ie := ["SL DRB to Be Setup List", "Duplication Indication"], held := (.oneOf [.word "true"]) }]

/-- What the sender of 9.2.2.1 says. -/
def ueContextSetupRequestMeanings : List MessageMeaning := [
    { ie := ["SpCell ID"], written := .any, fact := "this is the Special Cell of TS 38.321" },
    { ie := ["SpCell ID"], written := .any, fact := "for a handover, this is the target cell" },
    { ie := ["Candidate SpCell List", "Candidate SpCell ID"], written := .any, fact := "this is the Special Cell of TS 38.321" },
    { ie := ["SCell To Be Setup List", "SCell ID"], written := .any, fact := "this identifies an SCell in the gNB" },
    { ie := ["SRB to Be Setup List", "SRB Mapping Info"], written := .any, fact := "the SRB is mapped to this Uu Relay RLC channel" },
    { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], written := .any, fact := "it gives the QoS parameters of the E-RAB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "TSC Traffic Characteristics"], written := .any, fact := "this is the traffic pattern of the QFI, as TS 23.501 details it" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "start"), fact := "the UL discard by PSI is configured or reconfigured for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "stop"), fact := "the UL discard by PSI is released for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "not-configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB", so := false },
    { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], written := .any, fact := "the DL tunnel of this UL tunnel is mapped to this Uu Relay RLC channel" },
    { ie := ["DRB to Be Setup List", "Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on CA" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on DC, or of the one of a multi-path relay" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], written := (.word "true"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], written := (.word "false"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured", so := false },
    { ie := ["DRB to Be Setup List", "UL Configuration"], written := .any, fact := "this is how the UL is used in the gNB-DU" },
    { ie := ["DRB to Be Setup List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU" },
    { ie := ["Serving PLMN"], written := .any, fact := "this PLMN serves the UE" },
    { ie := ["RRC Delivery Status Request"], written := (.word "true"), fact := "the RRC DELIVERY REPORT procedure is requested for the RRC message" },
    { ie := ["Configured BAP Address"], written := .any, fact := "this BAP address is configured for the corresponding child IAB-node" },
    { ie := ["Conditional Inter-DU Mobility Information", "Target gNB-DU UE F1AP ID"], written := .any, fact := "the target gNB-DU allocated it" },
    { ie := ["Conditional Inter-DU Mobility Information", "S-CPAC Request"], written := (.word "initiation"), fact := "the change of SN is to prepare an S-CPAC" },
    { ie := ["MDT Polluted Measurement Indicator"], written := (.word "IDC"), fact := "something such as IDC affects the MDT measurements" },
    { ie := ["MDT Polluted Measurement Indicator"], written := (.word "no-IDC"), fact := "something such as IDC affects the MDT measurements", so := false },
    { ie := ["Uu RLC Channel to Be Setup List", "Uu Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the Uu Relay RLC Channel" },
    { ie := ["PC5 RLC Channel to Be Setup List", "PC5 Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the PC5 Relay RLC Channel" },
    { ie := ["PC5 RLC Channel to Be Setup List", "Peer UE ID"], written := .any, fact := "it is the sl-DestinationIdentityL2-U2U of TS 38.331" },
    { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], written := .any, fact := "these are the greatest aggregate UL bit rates, for each slice" },
    { ie := ["Multicast MBS Session Setup List"], written := .any, fact := "the UE has joined these MBS sessions" },
    { ie := ["UE Multicast MRB to Be Setup List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["UE Multicast MRB to Be Setup List", "Source MRB ID"], written := .any, fact := "for a handover between gNB-DUs, the UE had this MRB ID in the source cell" },
    { ie := ["ServingCellMO List"], written := .any, fact := "these are for NCD-SSBs" },
    { ie := ["ServingCellMO List", "SSB frequency"], written := .any, fact := "this is an ARFCN" },
    { ie := ["SDT Volume Threshold"], written := .any, fact := "this volume is in bytes" },
    { ie := ["Early Sync Information Request", "LTM gNB-DUs List"], written := .any, fact := "it has the IDs of the source gNB-DU and of the candidate gNB-DUs, or, for an LTM between gNB-CUs, the IDs of the source gNB and of the candidate gNBs as requesters of early RACH resources" }]

/-- What the receiver of 9.2.2.1 does with these IEs. -/
def ueContextSetupRequestDuties : List ReceiverDuty := [
    { ie := ["SRB to Be Setup List", "Duplication Indication"], deed := "uses the IE", when := (.has "Additional Duplication Indication"), yes := false },
    { ie := ["DRB to Be Setup List", "Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"], deed := "enforces the bit rate" },
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for NR V2X services", yes := false },
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for LTE V2X services", yes := false },
    { ie := ["PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the QoS flow is a GBR one or is not unicast", yes := false },
    { ie := ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["5G ProSe PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["5G ProSe PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the QoS flow is a GBR one or is not unicast", yes := false },
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "applies the IE though the UE is not authorised for NR A2X services", yes := false },
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "applies the IE though the UE is not authorised for LTE A2X services", yes := false },
    { ie := ["Ranging and Sidelink Positioning Service Information"], deed := "applies the IE though the UE is authorised neither for NR V2X services nor for 5G ProSe services", yes := false },
    { ie := ["Uu RLC Channel to Be Setup List"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel to Be Setup List", "Remote UE Local ID"], deed := "uses the IE", yes := false },
    { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], deed := "enforces the bit rates, when this is feasible", when := (.has "DRB to Be Setup List") },
    { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], deed := "uses the IE", when := (.not (.has "DRB to Be Setup List")), yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextSetupRequestExample : MessageSent "UE CONTEXT SETUP REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "Candidate SpCell List" [[num "Candidate SpCell ID" 7]], group "Resource Coordination Transfer Container" [group "MR-DC Resource Coordination Information" []], list "SCell To Be Setup List" [[num "SCell ID" 7, num "SCellIndex" 1]], list "SRB to Be Setup List" [[num "SRB ID" 7, word "Duplication Indication" "true", word "Additional Duplication Indication" "three", group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], list "DRB to Be Setup List" [[num "DRB ID" 7, group "DRB Information" [num "DRB QoS" 7, num "S-NSSAI" 7, list "Flows Mapped to DRB Item" [[num "QoS Flow Identifier" 7, num "QoS Flow Level QoS Parameters" 7]], word "PSI based SDU Discard UL" "start"], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, num "Duplication Activation" 7, num "DC Based Duplication Activation" 7, word "DL PDCP SN length" "12bits", num "RLC Duplication Information" 7, group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], num "gNB-DU UE Aggregate Maximum Bit Rate Uplink" 7, list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .ignore)]
  facts := [
    { what := "this is an NG-RAN case" },
    { what := "this is the SA case" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] },
    { what := "for a handover, this is the target cell", ie := ["SpCell ID"] },
    { what := "this is the Special Cell of TS 38.321", ie := ["Candidate SpCell List", "Candidate SpCell ID"], place := [1] },
    { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] }]

/-! ## 9.2.2.2 UE CONTEXT SETUP RESPONSE -/

/-- The table of 9.2.2.2. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/25 in problems.json. -/
def ueContextSetupResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "DU To CU RRC Information" (.elsewhere "38.473 9.3.1.26") (some .reject),
  may_ "C-RNTI" (.elsewhere "38.473 9.3.1.32") (some .ignore),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  may_ "Full Configuration" (.words ["full"]) (some .reject),
  .list "DRB Setup List" .optional (some .ignore) "DRB Setup Item Iist" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "LCID" (.elsewhere "38.473 9.3.1.35"),
    .list "DL UP TNL Information to be setup List" .mandatory none "DL UP TNL Information to Be Setup Item IEs" none 1 2 [
      must_ "DL UP TNL Information" (.elsewhere "38.473 9.3.2.1")],
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)],
    may_ "Current QoS Parameters Set Index" (.elsewhere "38.473 9.3.1.123") (some .ignore),
    may_ "TSC Traffic Characteristics Feedback" (.elsewhere "38.473 9.3.1.302") (some .ignore),
    may_ "ECN Marking or Congestion Information Reporting Status" (.elsewhere "38.473 9.3.1.322") (some .ignore)],
  .list "SRB Failed to Setup List" .optional (some .ignore) "SRB Failed to Setup Item" (some .ignore) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "DRB Failed to Setup List" .optional (some .ignore) "DRB Failed to Setup Item" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "SCell Failed To Setup List" .optional (some .ignore) "SCell Failed to Setup Item" (some .ignore) 1 32 [
    must_ "SCell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Inactivity Monitoring Response" (.words ["not-supported"]) (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "SRB Setup List" .optional (some .ignore) "SRB Setup Item" (some .ignore) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    must_ "LCID" (.elsewhere "38.473 9.3.1.35")],
  .list "BH RLC Channel Setup List" .optional (some .ignore) "BH RLC Channel Setup Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
  .list "BH RLC Channel Failed to be Setup List" .optional (some .ignore) "BH RLC Channel Failed to be Setup Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "SL DRB Setup List" .optional (some .ignore) "SL DRB Setup Item IEs" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "SL DRB Failed To Setup List" .optional (some .ignore) "SL DRB Failed To Setup Item IE" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Requested Target Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject),
  may_ "SCG Activation Status" (.elsewhere "38.473 9.3.1.234") (some .ignore),
  .list "Uu RLC Channel Setup List" .optional (some .ignore) "Uu RLC Channel Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "Uu RLC Channel Failed to be Setup List" .optional (some .ignore) "Uu RLC Channel Failed to be Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "PC5 RLC Channel Setup List" .optional (some .ignore) "PC5 RLC Channel Setup Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "PC5 RLC Channel Failed to be Setup List" .optional (some .ignore) "PC5 RLC Channel Failed to be Setup Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "ServingCellMO-encoded-in-CGC List" .optional (some .ignore) "ServingCellMO-encoded-in-CGC Item IEs" none 1 8 [
    must_ "servingCellMO" (.integer [(1, 64)]),
    may_ "BWP ID" (.integer [(0, 4)]) (some .ignore)],
  .list "UE Multicast MRB Setup List" .optional (some .reject) "UE Multicast MRB Setup Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "Multicast F1-U Context Reference CU" (.elsewhere "38.473 9.3.2.13")],
  may_ "Dedicated SI Delivery Indication" (.words ["true"]) (some .ignore),
  .list "Configured BWP List" .optional (some .ignore) "Configured BWP Item IEs" none 1 8 [
    must_ "BWP-Id" (.integer [(0, 4)]),
    must_ "BWP Location And Bandwidth" (.integer [(0, 37949)])],
  .group "Early Sync Information" .optional (some .ignore) [
    must_ "TCI States Configurations List" (.octets none),
    may_ "Early UL Sync Configuration" (.elsewhere "38.473 9.3.1.328"),
    may_ "Early UL Sync Configuration for SUL" (.elsewhere "38.473 9.3.1.328")],
  .group "LTM Configuration" .optional (some .ignore) [
    must_ "SSB Information" (.elsewhere "38.473 9.3.1.202"),
    may_ "Reference Configuration Information" (.octets none),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"]),
    may_ "LTM CFRA Resource Configuration" (.octets none),
    may_ "LTM CFRA Resource Configuration for SUL" (.octets none),
    may_ "TCI States Configurations List" (.octets none) (some .reject),
    may_ "L1 Execution Condition List" (.elsewhere "38.473 9.3.1.362") (some .ignore),
    may_ "CSI-RS Resource Configuration for L1 measurement" (.elsewhere "38.473 9.3.1.360") (some .ignore),
    may_ "CSI-RS Resource Configuration for Early CSI acquisition" (.elsewhere "38.473 9.3.1.360") (some .ignore),
    may_ "CSI Report Configuration for Early CSI acquisition" (.octets none) (some .ignore)],
  .group "S-CPAC Configuration" .optional (some .ignore) [
    may_ "Reference Configuration Information" (.octets none),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"])]]⟩

/-- When these IEs of 9.2.2.2 are there. -/
def ueContextSetupResponseConditions : List PresenceCondition := [
    { ie := ["Configured BWP List"], when := (.fact "the gNB-DU configures a BWP with an NCD-SSB or without SSB") }]

/-- What these IEs of 9.2.2.2 have in them. -/
def ueContextSetupResponseContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["SgNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["Early Sync Information", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Configuration", "Reference Configuration Information"], held := (.holds ["CellGroupConfig"]) },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration for SUL"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["LTM Configuration", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Configuration", "CSI Report Configuration for Early CSI acquisition"], held := (.holds ["ltm-CSI-ReportConfig-r19"]) },
    { ie := ["S-CPAC Configuration", "Reference Configuration Information"], held := (.holds ["CellGroupConfig"]) }]

/-- What the sender of 9.2.2.2 says. -/
def ueContextSetupResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the UE context is set up" },
    { ie := ["C-RNTI"], written := .any, fact := "the gNB-DU allocated this C-RNTI" },
    { ie := ["DRB Setup List"], written := .any, fact := "these DRBs are established" },
    { ie := ["DRB Setup List", "LCID"], written := .any, fact := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies" },
    { ie := ["DRB Setup List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Setup List", "Current QoS Parameters Set Index"], written := .any, fact := "this alternative set of QoS parameters is the one fulfilled now" },
    { ie := ["SCell Failed To Setup List", "SCell ID"], written := .any, fact := "this identifies an SCell in the gNB" },
    { ie := ["SRB Setup List", "LCID"], written := .any, fact := "this is the LCID of the primary path if PDCP duplication applies" },
    { ie := ["BH RLC Channel Setup List"], written := .any, fact := "these BH RLC channels are established" },
    { ie := ["BH RLC Channel Failed to be Setup List"], written := .any, fact := "the setup of these BH RLC channels has failed" },
    { ie := ["SL DRB Setup List"], written := .any, fact := "these SL DRBs are established" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave" },
    { ie := ["ServingCellMO-encoded-in-CGC List"], written := .any, fact := "these servingCellMOs are encoded in the CellGroupConfig" },
    { ie := ["UE Multicast MRB Setup List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["Configured BWP List", "BWP-Id"], written := .any, fact := "this refers to one BWP" },
    { ie := ["Configured BWP List", "BWP Location And Bandwidth"], written := .any, fact := "it has the same range as the locationAndBandwidth of TS 38.331" },
    { ie := ["LTM Configuration", "SSB Information"], written := .any, fact := "it is about the SSBs of the target cell that is requested" },
    { ie := ["LTM Configuration", "TCI States Configurations List"], written := .any, fact := "these are the TCI states of the LTM candidate cell, where early synchronisation is not configured" }]

/-- What the receiver of 9.2.2.2 does with these IEs. -/
def ueContextSetupResponseDuties : List ReceiverDuty := [
    { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "uses the IE", yes := false },
    { ie := ["Uu RLC Channel Setup List"], deed := "uses the IE", yes := false },
    { ie := ["Uu RLC Channel Failed to be Setup List"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Setup List", "Remote UE Local ID"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Setup List", "Peer UE ID"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Failed to be Setup List", "Remote UE Local ID"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Failed to be Setup List", "Peer UE ID"], deed := "uses the IE", yes := false },
    { ie := ["Early Sync Information", "Early UL Sync Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false },
    { ie := ["LTM Configuration", "CSI Report Configuration for Early CSI acquisition"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextSetupResponseExample : MessageSent "UE CONTEXT SETUP RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7, num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 7, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 7]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" },
    { what := "this is the EN-DC case" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "the UE context is set up" },
    { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
    { what := "these DRBs are established", ie := ["DRB Setup List"] },
    { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] }]

/-! ## 9.2.2.3 UE CONTEXT SETUP FAILURE -/

/-- The table of 9.2.2.3. -/
def ueContextSetupFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  may_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .ignore),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  .list "Potential SpCell List" .optional (some .ignore) "Potential SpCell Item IEs" (some .ignore) 0 64 [
    must_ "Potential SpCell ID" (.elsewhere "38.473 9.3.1.12")],
  may_ "Requested Target Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject)]⟩

/-- What the sender of 9.2.2.3 says. -/
def ueContextSetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the setup of the UE context was unsuccessful" },
    { ie := ["Potential SpCell List", "Potential SpCell ID"], written := .any, fact := "this is the Special Cell of TS 38.321" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave" }]

/-- An example of this message, with what its sender knows. -/
def ueContextSetupFailureExample : MessageSent "UE CONTEXT SETUP FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]], num "Requested Target Cell ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .ignore)]
  facts := [
    { what := "the setup of the UE context was unsuccessful" },
    { what := "this is the Special Cell of TS 38.321", ie := ["Potential SpCell List", "Potential SpCell ID"], place := [1] },
    { what := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave", ie := ["Requested Target Cell ID"] }]

/-! ## 9.2.2.4 UE CONTEXT RELEASE REQUEST -/

/-- The table of 9.2.2.4. -/
def ueContextReleaseRequestTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  .list "Candidate Cells To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target Cell ID" (.elsewhere "38.473 9.3.1.12")],
  may_ "LTM Cells To Be Released List" (.elsewhere "38.473 9.3.1.291") (some .reject)]⟩

/-- An example of this message, with what its sender knows. -/
def ueContextReleaseRequestExample : MessageSent "UE CONTEXT RELEASE REQUEST" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.2.5 UE CONTEXT RELEASE COMMAND -/

/-- The table of 9.2.2.5. -/
def ueContextReleaseCommandTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .ignore),
  if_ "SRB ID" (.elsewhere "38.473 9.3.1.7") (some .ignore),
  may_ "old gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .ignore),
  may_ "Execute Duplication" (.words ["true"]) (some .ignore),
  may_ "RRC Delivery Status Request" (.words ["true"]) (some .ignore),
  .list "Candidate Cells To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target Cell ID" (.elsewhere "38.473 9.3.1.12")],
  may_ "Positioning Context Reservation Indication" (.words ["true"]) (some .ignore),
  may_ "CG-SDT Kept Indicator" (.words ["true"]) (some .ignore),
  may_ "LTM Cells To Be Released List" (.elsewhere "38.473 9.3.1.291") (some .reject),
  may_ "DL LBT Failure Information Request" (.words ["inquiry"]) (some .ignore)]⟩

/-- When these IEs of 9.2.2.5 are there. -/
def ueContextReleaseCommandConditions : List PresenceCondition := [
    { ie := ["SRB ID"], when := (.has "RRC-Container") },
    { ie := ["old gNB-DU UE F1AP ID"], when := (.fact "an RRCReestablishmentRequest is not accepted") },
    { ie := ["Execute Duplication"], when := (.fact "duplication is configured for the UE"), whenever := false }]

/-- What these IEs of 9.2.2.5 have in them. -/
def ueContextReleaseCommandContents : List Content := [
    { ie := ["RRC-Container"], held := (.holds ["DL-DCCH-Message", "DL-CCCH-Message"]) }]

/-- What the sender of 9.2.2.5 says. -/
def ueContextReleaseCommandMeanings : List MessageMeaning := [
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU" },
    { ie := ["RRC Delivery Status Request"], written := (.word "true"), fact := "the RRC DELIVERY REPORT procedure is requested for the RRC message" }]

/-- What the receiver of 9.2.2.5 does with these IEs. -/
def ueContextReleaseCommandDuties : List ReceiverDuty := [
    { ie := ["SRB ID"], deed := "sends the RRC message on this SRB", when := (.has "RRC-Container") }]

/-- An example of this message, with what its sender knows. -/
def ueContextReleaseCommandExample : MessageSent "UE CONTEXT RELEASE COMMAND" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "an RRCReestablishmentRequest is not accepted" },
    { what := "duplication is configured for the UE" },
    { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] }]

/-! ## 9.2.2.6 UE CONTEXT RELEASE COMPLETE -/

/-- The table of 9.2.2.6. -/
def ueContextReleaseCompleteTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Recommended SSBs for Paging List" (.elsewhere "38.473 9.3.1.297") (some .ignore)]⟩

/-- What the sender of 9.2.2.6 says. -/
def ueContextReleaseCompleteMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the release asked for is done" }]

/-- An example of this message, with what its sender knows. -/
def ueContextReleaseCompleteExample : MessageSent "UE CONTEXT RELEASE COMPLETE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the release asked for is done" }]

end FiveG.F1ap
