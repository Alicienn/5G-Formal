import FiveG.F1ap.Statements

/-! F1AP, modification of the UE context: the tables of 38.473 9.2.2.7 to 9.2.2.11A, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.7 UE CONTEXT MODIFICATION REQUEST -/

/-- The table of 9.2.2.7. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/22, 38.473/23, 38.473/24, 38.473/25 in problems.json. -/
def ueContextModificationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "SpCell ID" (.elsewhere "38.473 9.3.1.12") (some .ignore),
  may_ "ServCellIndex" (.integer [(0, 31)]) (some .reject),
  may_ "SpCell UL Configured" (.elsewhere "38.473 9.3.1.33") (some .ignore),
  may_ "DRX Cycle" (.elsewhere "38.473 9.3.1.24") (some .ignore),
  may_ "CU to DU RRC Information" (.elsewhere "38.473 9.3.1.25") (some .reject),
  may_ "Transmission Action Indicator" (.elsewhere "38.473 9.3.1.11") (some .ignore),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  may_ "RRC Reconfiguration Complete Indicator" (.elsewhere "38.473 9.3.1.30") (some .ignore),
  may_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .reject),
  .list "SCell To Be Setup List" .optional (some .ignore) "SCell to Be Setup Item IEs" (some .ignore) 1 32 [
    must_ "SCell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "SCellIndex" (.integer [(1, 31)]),
    may_ "SCell UL Configured" (.elsewhere "38.473 9.3.1.33"),
    may_ "servingCellMO" (.integer [(1, 64)]) (some .ignore),
    may_ "servingCellMO-On-demand" (.integer [(1, 64)]) (some .ignore)],
  .list "SCell To Be Removed List" .optional (some .ignore) "SCell to Be Removed Item IEs" (some .ignore) 1 32 [
    must_ "SCell ID" (.elsewhere "38.473 9.3.1.12")],
  .list "SRB to Be Setup List" .optional (some .reject) "SRB to Be Setup Item IEs" (some .reject) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    may_ "Duplication Indication" (.words ["true", "false"]),
    may_ "Additional Duplication Indication" (.words ["three", "four"]) (some .ignore),
    may_ "SRB Mapping Info" (.elsewhere "38.473 9.3.1.266") (some .ignore),
    may_ "SDT Indicator Setup" (.words ["true"]) (some .reject)],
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
    may_ "DL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    may_ "UL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)],
    may_ "RLC Duplication Information" (.elsewhere "38.473 9.3.1.146") (some .ignore),
    may_ "SDT Indicator Setup" (.words ["true"]) (some .reject)],
  .list "DRB to Be Modified List" .optional (some .reject) "DRB to Be Modified Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    .choice "QoS Information" .optional none [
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
    may_ "UL Configuration" (.elsewhere "38.473 9.3.1.31"),
    may_ "DL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    may_ "UL PDCP SN length" (.words ["12bits", "18bits"]) (some .ignore),
    may_ "Bearer Type Change" (.words ["true"]) (some .ignore),
    may_ "RLC Mode" (.elsewhere "38.473 9.3.1.27") (some .ignore),
    may_ "Duplication Activation" (.elsewhere "38.473 9.3.1.36") (some .reject),
    may_ "DC Based Duplication Configured" (.words ["true", "false"]) (some .reject),
    may_ "DC Based Duplication Activation" (.elsewhere "38.473 9.3.1.36") (some .reject),
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)],
    may_ "RLC Duplication Information" (.elsewhere "38.473 9.3.1.146") (some .ignore),
    may_ "Transmission Stop Indicator" (.elsewhere "38.473 9.3.1.209") (some .ignore),
    may_ "SDT Indicator Modify" (.words ["true", "false"]) (some .reject)],
  .list "SRB To Be Released List" .optional (some .reject) "SRB To Be Released Item IEs" (some .reject) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7")],
  .list "DRB to Be Released List" .optional (some .reject) "DRB to Be Released Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8")],
  may_ "Inactivity Monitoring Request" (.words ["true"]) (some .reject),
  may_ "RAT-Frequency Priority Information" (.elsewhere "38.473 9.3.1.34") (some .reject),
  may_ "DRX configuration indicator" (.words ["release"]) (some .ignore),
  may_ "RLC Failure Indication" (.elsewhere "38.473 9.3.1.66") (some .ignore),
  may_ "Uplink TxDirectCurrentList Information" (.elsewhere "38.473 9.3.1.67") (some .ignore),
  may_ "GNB-DU Configuration Query" (.words ["true"]) (some .reject),
  may_ "gNB-DU UE Aggregate Maximum Bit Rate Uplink" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  may_ "Execute Duplication" (.words ["true"]) (some .ignore),
  may_ "RRC Delivery Status Request" (.words ["true"]) (some .ignore),
  may_ "Resource Coordination Transfer Information" (.elsewhere "38.473 9.3.1.73") (some .ignore),
  may_ "servingCellMO" (.integer [(1, 64)]) (some .ignore),
  may_ "Need for Gap" (.words ["true"]) (some .ignore),
  may_ "Full Configuration" (.words ["full"]) (some .reject),
  may_ "Additional RRM Policy Index" (.elsewhere "38.473 9.3.1.90") (some .ignore),
  may_ "Lower Layer Presence Status Change" (.elsewhere "38.473 9.3.1.94") (some .ignore),
  .list "BH RLC Channel to be Setup List" .optional (some .reject) "BH RLC Channel to be Setup Item IEs" (some .reject) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    .choice "BH QoS information" .mandatory none [
      or_ "BH RLC CH QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "E-UTRAN BH RLC CH QoS" (.elsewhere "38.473 9.3.1.19"),
      or_ "Control Plane Traffic Type" (.elsewhere "38.473 9.3.1.115")],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "BAP Control PDU Channel" (.words ["true"]),
    may_ "Traffic Mapping Information" (.elsewhere "38.473 9.3.1.95")],
  .list "BH RLC Channel to be Modified List" .optional (some .reject) "BH RLC Channel to be Modified Item IEs" (some .reject) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    .choice "BH QoS information" .mandatory none [
      or_ "BH RLC CH QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "E-UTRAN BH RLC CH QoS" (.elsewhere "38.473 9.3.1.19"),
      or_ "Control Plane Traffic Type" (.elsewhere "38.473 9.3.1.115")],
    may_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "BAP Control PDU Channel" (.words ["true"]),
    may_ "Traffic Mapping Information" (.elsewhere "38.473 9.3.1.95")],
  .list "BH RLC Channel to be Released List" .optional (some .reject) "BH RLC Channel to be Released Item IEs" (some .reject) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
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
    may_ "RLC mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Duplication Indication" (.words ["true", "false"]) (some .ignore)],
  .list "SL DRB to Be Modified List" .optional (some .reject) "SL DRB to Be Modified Item IEs" (some .reject) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120"),
    .group "SL DRB Information" .optional none [
      must_ "SL DRB QoS" (.elsewhere "38.473 9.3.1.122"),
      .list "Flows Mapped to SL DRB Item" .mandatory none "" none 1 2048 [
        must_ "PC5 QoS Flow Identifier" (.elsewhere "38.473 9.3.1.121")]],
    may_ "RLC mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Duplication Indication" (.words ["true", "false"]) (some .ignore)],
  .list "SL DRB to Be Released List" .optional (some .reject) "SL DRB to Be Released Item IEs" (some .reject) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .group "Conditional Intra-DU Mobility Information" .optional (some .reject) [
    must_ "CHO Trigger" (.words ["CHO-initiation", "CHO-replace", "CHO-cancel"]),
    .list "Candidate Cells To Be Cancelled List" .conditional none "" none 1 8 [
      must_ "Target Cell ID" (.elsewhere "38.473 9.3.1.12")],
    may_ "Estimated Arrival Probability" (.integer [(1, 100)]) (some .ignore),
    may_ "S-CPAC Request" (.words ["initiation"]) (some .reject),
    may_ "S-CPAC Lower Layer Reference Config Request" (.words ["true"]) (some .reject)],
  may_ "F1-C Transfer Path" (.elsewhere "38.473 9.3.1.207") (some .reject),
  may_ "SCG Indicator" (.words ["released"]) (some .ignore),
  may_ "Uplink TxDirectCurrentTwoCarrierList Information" (.elsewhere "38.473 9.3.1.283") (some .ignore),
  may_ "IAB Conditional RRC Message Delivery Indication" (.words ["true"]) (some .reject),
  may_ "F1-C Transfer Path NRDC" (.elsewhere "38.473 9.3.1.228") (some .reject),
  may_ "MDT Polluted Measurement Indicator" (.words ["IDC", "no-IDC"]) (some .ignore),
  may_ "SCG Activation Request" (.elsewhere "38.473 9.3.1.233") (some .ignore),
  may_ "CG-SDT Query Indication" (.words ["true"]) (some .ignore),
  may_ "5G ProSe Authorized" (.elsewhere "38.473 9.3.1.268") (some .ignore),
  may_ "5G ProSe UE PC5 Aggregate Maximum Bit Rate" (.elsewhere "38.473 9.3.1.119") (some .ignore),
  may_ "5G ProSe PC5 Link Aggregate Bit Rate" (.elsewhere "38.473 9.3.1.22") (some .ignore),
  may_ "Updated Remote UE Local ID" (.elsewhere "38.473 9.3.1.267") (some .ignore),
  .list "Uu RLC Channel to Be Setup List" .optional (some .reject) "Uu RLC Channel to be Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266"),
    .choice "Uu RLC Channel QoS Information" .mandatory none [
      or_ "Uu RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "Uu Control Plane Traffic Type" (.words ["SRB0", "SRB1", "SRB2"])],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27")],
  .list "Uu RLC Channel to Be Modified List" .optional (some .reject) "Uu RLC Channel to be Modified Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266"),
    .choice "Uu RLC Channel QoS Information" .optional none [
      or_ "Uu RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "Uu Control Plane Traffic Type" (.words ["SRB0", "SRB1", "SRB2"])],
    may_ "RLC Mode" (.elsewhere "38.473 9.3.1.27")],
  .list "Uu RLC Channel to Be Released List" .optional (some .reject) "Uu RLC Channel to Be Released Item IEs" none 1 32 [
    must_ "Uu RLC channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "PC5 RLC Channel to Be Setup List" .optional (some .reject) "PC5 RLC Channel to be Setup Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    .choice "PC5 RLC Channel QoS Information" .mandatory none [
      or_ "PC5 RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "PC5 Control Plane Traffic Type" (.words ["SRB1", "SRB2", "SRB0"]),
      or_ "U2U RLC Channel QoS" (.elsewhere "38.473 9.3.1.122") (some .reject)],
    must_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "PC5 RLC Channel to Be Modified List" .optional (some .reject) "PC5 RLC Channel to be Modified Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    .choice "PC5 RLC Channel QoS Information" .optional none [
      or_ "PC5 RLC Channel QoS" (.elsewhere "38.473 9.3.1.45"),
      or_ "PC5 Control Plane Traffic Type" (.words ["SRB1", "SRB2", "SRB0"]),
      or_ "U2U RLC Channel QoS" (.elsewhere "38.473 9.3.1.122") (some .reject)],
    may_ "RLC Mode" (.elsewhere "38.473 9.3.1.27"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "PC5 RLC Channel to Be Released List" .optional (some .reject) "PC5 RLC Channel to be Released Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  may_ "Path Switch Configuration" (.elsewhere "38.473 9.3.1.263") (some .ignore),
  may_ "gNB-DU UE Slice Maximum Bit Rate List" (.elsewhere "38.473 9.3.1.271") (some .ignore),
  may_ "Multicast MBS Session Setup List" (.elsewhere "38.473 9.3.1.272") (some .reject),
  may_ "Multicast MBS Session Remove List" (.elsewhere "38.473 9.3.1.272") (some .reject),
  .list "UE Multicast MRB to Be Setup at Modify List" .optional (some .reject) "UE Multicast MRB to Be Setup at Modify Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MBS PTP Retransmission Tunnel Required" (.elsewhere "38.473 9.3.2.10"),
    may_ "MBS PTP Forwarding Tunnel Required Information" (.elsewhere "38.473 9.3.2.12")],
  .list "UE Multicast MRB to Be Released List" .optional (some .reject) "UE Multicast MRB to Be Released Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  .list "SL DRX Cycle List" .optional (some .ignore) "SL DRX Cycle Item IEs" none 1 32 [
    must_ "RX UE ID" (.bits 24 24),
    .choice "SL DRX Information" .mandatory none [
      .group "SL DRX Cycle" .alternative none [
        must_ "SL DRX Cycle Length" (.words ["ms10", "ms20", "ms32", "ms40", "ms60", "ms64", "ms70", "ms80", "ms128", "ms160", "ms256", "ms320", "ms512", "ms640", "ms1024", "ms1280", "ms2048", "ms2560", "ms5120", "ms10240"])],
      .group "No SL DRX" .alternative none [
        must_ "SL DRX configuration indicator" (.words ["release"])]]],
  may_ "Management Based MDT PLMN Modification List" (.elsewhere "38.473 9.3.1.274") (some .ignore),
  may_ "SDT Bearer Configuration Query Indication" (.words ["true"]) (some .ignore),
  may_ "DAPS HO status" (.words ["initiation"]) (some .ignore),
  .list "ServingCellMO List" .optional (some .ignore) "ServingCellMO Item IEs" (some .reject) 1 16 [
    must_ "servingCellMO" (.integer [(1, 64)]),
    must_ "SSB frequency" (.integer [(0, 3279165)])],
  may_ "Uplink TxDirectCurrentMoreCarrierList Information" (.elsewhere "38.473 9.3.1.284") (some .ignore),
  .group "CPAC MCG Information" .optional (some .ignore) [
    must_ "CPAC Trigger" (.words ["CPAC-preparation", "CPAC-executed", "CPAC-cancel"]),
    must_ "PSCell ID" (.elsewhere "38.473 9.3.1.12"),
    .list "Candidate PSCells To Be Cancelled List" .conditional (some .ignore) "Candidate PSCells To Be Cancelled Item IEs" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.473 9.3.1.12")]],
  may_ "Network Controlled Repeater Authorized" (.elsewhere "38.473 9.3.1.288") (some .ignore),
  may_ "SDT Volume Threshold" (.integer [(1, 192000)]) (some .ignore),
  .group "LTM Information Modify" .optional (some .reject) [
    must_ "LTM Indicator" (.words ["true", "C-LTM"]),
    may_ "Reference Configuration" (.elsewhere "38.473 9.3.1.292"),
    may_ "CSI Resource Configuration" (.elsewhere "38.473 9.3.1.330"),
    may_ "Request for CSI-RS Resource Configuration for L1 measurements" (.words ["true"]) (some .reject),
    may_ "Request for L1 Execution Condition" (.elsewhere "38.473 9.3.1.361") (some .reject)],
  .list "LTM CFRA Resource Config List" .optional (some .ignore) "LTM CFRA Resource Config Item IEs" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "LTM CFRA Resource Configuration" (.octets none),
    may_ "LTM CFRA Resource Configuration for SUL" (.octets none)],
  may_ "LTM Configuration ID Mapping List" (.elsewhere "38.473 9.3.1.294") (some .reject),
  .group "Early Sync Information Request" .optional (some .ignore) [
    must_ "Request for RACH Configuration" (.words ["true"]),
    .list "LTM gNB-DUs ID List" .mandatory none "LTM gNB-DUs Item IEs" none 1 8 [
      must_ "LTM gNB-DU ID" (.elsewhere "38.473 9.3.1.9"),
      may_ "LTM gNB ID" (.elsewhere "38.473 9.3.1.305") (some .reject)]],
  .list "Early Sync Candidate Cell Information List" .optional (some .ignore) "Early Sync Candidate Cell Information Item IEs" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "TCI States Configurations List" (.octets none),
    may_ "Early UL Sync Configuration" (.elsewhere "38.473 9.3.1.328"),
    may_ "Early UL Sync Configuration for SUL" (.elsewhere "38.473 9.3.1.328"),
    may_ "TA Assistance Information" (.words ["zero"]),
    may_ "UE Based TA Measurement Configuration" (.octets none),
    if_ "SSB Positions In Burst" (.elsewhere "38.473 9.3.1.138") (some .ignore),
    may_ "LTM Residual TA Information List" (.elsewhere "38.473 9.3.1.363") (some .ignore),
    may_ "Early Sync Information Release" (.elsewhere "38.473 9.3.1.377") (some .reject)],
  .group "Early Sync Serving Cell Information" .optional (some .ignore) [
    may_ "UE Based TA Measurement Configuration" (.octets none),
    may_ "Early Sync Information Release" (.elsewhere "38.473 9.3.1.377") (some .reject)],
  may_ "LTM Cells To Be Released List" (.elsewhere "38.473 9.3.1.291") (some .reject),
  may_ "Path Addition Information" (.elsewhere "38.473 9.3.1.296") (some .reject),
  may_ "NR A2X Services Authorized" (.elsewhere "38.473 9.3.1.323") (some .ignore),
  may_ "LTE A2X Services Authorized" (.elsewhere "38.473 9.3.1.324") (some .ignore),
  may_ "NR UE Sidelink Aggregate Maximum Bit Rate for A2X" (.elsewhere "38.473 9.3.1.119") (some .ignore),
  may_ "LTE UE Sidelink Aggregate Maximum Bit Rate for A2X" (.elsewhere "38.473 9.3.1.118") (some .ignore),
  may_ "DL LBT Failure Information Request" (.words ["inquiry"]) (some .ignore),
  may_ "Ranging and Sidelink Positioning Service Information" (.elsewhere "38.473 9.3.1.331") (some .ignore),
  may_ "Non-Integer DRX Cycle" (.elsewhere "38.473 9.3.1.344") (some .ignore),
  may_ "LTM Reset Information" (.elsewhere "38.473 9.3.1.346") (some .ignore),
  .list "LTM TCI States Configurations List" .optional (some .reject) "LTM TCI States Configurations Item IEs" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "TCI States Configurations List" (.octets none)],
  may_ "LTM Security Information" (.elsewhere "38.473 9.3.1.359") (some .reject),
  .group "LTM Information SN Modification" .optional (some .reject) [
    must_ "LTM with SCG Indicator" (.words ["true"])],
  .group "Inter-SN LTM MCG Information" .optional (some .ignore) [
    must_ "Inter-SN LTM Trigger" (.words ["LTM-preparation", "LTM-executed", "LTM-cancel"]),
    if_ "PSCell ID" (.elsewhere "38.473 9.3.1.12"),
    .list "Candidate PSCells To Be Cancelled List" .conditional none "Candidate PSCells To Be Cancelled Item IEs" none 1 8 [
      must_ "PSCell ID" (.elsewhere "38.473 9.3.1.12")]]]⟩

/-- When these IEs of 9.2.2.7 are there. -/
def ueContextModificationRequestConditions : List PresenceCondition := [
    { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], when := (.fact "this is the EN-DC case") },
    { ie := ["DRB to Be Setup List", "DRB Information"], when := (.fact "this is an NG-RAN case") },
    { ie := ["DRB to Be Modified List", "E-UTRAN QoS"], when := (.fact "this is the EN-DC case"), whenever := false },
    { ie := ["DRB to Be Modified List", "DRB Information"], when := (.fact "this is an NG-RAN case"), whenever := false },
    { ie := ["Execute Duplication"], when := (.fact "duplication is configured for the UE"), whenever := false },
    { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS"], when := (.fact "this is the SA case") },
    { ie := ["BH RLC Channel to be Setup List", "E-UTRAN BH RLC CH QoS"], when := (.fact "this is the EN-DC case") },
    { ie := ["BH RLC Channel to be Modified List", "BH RLC CH QoS"], when := (.fact "this is the SA case"), whenever := false },
    { ie := ["BH RLC Channel to be Modified List", "E-UTRAN BH RLC CH QoS"], when := (.fact "this is the EN-DC case"), whenever := false },
    { ie := ["BH RLC Channel to be Modified List", "BH RLC CH QoS"], when := (.not (.fact "this is the EN-DC case")), whenever := false },
    { ie := ["BH RLC Channel to be Modified List", "E-UTRAN BH RLC CH QoS"], when := (.not (.fact "this is the SA case")), whenever := false },
    { ie := ["Conditional Intra-DU Mobility Information", "Candidate Cells To Be Cancelled List"], when := (.is "CHO Trigger" ["CHO-cancel"]) },
    { ie := ["PC5 RLC Channel to Be Setup List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2U Remote UE or an L2 U2U Relay UE in U2U relay communication, or with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel to Be Modified List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel to Be Released List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["CPAC MCG Information", "Candidate PSCells To Be Cancelled List"], when := (.is "CPAC Trigger" ["CPAC-cancel"]), whenever := false },
    { ie := ["Early Sync Candidate Cell Information List", "SSB Positions In Burst"], when := (.either (.has "Early UL Sync Configuration") (.has "Early UL Sync Configuration for SUL")) },
    { ie := ["Inter-SN LTM MCG Information", "PSCell ID"], when := (.is "Inter-SN LTM Trigger" ["LTM-preparation", "LTM-executed"]) },
    { ie := ["Inter-SN LTM MCG Information", "Candidate PSCells To Be Cancelled List"], when := (.is "Inter-SN LTM Trigger" ["LTM-cancel"]) }]

/-- IEs of 9.2.2.7 that may be there when something is so. -/
def ueContextModificationRequestAllowed : List PresenceCondition := [
    { ie := ["CPAC MCG Information", "Candidate PSCells To Be Cancelled List"], when := (.is "CPAC Trigger" ["CPAC-cancel"]) }]

/-- What these IEs of 9.2.2.7 have in them. -/
def ueContextModificationRequestContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MeNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["RRC-Container"], held := (.holds ["DL-DCCH-Message"]) },
    { ie := ["DRB to Be Setup List", "DRB Information", "UE Performance Delay Monitoring"], held := (.oneOf [.word "UL and DL"]) },
    { ie := ["LTM CFRA Resource Config List", "LTM CFRA Resource Configuration"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["LTM CFRA Resource Config List", "LTM CFRA Resource Configuration for SUL"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["Early Sync Candidate Cell Information List", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["Early Sync Candidate Cell Information List", "UE Based TA Measurement Configuration"], held := (.holds ["ltm-UE-MeasuredTA-ID"]) },
    { ie := ["Early Sync Serving Cell Information", "UE Based TA Measurement Configuration"], held := (.holds ["ltm-ServingCellUE-MeasuredTA-ID"]) },
    { ie := ["LTM TCI States Configurations List", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) }]

/-- The values that the sender of 9.2.2.7 should take. -/
def ueContextModificationRequestAdvised : List Content := [
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], held := (.oneOf [.word "true"]) },
    { ie := ["SL DRB to Be Setup List", "Duplication Indication"], held := (.oneOf [.word "true"]) }]

/-- What the sender of 9.2.2.7 says. -/
def ueContextModificationRequestMeanings : List MessageMeaning := [
    { ie := ["SpCell ID"], written := .any, fact := "this is the Special Cell of TS 38.321" },
    { ie := ["SpCell ID"], written := .any, fact := "for a handover, this is the target cell" },
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU" },
    { ie := ["SCell To Be Setup List", "SCell ID"], written := .any, fact := "this identifies an SCell in the gNB" },
    { ie := ["SCell To Be Removed List", "SCell ID"], written := .any, fact := "this identifies an SCell in the gNB" },
    { ie := ["SRB to Be Setup List", "SRB Mapping Info"], written := .any, fact := "the SRB is mapped to this Uu Relay RLC channel" },
    { ie := ["SRB to Be Setup List", "SDT Indicator Setup"], written := (.word "true"), fact := "the SRB is an SDT SRB" },
    { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], written := .any, fact := "it gives the QoS parameters of the E-RAB" },
    { ie := ["DRB to Be Modified List", "E-UTRAN QoS"], written := .any, fact := "it gives the QoS parameters of the E-RAB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "TSC Traffic Characteristics"], written := .any, fact := "this is the traffic pattern of the QFI, as TS 23.501 details it" },
    { ie := ["DRB to Be Modified List", "DRB Information", "Flows Mapped to DRB Item", "TSC Traffic Characteristics"], written := .any, fact := "this is the traffic pattern of the QFI, as TS 23.501 details it" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "start"), fact := "the UL discard by PSI is configured or reconfigured for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "stop"), fact := "the UL discard by PSI is released for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB" },
    { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "not-configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB", so := false },
    { ie := ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "start"), fact := "the UL discard by PSI is configured or reconfigured for the DRB" },
    { ie := ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard UL"], written := (.word "stop"), fact := "the UL discard by PSI is released for the DRB" },
    { ie := ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB" },
    { ie := ["DRB to Be Modified List", "DRB Information", "PSI based SDU Discard DL"], written := (.word "not-configured"), fact := "the DL discard of SDUs by PSI is configured for the DRB", so := false },
    { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB to Be Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], written := .any, fact := "the DL tunnel of this UL tunnel is mapped to this Uu Relay RLC channel" },
    { ie := ["DRB to Be Setup List", "Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on CA, or is the one of a multi-path relay" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on DC, or of the one of a multi-path relay" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], written := (.word "true"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured" },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], written := (.word "false"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured", so := false },
    { ie := ["DRB to Be Setup List", "UL Configuration"], written := .any, fact := "this is how the UL is used in the gNB-DU" },
    { ie := ["DRB to Be Modified List", "Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on CA, or is the one of a multi-path relay" },
    { ie := ["DRB to Be Modified List", "DC Based Duplication Activation"], written := .any, fact := "this is the initial state of the UL PDCP duplication that is based on DC, or of the one of a multi-path relay" },
    { ie := ["DRB to Be Modified List", "DC Based Duplication Configured"], written := (.word "true"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured" },
    { ie := ["DRB to Be Modified List", "DC Based Duplication Configured"], written := (.word "false"), fact := "the PDCP duplication based on DC, or the one of a multi-path relay, is configured", so := false },
    { ie := ["DRB to Be Modified List", "UL Configuration"], written := .any, fact := "this is how the UL is used in the gNB-DU" },
    { ie := ["DRB to Be Setup List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB to Be Setup List", "SDT Indicator Setup"], written := (.word "true"), fact := "the DRB is an SDT DRB" },
    { ie := ["DRB to Be Modified List", "SDT Indicator Modify"], written := (.word "true"), fact := "the DRB is an SDT DRB" },
    { ie := ["DRB to Be Modified List", "SDT Indicator Modify"], written := (.word "false"), fact := "the DRB is an SDT DRB", so := false },
    { ie := ["GNB-DU Configuration Query"], written := (.word "true"), fact := "the gNB-DU is asked for its configuration" },
    { ie := ["RRC Delivery Status Request"], written := (.word "true"), fact := "the RRC DELIVERY REPORT procedure is requested for the RRC message" },
    { ie := ["Need for Gap"], written := (.word "true"), fact := "a gap is asked for, for a measurement that the SeNB configured" },
    { ie := ["Conditional Intra-DU Mobility Information", "S-CPAC Request"], written := (.word "initiation"), fact := "the change of SN is to prepare an S-CPAC" },
    { ie := ["SCG Indicator"], written := (.word "released"), fact := "the SCG is released, at the MN in NR-DC or NE-DC" },
    { ie := ["IAB Conditional RRC Message Delivery Indication"], written := (.word "true"), fact := "the RRC message in this message has to be withheld" },
    { ie := ["MDT Polluted Measurement Indicator"], written := (.word "IDC"), fact := "something such as IDC affects the MDT measurements" },
    { ie := ["MDT Polluted Measurement Indicator"], written := (.word "no-IDC"), fact := "something such as IDC affects the MDT measurements", so := false },
    { ie := ["Updated Remote UE Local ID"], written := .any, fact := "the U2N Remote UE associated with the F1AP IDs now has this Remote UE Local ID" },
    { ie := ["Uu RLC Channel to Be Setup List", "Uu Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the Uu Relay RLC Channel" },
    { ie := ["Uu RLC Channel to Be Modified List", "Uu Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the Uu Relay RLC Channel" },
    { ie := ["PC5 RLC Channel to Be Setup List", "PC5 Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the PC5 Relay RLC Channel" },
    { ie := ["PC5 RLC Channel to Be Modified List", "PC5 Control Plane Traffic Type"], written := .any, fact := "these SRBs are carried over the PC5 Relay RLC Channel" },
    { ie := ["PC5 RLC Channel to Be Setup List", "Peer UE ID"], written := .any, fact := "it is the sl-DestinationIdentityL2-U2U of TS 38.331, or the L2 ID of the parent UE or of a child UE in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel to Be Modified List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel to Be Released List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], written := .any, fact := "these are the greatest aggregate UL bit rates, for each slice" },
    { ie := ["Multicast MBS Session Setup List"], written := .any, fact := "the UE has joined these MBS sessions" },
    { ie := ["Multicast MBS Session Remove List"], written := .any, fact := "the UE has left these MBS sessions" },
    { ie := ["UE Multicast MRB to Be Setup at Modify List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["UE Multicast MRB to Be Released List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["SL DRX Cycle List", "RX UE ID"], written := .any, fact := "this is the destination L2 ID of the RX UE that is associated with this UE" },
    { ie := ["SL DRX Cycle List", "SL DRX Cycle", "SL DRX Cycle Length"], written := .any, fact := "this SL DRX cycle is the one desired for the RX UE that is associated with this UE" },
    { ie := ["DAPS HO status"], written := (.word "initiation"), fact := "a DAPS handover is initiated" },
    { ie := ["ServingCellMO List"], written := .any, fact := "these are for NCD-SSBs" },
    { ie := ["ServingCellMO List", "SSB frequency"], written := .any, fact := "this is an ARFCN" },
    { ie := ["CPAC MCG Information"], written := .any, fact := "it is used at the MN to configure the MCG for CPAC, as TS 37.340 specifies" },
    { ie := ["CPAC MCG Information", "PSCell ID"], written := .any, fact := "it is the PSCell of the CG-Config that is included, for a preparation, or the PSCell that the UE selected, for an execution" },
    { ie := ["CPAC MCG Information", "Candidate PSCells To Be Cancelled List", "PSCell ID"], written := .any, fact := "this PSCell is cancelled" },
    { ie := ["SDT Volume Threshold"], written := .any, fact := "this volume is in bytes" },
    { ie := ["Early Sync Information Request", "LTM gNB-DUs ID List"], written := .any, fact := "it has the IDs of the source gNB-DU and of the candidate gNB-DUs, or, for an LTM between gNB-CUs, the IDs of the source gNB and of the candidate gNBs as requesters of early RACH resources" },
    { ie := ["Early Sync Candidate Cell Information List", "TA Assistance Information"], written := (.word "zero"), fact := "the TA value of the cell is zero" },
    { ie := ["Early Sync Candidate Cell Information List", "UE Based TA Measurement Configuration"], written := .any, fact := "it is for the LTM candidate cell that the Cell ID IE gives" },
    { ie := ["Early Sync Candidate Cell Information List", "LTM Residual TA Information List"], written := .any, fact := "it gives the TA value and the time that is left for the TA timers of the cell" },
    { ie := ["Early Sync Serving Cell Information", "UE Based TA Measurement Configuration"], written := .any, fact := "it is for the current serving cell" },
    { ie := ["Inter-SN LTM MCG Information"], written := .any, fact := "it is used at the MN to configure the MCG for an LTM between SNs, as TS 37.340 specifies" },
    { ie := ["Inter-SN LTM MCG Information", "PSCell ID"], written := .any, fact := "it is the PSCell of the CG-Config that is included, for a preparation, or the PSCell selected for the UE, for an execution" },
    { ie := ["Inter-SN LTM MCG Information", "Candidate PSCells To Be Cancelled List", "PSCell ID"], written := .any, fact := "this PSCell is cancelled" }]

/-- What the receiver of 9.2.2.7 does with these IEs. -/
def ueContextModificationRequestDuties : List ReceiverDuty := [
    { ie := ["SRB to Be Setup List", "Duplication Indication"], deed := "uses the IE", when := (.has "Additional Duplication Indication"), yes := false },
    { ie := ["DRB to Be Setup List", "Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["DRB to Be Modified List", "Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["DRB to Be Modified List", "DC Based Duplication Activation"], deed := "uses the IE", when := (.has "RLC Duplication Information"), yes := false },
    { ie := ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"], deed := "enforces the bit rate" },
    { ie := ["Need for Gap"], deed := "applies the IE though the scenario is not NE-DC", yes := false },
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for NR V2X services", yes := false },
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for LTE V2X services", yes := false },
    { ie := ["PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the QoS flow is a GBR one or is not unicast", yes := false },
    { ie := ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["5G ProSe PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the UE is not authorised for 5G ProSe services", yes := false },
    { ie := ["5G ProSe PC5 Link Aggregate Bit Rate"], deed := "applies the IE though the QoS flow is a GBR one or is not unicast", yes := false },
    { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "applies the IE though the UE is not authorised for NR A2X services", yes := false },
    { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "applies the IE though the UE is not authorised for LTE A2X services", yes := false },
    { ie := ["Ranging and Sidelink Positioning Service Information"], deed := "applies the IE though the UE is authorised neither for NR V2X services nor for 5G ProSe services", yes := false },
    { ie := ["IAB Conditional RRC Message Delivery Indication"], deed := "applies the IE though the UE is not an IAB-MT or the gNB-DU is not an IAB-DU", yes := false },
    { ie := ["F1-C Transfer Path NRDC"], deed := "applies the IE though the UE is not an IAB-MT", yes := false },
    { ie := ["PC5 RLC Channel to Be Setup List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel to Be Modified List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel to Be Released List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], deed := "enforces the bit rates, when this is feasible" },
    { ie := ["CPAC MCG Information", "PSCell ID"], deed := "uses the IE", when := (.is "CPAC Trigger" ["CPAC-cancel"]), yes := false },
    { ie := ["LTM CFRA Resource Config List", "LTM CFRA Resource Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false },
    { ie := ["Early Sync Candidate Cell Information List", "Early UL Sync Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false },
    { ie := ["Early Sync Candidate Cell Information List", "SSB Positions In Burst"], deed := "applies the IE though no TA is acquired early", yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationRequestExample : MessageSent "UE CONTEXT MODIFICATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SpCell ID" 7, group "Resource Coordination Transfer Container" [group "MR-DC Resource Coordination Information" []], group "RRC-Container" [group "DL-DCCH-Message" []], list "SCell To Be Setup List" [[num "SCell ID" 7, num "SCellIndex" 1]], list "SRB to Be Setup List" [[num "SRB ID" 7, word "Duplication Indication" "true", word "Additional Duplication Indication" "three"]], list "DRB to Be Setup List" [[num "DRB ID" 7, group "DRB Information" [num "DRB QoS" 7, num "S-NSSAI" 7, list "Flows Mapped to DRB Item" [[num "QoS Flow Identifier" 7, num "QoS Flow Level QoS Parameters" 7]], word "PSI based SDU Discard UL" "start", word "UE Performance Delay Monitoring" "UL and DL"], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, num "Duplication Activation" 7, word "DC Based Duplication Configured" "true", num "DC Based Duplication Activation" 7, num "RLC Duplication Information" 7]], list "DRB to Be Modified List" [[num "DRB ID" 7, group "DRB Information" [num "DRB QoS" 7, num "S-NSSAI" 7, list "Flows Mapped to DRB Item" [[num "QoS Flow Identifier" 7, num "QoS Flow Level QoS Parameters" 7]]], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "Duplication Activation" 7, num "RLC Duplication Information" 7]], word "Execute Duplication" "true", group "CPAC MCG Information" [word "CPAC Trigger" "CPAC-cancel", num "PSCell ID" 7, list "Candidate PSCells To Be Cancelled List" [[num "PSCell ID" 7]]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "this is an NG-RAN case" },
    { what := "duplication is configured for the UE" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] },
    { what := "for a handover, this is the target cell", ie := ["SpCell ID"] },
    { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] }]

/-! ## 9.2.2.8 UE CONTEXT MODIFICATION RESPONSE -/

/-- The table of 9.2.2.8. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/25 in problems.json. -/
def ueContextModificationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  may_ "DU To CU RRC Information" (.elsewhere "38.473 9.3.1.26") (some .reject),
  .list "DRB Setup List" .optional (some .ignore) "DRB Setup Item IEs" (some .ignore) 1 64 [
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
  .list "DRB Modified List" .optional (some .ignore) "DRB Modified Item IEs" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "LCID" (.elsewhere "38.473 9.3.1.35"),
    .list "DL UP TNL Information to be setup List" .mandatory none "DL UP TNL Information to Be Setup Item IEs" none 1 2 [
      must_ "DL UP TNL Information" (.elsewhere "38.473 9.3.2.1")],
    may_ "RLC Status" (.elsewhere "38.473 9.3.1.69") (some .ignore),
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)],
    may_ "Current QoS Parameters Set Index" (.elsewhere "38.473 9.3.1.123") (some .ignore),
    may_ "TSC Traffic Characteristics Feedback" (.elsewhere "38.473 9.3.1.302") (some .ignore),
    may_ "ECN Marking or Congestion Information Reporting Status" (.elsewhere "38.473 9.3.1.322") (some .ignore)],
  .list "SRB Failed to be Setup List" .optional (some .ignore) "SRB Failed to be Setup Item IEs" (some .ignore) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "DRB Failed to be Setup List" .optional (some .ignore) "DRB Failed to be Setup Item IEs" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "SCell Failed To Setup List" .optional (some .ignore) "SCell Failed to Setup Item" (some .ignore) 1 32 [
    must_ "SCell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "DRB Failed to be Modified List" .optional (some .ignore) "DRB Failed to be Modified Item IEs" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Inactivity Monitoring Response" (.words ["Not-supported"]) (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "C-RNTI" (.elsewhere "38.473 9.3.1.32") (some .ignore),
  may_ "Associated SCell List" (.elsewhere "38.473 9.3.1.77") (some .ignore),
  .list "SRB Setup List" .optional (some .ignore) "SRB Setup Item" (some .ignore) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    must_ "LCID" (.elsewhere "38.473 9.3.1.35")],
  .list "SRB Modified List" .optional (some .ignore) "SRB Modified Item" (some .ignore) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7"),
    must_ "LCID" (.elsewhere "38.473 9.3.1.35")],
  may_ "Full Configuration" (.words ["full"]) (some .reject),
  .list "BH RLC Channel Setup List" .optional (some .ignore) "BH RLC Channel Setup Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
  .list "BH RLC Channel Modified List" .optional (some .ignore) "BH RLC Channel Modified Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
  .list "BH RLC Channel Failed to be Setup List" .optional (some .ignore) "BH RLC Channel Failed to be Setup Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "BH RLC Channel Failed to be Modified List" .optional (some .ignore) "BH RLC Channel Failed to be Modified Item" (some .ignore) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "SL DRB Setup List" .optional (some .ignore) "SL DRB Setup Item IEs" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "SL DRB Modified List" .optional (some .ignore) "SL DRB Modified Item IEs" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "SL DRB Failed To Setup List" .optional (some .ignore) "SL DRB Failed To Setup Item" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "SL DRB Failed To be Modified List" .optional (some .ignore) "SL DRB Failed To be Modified Item" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120"),
    may_ "cause" (.elsewhere "38.473 9.3.1.2")],
  may_ "Requested Target Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject),
  may_ "SCG Activation Status" (.elsewhere "38.473 9.3.1.234") (some .ignore),
  .list "Uu RLC Channel Setup List" .optional (some .ignore) "Uu RLC Channel Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "Uu RLC Channel Failed to be Setup List" .optional (some .ignore) "Uu RLC Channel Failed to be Setup Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2")],
  .list "Uu RLC Channel Modified List" .optional (some .ignore) "Uu RLC Channel Modified Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "Uu RLC Channel Failed to be Modified List" .optional (some .ignore) "Uu RLC Channel Failed to be Modified Item IEs" none 1 32 [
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
  .list "PC5 RLC Channel Modified List" .optional (some .ignore) "PC5 RLC Channel Modified Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "PC5 RLC Channel Failed to be Modified List" .optional (some .ignore) "PC5 RLC Channel Failed to be Modified Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Cause" (.elsewhere "38.473 9.3.1.2"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  may_ "SDT Bearer Configuration Info" (.elsewhere "38.473 9.3.1.277") (some .ignore),
  .list "UE Multicast MRB Setup List" .optional (some .reject) "UE Multicast MRB Setup Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    must_ "Multicast F1-U Context Reference CU" (.elsewhere "38.473 9.3.2.13")],
  .list "ServingCellMO-encoded-in-CGC List" .optional (some .ignore) "ServingCellMO-encoded-in-CGC Item IEs" none 1 8 [
    must_ "servingCellMO" (.integer [(1, 64)]),
    may_ "BWP ID" (.integer [(0, 4)]) (some .ignore)],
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
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"])],
  .list "TA Remaining Information List" .optional (some .ignore) "TA Remaining Information Item IEs" none 1 8 [
    must_ "Cell ID" (.elsewhere "38.473 9.3.1.12"),
    must_ "LTM Residual TA Information List" (.elsewhere "38.473 9.3.1.363")]]⟩

/-- When these IEs of 9.2.2.8 are there. -/
def ueContextModificationResponseConditions : List PresenceCondition := [
    { ie := ["PC5 RLC Channel Setup List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel Failed to be Setup List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel Failed to be Modified List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["Configured BWP List"], when := (.fact "the gNB-DU configures a BWP with an NCD-SSB or without SSB") }]

/-- What these IEs of 9.2.2.8 have in them.
Differs: FiveG.F1ap.ueContextSetupResponseContents, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def ueContextModificationResponseContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["SgNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["Early Sync Information", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Configuration", "Reference Configuration Information"], held := (.holds ["CellGroupConfig"]) },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration for SUL"], held := (.holds ["RACH-ConfigDedicated"]) },
    { ie := ["LTM Configuration", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) },
    { ie := ["LTM Configuration", "CSI Report Configuration for Early CSI acquisition"], held := (.holds ["ltm-CSI-ReportConfig-r19"]) },
    { ie := ["S-CPAC Configuration", "Reference Configuration Information"], held := (.holds ["CellGroupConfig"]) }]

/-- What the sender of 9.2.2.8 says. -/
def ueContextModificationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the UE context is modified" },
    { ie := ["DRB Setup List"], written := .any, fact := "these DRBs are established" },
    { ie := ["DRB Setup List", "LCID"], written := .any, fact := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies" },
    { ie := ["DRB Modified List", "LCID"], written := .any, fact := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies" },
    { ie := ["DRB Setup List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Setup List", "Current QoS Parameters Set Index"], written := .any, fact := "this alternative set of QoS parameters is the one fulfilled now" },
    { ie := ["DRB Modified List", "Current QoS Parameters Set Index"], written := .any, fact := "this alternative set of QoS parameters is the one fulfilled now" },
    { ie := ["DRB Modified List"], written := .any, fact := "these DRBs are modified" },
    { ie := ["SRB Failed to be Setup List"], written := .any, fact := "these SRBs could not be established" },
    { ie := ["DRB Failed to be Setup List"], written := .any, fact := "these DRBs could not be set up" },
    { ie := ["DRB Failed to be Modified List"], written := .any, fact := "these DRBs could not be modified" },
    { ie := ["BH RLC Channel Setup List"], written := .any, fact := "these BH RLC channels are established" },
    { ie := ["BH RLC Channel Modified List"], written := .any, fact := "these BH RLC channels are modified" },
    { ie := ["BH RLC Channel Failed to be Setup List"], written := .any, fact := "the setup of these BH RLC channels has failed" },
    { ie := ["BH RLC Channel Failed to be Modified List"], written := .any, fact := "the modification of these BH RLC channels has failed" },
    { ie := ["SL DRB Setup List"], written := .any, fact := "these SL DRBs are established" },
    { ie := ["SL DRB Modified List"], written := .any, fact := "these SL DRBs are modified" },
    { ie := ["SL DRB Failed To Setup List"], written := .any, fact := "these SL DRBs could not be set up" },
    { ie := ["SL DRB Failed To be Modified List"], written := .any, fact := "these SL DRBs could not be modified" },
    { ie := ["DRB Modified List", "RLC Status"], written := .any, fact := "the RLC has been re-established at the gNB-DU" },
    { ie := ["SCell Failed To Setup List", "SCell ID"], written := .any, fact := "this identifies an SCell in the gNB" },
    { ie := ["C-RNTI"], written := .any, fact := "the gNB-DU allocated this C-RNTI" },
    { ie := ["SRB Setup List", "LCID"], written := .any, fact := "this is the LCID of the primary path if PDCP duplication applies" },
    { ie := ["SRB Modified List", "LCID"], written := .any, fact := "this is the LCID of the primary path if PDCP duplication applies" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "the UE CONTEXT MODIFICATION REQUEST message gave this cell, as the Special Cell, or as the PSCell of its CPAC MCG Information or of its Inter-SN LTM MCG Information" },
    { ie := ["PC5 RLC Channel Setup List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel Failed to be Setup List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel Failed to be Modified List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["UE Multicast MRB Setup List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["ServingCellMO-encoded-in-CGC List"], written := .any, fact := "these servingCellMOs are encoded in the CellGroupConfig" },
    { ie := ["Configured BWP List", "BWP-Id"], written := .any, fact := "this refers to one BWP" },
    { ie := ["Configured BWP List", "BWP Location And Bandwidth"], written := .any, fact := "it has the same range as the locationAndBandwidth of TS 38.331" },
    { ie := ["LTM Configuration", "SSB Information"], written := .any, fact := "it is about the SSBs of the target cell that is requested" },
    { ie := ["LTM Configuration", "TCI States Configurations List"], written := .any, fact := "these are the TCI states of the LTM candidate cell, where early synchronisation is not configured" },
    { ie := ["TA Remaining Information List", "LTM Residual TA Information List"], written := .any, fact := "it gives the TA value and the time that is left for the TA timers of the cell" }]

/-- What the receiver of 9.2.2.8 does with these IEs. -/
def ueContextModificationResponseDuties : List ReceiverDuty := [
    { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "uses the IE", yes := false },
    { ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Setup List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel Failed to be Setup List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel Failed to be Modified List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["Early Sync Information", "Early UL Sync Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false },
    { ie := ["LTM Configuration", "LTM CFRA Resource Configuration for SUL"], deed := "applies the IE though the carrier is not an SUL carrier", yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationResponseExample : MessageSent "UE CONTEXT MODIFICATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 7, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "DRB Modified List" [[num "DRB ID" 7, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "PC5 RLC Channel Modified List" [[num "PC5 RLC Channel ID" 7, word "Peer UE ID" "000000000000000000000000"]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    { what := "this is the EN-DC case" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "the UE context is modified" },
    { what := "these DRBs are established", ie := ["DRB Setup List"] },
    { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] },
    { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Modified List", "LCID"], place := [1] }]

/-! ## 9.2.2.9 UE CONTEXT MODIFICATION FAILURE -/

/-- The table of 9.2.2.9. -/
def ueContextModificationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Requested Target Cell ID" (.elsewhere "38.473 9.3.1.12") (some .reject)]⟩

/-- What the sender of 9.2.2.9 says. -/
def ueContextModificationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification of the UE context has failed" },
    { ie := ["Requested Target Cell ID"], written := .any, fact := "this is the Special Cell that the UE CONTEXT MODIFICATION REQUEST message gave" }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationFailureExample : MessageSent "UE CONTEXT MODIFICATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, num "Requested Target Cell ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the modification of the UE context has failed" },
    { what := "this is the Special Cell that the UE CONTEXT MODIFICATION REQUEST message gave", ie := ["Requested Target Cell ID"] }]

/-! ## 9.2.2.10 UE CONTEXT MODIFICATION REQUIRED -/

/-- The table of 9.2.2.10. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
def ueContextModificationRequiredTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  may_ "DU To CU RRC Information" (.elsewhere "38.473 9.3.1.26") (some .reject),
  .list "DRB Required to Be Modified List" .optional (some .reject) "DRB Required to Be Modified Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    .list "DL UP TNL Information to be setup List" .mandatory none "DL UP TNL Information to Be Setup Item IEs" none 1 2 [
      must_ "DL UP TNL Information" (.elsewhere "38.473 9.3.2.1")],
    may_ "RLC Status" (.elsewhere "38.473 9.3.1.69") (some .ignore),
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)]],
  .list "SRB Required to be Released List" .optional (some .reject) "SRB Required to be Released List Item IEs" (some .reject) 1 8 [
    must_ "SRB ID" (.elsewhere "38.473 9.3.1.7")],
  .list "DRB Required to be Released List" .optional (some .reject) "DRB Required to be Released List Item IEs" (some .reject) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8")],
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  .list "BH RLC Channel Required to be Released List" .optional (some .reject) "BH RLC Channel Required to be Released Item IEs" (some .reject) 1 65536 [
    must_ "BH RLC CH ID" (.elsewhere "38.473 9.3.1.113")],
  .list "SL DRB Required to Be Modified List" .optional (some .reject) "SL DRB Required to Be Modified Item IEs" (some .reject) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "SL DRB Required to be Released List" .optional (some .reject) "SL DRB Required to be Release Item IEs" (some .reject) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "Candidate Cells To Be Cancelled List" .optional (some .reject) "" none 1 8 [
    must_ "Target Cell ID" (.elsewhere "38.473 9.3.1.12")],
  .list "Uu RLC Channel Required to be Modified List" .optional (some .reject) "Uu RLC Channel Required to be Modified Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "Uu RLC Channel Required to be Released List" .optional (some .reject) "Uu RLC Channel Required to be Released Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "PC5 RLC Channel Required to be Modified List" .optional (some .reject) "PC5 RLC Channel Required to be Modified Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "PC5 RLC Channel Required to be Released List" .optional (some .reject) "PC5 RLC Channel Required to be Released Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "UE Multicast MRB Required to Be Modified List" .optional (some .reject) "UE Multicast MRB Required to Be Modified Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MRB type reconfiguration" (.words ["true"]),
    if_ "MRB Reconfigured RLC mode" (.elsewhere "38.473 9.3.1.275"),
    may_ "Multicast F1-U Context Reference CU" (.elsewhere "38.473 9.3.2.13") (some .reject)],
  .list "UE Multicast MRB Required to Be Released List" .optional (some .reject) "UE Multicast MRB Required to Be Released Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224")],
  may_ "LTM Cells To Be Released List" (.elsewhere "38.473 9.3.1.291") (some .reject),
  .list "LTM Configurations to Modify List" .optional (some .ignore) "LTM Configurations to Modify Item" none 1 8 [
    must_ "Candidate Cell ID" (.elsewhere "38.473 9.3.1.12"),
    may_ "TCI States Configurations List" (.octets none),
    may_ "CSI-RS Resource Configuration for L1 measurement" (.elsewhere "38.473 9.3.1.360"),
    may_ "CSI-RS Resource Configuration for Early CSI acquisition" (.elsewhere "38.473 9.3.1.360"),
    may_ "Complete Candidate Configuration Indicator" (.words ["complete"]),
    may_ "Early Sync Information Release" (.elsewhere "38.473 9.3.1.377") (some .reject)]]⟩

/-- When these IEs of 9.2.2.10 are there. -/
def ueContextModificationRequiredConditions : List PresenceCondition := [
    { ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["PC5 RLC Channel Required to be Released List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") },
    { ie := ["UE Multicast MRB Required to Be Modified List", "MRB Reconfigured RLC mode"], when := (.has "MRB type reconfiguration") }]

/-- What these IEs of 9.2.2.10 have in them. -/
def ueContextModificationRequiredContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["SgNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["LTM Configurations to Modify List", "TCI States Configurations List"], held := (.holds ["LTM-TCI-Info"]) }]

/-- What the sender of 9.2.2.10 says. -/
def ueContextModificationRequiredMeanings : List MessageMeaning := [
    { ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["DRB Required to Be Modified List", "RLC Status"], written := .any, fact := "the RLC has been re-established at the gNB-DU" },
    { ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of DL PDUs" },
    { ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["PC5 RLC Channel Required to be Released List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["UE Multicast MRB Required to Be Modified List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" },
    { ie := ["UE Multicast MRB Required to Be Released List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" }]

/-- What the receiver of 9.2.2.10 does with these IEs. -/
def ueContextModificationRequiredDuties : List ReceiverDuty := [
    { ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false },
    { ie := ["PC5 RLC Channel Required to be Released List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationRequiredExample : MessageSent "UE CONTEXT MODIFICATION REQUIRED" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7, list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], num "Cause" 7, list "PC5 RLC Channel Required to be Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "PC5 RLC Channel Required to be Released List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Required to Be Modified List" [[num "MRB ID" 7, word "MRB type reconfiguration" "true", num "MRB Reconfigured RLC mode" 7]], list "LTM Configurations to Modify List" [[num "Candidate Cell ID" 7, group "TCI States Configurations List" [group "LTM-TCI-Info" []]]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    { what := "this is the EN-DC case" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], place := [1, 1] },
    { what := "the RLC has been re-established at the gNB-DU", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] },
    { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] },
    { what := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication", ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], place := [1] }]

/-! ## 9.2.2.11 UE CONTEXT MODIFICATION CONFIRM -/

/-- The table of 9.2.2.11. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21, 38.473/24 in problems.json. -/
def ueContextModificationConfirmTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "Resource Coordination Transfer Container" (.octets none) (some .ignore),
  .list "DRB Modified List" .optional (some .ignore) "DRB Modified Item IEs" (some .ignore) 1 64 [
    must_ "DRB ID" (.elsewhere "38.473 9.3.1.8"),
    .list "UL UP TNL Information to be setup List" .mandatory none "UL UP TNL Information to Be Setup Item IEs" none 1 2 [
      must_ "UL UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore),
      may_ "DRB Mapping Info" (.elsewhere "38.473 9.3.1.266") (some .ignore)],
    .list "Additional PDCP Duplication TNL List" .optional (some .ignore) "Additional PDCP Duplication TNL Items" none 1 2 [
      must_ "Additional PDCP Duplication UP TNL Information" (.elsewhere "38.473 9.3.2.1"),
      may_ "BH Information" (.elsewhere "38.473 9.3.1.114") (some .ignore)]],
  may_ "RRC-Container" (.elsewhere "38.473 9.3.1.6") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "Execute Duplication" (.words ["true"]) (some .ignore),
  may_ "Resource Coordination Transfer Information" (.elsewhere "38.473 9.3.1.73") (some .ignore),
  .list "SL DRB Modified List" .optional (some .ignore) "SL DRB Modified Item IEs" (some .ignore) 1 512 [
    must_ "SL DRB ID" (.elsewhere "38.473 9.3.1.120")],
  .list "Uu RLC Channel Modified List" .optional (some .reject) "Uu RLC Channel Modified Item IEs" none 1 32 [
    must_ "Uu RLC Channel ID" (.elsewhere "38.473 9.3.1.266")],
  .list "PC5 RLC Channel Modified List" .optional (some .reject) "PC5 RLC Channel Modified Item IEs" none 1 512 [
    must_ "PC5 RLC Channel ID" (.elsewhere "38.473 9.3.1.265"),
    may_ "Remote UE Local ID" (.elsewhere "38.473 9.3.1.267"),
    may_ "Peer UE ID" (.bits 24 24) (some .reject)],
  .list "UE Multicast MRB Confirmed to Be Modified List" .optional (some .reject) "UE Multicast MRB Confirmed to Be Modified Item IEs" (some .reject) 1 64 [
    must_ "MRB ID" (.elsewhere "38.473 9.3.1.224"),
    may_ "MBS PTP Retransmission Tunnel Required" (.elsewhere "38.473 9.3.2.10")]]⟩

/-- When these IEs of 9.2.2.11 are there. -/
def ueContextModificationConfirmConditions : List PresenceCondition := [
    { ie := ["Execute Duplication"], when := (.fact "duplication is configured for the UE"), whenever := false },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], when := (.fact "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication") }]

/-- What these IEs of 9.2.2.11 have in them. -/
def ueContextModificationConfirmContents : List Content := [
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MeNB Resource Coordination Information"]), when := (.fact "this is the EN-DC case") },
    { ie := ["Resource Coordination Transfer Container"], held := (.holds ["MR-DC Resource Coordination Information"]), when := (.fact "this is the NGEN-DC or the NE-DC case") },
    { ie := ["RRC-Container"], held := (.holds ["DL-DCCH-Message"]) }]

/-- What the sender of 9.2.2.11 says. -/
def ueContextModificationConfirmMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification was successful" },
    { ie := ["DRB Modified List"], written := .any, fact := "these DRBs are modified" },
    { ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], written := .any, fact := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], written := .any, fact := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of UL PDUs" },
    { ie := ["RRC-Container"], written := .any, fact := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU" },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], written := .any, fact := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication" },
    { ie := ["UE Multicast MRB Confirmed to Be Modified List", "MRB ID"], written := .any, fact := "this is the MRB ID for the UE" }]

/-- What the receiver of 9.2.2.11 does with these IEs. -/
def ueContextModificationConfirmDuties : List ReceiverDuty := [
    { ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], deed := "uses the IE", yes := false },
    { ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], deed := "uses the IE", when := (.has "Remote UE Local ID"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationConfirmExample : MessageSent "UE CONTEXT MODIFICATION CONFIRM" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "MeNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7, num "DRB Mapping Info" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7]]]], group "RRC-Container" [group "DL-DCCH-Message" []], word "Execute Duplication" "true", list "PC5 RLC Channel Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "duplication is configured for the UE" },
    { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    { what := "this is the EN-DC case" },
    { what := "this is the NGEN-DC or the NE-DC case" },
    { what := "the modification was successful" },
    { what := "these DRBs are modified", ie := ["DRB Modified List"] },
    { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], place := [1, 1] },
    { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] }]

/-! ## 9.2.2.11A UE CONTEXT MODIFICATION REFUSE -/

/-- The table of 9.2.2.11A.
Differs: FiveG.F1ap.measurementPreconfigurationRefuseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def ueContextModificationRefuseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.2.11A says. -/
def ueContextModificationRefuseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the modification of the UE context was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def ueContextModificationRefuseExample : MessageSent "UE CONTEXT MODIFICATION REFUSE" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the modification of the UE context was unsuccessful" }]

end FiveG.F1ap
