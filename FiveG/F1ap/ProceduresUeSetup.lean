import FiveG.F1ap.Procedures

/-! F1AP, the setup of the context of a UE: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.3.1.1 General of UE Context Setup -/

/-- The messages of the procedure use the signalling of one UE: they name it by an identifier of the F1 interface at least. -/
abbrev ueContextSetupRequestSignallingInGeneral : Rule (Signalled "UE Context Setup") where
  sources := [⟨"38.473", "8.3.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := ∃ i ∈ x.identifiers, i ∈ ueIdentifiers
  respected := ⟨"UE CONTEXT SETUP REQUEST", ["gNB-CU UE F1AP ID"]⟩
  broken := ⟨"UE CONTEXT SETUP REQUEST", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestSignallingInGeneral.watch : Watch ueContextSetupRequestSignallingInGeneral where read := signalled "UE Context Setup" ["UE CONTEXT SETUP REQUEST", "UE CONTEXT SETUP RESPONSE", "UE CONTEXT SETUP FAILURE"]

/-! ## 8.3.1.2 Successful Operation of UE Context Setup -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextSetupRequestAtWork : MessageSent "UE CONTEXT SETUP REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "CG-ConfigInfo" [1], raw "UEAssistanceInformation" [1], raw "UEAssistanceInformationEUTRA" [1]], list "Candidate SpCell List" [[num "Candidate SpCell ID" 7]], group "Resource Coordination Transfer Container" [group "MR-DC Resource Coordination Information" []], list "SCell To Be Setup List" [[num "SCell ID" 7, num "SCellIndex" 1]], list "SRB to Be Setup List" [[num "SRB ID" 7, word "Duplication Indication" "true", word "Additional Duplication Indication" "three", group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, num "Duplication Activation" 7, num "DC Based Duplication Activation" 7, word "DL PDCP SN length" "12bits", num "RLC Duplication Information" 7, group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]], num "gNB-DU UE Aggregate Maximum Bit Rate Uplink" 7, num "Additional RRM Policy Index" 7, list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]]], facts := [{ what := "this is the SA case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] }, { what := "for a handover, this is the target cell", ie := ["SpCell ID"] }, { what := "this is the Special Cell of TS 38.321", ie := ["Candidate SpCell List", "Candidate SpCell ID"], place := [1] }, { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] }, { what := "the gNB-CU has received it from the UE", ie := ["CU to DU RRC Information", "UEAssistanceInformation"] }, { what := "the gNB-CU has received it from the UE", ie := ["CU to DU RRC Information", "UEAssistanceInformationEUTRA"] }, { what := "it is for sidelink operation", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] }, { what := "the gNB-CU has received from the UE information on its sidelink", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", yes := false, ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", yes := false, ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"] }, { what := "the gNB-CU has received it from an MeNB", ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"] }, { what := "the gNB-CU has received it from an MeNB", ie := ["RAT-Frequency Priority Information"] }, { what := "the gNB-CU has received it from an MeNB", ie := ["Additional RRM Policy Index"] }, { what := "supports it", ie := ["Additional RRM Policy Index"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] }, { what := "the gNB-CU has it", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["RAT-Frequency Priority Information"] }, { what := "the gNB-CU has it", ie := ["RAT-Frequency Priority Information"] }, { what := "it is for DC operation", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] }, { what := "the gNB is the secondary node", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] }, { what := "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423", ie := ["Resource Coordination Transfer Container"] }, { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Resource Coordination Transfer Container"] }, { what := "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423", ie := ["Resource Coordination Transfer Container"] }, { what := "it names SRB0", yes := false, ie := ["SRB to Be Setup List", "SRB ID"], place := [1] }, { what := "it is what the gNB-CU has received, passed on as it came", ie := ["Resource Coordination Transfer Container"] }] }

/-- The gNB-CU sends a UE CONTEXT SETUP REQUEST to the gNB-DU, which starts the procedure. -/
abbrev ueContextSetupRequestPasses : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := ueContextSetupRequestAtWork
  broken := { ueContextSetupRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestPasses.watch : Watch ueContextSetupRequestPasses where read := sentAfter "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestOccasionsRows : List Occasion := [
  { when := .both (.fact "the setup is for a handover or for the addition of a secondary node") (.not (.fact "at least one DRB is set up for the UE, or at least one BH RLC channel for the IAB-MT")), yes := false }]

/-- When the gNB-CU sends a UE CONTEXT SETUP REQUEST, and when it does not. -/
abbrev ueContextSetupRequestOccasions : Rule (SendingMoment "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextSetupRequestOccasionsRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupRequestOccasionsRows, x.sent = yes
  respected := { node := "gNB-CU", known := [{ what := "the setup is for a handover or for the addition of a secondary node" }, { what := "at least one DRB is set up for the UE, or at least one BH RLC channel for the IAB-MT", yes := false }], sent := false }
  broken := { node := "gNB-CU", known := [{ what := "the setup is for a handover or for the addition of a secondary node" }, { what := "at least one DRB is set up for the UE, or at least one BH RLC channel for the IAB-MT", yes := false }], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestOccasions.watch : Watch ueContextSetupRequestOccasions where read := moments "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestHandlingRows : List Duty := [
  { deed := "sends UE CONTEXT SETUP RESPONSE", when := .both (.fact "it can establish the context of the UE, with at least one bearer") (.fact "it can accept the SpCell ID") },
  { deed := "sends UE CONTEXT SETUP RESPONSE", when := .not (.fact "it can establish the context of the UE, with at least one bearer"), yes := false },
  { deed := "sends UE CONTEXT SETUP RESPONSE", when := .not (.fact "it can accept the SpCell ID"), yes := false },
  { deed := "establishes the UE-associated logical F1-connection as part of the procedure", when := .fact "no UE-associated logical F1-connection exists for the UE" },
  { ie := ["SpCell UL Configured"], deed := "configures the uplink of the SpCell as it says" },
  { ie := ["servingCellMO"], deed := "configures the servingCellMO of the SpCell as it says" },
  { ie := ["SCell To Be Setup List", "SCell ID"], deed := "takes the cell as a candidate SCell to set up" },
  { ie := ["SCell To Be Setup List", "SCell UL Configured"], deed := "configures the uplink of the SCell as it says" },
  { ie := ["SCell To Be Setup List", "servingCellMO"], deed := "configures the servingCellMO of the SCell as it says" },
  { ie := ["SCell To Be Setup List", "servingCellMO-On-demand"], deed := "configures with it the servingCellMO for the on-demand SSB of the SCell", ifSupported := true },
  { ie := ["DRX Cycle"], deed := "uses the value that it gives" },
  { ie := ["Non-Integer DRX Cycle"], deed := "uses the value that it gives", ifSupported := true },
  { ie := ["CU to DU RRC Information", "UE-CapabilityRAT-ContainerList"], deed := "takes it into account for the configurations that are specific to the UE" },
  { ie := ["CU to DU RRC Information", "CG-ConfigInfo"], deed := "takes it as an indication of information on V2X sidelink or NR sidelink, as TS 38.331 defines it", when := .fact "it is for sidelink operation" },
  { ie := ["CU to DU RRC Information", "Measurement Timing Configuration"], deed := "generates the measurement gaps from this SMTC", when := .fact "it has the SMTC of the frequencies that are measured" },
  { ie := ["CU to DU RRC Information", "MeasConfig"], deed := "takes it that the configuration of the measurements has to change" },
  { ie := ["CU to DU RRC Information", "NeedForGapsInfoNR"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["CU to DU RRC Information", "NeedForGapNCSG-InfoNR"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["CU to DU RRC Information", "NeedForGapNCSG-InfoEUTRA"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["CU to DU RRC Information", "NeedForInterruptionInfoNR"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["CU to DU RRC Information", "UEAssistanceInformation"], deed := "takes it into account when it configures resources for the UE", ifSupported := true },
  { ie := ["CU to DU RRC Information", "UEAssistanceInformationEUTRA"], deed := "takes it into account when it configures LTE sidelink resources for the UE", ifSupported := true },
  { ie := ["CU to DU RRC Information", "MUSIM-GapConfig"], deed := "uses it as the MUSIM gap configuration, or selects another one from the UEAssistanceInformation that it has received", ifSupported := true },
  { ie := ["CU to DU RRC Information", "MBSInterestIndication"], deed := "takes it into account when it configures resources for the UE", ifSupported := true },
  { ie := ["CU to DU RRC Information", "musim-CandidateBandList"], deed := "uses it to restrict the capabilities of the UE for a time", ifSupported := true },
  { ie := ["SRB to Be Setup List", "SRB ID"], deed := "acts on it as TS 38.401 says" },
  { ie := ["SRB to Be Setup List", "SRB Mapping Info"], deed := "stores that this SRB is mapped to this Uu Relay RLC channel", ifSupported := true },
  { ie := ["SRB to Be Setup List", "SRB Mapping Info"], deed := "uses the stored mapping to map the data of the SRB to the Uu Relay RLC channel", when := .fact "it has stored the mapping" },
  { ie := ["DRB to Be Setup List", "DRB ID"], deed := "acts on it as TS 38.401 says" },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], deed := "stores that this DRB is mapped to this Uu Relay RLC channel", ifSupported := true },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], deed := "uses the stored mapping to map the data of the DRB to the Uu Relay RLC channel", when := .fact "it has stored the mapping" },
  { ie := ["DRB to Be Setup List", "UL Configuration"], deed := "takes it into account for the uplink scheduling" },
  { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard UL"], deed := "takes it into account to activate or deactivate for the DRB the discarding of uplink SDUs that is based on the PSI, as in TS 38.321", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "PSI based SDU Discard DL"], deed := "takes it into account to suggest whether the discarding of downlink SDUs that is based on the PSI is to be activated or deactivated for the DRB", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "GBR QoS Flow Information", "Alternative QoS Parameters Set List"], deed := "does as the NG-RAN node does in the PDU Session Resource Setup procedure of TS 38.413", when := .fact "the DRB is a GBR DRB", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "GBR QoS Flow Information", "Alternative QoS Parameters Set List"], deed := "does as the NG-RAN node does in the PDU Session Resource Setup procedure of TS 38.413", when := .fact "the DRB is a GBR DRB", ifSupported := true },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List", "BH Information"], deed := "sends the GTP-U packets concerned to the IAB-donor with this BAP Routing ID and over this BH RLC channel, as in TS 38.340", ifSupported := true },
  { ie := ["DRB to Be Setup List", "Additional PDCP Duplication TNL List", "BH Information"], deed := "sends the GTP-U packets concerned to the IAB-donor with this BAP Routing ID and over this BH RLC channel, as in TS 38.340", ifSupported := true },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List"], deed := "takes the tunnel of the first item for the primary path", when := .fact "the list has two items" },
  { ie := ["DRB to Be Setup List", "RLC Duplication Information", "RLC Duplication State List"], deed := "takes it into account when it activates or deactivates the DC based PDCP duplication of the DRB", when := .both (.fact "DC based PDCP duplication is configured for the DRB") (.fact "the DRB has more than two RLC entities"), ifSupported := true },
  { ie := ["DRB to Be Setup List", "RLC Duplication Information", "Primary Path Indication"], deed := "takes it into account when it performs the DC based PDCP duplication of the DRB", when := .fact "the DRB has more than two RLC entities", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], deed := "considers that DC based PDCP duplication is configured for the DRB", when := .is "DC Based Duplication Configured" ["true"] },
  { ie := ["DRB to Be Setup List", "UL PDCP SN length"], deed := "stores it and uses it for the configuration of the lower layers", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Notification Control"], deed := "watches the QoS of the DRB, and tells the gNB-CU when it can no longer be fulfilled and when it can be again", when := .is "Notification Control" ["Active"], ifSupported := true },
  { ie := ["DRB to Be Setup List", "E-UTRAN QoS", "Allocation and Retention Priority"], deed := "allocates the resources according to it by the principles of the E-RAB Setup procedure of TS 36.413" },
  { ie := ["DRB to Be Setup List", "E-UTRAN QoS", "ENB DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "PDCP Terminating Node DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "PDCP Terminating Node DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS", "PDCP Terminating Node DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["Uu RLC Channel to Be Setup List", "Uu RLC Channel QoS", "PDCP Terminating Node DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel QoS", "PDCP Terminating Node DL Transport Layer Address"], deed := "uses it when it configures the ACL functionality", when := .fact "the ACL functionality is deployed", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "PDU Set QoS Parameters"], deed := "stores it and uses it as TS 23.501 says", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "PDU Set QoS Parameters"], deed := "stores it and uses it as TS 23.501 says", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS", "PDU Set QoS Parameters"], deed := "stores it and uses it as TS 23.501 says", ifSupported := true },
  { ie := ["Uu RLC Channel to Be Setup List", "Uu RLC Channel QoS", "PDU Set QoS Parameters"], deed := "stores it and uses it as TS 23.501 says", ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel QoS", "PDU Set QoS Parameters"], deed := "stores it and uses it as TS 23.501 says", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "DL PDU Set Information Marking Support Indication"], deed := "stores it and uses it as TS 23.501 says", when := .is "DL PDU Set Information Marking Support Indication" ["true"], ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "DL PDU Set Information Marking Support Indication"], deed := "stores it and uses it as TS 23.501 says", when := .is "DL PDU Set Information Marking Support Indication" ["true"], ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS", "DL PDU Set Information Marking Support Indication"], deed := "stores it and uses it as TS 23.501 says", when := .is "DL PDU Set Information Marking Support Indication" ["true"], ifSupported := true },
  { ie := ["Uu RLC Channel to Be Setup List", "Uu RLC Channel QoS", "DL PDU Set Information Marking Support Indication"], deed := "stores it and uses it as TS 23.501 says", when := .is "DL PDU Set Information Marking Support Indication" ["true"], ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel QoS", "DL PDU Set Information Marking Support Indication"], deed := "stores it and uses it as TS 23.501 says", when := .is "DL PDU Set Information Marking Support Indication" ["true"], ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "ECN Marking or Congestion Information Reporting Request"], deed := "uses it accordingly for this DRB", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "TSC Traffic Characteristics"], deed := "takes its information into account", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "TSC Traffic Characteristics", "TSC Assistance Information Uplink"], deed := "takes it into account to determine the feedback that it gives in the TSC Traffic Characteristics Feedback", when := .either (.inside "TSC Assistance Information Uplink" (.has "proactive")) (.inside "TSC Assistance Information Uplink" (.has "reactive")), ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "Indication of Bitrate Adaptation"], deed := "stores the indication and uses it as TS 38.300 says", when := .is "Indication of Bitrate Adaptation" ["uplink"], ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "Indication of Bitrate Adaptation"], deed := "stores the indication and uses it as TS 38.300 says", when := .is "Indication of Bitrate Adaptation" ["uplink"], ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS", "Indication of Bitrate Adaptation"], deed := "stores the indication and uses it as TS 38.300 says", when := .is "Indication of Bitrate Adaptation" ["uplink"], ifSupported := true },
  { ie := ["Uu RLC Channel to Be Setup List", "Uu RLC Channel QoS", "Indication of Bitrate Adaptation"], deed := "stores the indication and uses it as TS 38.300 says", when := .is "Indication of Bitrate Adaptation" ["uplink"], ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel QoS", "Indication of Bitrate Adaptation"], deed := "stores the indication and uses it as TS 38.300 says", when := .is "Indication of Bitrate Adaptation" ["uplink"], ifSupported := true },
  { ie := ["SL DRB to Be Setup List", "Duplication Indication"], deed := "generates two PC5 RLC bearer configurations for the SL DRB", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"], deed := "stores this mapping for the egress BH RLC channel that the BH RLC CH ID names", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"], deed := "removes what it had stored of the mapping, as the item indicates", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "IP to layer2 Traffic Mapping Info"], deed := "uses the stored mapping to map IP traffic to layer 2, as in TS 38.340", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add"], deed := "stores this mapping for the egress or the ingress BH RLC channel that the BH RLC CH ID names", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Remove"], deed := "removes what it had stored of the mapping, as the item indicates", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info"], deed := "uses the stored mapping when it forwards traffic on the BAP sublayer, as in TS 38.340", ifSupported := true },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH ID"], deed := "acts on it as TS 38.401 says" },
  { ie := ["BH RLC Channel to be Setup List", "BAP Control PDU Channel"], deed := "considers that the BH RLC channel can carry BAP Control PDUs, and uses it as TS 38.340 says", ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel ID"], deed := "acts on it as TS 38.401 says", ifSupported := true },
  { ie := ["Resource Coordination Transfer Information"], deed := "uses it to coordinate the resources", ifSupported := true },
  { ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information"], deed := "stores it in the place of what it had received for the same E-UTRA cell, and uses it to coordinate the resources", when := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB") },
  { ie := ["Resource Coordination Transfer Information", "Resource Coordination E-UTRA Cell Information", "E-UTRA PRACH Configuration"], deed := "ignores it", when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.is "Ignore PRACH Configuration" ["true"]) },
  { ie := ["Resource Coordination Transfer Container"], deed := "uses it to receive the MeNB Resource Coordination Information at the gNB that is the secondary node, as in TS 36.423", when := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB") },
  { ie := ["Resource Coordination Transfer Container"], deed := "uses it to receive the MR-DC Resource Coordination Information at the gNB, as in TS 38.423", when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"], deed := "stores it in the context of the UE and uses it as TS 36.300 says" },
  { ie := ["Additional RRM Policy Index"], deed := "stores it in the context of the UE and uses it as TS 36.300 says", ifSupported := true },
  { ie := ["F1-C Transfer Path"], deed := "takes it into account", ifSupported := true },
  { ie := ["F1-C Transfer Path NRDC"], deed := "takes it into account", ifSupported := true },
  { ie := ["MDT Polluted Measurement Indicator"], deed := "takes it into account as TS 38.401 says" },
  { ie := ["SDT Volume Threshold"], deed := "uses it during an SDT transaction to inform the gNB-CU by the UE INACTIVITY NOTIFICATION, as in TS 38.401", ifSupported := true },
  { ie := ["LTM Configuration ID Mapping List"], deed := "takes it as the mapping information of the LTM candidate cells", ifSupported := true },
  { ie := ["DL LBT Failure Information Request"], deed := "considers that the gNB-CU asks for information on DL LBT failures to analyse the MRO events of the UE, and acts as TS 38.401 says", ifSupported := true },
  { ie := ["Path Addition Information", "Direct Path Addition"], deed := "considers that the direct path is to be added for the cell of the SpCell ID, as in TS 38.401, and treats it as a reconfiguration with sync", ifSupported := true },
  { ie := ["Path Addition Information", "Indirect Path Addition"], deed := "considers that the indirect path is to be added for the MP Remote UE over a PC5 link, as in TS 38.401", ifSupported := true },
  { ie := ["Path Addition Information", "N3C Indirect Path Addition"], deed := "considers that the indirect path is to be added for the MP Remote UE over N3C, as in TS 38.401", ifSupported := true },
  { ie := ["UE Multicast MRB to Be Setup List", "MBS PTP Retransmission Tunnel Required"], deed := "triggers the establishment of the F1-U tunnel for MBS PTP retransmission", ifSupported := true },
  { ie := ["UE Multicast MRB to Be Setup List", "MBS PTP Forwarding Tunnel Required Information"], deed := "triggers the establishment of the F1-U tunnel for MBS PTP forwarding", ifSupported := true },
  { ie := ["NR V2X Services Authorized", "Vehicle UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Vehicle UE" ["authorized"], ifSupported := true },
  { ie := ["NR V2X Services Authorized", "Pedestrian UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Pedestrian UE" ["authorized"], ifSupported := true },
  { ie := ["LTE V2X Services Authorized", "Vehicle UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Vehicle UE" ["authorized"], ifSupported := true },
  { ie := ["LTE V2X Services Authorized", "Pedestrian UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Pedestrian UE" ["authorized"], ifSupported := true },
  { ie := ["NR A2X Services Authorized", "Aerial UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Aerial UE" ["authorized"], ifSupported := true },
  { ie := ["NR A2X Services Authorized", "Aerial Controller UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Aerial Controller UE" ["authorized"], ifSupported := true },
  { ie := ["LTE A2X Services Authorized", "Aerial UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Aerial UE" ["authorized"], ifSupported := true },
  { ie := ["LTE A2X Services Authorized", "Aerial Controller UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "Aerial Controller UE" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Direct Discovery"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Direct Discovery" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Direct Communication"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Direct Communication" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 UE-to-Network Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 UE-to-Network Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-3 UE-to-Network Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-3 UE-to-Network Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 Remote UE"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 Remote UE" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 Multi-path"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 Multi-path" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 UE-to-UE Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 UE-to-UE Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 UE-to-UE Remote"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 UE-to-UE Remote" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-3 Multi-Hop UE-to-Network Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-3 Multi-Hop UE-to-Network Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 Multi-Hop UE-to-Network Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 Multi-Hop UE-to-Network Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 Multi-Hop Intermediate UE-to-Network Relay" ["authorized"], ifSupported := true },
  { ie := ["5G ProSe Authorized", "5G ProSe Layer-2 Multi-Hop Remote"], deed := "considers that the UE is authorised for the service that this IE names", when := .is "5G ProSe Layer-2 Multi-Hop Remote" ["authorized"], ifSupported := true },
  { ie := ["LTM Information Setup", "LTM Indicator"], deed := "considers that the request is about LTM for the cell of the SpCell ID", when := .is "LTM Indicator" ["true"], ifSupported := true },
  { ie := ["LTM Information Setup", "LTM Indicator"], deed := "treats it as a reconfiguration with sync, as TS 38.331 defines it", when := .is "LTM Indicator" ["true"], ifSupported := true },
  { ie := ["LTM Information Setup", "LTM Indicator"], deed := "considers that the request is about conditional LTM for the cell of the SpCell ID", when := .is "LTM Indicator" ["C-LTM"], ifSupported := true },
  { ie := ["LTM Information Setup", "Request for L1 Execution Condition"], deed := "generates the L1 execution conditions of the conditional LTM for these candidate cells", when := .is "LTM Indicator" ["C-LTM"] },
  { ie := ["LTM Information Setup", "Reference Configuration", "Reference Configuration Information"], deed := "takes it into account to generate the lower layer configuration of the LTM", ifSupported := true },
  { ie := ["ServingCellMO List"], deed := "selects the servingCellMO once it has determined the list of BWPs of the UE", ifSupported := true },
  { ie := ["SRB to Be Setup List", "Duplication Indication"], deed := "sets up two RLC entities for the SRB", ifSupported := true },
  { ie := ["SRB to Be Setup List", "Additional Duplication Indication"], deed := "sets up for the SRB the RLC entities that it indicates", ifSupported := true },
  { ie := ["SRB to Be Setup List", "SDT RLC Bearer Configuration"], deed := "uses it to transmit the packets of the SDT SRB that the SRB ID names", ifSupported := true },
  { ie := ["DRB to Be Setup List", "SDT RLC Bearer Configuration"], deed := "uses it to transmit the packets of the SDT DRB that the DRB ID names", ifSupported := true },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List"], deed := "sets up two RLC entities for the DRB", when := .fact "the list has two items" },
  { ie := ["DRB to Be Setup List", "UL UP TNL Information to be setup List"], deed := "uses them, with the DL UP TNL Information of its answer, for the packet duplication by CA inside the gNB-DU, as in TS 38.470", when := .fact "the list has two items" },
  { ie := ["DRB to Be Setup List", "Additional PDCP Duplication TNL List"], deed := "sets up one or two more RLC entities for the DRB, one for each item", ifSupported := true },
  { ie := ["DRB to Be Setup List", "Additional PDCP Duplication TNL List"], deed := "uses them, with those of its answer, for the packet duplication by CA inside the gNB-DU, as in TS 38.470", ifSupported := true },
  { ie := ["DRB to Be Setup List", "RLC Duplication Information", "RLC Duplication State List"], deed := "takes it into account when it activates or deactivates the CA based PDCP duplication of the DRB", when := .both (.fact "CA based PDCP duplication is configured for the DRB") (.fact "the DRB has more than two RLC entities"), ifSupported := true },
  { ie := ["CU to DU RRC Information", "CG-ConfigInfo"], deed := "treats it as a reconfiguration with sync, as TS 38.331 defines it", when := .fact "it is for DC operation" },
  { ie := ["CU to DU RRC Information", "Handover Preparation Information"], deed := "treats it as a reconfiguration with sync, as TS 38.331 defines it", when := .fact "the gNB is the master node" },
  { ie := ["CU to DU RRC Information", "Handover Preparation Information"], deed := "takes it as an indication of information on V2X sidelink or NR sidelink, as TS 38.331 defines it", when := .fact "it has information on the sidelink of the UE" },
  { ie := ["CU to DU RRC Information"], deed := "generates the configuration of the cell group as a full configuration", when := .not (.fact "it has the configuration of the source cell group") },
  { ie := ["CU to DU RRC Information", "MeasConfig"], deed := "takes it that the frequencies that this list adds are to be activated", when := .fact "it has a measObjectToAddModList" },
  { ie := ["CU to DU RRC Information", "MeasConfig"], deed := "decides whether measurement gaps are needed" },
  { ie := ["CU to DU RRC Information", "MeasConfig"], deed := "ignores this list", when := .fact "it has a measObjectToRemoveList" },
  { ie := ["CU to DU RRC Information", "musim-CapabilityRestrictionIndication"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["Masked IMEISV"], deed := "uses it to determine the characteristics of the UE for what follows", ifSupported := true },
  { ie := ["RRC-Container"], deed := "sends the RRC message that it holds to the UE over SRB1" },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "UL PDU Session Aggregate Maximum Bit Rate"], deed := "stores it and uses it to police the uplink traffic of the non-GBR bearers of the UE, as in TS 23.501" },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "UL PDU Session Aggregate Maximum Bit Rate"], deed := "stores it and uses it to police the uplink traffic of the non-GBR bearers of the UE, as in TS 23.501" },
  { ie := ["BH RLC Channel to be Setup List", "BH RLC CH QoS", "UL PDU Session Aggregate Maximum Bit Rate"], deed := "stores it and uses it to police the uplink traffic of the non-GBR bearers of the UE, as in TS 23.501" },
  { ie := ["Uu RLC Channel to Be Setup List", "Uu RLC Channel QoS", "UL PDU Session Aggregate Maximum Bit Rate"], deed := "stores it and uses it to police the uplink traffic of the non-GBR bearers of the UE, as in TS 23.501" },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel QoS", "UL PDU Session Aggregate Maximum Bit Rate"], deed := "stores it and uses it to police the uplink traffic of the non-GBR bearers of the UE, as in TS 23.501" },
  { ie := ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"], deed := "stores it and uses it for the non-GBR bearers of the UE" },
  { ie := ["New gNB-CU UE F1AP ID"], deed := "replaces by it the value of the gNB-CU UE F1AP ID that it has received, and uses it in the signalling that follows", ifSupported := true },
  { ie := ["RAN UE ID"], deed := "stores it in the place of what it had received before" },
  { ie := ["Trace Activation"], deed := "starts the trace function that it asks for, as in TS 32.422", when := .not (.inside "Trace Activation" (.has "MDT Configuration")), ifSupported := true },
  { ie := ["Trace Activation", "MDT Configuration", "MDT Activation"], deed := "starts the trace session and the MDT session that are asked for, as in TS 32.422", when := .is "MDT Activation" ["Immediate MDT and Trace"], ifSupported := true },
  { ie := ["Trace Activation", "MDT Configuration", "MDT Activation"], deed := "starts the MDT session that is asked for, as in TS 32.422", when := .is "MDT Activation" ["Immediate MDT only"], ifSupported := true },
  { ie := ["Trace Activation", "Interfaces To Trace"], deed := "ignores it", when := .inside "MDT Configuration" (.is "MDT Activation" ["Immediate MDT only"]), ifSupported := true },
  { ie := ["Trace Activation", "Trace Depth"], deed := "ignores it", when := .inside "MDT Configuration" (.is "MDT Activation" ["Immediate MDT only"]), ifSupported := true },
  { ie := ["Management Based MDT PLMN List"], deed := "stores it in the context of the UE, and lets it decide whether the UE can be selected later for management based MDT, as in TS 32.422", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "QoS Monitoring Request"], deed := "stores it", when := .fact "the DRB of the flow is established" },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "QoS Monitoring Request"], deed := "stores it", when := .fact "the DRB of the flow is established" },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "QoS Monitoring Request"], deed := "measures the delay and monitors the QoS, as in TS 23.501", when := .fact "the DRB of the flow is established", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "QoS Monitoring Request"], deed := "measures the delay and monitors the QoS, as in TS 23.501", when := .fact "the DRB of the flow is established", ifSupported := true },
  { ie := ["Configured BAP Address"], deed := "stores it as the BAP address that is configured for the child IAB-node, and uses it as TS 38.340 says", ifSupported := true },
  { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"], deed := "uses it for the sidelink of the UE in network scheduled mode for NR V2X services", ifSupported := true },
  { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"], deed := "uses it for the sidelink of the UE in network scheduled mode for LTE V2X services", ifSupported := true },
  { ie := ["PC5 Link Aggregate Bit Rate"], deed := "uses it for the sidelink of the UE in network scheduled mode for NR V2X services, as in TS 23.287", ifSupported := true },
  { ie := ["NR UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "uses it for the sidelink of the UE in network scheduled mode for NR A2X services", ifSupported := true },
  { ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate for A2X"], deed := "uses it for the sidelink of the UE in network scheduled mode for LTE A2X services", ifSupported := true },
  { ie := ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], deed := "uses it for the sidelink of the UE in network scheduled mode for 5G ProSe services", ifSupported := true },
  { ie := ["5G ProSe PC5 Link Aggregate Bit Rate"], deed := "uses it for the sidelink of the UE in network scheduled mode for 5G ProSe services, as in TS 23.304", ifSupported := true },
  { ie := ["Conditional Inter-DU Mobility Information"], deed := "considers that the request is about a conditional handover, a conditional addition or change of PSCell or a subsequent CPAC, for the cell of the SpCell ID" },
  { ie := ["Conditional Inter-DU Mobility Information"], deed := "treats it as a reconfiguration with sync, as TS 38.331 defines it" },
  { ie := ["Conditional Inter-DU Mobility Information", "Target gNB-DU UE F1AP ID"], deed := "replaces the conditional handover, the conditional addition or change of PSCell or the subsequent CPAC that it had prepared for this ID and the cell of the SpCell ID", when := .fact "the cell of the SpCell ID was prepared over the same UE-associated signalling connection" },
  { ie := ["Serving NID"], deed := "identifies the serving NPN by it together with the Serving PLMN" },
  { ie := ["Conditional Inter-DU Mobility Information", "S-CPAC Request"], deed := "considers that the procedure is to prepare an S-CPAC", when := .is "S-CPAC Request" ["initiation"], ifSupported := true },
  { ie := ["SCG Activation Request"], deed := "activates the resources of the SCG", when := .is "SCG Activation Request" ["activate SCG"] },
  { ie := ["Old CG-SDT Session Info"], deed := "retrieves, by the two UE F1AP IDs in it, the old context of the UE and the old configuration of its CG-SDT resources", ifSupported := true },
  { ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel ID"], deed := "generates the configuration of the PC5 Relay RLC channel", when := .fact "the UE is a L2 U2U Relay UE, or a L2 Remote UE of a U2U or of a U2N relay" },
  { ie := ["Path Switch Configuration"], deed := "configures with it the switch from a direct path to an indirect one, or from a single-hop indirect path to another indirect one, or from a multi-hop indirect path to a single-hop one, as in TS 38.401 and TS 38.300", ifSupported := true },
  { ie := ["gNB-DU UE Slice Maximum Bit Rate List"], deed := "stores it and uses it to police the uplink traffic of each of these slices, as in TS 23.501", ifSupported := true },
  { ie := ["Multicast MBS Session Setup List"], deed := "stores it and uses it to configure the MBS Session Resources", when := .fact "it applies", ifSupported := true },
  { ie := ["UE Multicast MRB to Be Setup List", "MRB ID"], deed := "takes it into account to configure the MBS Session Resources", when := .fact "it applies", ifSupported := true },
  { ie := ["UE Multicast MRB to Be Setup List", "Source MRB ID"], deed := "finds by it the configuration that the UE has for this MRB in the source cell, and takes it into account to configure the MBS Session Resources", ifSupported := true },
  { ie := ["Network Controlled Repeater Authorized"], deed := "considers that the UE is authorised as a Network Controlled Repeater", when := .is "Network Controlled Repeater Authorized" ["authorized"], ifSupported := true },
  { ie := ["LTM Information Setup", "CSI Resource Configuration"], deed := "generates with it in the CellGroupConfig the configurations of the CSI reporting for LTM, for the candidate cell that is requested", ifSupported := true },
  { ie := ["LTM Information SN Addition", "LTM with SCG Indicator"], deed := "considers that the setup is a part of an LTM of the MCG", when := .is "LTM with SCG Indicator" ["true"], ifSupported := true },
  { ie := ["LTM Information SN Addition", "LTM with SCG Indicator"], deed := "considers that the request is about the addition or the change of a PSCell, for the cell of the SpCell ID", when := .is "LTM with SCG Indicator" ["true"] },
  { ie := ["LTM Information SN Addition", "LTM with SCG Indicator"], deed := "treats it as a reconfiguration with sync, as TS 38.331 defines it", when := .is "LTM with SCG Indicator" ["true"] },
  { ie := ["Ranging and Sidelink Positioning Service Information"], deed := "takes it into account for the Ranging and Sidelink Positioning service of the UE", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "GBR QoS Flow Information", "Monitoring Request on Available Bitrate"], deed := "stores it and monitors the available bitrate, as in TS 23.501", when := .both (.fact "the DRB of the flow is established") (.fact "the flow is a GBR QoS flow"), ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "GBR QoS Flow Information", "Monitoring Request on Available Bitrate"], deed := "stores it and monitors the available bitrate, as in TS 23.501", when := .both (.fact "the DRB of the flow is established") (.fact "the flow is a GBR QoS flow"), ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "MMSID"], deed := "considers that the QoS flow is a part of a multi-modal service, as in TS 23.501 and TS 38.300", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Level QoS Parameters", "MMSID"], deed := "considers that the QoS flow is a part of a multi-modal service, as in TS 23.501 and TS 38.300", ifSupported := true },
  { ie := ["DRB to Be Setup List", "DRB Information", "UE Performance Delay Monitoring"], deed := "stores it and uses it to measure the delay on the DRB", when := .fact "the DRB is established", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT SETUP REQUEST. -/
abbrev ueContextSetupRequestHandling : Rule (Conduct "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextSetupRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7], found := [{ what := "it can establish the context of the UE, with at least one bearer" }, { what := "it can accept the SpCell ID" }], deed := { what := "sends UE CONTEXT SETUP RESPONSE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7], found := [{ what := "it can establish the context of the UE, with at least one bearer" }, { what := "it can accept the SpCell ID" }], deed := { what := "sends UE CONTEXT SETUP RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestHandling.watch : Watch ueContextSetupRequestHandling where read := conduct "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestIncludesRows : List Inclusion := [
  { ie := ["CU to DU RRC Information", "UEAssistanceInformation"], when := .fact "the gNB-CU has received it from the UE" },
  { ie := ["CU to DU RRC Information", "UEAssistanceInformationEUTRA"], when := .fact "the gNB-CU has received it from the UE" },
  { ie := ["CU to DU RRC Information", "CG-ConfigInfo"], when := .both (.fact "it is for sidelink operation") (.fact "the gNB-CU has received from the UE information on its sidelink") },
  { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], when := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB") },
  { ie := ["DRB to Be Setup List", "DRB Information"], when := .fact "the interface is one of the NG-RAN, not of an en-gNB" },
  { ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"], when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.fact "the gNB-CU has received it from an MeNB") },
  { ie := ["RAT-Frequency Priority Information"], when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.fact "the gNB-CU has received it from an MeNB") },
  { ie := ["RAT-Frequency Priority Information", "EN-DC"], when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.fact "the gNB-CU has received it from an MeNB") },
  { ie := ["Additional RRM Policy Index"], when := .fact "the gNB-CU has received it from an MeNB", ifSupported := true },
  { ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.fact "the gNB-CU has it") },
  { ie := ["RAT-Frequency Priority Information"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.fact "the gNB-CU has it") },
  { ie := ["RAT-Frequency Priority Information", "NG-RAN"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.fact "the gNB-CU has it") },
  { ie := ["CU to DU RRC Information", "CG-ConfigInfo"], when := .both (.fact "it is for DC operation") (.fact "the gNB is the secondary node") },
  { ie := ["Resource Coordination Transfer Container"], when := .both (.not (.fact "the interface is one of the NG-RAN, not of an en-gNB")) (.fact "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423") },
  { ie := ["Resource Coordination Transfer Container"], when := .both (.fact "the interface is one of the NG-RAN, not of an en-gNB") (.fact "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423") }]

/-- The IEs that the gNB-CU writes in a UE CONTEXT SETUP REQUEST, or leaves out, in each case. -/
abbrev ueContextSetupRequestIncludes : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.includes ueContextSetupRequestIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes ueContextSetupRequestIncludesRows, right = true
  respected := ueContextSetupRequestAtWork
  broken := ueContextSetupRequestAtWork.lacking [["CU to DU RRC Information", "UEAssistanceInformation"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestIncludes.watch : Watch ueContextSetupRequestIncludes where read := sentAfter "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestTellsRows : List Telling := [
  { ie := ["SRB to Be Setup List", "SRB ID"], fact := "it names SRB0", yes := false },
  { ie := ["DRB to Be Setup List", "DRB Information", "Notification Control"], fact := "the DRB is a GBR bearer" },
  { ie := ["Resource Coordination Transfer Container"], fact := "it is what the gNB-CU has received, passed on as it came" }]

/-- What the gNB-CU says by a UE CONTEXT SETUP REQUEST, or by an IE in it, is so. -/
abbrev ueContextSetupRequestTells : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells ueContextSetupRequestTellsRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextSetupRequestTellsRows, right = true
  respected := ueContextSetupRequestAtWork
  broken := ueContextSetupRequestAtWork.denying "it names SRB0"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestTells.watch : Watch ueContextSetupRequestTells where read := sentAfter "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestHandlingAdvisedRows : List Duty := [
  { ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], deed := "takes charge of the activation and the deactivation of PDCP duplication", when := .is "DC Based Duplication Configured" ["true"] },
  { ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], deed := "takes it into account when it activates or deactivates the DC based PDCP duplication of the DRB" },
  { ie := ["DRB to Be Setup List", "Duplication Activation"], deed := "takes it into account when it activates or deactivates the CA based PDCP duplication of the DRB" }]

/-- What the gNB-DU should do with a UE CONTEXT SETUP REQUEST. -/
abbrev ueContextSetupRequestHandlingAdvised : Rule (Conduct "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.asked ueContextSetupRequestHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupRequestHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DC Based Duplication Configured" "true", word "DL PDCP SN length" "12bits"]]], deed := { what := "takes charge of the activation and the deactivation of PDCP duplication", ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DC Based Duplication Configured" "true", word "DL PDCP SN length" "12bits"]]], deed := { what := "takes charge of the activation and the deactivation of PDCP duplication", yes := false, ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestHandlingAdvised.watch : Watch ueContextSetupRequestHandlingAdvised where read := conduct "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupRequestHandlingAllowedRows : List Duty := [
  { ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"], deed := "uses it to manage the radio resources" },
  { ie := ["Inactivity Monitoring Request"], deed := "considers that the gNB-CU asks it to watch the inactivity of the UE" },
  { ie := ["SCG Activation Request"], deed := "configures with it the resources of the SCG, as in TS 37.340" },
  { ie := ["DRB to Be Setup List", "DRB Information", "Flows Mapped to DRB Item", "QoS Flow Mapping Indication"], deed := "takes it into account that only the uplink or only the downlink of the QoS flow is mapped to the DRB" },
  { ie := ["CU to DU RRC Information"], deed := "generates the configuration of the cell group as a delta configuration", when := .fact "it has the configuration of the source cell group" },
  { ie := ["Serving NID"], deed := "takes the serving NPN into account to establish the context of the UE" },
  { ie := ["Conditional Inter-DU Mobility Information", "Estimated Arrival Probability"], deed := "allocates with it the resources that the UE needs" }]

/-- What the gNB-DU may do with a UE CONTEXT SETUP REQUEST. -/
abbrev ueContextSetupRequestHandlingAllowed : Rule (Conduct "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked ueContextSetupRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]], deed := { what := "uses it to manage the radio resources", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]], deed := { what := "uses it to manage the radio resources", yes := false, ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestHandlingAllowed.watch : Watch ueContextSetupRequestHandlingAllowed where read := conduct "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupResponseHandlingRows : List Duty := [
  { deed := "performs an RRC Reconfiguration or an RRC connection resume, which brings the UE to RRC_CONNECTED as in TS 38.331", when := .both (.not (.fact "it is for an SDT based on RACH")) (.not (.fact "the UE has a servingCellMO of its own for a BWP")) },
  { ie := ["DU To CU RRC Information", "CellGroupConfig"], deed := "passes it to the UE as it is, as in TS 38.331", when := .both (.not (.fact "it is for an SDT based on RACH")) (.not (.fact "the UE has a servingCellMO of its own for a BWP")) },
  { ie := ["DU To CU RRC Information", "CellGroupConfig"], deed := "ignores it", when := .fact "it is for an SDT based on RACH" },
  { ie := ["DU To CU RRC Information", "CellGroupConfig"], deed := "ignores it", when := .fact "the UE has a servingCellMO of its own for a BWP" },
  { ie := ["Configured BWP List"], deed := "takes it into account when it asks the gNB-DU to generate preconfigured measurement gaps for these BWPs", ifSupported := true },
  { ie := ["Resource Coordination Transfer Container"], deed := "transfers it transparently, to coordinate the resources as in TS 36.423 and TS 38.423" },
  { ie := ["SCell Failed To Setup List", "SCell ID"], deed := "considers that the SCell could not be set up, for the cause given" },
  { ie := ["Inactivity Monitoring Response"], deed := "considers that the gNB-DU cannot watch the inactivity of this UE", when := .is "Inactivity Monitoring Response" ["not-supported"] },
  { ie := ["DU To CU RRC Information", "ServCellInfoList"], deed := "takes it into account to generate what it puts in CG-Config or CG-ConfigInfo, as in TS 38.331" },
  { ie := ["Full Configuration"], deed := "considers that the gNB-DU has generated the CellGroupConfig with a full configuration" },
  { ie := ["C-RNTI"], deed := "considers that the gNB-DU has allocated the C-RNTI for this context of the UE" },
  { ie := ["Dedicated SI Delivery Indication"], deed := "takes it into account for the delivery of system information to the UE, as in TS 38.331", ifSupported := true },
  { ie := ["DRB Setup List", "ECN Marking or Congestion Information Reporting Status"], deed := "finds out from it whether ECN marking or the reporting of congestion information is active", ifSupported := true },
  { ie := ["DU To CU RRC Information", "InterFrequencyConfig-NoGap"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["DU To CU RRC Information", "ul-GapFR2-Config"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["DU To CU RRC Information", "TwoPHRModeMCG"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["DU To CU RRC Information", "TwoPHRModeSCG"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["DU To CU RRC Information", "ncd-SSB-RedCapInitialBWP-SDT"], deed := "uses it as TS 38.331 says", ifSupported := true },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition"], deed := "acts on it as TS 38.401 says", ifSupported := true },
  { ie := ["Early Sync Information", "Early UL Sync Configuration"], deed := "takes it as the early UL sync information that the accepted candidate cell of the gNB-DU has generated", ifSupported := true },
  { ie := ["Early Sync Information", "Early UL Sync Configuration for SUL"], deed := "takes it as the early UL sync information for the SUL that the accepted candidate cell of the gNB-DU has generated", ifSupported := true },
  { ie := ["LTM Configuration"], deed := "takes it as the configuration for LTM that the accepted candidate cell of the gNB-DU has generated", ifSupported := true },
  { ie := ["LTM Configuration", "Complete Candidate Configuration Indicator"], deed := "considers that the LTM candidate configuration is a complete one", when := .is "Complete Candidate Configuration Indicator" ["complete"], ifSupported := true },
  { ie := ["S-CPAC Configuration", "Complete Candidate Configuration Indicator"], deed := "considers that the S-CPAC candidate configuration is a complete one", when := .is "Complete Candidate Configuration Indicator" ["complete"], ifSupported := true },
  { ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], deed := "uses them, with the UL UP TNL Information of its request, for the packet duplication by CA inside the gNB-DU, as in TS 38.470", when := .fact "the list has two items" },
  { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], deed := "uses them, with those of its request, for the packet duplication by CA inside the gNB-DU, as in TS 38.470", ifSupported := true }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT SETUP RESPONSE. -/
abbrev ueContextSetupResponseHandling : Rule (Conduct "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextSetupResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7], found := [{ what := "it is for an SDT based on RACH", yes := false }, { what := "the UE has a servingCellMO of its own for a BWP", yes := false }], deed := { what := "performs an RRC Reconfiguration or an RRC connection resume, which brings the UE to RRC_CONNECTED as in TS 38.331" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7], found := [{ what := "it is for an SDT based on RACH", yes := false }, { what := "the UE has a servingCellMO of its own for a BWP", yes := false }], deed := { what := "performs an RRC Reconfiguration or an RRC connection resume, which brings the UE to RRC_CONNECTED as in TS 38.331", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseHandling.watch : Watch ueContextSetupResponseHandling where read := conduct "UE CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def ueContextSetupResponseIncludesRows : List Inclusion := [
  { ie := ["DU To CU RRC Information", "MeasGapConfig"], when := .both (.top (.inside "UE CONTEXT SETUP REQUEST" (.inside "CU to DU RRC Information" (.has "Measurement Timing Configuration")))) (.fact "the gNB-DU has generated measurement gaps from the SMTC of the request") },
  { ie := ["DU To CU RRC Information", "MUSIM-GapConfig"], when := .both (.top (.inside "UE CONTEXT SETUP REQUEST" (.inside "CU to DU RRC Information" (.has "MUSIM-GapConfig")))) (.fact "the gNB-DU has selected from the UEAssistanceInformation another MUSIM gap configuration than that of the request") },
  { ie := ["DU To CU RRC Information", "MUSIM-GapConfig"], when := .both (.not (.top (.inside "UE CONTEXT SETUP REQUEST" (.inside "CU to DU RRC Information" (.has "MUSIM-GapConfig"))))) (.fact "the gNB-DU has selected a MUSIM gap configuration from the UEAssistanceInformation"), ifSupported := true },
  { ie := ["SCG Activation Status"], when := .inside "UE CONTEXT SETUP REQUEST" (.has "SCG Activation Request"), ifSupported := true },
  { ie := ["ServingCellMO-encoded-in-CGC List"], when := .inside "UE CONTEXT SETUP REQUEST" (.has "ServingCellMO List"), ifSupported := true },
  { ie := ["Early Sync Information"], when := .inside "UE CONTEXT SETUP REQUEST" (.has "Early Sync Information Request"), ifSupported := true },
  { ie := ["S-CPAC Configuration", "Reference Configuration Information"], when := .top (.inside "UE CONTEXT SETUP REQUEST" (.inside "Conditional Inter-DU Mobility Information" (.is "S-CPAC Lower Layer Reference Config Request" ["true"]))), ifSupported := true },
  { ie := ["S-CPAC Configuration"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "Conditional Inter-DU Mobility Information" (.is "S-CPAC Lower Layer Reference Config Request" ["true"])), ifSupported := true },
  { ie := ["Requested Target Cell ID"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.is "LTM Indicator" ["true", "C-LTM"])), ifSupported := true },
  { ie := ["LTM Configuration", "L1 Execution Condition List"], when := .top (.inside "UE CONTEXT SETUP REQUEST" (.both (.inside "LTM Information Setup" (.is "LTM Indicator" ["C-LTM"])) (.inside "LTM Information Setup" (.has "Request for L1 Execution Condition")))) },
  { ie := ["LTM Configuration"], when := .inside "UE CONTEXT SETUP REQUEST" (.both (.inside "LTM Information Setup" (.is "LTM Indicator" ["C-LTM"])) (.inside "LTM Information Setup" (.has "Request for L1 Execution Condition"))) },
  { ie := ["LTM Configuration", "Reference Configuration Information"], when := .top (.inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.inside "Reference Configuration" (.is "Request for Lower Layer Configuration" ["true"])))), ifSupported := true },
  { ie := ["LTM Configuration"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.inside "Reference Configuration" (.is "Request for Lower Layer Configuration" ["true"]))), ifSupported := true },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"], when := .top (.inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.is "Request for CSI-RS Resource Configuration for L1 measurements" ["true"]))), ifSupported := true },
  { ie := ["LTM Configuration"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.is "Request for CSI-RS Resource Configuration for L1 measurements" ["true"])), ifSupported := true },
  { ie := ["DU To CU RRC Information", "MeasGapConfig"], when := .both (.top (.inside "UE CONTEXT SETUP REQUEST" (.inside "CU to DU RRC Information" (.has "MeasConfig")))) (.fact "the gNB-DU has decided that measurement gaps are needed") },
  { ie := ["SRB Failed to Setup List"], when := .fact "the gNB-DU has failed to establish an SRB of the request" },
  { ie := ["SRB Setup List"], when := .fact "CA based PDCP duplication is initiated for an SRB that is established" },
  { ie := ["SRB Setup List"], when := .not (.fact "CA based PDCP duplication is initiated for an SRB that is established"), yes := false },
  { ie := ["Requested Target Cell ID"], when := .inside "UE CONTEXT SETUP REQUEST" (.has "Conditional Inter-DU Mobility Information") },
  { ie := ["Requested Target Cell ID"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information SN Addition" (.is "LTM with SCG Indicator" ["true"])) }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextSetupResponseAtWork : MessageSent "UE CONTEXT SETUP RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MeasGapConfig" [1], raw "MUSIM-GapConfig" [1]], num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 21, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "SRB Failed to Setup List" [[num "SRB ID" 7, num "Cause" 7]], list "DRB Failed to Setup List" [[num "DRB ID" 7, num "Cause" 7]], list "BH RLC Channel Setup List" [[num "BH RLC CH ID" 7]], list "SL DRB Setup List" [[num "SL DRB ID" 21]], list "SL DRB Failed To Setup List" [[num "SL DRB ID" 7, num "Cause" 7]], num "Requested Target Cell ID" 7, word "SCG Activation Status" "SCG activated", list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 21]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 21, num "Remote UE Local ID" 7]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Cause" 7]], list "ServingCellMO-encoded-in-CGC List" [[num "servingCellMO" 1]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]], group "LTM Configuration" [num "SSB Information" 7, raw "Reference Configuration Information" [1], num "L1 Execution Condition List" 7, num "CSI-RS Resource Configuration for L1 measurement" 7], group "S-CPAC Configuration" [raw "Reference Configuration Information" [1]], group "UE CONTEXT SETUP REQUEST" [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "MeasConfig" [1], raw "Measurement Timing Configuration" [1]], list "DRB to Be Setup List" [[num "DRB ID" 21, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]], list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]], list "SL DRB to Be Setup List" [[num "SL DRB ID" 21, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 7]]], num "RLC mode" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation", word "S-CPAC Lower Layer Reference Config Request" "true"], word "SCG Activation Request" "activate SCG", list "Uu RLC Channel to Be Setup List" [[num "Uu RLC Channel ID" 21, num "Uu RLC Channel QoS" 7, num "RLC Mode" 7]], list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 21, num "PC5 RLC Channel QoS" 7, num "RLC Mode" 7]], list "ServingCellMO List" [[num "servingCellMO" 1, num "SSB frequency" 1]], group "LTM Information Setup" [word "LTM Indicator" "C-LTM", group "Reference Configuration" [word "Request for Lower Layer Configuration" "true"], word "Request for CSI-RS Resource Configuration for L1 measurements" "true", num "Request for L1 Execution Condition" 7], group "Early Sync Information Request" [word "Request for RACH Configuration" "true", list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 7]]], group "LTM Information SN Addition" [word "LTM with SCG Indicator" "true"]]], facts := [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" }, { what := "this is the EN-DC case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "the UE context is set up" }, { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] }, { what := "these DRBs are established", ie := ["DRB Setup List"] }, { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] }, { what := "the gNB-DU has generated measurement gaps from the SMTC of the request", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has selected from the UEAssistanceInformation another MUSIM gap configuration than that of the request", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "the gNB-DU has selected a MUSIM gap configuration from the UEAssistanceInformation", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["SCG Activation Status"] }, { what := "supports it", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "supports it", ie := ["Early Sync Information"] }, { what := "supports it", ie := ["S-CPAC Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["S-CPAC Configuration"] }, { what := "supports it", ie := ["Requested Target Cell ID"] }, { what := "supports it", ie := ["LTM Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["LTM Configuration"] }, { what := "supports it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"] }, { what := "the gNB-DU has decided that measurement gaps are needed", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has failed to establish an SRB of the request", ie := ["SRB Failed to Setup List"] }, { what := "CA based PDCP duplication is initiated for an SRB that is established", yes := false, ie := ["SRB Setup List"] }, { what := "it has the servingCellMOs that are encoded in the CellGroupConfig", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "the request has two UL UP TNL Information for this DRB", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the list has two items", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, and the gNB-DU supports it", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "the list is there with one or two items", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "it is that of the accepted candidate cell, for an early acquisition of the TA", ie := ["Early Sync Information"] }, { what := "it has done for it what the request asks", ie := ["DRB Setup List", "DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["DRB Failed to Setup List", "DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["BH RLC Channel Setup List", "BH RLC CH ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["SL DRB Setup List", "SL DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["SL DRB Failed To Setup List", "SL DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Uu RLC Channel Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it names all the SRBs of the request that are not established", ie := ["SRB Failed to Setup List"] }, { what := "it could not do for it what the request asks", ie := ["SRB Failed to Setup List", "SRB ID"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["DRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SL DRB Failed To Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["PC5 RLC Channel Failed to be Setup List", "Cause"], place := [1] }, { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] }] }

/-- The IEs that the gNB-DU writes in a UE CONTEXT SETUP RESPONSE, or leaves out, in each case. -/
abbrev ueContextSetupResponseIncludes : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes ueContextSetupResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes ueContextSetupResponseIncludesRows, right = true
  respected := ueContextSetupResponseAtWork
  broken := ueContextSetupResponseAtWork.lacking [["DU To CU RRC Information", "MeasGapConfig"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseIncludes.watch : Watch ueContextSetupResponseIncludes where read := fun l => sentAfter "UE CONTEXT SETUP RESPONSE" l (earlier := ["UE CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def ueContextSetupResponseHandlingAdvisedRows : List Duty := [
  { ie := ["DU To CU RRC Information", "MUSIM-GapConfig"], deed := "uses this value" }]

/-- What the gNB-CU should do with a UE CONTEXT SETUP RESPONSE. -/
abbrev ueContextSetupResponseHandlingAdvised : Rule (Conduct "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked ueContextSetupResponseHandlingAdvisedRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupResponseHandlingAdvisedRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MUSIM-GapConfig" [1]]], deed := { what := "uses this value", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MUSIM-GapConfig" [1]]], deed := { what := "uses this value", yes := false, ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseHandlingAdvised.watch : Watch ueContextSetupResponseHandlingAdvised where read := conduct "UE CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def ueContextSetupResponseTellsRows : List Telling := [
  { ie := ["ServingCellMO-encoded-in-CGC List"], fact := "it has the servingCellMOs that are encoded in the CellGroupConfig" },
  { ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], fact := "the list has two items", when := .fact "the request has two UL UP TNL Information for this DRB" },
  { ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], fact := "the list is there with one or two items", when := .fact "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, and the gNB-DU supports it" },
  { ie := ["Early Sync Information"], fact := "it is that of the accepted candidate cell, for an early acquisition of the TA", when := .inside "UE CONTEXT SETUP REQUEST" (.has "Early Sync Information Request") },
  { ie := ["DRB Setup List", "DRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["DRB Failed to Setup List", "DRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["BH RLC Channel Setup List", "BH RLC CH ID"], fact := "it has done for it what the request asks" },
  { ie := ["BH RLC Channel Failed to be Setup List", "BH RLC CH ID"], fact := "it could not do for it what the request asks" },
  { ie := ["SL DRB Setup List", "SL DRB ID"], fact := "it has done for it what the request asks" },
  { ie := ["SL DRB Failed To Setup List", "SL DRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["Uu RLC Channel Setup List", "Uu RLC Channel ID"], fact := "it has done for it what the request asks" },
  { ie := ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"], fact := "it could not do for it what the request asks" },
  { ie := ["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], fact := "it has done for it what the request asks" },
  { ie := ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"], fact := "it could not do for it what the request asks" },
  { ie := ["SRB Failed to Setup List"], fact := "it names all the SRBs of the request that are not established" },
  { ie := ["SRB Failed to Setup List", "SRB ID"], fact := "it could not do for it what the request asks" },
  { ie := ["SRB Setup List", "SRB ID"], fact := "the SRB is established, and CA based PDCP duplication is initiated for it" },
  { ie := ["SRB Setup List", "LCID"], fact := "it is the logical channel identity of the primary path" },
  { ie := ["Requested Target Cell ID"], fact := "it is the SpCell ID of the request" }]

/-- What the gNB-DU says by a UE CONTEXT SETUP RESPONSE, or by an IE in it, is so. -/
abbrev ueContextSetupResponseTells : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells ueContextSetupResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextSetupResponseTellsRows, right = true
  respected := ueContextSetupResponseAtWork
  broken := ueContextSetupResponseAtWork.denying "it has the servingCellMOs that are encoded in the CellGroupConfig"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseTells.watch : Watch ueContextSetupResponseTells where read := fun l => sentAfter "UE CONTEXT SETUP RESPONSE" l (earlier := ["UE CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def ueContextSetupResponseAccountsRows : List Accounting := [
  { each := [["UE CONTEXT SETUP REQUEST", "DRB to Be Setup List", "DRB ID"]], among := [["DRB Setup List", "DRB ID"], ["DRB Failed to Setup List", "DRB ID"]] },
  { each := [["UE CONTEXT SETUP REQUEST", "BH RLC Channel to be Setup List", "BH RLC CH ID"]], among := [["BH RLC Channel Setup List", "BH RLC CH ID"], ["BH RLC Channel Failed to be Setup List", "BH RLC CH ID"]] },
  { each := [["UE CONTEXT SETUP REQUEST", "SL DRB to Be Setup List", "SL DRB ID"]], among := [["SL DRB Setup List", "SL DRB ID"], ["SL DRB Failed To Setup List", "SL DRB ID"]] },
  { each := [["UE CONTEXT SETUP REQUEST", "Uu RLC Channel to Be Setup List", "Uu RLC Channel ID"]], among := [["Uu RLC Channel Setup List", "Uu RLC Channel ID"], ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"]] },
  { each := [["UE CONTEXT SETUP REQUEST", "PC5 RLC Channel to Be Setup List", "PC5 RLC Channel ID"]], among := [["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"]], once := false }]

/-- What one place of a UE CONTEXT SETUP RESPONSE, or of the request before it, lists is listed in another one. -/
abbrev ueContextSetupResponseAccounts : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ a ∈ ueContextSetupResponseAccountsRows, a.speaks x = true
  demands x := ∀ a ∈ ueContextSetupResponseAccountsRows, a.speaks x = true → a.fits x = true
  respected := ueContextSetupResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MeasGapConfig" [1], raw "MUSIM-GapConfig" [1]], num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 99, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "SRB Failed to Setup List" [[num "SRB ID" 7, num "Cause" 7]], list "DRB Failed to Setup List" [[num "DRB ID" 99, num "Cause" 7]], list "BH RLC Channel Setup List" [[num "BH RLC CH ID" 7]], list "SL DRB Setup List" [[num "SL DRB ID" 21]], list "SL DRB Failed To Setup List" [[num "SL DRB ID" 7, num "Cause" 7]], num "Requested Target Cell ID" 7, word "SCG Activation Status" "SCG activated", list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 21]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 21, num "Remote UE Local ID" 7]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Cause" 7]], list "ServingCellMO-encoded-in-CGC List" [[num "servingCellMO" 1]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]], group "LTM Configuration" [num "SSB Information" 7, raw "Reference Configuration Information" [1], num "L1 Execution Condition List" 7, num "CSI-RS Resource Configuration for L1 measurement" 7], group "S-CPAC Configuration" [raw "Reference Configuration Information" [1]], group "UE CONTEXT SETUP REQUEST" [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "MeasConfig" [1], raw "Measurement Timing Configuration" [1]], list "DRB to Be Setup List" [[num "DRB ID" 21, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]], list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]], list "SL DRB to Be Setup List" [[num "SL DRB ID" 21, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 7]]], num "RLC mode" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation", word "S-CPAC Lower Layer Reference Config Request" "true"], word "SCG Activation Request" "activate SCG", list "Uu RLC Channel to Be Setup List" [[num "Uu RLC Channel ID" 21, num "Uu RLC Channel QoS" 7, num "RLC Mode" 7]], list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 21, num "PC5 RLC Channel QoS" 7, num "RLC Mode" 7]], list "ServingCellMO List" [[num "servingCellMO" 1, num "SSB frequency" 1]], group "LTM Information Setup" [word "LTM Indicator" "C-LTM", group "Reference Configuration" [word "Request for Lower Layer Configuration" "true"], word "Request for CSI-RS Resource Configuration for L1 measurements" "true", num "Request for L1 Execution Condition" 7], group "Early Sync Information Request" [word "Request for RACH Configuration" "true", list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 7]]], group "LTM Information SN Addition" [word "LTM with SCG Indicator" "true"]]], facts := [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" }, { what := "this is the EN-DC case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "the UE context is set up" }, { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] }, { what := "these DRBs are established", ie := ["DRB Setup List"] }, { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] }, { what := "the gNB-DU has generated measurement gaps from the SMTC of the request", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has selected from the UEAssistanceInformation another MUSIM gap configuration than that of the request", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "the gNB-DU has selected a MUSIM gap configuration from the UEAssistanceInformation", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["SCG Activation Status"] }, { what := "supports it", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "supports it", ie := ["Early Sync Information"] }, { what := "supports it", ie := ["S-CPAC Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["S-CPAC Configuration"] }, { what := "supports it", ie := ["Requested Target Cell ID"] }, { what := "supports it", ie := ["LTM Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["LTM Configuration"] }, { what := "supports it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"] }, { what := "the gNB-DU has decided that measurement gaps are needed", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has failed to establish an SRB of the request", ie := ["SRB Failed to Setup List"] }, { what := "CA based PDCP duplication is initiated for an SRB that is established", yes := false, ie := ["SRB Setup List"] }, { what := "it has the servingCellMOs that are encoded in the CellGroupConfig", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "the request has two UL UP TNL Information for this DRB", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the list has two items", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, and the gNB-DU supports it", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "the list is there with one or two items", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "it is that of the accepted candidate cell, for an early acquisition of the TA", ie := ["Early Sync Information"] }, { what := "it has done for it what the request asks", ie := ["DRB Setup List", "DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["DRB Failed to Setup List", "DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["BH RLC Channel Setup List", "BH RLC CH ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["SL DRB Setup List", "SL DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["SL DRB Failed To Setup List", "SL DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Uu RLC Channel Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it names all the SRBs of the request that are not established", ie := ["SRB Failed to Setup List"] }, { what := "it could not do for it what the request asks", ie := ["SRB Failed to Setup List", "SRB ID"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["DRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SL DRB Failed To Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["PC5 RLC Channel Failed to be Setup List", "Cause"], place := [1] }, { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseAccounts.watch : Watch ueContextSetupResponseAccounts where read := fun l => sentAfter "UE CONTEXT SETUP RESPONSE" l (earlier := ["UE CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def ueContextSetupResponseShouldTellRows : List Telling := [
  { ie := ["DRB Failed to Setup List", "Cause"], fact := "the cause is precise enough for the gNB-CU to know why it has failed" },
  { ie := ["SRB Failed to Setup List", "Cause"], fact := "the cause is precise enough for the gNB-CU to know why it has failed" },
  { ie := ["SL DRB Failed To Setup List", "Cause"], fact := "the cause is precise enough for the gNB-CU to know why it has failed" },
  { ie := ["BH RLC Channel Failed to be Setup List", "Cause"], fact := "the cause is precise enough for the gNB-CU to know why it has failed" },
  { ie := ["PC5 RLC Channel Failed to be Setup List", "Cause"], fact := "the cause is precise enough for the gNB-CU to know why it has failed" }]

/-- What the gNB-DU says by a UE CONTEXT SETUP RESPONSE, or by an IE in it, is so. -/
abbrev ueContextSetupResponseShouldTell : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.tells ueContextSetupResponseShouldTellRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextSetupResponseShouldTellRows, right = true
  respected := ueContextSetupResponseAtWork
  broken := ueContextSetupResponseAtWork.denying "the cause is precise enough for the gNB-CU to know why it has failed"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseShouldTell.watch : Watch ueContextSetupResponseShouldTell where read := sentAfter "UE CONTEXT SETUP RESPONSE"

/-- The rows of the rule below. -/
def ueContextSetupResponseValuesRows : List Content := [
  { ie := ["SCG Activation Status"], held := .oneOf [.word "SCG activated"], when := .inside "UE CONTEXT SETUP REQUEST" (.is "SCG Activation Request" ["activate SCG"]) }]

/-- The values that the gNB-DU gives to IEs of a UE CONTEXT SETUP RESPONSE. -/
abbrev ueContextSetupResponseValues : Rule (MessageSent "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ ueContextSetupResponseValuesRows, c.cases x ≠ []
  demands x := x.misfilled ueContextSetupResponseValuesRows = []
  respected := ueContextSetupResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MeasGapConfig" [1], raw "MUSIM-GapConfig" [1]], num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 21, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "SRB Failed to Setup List" [[num "SRB ID" 7, num "Cause" 7]], list "DRB Failed to Setup List" [[num "DRB ID" 7, num "Cause" 7]], list "BH RLC Channel Setup List" [[num "BH RLC CH ID" 7]], list "SL DRB Setup List" [[num "SL DRB ID" 21]], list "SL DRB Failed To Setup List" [[num "SL DRB ID" 7, num "Cause" 7]], num "Requested Target Cell ID" 7, word "SCG Activation Status" "another value", list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 21]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 21, num "Remote UE Local ID" 7]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Cause" 7]], list "ServingCellMO-encoded-in-CGC List" [[num "servingCellMO" 1]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]], group "LTM Configuration" [num "SSB Information" 7, raw "Reference Configuration Information" [1], num "L1 Execution Condition List" 7, num "CSI-RS Resource Configuration for L1 measurement" 7], group "S-CPAC Configuration" [raw "Reference Configuration Information" [1]], group "UE CONTEXT SETUP REQUEST" [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "MeasConfig" [1], raw "Measurement Timing Configuration" [1]], list "DRB to Be Setup List" [[num "DRB ID" 21, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]], list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]], list "SL DRB to Be Setup List" [[num "SL DRB ID" 21, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 7]]], num "RLC mode" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation", word "S-CPAC Lower Layer Reference Config Request" "true"], word "SCG Activation Request" "activate SCG", list "Uu RLC Channel to Be Setup List" [[num "Uu RLC Channel ID" 21, num "Uu RLC Channel QoS" 7, num "RLC Mode" 7]], list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 21, num "PC5 RLC Channel QoS" 7, num "RLC Mode" 7]], list "ServingCellMO List" [[num "servingCellMO" 1, num "SSB frequency" 1]], group "LTM Information Setup" [word "LTM Indicator" "C-LTM", group "Reference Configuration" [word "Request for Lower Layer Configuration" "true"], word "Request for CSI-RS Resource Configuration for L1 measurements" "true", num "Request for L1 Execution Condition" 7], group "Early Sync Information Request" [word "Request for RACH Configuration" "true", list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 7]]], group "LTM Information SN Addition" [word "LTM with SCG Indicator" "true"]]], facts := [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" }, { what := "this is the EN-DC case" }, { what := "this is the NGEN-DC or the NE-DC case" }, { what := "the UE context is set up" }, { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] }, { what := "these DRBs are established", ie := ["DRB Setup List"] }, { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] }, { what := "the gNB-DU has generated measurement gaps from the SMTC of the request", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has selected from the UEAssistanceInformation another MUSIM gap configuration than that of the request", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "the gNB-DU has selected a MUSIM gap configuration from the UEAssistanceInformation", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] }, { what := "supports it", ie := ["SCG Activation Status"] }, { what := "supports it", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "supports it", ie := ["Early Sync Information"] }, { what := "supports it", ie := ["S-CPAC Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["S-CPAC Configuration"] }, { what := "supports it", ie := ["Requested Target Cell ID"] }, { what := "supports it", ie := ["LTM Configuration", "Reference Configuration Information"] }, { what := "supports it", ie := ["LTM Configuration"] }, { what := "supports it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"] }, { what := "the gNB-DU has decided that measurement gaps are needed", ie := ["DU To CU RRC Information", "MeasGapConfig"] }, { what := "the gNB-DU has failed to establish an SRB of the request", ie := ["SRB Failed to Setup List"] }, { what := "CA based PDCP duplication is initiated for an SRB that is established", yes := false, ie := ["SRB Setup List"] }, { what := "it has the servingCellMOs that are encoded in the CellGroupConfig", ie := ["ServingCellMO-encoded-in-CGC List"] }, { what := "the request has two UL UP TNL Information for this DRB", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the list has two items", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] }, { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, and the gNB-DU supports it", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "the list is there with one or two items", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] }, { what := "it is that of the accepted candidate cell, for an early acquisition of the TA", ie := ["Early Sync Information"] }, { what := "it has done for it what the request asks", ie := ["DRB Setup List", "DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["DRB Failed to Setup List", "DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["BH RLC Channel Setup List", "BH RLC CH ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["SL DRB Setup List", "SL DRB ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["SL DRB Failed To Setup List", "SL DRB ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["Uu RLC Channel Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"], place := [1] }, { what := "it has done for it what the request asks", ie := ["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it could not do for it what the request asks", ie := ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"], place := [1] }, { what := "it names all the SRBs of the request that are not established", ie := ["SRB Failed to Setup List"] }, { what := "it could not do for it what the request asks", ie := ["SRB Failed to Setup List", "SRB ID"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["DRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SRB Failed to Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SL DRB Failed To Setup List", "Cause"], place := [1] }, { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["PC5 RLC Channel Failed to be Setup List", "Cause"], place := [1] }, { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseValues.watch : Watch ueContextSetupResponseValues where read := fun l => sentAfter "UE CONTEXT SETUP RESPONSE" l (earlier := ["UE CONTEXT SETUP REQUEST"])

/-! ## 8.3.1.3 Unsuccessful Operation of UE Context Setup -/

/-- The rows of the rule below. -/
def ueContextSetupRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends UE CONTEXT SETUP FAILURE", when := .not (.fact "it can establish the context of the UE, with at least one bearer") },
  { deed := "sends UE CONTEXT SETUP FAILURE", when := .both (.fact "it can establish the context of the UE, with at least one bearer") (.fact "it can accept the SpCell ID"), yes := false }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT SETUP REQUEST. -/
abbrev ueContextSetupRequestHandlingUnsuccessfully : Rule (Conduct "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextSetupRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7], found := [{ what := "it can establish the context of the UE, with at least one bearer", yes := false }], deed := { what := "sends UE CONTEXT SETUP FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7], found := [{ what := "it can establish the context of the UE, with at least one bearer", yes := false }], deed := { what := "sends UE CONTEXT SETUP FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestHandlingUnsuccessfully.watch : Watch ueContextSetupRequestHandlingUnsuccessfully where read := conduct "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupFailureIncludesUnsuccessfullyRows : List Inclusion := [
  { ie := ["Requested Target Cell ID"], when := .inside "UE CONTEXT SETUP REQUEST" (.has "Conditional Inter-DU Mobility Information") },
  { ie := ["Requested Target Cell ID"], when := .inside "UE CONTEXT SETUP REQUEST" (.inside "LTM Information Setup" (.has "LTM Indicator")) },
  { ie := ["Potential SpCell List"], when := .both (.inside "UE CONTEXT SETUP REQUEST" (.has "Candidate SpCell List")) (.fact "the gNB-DU cannot accept the SpCell ID"), ifSupported := true }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def ueContextSetupFailureAtWork : MessageSent "UE CONTEXT SETUP FAILURE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]], num "Requested Target Cell ID" 7, group "UE CONTEXT SETUP REQUEST" [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "Candidate SpCell List" [[num "Candidate SpCell ID" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation"], group "LTM Information Setup" [word "LTM Indicator" "true"]]], facts := [{ what := "the setup of the UE context was unsuccessful" }, { what := "this is the Special Cell of TS 38.321", ie := ["Potential SpCell List", "Potential SpCell ID"], place := [1] }, { what := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave", ie := ["Requested Target Cell ID"] }, { what := "the gNB-DU cannot accept the SpCell ID", ie := ["Potential SpCell List"] }, { what := "supports it", ie := ["Potential SpCell List"] }, { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] }, { what := "the gNB-DU cannot accept the SpCell ID", ie := ["Cause"] }, { what := "it tells why the setup has failed", ie := ["Cause"] }, { what := "its cells go from the one most wanted to the one least wanted", ie := ["Potential SpCell List"] }] }

/-- The IEs that the gNB-DU writes in a UE CONTEXT SETUP FAILURE, or leaves out, in each case. -/
abbrev ueContextSetupFailureIncludesUnsuccessfully : Rule (MessageSent "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "8.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes ueContextSetupFailureIncludesUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.includes ueContextSetupFailureIncludesUnsuccessfullyRows, right = true
  respected := ueContextSetupFailureAtWork
  broken := ueContextSetupFailureAtWork.lacking [["Requested Target Cell ID"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureIncludesUnsuccessfully.watch : Watch ueContextSetupFailureIncludesUnsuccessfully where read := fun l => sentAfter "UE CONTEXT SETUP FAILURE" l (earlier := ["UE CONTEXT SETUP REQUEST"])

/-- The rows of the rule below. -/
def ueContextSetupFailureTellsUnsuccessfullyRows : List Telling := [
  { ie := ["Requested Target Cell ID"], fact := "it is the SpCell ID of the request" },
  { ie := ["Cause"], fact := "it tells why the setup has failed", when := .fact "the gNB-DU cannot accept the SpCell ID" },
  { ie := ["Potential SpCell List"], fact := "its cells go from the one most wanted to the one least wanted" }]

/-- What the gNB-DU says by a UE CONTEXT SETUP FAILURE, or by an IE in it, is so. -/
abbrev ueContextSetupFailureTellsUnsuccessfully : Rule (MessageSent "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "8.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells ueContextSetupFailureTellsUnsuccessfullyRows ≠ []
  demands x := ∀ right ∈ x.tells ueContextSetupFailureTellsUnsuccessfullyRows, right = true
  respected := ueContextSetupFailureAtWork
  broken := ueContextSetupFailureAtWork.denying "it is the SpCell ID of the request"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureTellsUnsuccessfully.watch : Watch ueContextSetupFailureTellsUnsuccessfully where read := sentAfter "UE CONTEXT SETUP FAILURE"

/-- The rows of the rule below. -/
def ueContextSetupFailureHandlingAdvisedUnsuccessfullyRows : List Duty := [
  { ie := ["Potential SpCell List"], deed := "takes it into account to choose a suitable SpCell" },
  { ie := ["Potential SpCell List"], deed := "assumes that the gNB-DU can accept none of the cells of the Candidate SpCell List", when := .not (.inside "Potential SpCell List" (.has "Potential SpCell ID")) }]

/-- What the gNB-CU should do with a UE CONTEXT SETUP FAILURE. -/
abbrev ueContextSetupFailureHandlingAdvisedUnsuccessfully : Rule (Conduct "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "8.3.1.3"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.asked ueContextSetupFailureHandlingAdvisedUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupFailureHandlingAdvisedUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]]], deed := { what := "takes it into account to choose a suitable SpCell", ie := ["Potential SpCell List"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]]], deed := { what := "takes it into account to choose a suitable SpCell", yes := false, ie := ["Potential SpCell List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupFailureHandlingAdvisedUnsuccessfully.watch : Watch ueContextSetupFailureHandlingAdvisedUnsuccessfully where read := conduct "UE CONTEXT SETUP FAILURE"

/-! ## 8.3.1.4 Abnormal Conditions of UE Context Setup -/

/-- The rows of the rule below. -/
def ueContextSetupRequestHandlingAbnormallyRows : List Duty := [
  { ie := ["DRB to Be Setup List", "E-UTRAN QoS"], deed := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", when := .both (.fact "the DRB is a GBR QoS DRB") (.not (.inside "E-UTRAN QoS" (.has "GBR QoS Information"))) },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS"], deed := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", when := .both (.fact "the DRB is a GBR QoS DRB") (.not (.inside "DRB QoS" (.has "GBR QoS Flow Information"))) },
  { ie := ["DRB to Be Setup List", "DRB Information", "DRB QoS", "Dynamic 5QI", "Dynamic 5QI Descriptor", "Delay Critical"], deed := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", when := .both (.is "Delay Critical" ["delay critical"]) (.not (.has "Maximum Data Burst Volume")) },
  { ie := ["SpCell ID"], deed := "ignores this candidate cell", when := .both (.both (.inside "Conditional Inter-DU Mobility Information" (.is "CHO Trigger" ["CHO-replace"])) (.inside "Conditional Inter-DU Mobility Information" (.has "Target gNB-DU UE F1AP ID"))) (.not (.fact "the cell of the SpCell ID was prepared over the same UE-associated signalling connection")) }]

/-- What the gNB-DU does, and does not do, with a UE CONTEXT SETUP REQUEST. -/
abbrev ueContextSetupRequestHandlingAbnormally : Rule (Conduct "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "8.3.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked ueContextSetupRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, group "E-UTRAN QoS" [num "QCI" 1, num "Allocation and Retention Priority" 7], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]]], found := [{ what := "the DRB is a GBR QoS DRB", ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] }], deed := { what := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] } }
  broken := { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, group "E-UTRAN QoS" [num "QCI" 1, num "Allocation and Retention Priority" 7], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]]], found := [{ what := "the DRB is a GBR QoS DRB", ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] }], deed := { what := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", yes := false, ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestHandlingAbnormally.watch : Watch ueContextSetupRequestHandlingAbnormally where read := conduct "UE CONTEXT SETUP REQUEST"

/-- The rows of the rule below. -/
def ueContextSetupResponseHandlingAbnormallyRows : List Duty := [
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Configuration", "CSI-RS Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Semi Persistent CSI-RS Resource Configuration", "CSI-RS Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Periodic CSI-RS Resource Configuration", "CSI-RS Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Semi Persistent CSI-RS Resource Configuration", "CSI-RS Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Set Configuration", "CSI-RS Resource Set to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Semi-Persistent CSI-RS Resource Set Configuration", "CSI-RS Resource Set to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Periodic CSI-RS Resource Set Configuration", "CSI-RS Resource Set to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Semi-Persistent CSI-RS Resource Set Configuration", "CSI-RS Resource Set to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-IM Resource Configuration", "CSI-IM Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Semi-Persistent CSI-IM Resource Configuration", "CSI-IM Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Periodic CSI-IM Resource Configuration", "CSI-IM Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Semi-Persistent CSI-IM Resource Configuration", "CSI-IM Resource to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-IM Resource Configuration", "CSI-IM ResourceSet to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Semi-Persistent CSI-IM Resource Configuration", "CSI-IM ResourceSet to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Periodic CSI-IM Resource Configuration", "CSI-IM ResourceSet to Release List"], deed := "ignores it" },
  { ie := ["LTM Configuration", "CSI-RS Resource Configuration for Early CSI acquisition", "Semi-Persistent CSI-IM Resource Configuration", "CSI-IM ResourceSet to Release List"], deed := "ignores it" }]

/-- What the gNB-CU does, and does not do, with a UE CONTEXT SETUP RESPONSE. -/
abbrev ueContextSetupResponseHandlingAbnormally : Rule (Conduct "UE CONTEXT SETUP RESPONSE") where
  sources := [⟨"38.473", "8.3.1.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked ueContextSetupResponseHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked ueContextSetupResponseHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7, group "LTM Configuration" [num "SSB Information" 7, group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-RS Resource Configuration" [raw "CSI-RS Resource to Release List" [1]]]]], deed := { what := "ignores it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Configuration", "CSI-RS Resource to Release List"] } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7, group "LTM Configuration" [num "SSB Information" 7, group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-RS Resource Configuration" [raw "CSI-RS Resource to Release List" [1]]]]], deed := { what := "ignores it", yes := false, ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Configuration", "CSI-RS Resource to Release List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupResponseHandlingAbnormally.watch : Watch ueContextSetupResponseHandlingAbnormally where read := conduct "UE CONTEXT SETUP RESPONSE"

end FiveG.F1ap
