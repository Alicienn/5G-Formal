import FiveG.F1ap.ProceduresUeSetup

/-! F1AP, the setup of the context of a UE: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextSetupProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7] },
  finds 2 2 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it can establish the context of the UE, with at least one bearer" },
  finds 3 3 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it can accept the SpCell ID" },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MeasGapConfig" [1], raw "MUSIM-GapConfig" [1]], num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 21, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "SRB Failed to Setup List" [[num "SRB ID" 7, num "Cause" 7]], list "DRB Failed to Setup List" [[num "DRB ID" 7, num "Cause" 7]], list "BH RLC Channel Setup List" [[num "BH RLC CH ID" 7]], list "SL DRB Setup List" [[num "SL DRB ID" 21]], list "SL DRB Failed To Setup List" [[num "SL DRB ID" 7, num "Cause" 7]], num "Requested Target Cell ID" 7, word "SCG Activation Status" "SCG activated", list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 21]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 21, num "Remote UE Local ID" 7]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Cause" 7]], list "ServingCellMO-encoded-in-CGC List" [[num "servingCellMO" 1]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]], group "LTM Configuration" [num "SSB Information" 7, raw "Reference Configuration Information" [1], num "L1 Execution Condition List" 7, num "CSI-RS Resource Configuration for L1 measurement" 7], group "S-CPAC Configuration" [raw "Reference Configuration Information" [1]]] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DC Based Duplication Configured" "true", word "DL PDCP SN length" "12bits"]]] },
  does 6 6 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "takes charge of the activation and the deactivation of PDCP duplication", ie := ["DRB to Be Setup List", "DC Based Duplication Configured"], place := [1] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]]] },
  does 8 8 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "uses it to manage the radio resources", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7] },
  finds 10 10 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it is for an SDT based on RACH", yes := false },
  finds 11 11 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the UE has a servingCellMO of its own for a BWP", yes := false },
  does 12 12 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "performs an RRC Reconfiguration or an RRC connection resume, which brings the UE to RRC_CONNECTED as in TS 38.331" },
  knows 13 13 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the setup is for a handover or for the addition of a secondary node" },
  knows 14 14 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "at least one DRB is set up for the UE, or at least one BH RLC channel for the IAB-MT", yes := false },
  omits 15 15 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST",
  knows 16 16 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the SA case" },
  knows 17 17 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the NGEN-DC or the NE-DC case" },
  knows 18 18 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] },
  knows 19 19 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "for a handover, this is the target cell", ie := ["SpCell ID"] },
  knows 20 20 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the Special Cell of TS 38.321", ie := ["Candidate SpCell List", "Candidate SpCell ID"], place := [1] },
  knows 21 21 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] },
  knows 22 22 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received it from the UE", ie := ["CU to DU RRC Information", "UEAssistanceInformation"] },
  knows 23 23 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received it from the UE", ie := ["CU to DU RRC Information", "UEAssistanceInformationEUTRA"] },
  knows 24 24 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it is for sidelink operation", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] },
  knows 25 25 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received from the UE information on its sidelink", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] },
  knows 26 26 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", yes := false, ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] },
  knows 27 27 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", yes := false, ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"] },
  knows 28 28 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received it from an MeNB", ie := ["RAT-Frequency Priority Information", "EN-DC", "Subscriber Profile ID for RAT/Frequency priority"] },
  knows 29 29 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received it from an MeNB", ie := ["RAT-Frequency Priority Information"] },
  knows 30 30 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received it from an MeNB", ie := ["Additional RRM Policy Index"] },
  knows 31 31 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "supports it", ie := ["Additional RRM Policy Index"] },
  knows 32 32 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] },
  knows 33 33 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has it", ie := ["RAT-Frequency Priority Information", "NG-RAN", "Index to RAT/Frequency Selection Priority"] },
  knows 34 34 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["RAT-Frequency Priority Information"] },
  knows 35 35 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has it", ie := ["RAT-Frequency Priority Information"] },
  knows 36 36 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it is for DC operation", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] },
  knows 37 37 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB is the secondary node", ie := ["CU to DU RRC Information", "CG-ConfigInfo"] },
  knows 38 38 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423", ie := ["Resource Coordination Transfer Container"] },
  knows 39 39 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Resource Coordination Transfer Container"] },
  knows 40 40 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423", ie := ["Resource Coordination Transfer Container"] },
  knows 41 41 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it names SRB0", yes := false, ie := ["SRB to Be Setup List", "SRB ID"], place := [1] },
  knows 42 42 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it is what the gNB-CU has received, passed on as it came", ie := ["Resource Coordination Transfer Container"] },
  sends 43 43 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "CG-ConfigInfo" [1], raw "UEAssistanceInformation" [1], raw "UEAssistanceInformationEUTRA" [1]], list "Candidate SpCell List" [[num "Candidate SpCell ID" 7]], group "Resource Coordination Transfer Container" [group "MR-DC Resource Coordination Information" []], list "SCell To Be Setup List" [[num "SCell ID" 7, num "SCellIndex" 1]], list "SRB to Be Setup List" [[num "SRB ID" 7, word "Duplication Indication" "true", word "Additional Duplication Indication" "three", group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], list "DRB to Be Setup List" [[num "DRB ID" 7, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, num "Duplication Activation" 7, num "DC Based Duplication Activation" 7, word "DL PDCP SN length" "12bits", num "RLC Duplication Information" 7, group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]], group "RAT-Frequency Priority Information" [group "NG-RAN" [num "Index to RAT/Frequency Selection Priority" 1]], num "gNB-DU UE Aggregate Maximum Bit Rate Uplink" 7, num "Additional RRM Policy Index" 7, list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]]] }]
def ueContextSetupProcedureSubject : Subject where
  title := "F1AP: UE Context Setup"
  members := [⟨ueContextSetupRequestSignallingInGeneral.watch⟩, ⟨ueContextSetupRequestPasses.watch⟩, ⟨ueContextSetupRequestOccasions.watch⟩, ⟨ueContextSetupRequestHandling.watch⟩, ⟨ueContextSetupRequestIncludes.watch⟩, ⟨ueContextSetupRequestTells.watch⟩, ⟨ueContextSetupRequestHandlingAdvised.watch⟩, ⟨ueContextSetupRequestHandlingAllowed.watch⟩, ⟨ueContextSetupResponseHandling.watch⟩]
  scenario := ueContextSetupProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextSetupProcedure2Course : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MUSIM-GapConfig" [1]]] },
  does 2 2 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "uses this value", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7] },
  finds 4 4 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it can establish the context of the UE, with at least one bearer", yes := false },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]], num "Requested Target Cell ID" 7] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, group "CU to DU RRC Information" [raw "MeasConfig" [1], raw "Measurement Timing Configuration" [1]], list "DRB to Be Setup List" [[num "DRB ID" 21, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]], list "BH RLC Channel to be Setup List" [[num "BH RLC CH ID" 7, num "BH RLC CH QoS" 7, num "RLC Mode" 7]], list "SL DRB to Be Setup List" [[num "SL DRB ID" 21, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 7]]], num "RLC mode" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation", word "S-CPAC Lower Layer Reference Config Request" "true"], word "SCG Activation Request" "activate SCG", list "Uu RLC Channel to Be Setup List" [[num "Uu RLC Channel ID" 21, num "Uu RLC Channel QoS" 7, num "RLC Mode" 7]], list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 21, num "PC5 RLC Channel QoS" 7, num "RLC Mode" 7]], list "ServingCellMO List" [[num "servingCellMO" 1, num "SSB frequency" 1]], group "LTM Information Setup" [word "LTM Indicator" "C-LTM", group "Reference Configuration" [word "Request for Lower Layer Configuration" "true"], word "Request for CSI-RS Resource Configuration for L1 measurements" "true", num "Request for L1 Execution Condition" 7], group "Early Sync Information Request" [word "Request for RACH Configuration" "true", list "LTM gNB-DUs List" [[num "LTM gNB-DU ID" 7]]], group "LTM Information SN Addition" [word "LTM with SCG Indicator" "true"]] },
  knows 7 7 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" },
  knows 8 8 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the EN-DC case" },
  knows 9 9 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the NGEN-DC or the NE-DC case" },
  knows 10 10 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the UE context is set up" },
  knows 11 11 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
  knows 12 12 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "these DRBs are established", ie := ["DRB Setup List"] },
  knows 13 13 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] },
  knows 14 14 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU has generated measurement gaps from the SMTC of the request", ie := ["DU To CU RRC Information", "MeasGapConfig"] },
  knows 15 15 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU has selected from the UEAssistanceInformation another MUSIM gap configuration than that of the request", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] },
  knows 16 16 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU has selected a MUSIM gap configuration from the UEAssistanceInformation", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] },
  knows 17 17 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["DU To CU RRC Information", "MUSIM-GapConfig"] },
  knows 18 18 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["SCG Activation Status"] },
  knows 19 19 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["ServingCellMO-encoded-in-CGC List"] },
  knows 20 20 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Early Sync Information"] },
  knows 21 21 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["S-CPAC Configuration", "Reference Configuration Information"] },
  knows 22 22 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["S-CPAC Configuration"] },
  knows 23 23 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Requested Target Cell ID"] },
  knows 24 24 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["LTM Configuration", "Reference Configuration Information"] },
  knows 25 25 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["LTM Configuration"] },
  knows 26 26 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement"] },
  knows 27 27 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU has decided that measurement gaps are needed", ie := ["DU To CU RRC Information", "MeasGapConfig"] },
  knows 28 28 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU has failed to establish an SRB of the request", ie := ["SRB Failed to Setup List"] },
  knows 29 29 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "CA based PDCP duplication is initiated for an SRB that is established", yes := false, ie := ["SRB Setup List"] },
  knows 30 30 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has the servingCellMOs that are encoded in the CellGroupConfig", ie := ["ServingCellMO-encoded-in-CGC List"] },
  knows 31 31 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the request has two UL UP TNL Information for this DRB", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] },
  knows 32 32 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the list has two items", ie := ["DRB Setup List", "DL UP TNL Information to be setup List"], place := [1] },
  knows 33 33 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, and the gNB-DU supports it", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] },
  knows 34 34 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the list is there with one or two items", ie := ["DRB Setup List", "Additional PDCP Duplication TNL List"], place := [1] },
  knows 35 35 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it is that of the accepted candidate cell, for an early acquisition of the TA", ie := ["Early Sync Information"] },
  knows 36 36 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["DRB Setup List", "DRB ID"], place := [1] },
  knows 37 37 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it could not do for it what the request asks", ie := ["DRB Failed to Setup List", "DRB ID"], place := [1] },
  knows 38 38 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["BH RLC Channel Setup List", "BH RLC CH ID"], place := [1] },
  knows 39 39 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["SL DRB Setup List", "SL DRB ID"], place := [1] },
  knows 40 40 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it could not do for it what the request asks", ie := ["SL DRB Failed To Setup List", "SL DRB ID"], place := [1] },
  knows 41 41 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["Uu RLC Channel Setup List", "Uu RLC Channel ID"], place := [1] },
  knows 42 42 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it could not do for it what the request asks", ie := ["Uu RLC Channel Failed to be Setup List", "Uu RLC Channel ID"], place := [1] },
  knows 43 43 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["PC5 RLC Channel Setup List", "PC5 RLC Channel ID"], place := [1] },
  knows 44 44 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it could not do for it what the request asks", ie := ["PC5 RLC Channel Failed to be Setup List", "PC5 RLC Channel ID"], place := [1] },
  knows 45 45 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it names all the SRBs of the request that are not established", ie := ["SRB Failed to Setup List"] },
  knows 46 46 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it could not do for it what the request asks", ie := ["SRB Failed to Setup List", "SRB ID"], place := [1] },
  knows 47 47 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["DRB Failed to Setup List", "Cause"], place := [1] },
  knows 48 48 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SRB Failed to Setup List", "Cause"], place := [1] },
  knows 49 49 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["SL DRB Failed To Setup List", "Cause"], place := [1] },
  knows 50 50 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the cause is precise enough for the gNB-CU to know why it has failed", ie := ["PC5 RLC Channel Failed to be Setup List", "Cause"], place := [1] },
  knows 51 51 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] },
  sends 52 52 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "DU To CU RRC Information" [raw "CellGroupConfig" [1], raw "MeasGapConfig" [1], raw "MUSIM-GapConfig" [1]], num "C-RNTI" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Setup List" [[num "DRB ID" 21, num "LCID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], list "SRB Failed to Setup List" [[num "SRB ID" 7, num "Cause" 7]], list "DRB Failed to Setup List" [[num "DRB ID" 7, num "Cause" 7]], list "BH RLC Channel Setup List" [[num "BH RLC CH ID" 7]], list "SL DRB Setup List" [[num "SL DRB ID" 21]], list "SL DRB Failed To Setup List" [[num "SL DRB ID" 7, num "Cause" 7]], num "Requested Target Cell ID" 7, word "SCG Activation Status" "SCG activated", list "Uu RLC Channel Setup List" [[num "Uu RLC Channel ID" 21]], list "Uu RLC Channel Failed to be Setup List" [[num "Uu RLC Channel ID" 7]], list "PC5 RLC Channel Setup List" [[num "PC5 RLC Channel ID" 21, num "Remote UE Local ID" 7]], list "PC5 RLC Channel Failed to be Setup List" [[num "PC5 RLC Channel ID" 7, num "Cause" 7]], list "ServingCellMO-encoded-in-CGC List" [[num "servingCellMO" 1]], list "Configured BWP List" [[num "BWP-Id" 1, num "BWP Location And Bandwidth" 1]], group "Early Sync Information" [group "TCI States Configurations List" [group "LTM-TCI-Info" []]], group "LTM Configuration" [num "SSB Information" 7, raw "Reference Configuration Information" [1], num "L1 Execution Condition List" 7, num "CSI-RS Resource Configuration for L1 measurement" 7], group "S-CPAC Configuration" [raw "Reference Configuration Information" [1]]] },
  sends 53 53 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "Candidate SpCell List" [[num "Candidate SpCell ID" 7]], group "Conditional Inter-DU Mobility Information" [word "CHO Trigger" "CHO-initiation"], group "LTM Information Setup" [word "LTM Indicator" "true"]] },
  knows 54 54 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "the setup of the UE context was unsuccessful" },
  knows 55 55 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "this is the Special Cell of TS 38.321", ie := ["Potential SpCell List", "Potential SpCell ID"], place := [1] },
  knows 56 56 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave", ie := ["Requested Target Cell ID"] },
  knows 57 57 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "the gNB-DU cannot accept the SpCell ID", ie := ["Potential SpCell List"] },
  knows 58 58 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "supports it", ie := ["Potential SpCell List"] },
  knows 59 59 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "it is the SpCell ID of the request", ie := ["Requested Target Cell ID"] },
  knows 60 60 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "the gNB-DU cannot accept the SpCell ID", ie := ["Cause"] },
  knows 61 61 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "it tells why the setup has failed", ie := ["Cause"] },
  knows 62 62 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "its cells go from the one most wanted to the one least wanted", ie := ["Potential SpCell List"] },
  sends 63 63 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]], num "Requested Target Cell ID" 7] }]
def ueContextSetupProcedure2Subject : Subject where
  title := "F1AP: UE Context Setup, part 2"
  members := [⟨ueContextSetupResponseIncludes.watch⟩, ⟨ueContextSetupResponseHandlingAdvised.watch⟩, ⟨ueContextSetupResponseTells.watch⟩, ⟨ueContextSetupResponseAccounts.watch⟩, ⟨ueContextSetupResponseShouldTell.watch⟩, ⟨ueContextSetupResponseValues.watch⟩, ⟨ueContextSetupRequestHandlingUnsuccessfully.watch⟩, ⟨ueContextSetupFailureIncludesUnsuccessfully.watch⟩, ⟨ueContextSetupFailureTellsUnsuccessfully.watch⟩]
  scenario := ueContextSetupProcedure2Course
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextSetupProcedure3Course : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP FAILURE", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" [[num "Potential SpCell ID" 7]]] },
  does 2 2 "gNB-CU1" 1 "UE CONTEXT SETUP FAILURE" { what := "takes it into account to choose a suitable SpCell", ie := ["Potential SpCell List"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, list "DRB to Be Setup List" [[num "DRB ID" 7, group "E-UTRAN QoS" [num "QCI" 1, num "Allocation and Retention Priority" 7], list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], num "RLC Mode" 7, word "DL PDCP SN length" "12bits"]]] },
  finds 4 4 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the DRB is a GBR QoS DRB", ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] },
  does 5 5 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "reports in the DRB Failed to Setup List of its answer that the DRB is not established, with an appropriate cause", ie := ["DRB to Be Setup List", "E-UTRAN QoS"], place := [1] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP RESPONSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "DU To CU RRC Information" 7, group "LTM Configuration" [num "SSB Information" 7, group "CSI-RS Resource Configuration for L1 measurement" [group "Periodic CSI-RS Resource Configuration" [raw "CSI-RS Resource to Release List" [1]]]]] },
  does 7 7 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "ignores it", ie := ["LTM Configuration", "CSI-RS Resource Configuration for L1 measurement", "Periodic CSI-RS Resource Configuration", "CSI-RS Resource to Release List"] }]
def ueContextSetupProcedure3Subject : Subject where
  title := "F1AP: UE Context Setup, part 3"
  members := [⟨ueContextSetupFailureHandlingAdvisedUnsuccessfully.watch⟩, ⟨ueContextSetupRequestHandlingAbnormally.watch⟩, ⟨ueContextSetupResponseHandlingAbnormally.watch⟩]
  scenario := ueContextSetupProcedure3Course
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem ueContextSetupRequestHandlingOrUeContextSetupRequestHandlingAdvised : Apart ueContextSetupRequestHandling ueContextSetupRequestHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingOrUeContextSetupRequestHandlingAllowed : Apart ueContextSetupRequestHandling ueContextSetupRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingOrUeContextSetupRequestHandlingUnsuccessfully : Apart ueContextSetupRequestHandling ueContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingOrUeContextSetupRequestHandlingAbnormally : Apart ueContextSetupRequestHandling ueContextSetupRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingAdvisedOrUeContextSetupRequestHandlingAllowed : Apart ueContextSetupRequestHandlingAdvised ueContextSetupRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingAdvisedOrUeContextSetupRequestHandlingUnsuccessfully : Apart ueContextSetupRequestHandlingAdvised ueContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingAdvisedOrUeContextSetupRequestHandlingAbnormally : Apart ueContextSetupRequestHandlingAdvised ueContextSetupRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingAllowedOrUeContextSetupRequestHandlingUnsuccessfully : Apart ueContextSetupRequestHandlingAllowed ueContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingAllowedOrUeContextSetupRequestHandlingAbnormally : Apart ueContextSetupRequestHandlingAllowed ueContextSetupRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupResponseHandlingOrUeContextSetupResponseHandlingAdvised : Apart ueContextSetupResponseHandling ueContextSetupResponseHandlingAdvised := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupResponseHandlingOrUeContextSetupResponseHandlingAbnormally : Apart ueContextSetupResponseHandling ueContextSetupResponseHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupResponseHandlingAdvisedOrUeContextSetupResponseHandlingAbnormally : Apart ueContextSetupResponseHandlingAdvised ueContextSetupResponseHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextSetupRequestHandlingUnsuccessfullyOrUeContextSetupRequestHandlingAbnormally : Apart ueContextSetupRequestHandlingUnsuccessfully ueContextSetupRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
