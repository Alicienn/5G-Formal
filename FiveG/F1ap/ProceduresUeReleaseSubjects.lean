import FiveG.F1ap.ProceduresUeRelease

/-! F1AP, the release of the context of a UE, and the changes that the gNB-DU asks for: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextReleaseRequestGnbDuInitiatedProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]] },
  does 2 2 "gNB-CU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "considers that, of what is reserved under these two UE F1AP IDs, the gNB-DU is about to release only the resources for the candidate cells of the list", ie := ["Candidate Cells To Be Cancelled List"] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "UE rejection"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]] },
  finds 6 6 "gNB-CU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  does 7 7 "gNB-CU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  knows 8 8 "gNB-DU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  knows 10 10 "gNB-DU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "it is appropriate to the reason of the request", ie := ["Cause"] },
  sends 11 11 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] }]
def ueContextReleaseRequestGnbDuInitiatedProcedureSubject : Subject where
  title := "F1AP: UE Context Release Request (gNB-DU initiated)"
  members := [⟨ueContextReleaseRequestSignallingInGeneral.watch⟩, ⟨ueContextReleaseRequestPasses.watch⟩, ⟨ueContextReleaseRequestAllowedOccasions.watch⟩, ⟨ueContextReleaseRequestTells.watch⟩, ⟨ueContextReleaseRequestHandling.watch⟩, ⟨ueContextReleaseRequestHandlingAllowed.watch⟩, ⟨ueContextReleaseRequestHandlingAbnormally.watch⟩]
  scenario := ueContextReleaseRequestGnbDuInitiatedProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextReleaseGnbCuInitiatedProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  does 2 2 "gNB-DU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "releases all the resources for signalling and for user data that go with the context" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE COMPLETE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7] },
  finds 4 4 "gNB-CU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "supports it", ie := ["Recommended SSBs for Paging List"] },
  does 5 5 "gNB-CU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "stores it", ie := ["Recommended SSBs for Paging List"] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT RELEASE COMPLETE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Recommended SSBs for Paging List" 7] },
  does 7 7 "gNB-CU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "uses it to help a later paging", ie := ["Recommended SSBs for Paging List"] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]] },
  finds 9 9 "gNB-DU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  does 10 10 "gNB-DU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  knows 11 11 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" },
  sends 12 12 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "UE rejection"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"] },
  knows 13 13 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the gNB-CU rejects the access of the UE" },
  sends 14 14 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "UE rejection"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"] },
  knows 15 15 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "an RRCReestablishmentRequest is not accepted" },
  knows 16 16 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "duplication is configured for the UE" },
  knows 17 17 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
  knows 18 18 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] },
  knows 19 19 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the gNB-CU rejects the access of the UE", ie := ["Cause", "Radio Network Layer", "Radio Network Layer Cause"] },
  sends 20 20 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "UE rejection"]], group "RRC-Container" [group "DL-DCCH-Message" []], num "SRB ID" 7, num "old gNB-DU UE F1AP ID" 7, word "Execute Duplication" "true", word "RRC Delivery Status Request" "true"] }]
def ueContextReleaseGnbCuInitiatedProcedureSubject : Subject where
  title := "F1AP: UE Context Release (gNB-CU initiated)"
  members := [⟨ueContextReleaseCommandSignallingInGeneral.watch⟩, ⟨ueContextReleaseCommandPasses.watch⟩, ⟨ueContextReleaseCommandAllowedOccasions.watch⟩, ⟨ueContextReleaseCommandOccasions.watch⟩, ⟨ueContextReleaseCommandValues.watch⟩, ⟨ueContextReleaseCommandHandling.watch⟩, ⟨ueContextReleaseCompleteHandling.watch⟩, ⟨ueContextReleaseCompleteHandlingAllowed.watch⟩, ⟨ueContextReleaseCommandHandlingAbnormally.watch⟩]
  scenario := ueContextReleaseGnbCuInitiatedProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextModificationRequiredGnbDuInitiatedProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  finds 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it can perform at least one of the changes that are asked for" },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION CONFIRM", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "MeNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7, num "DRB Mapping Info" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7]]]], group "RRC-Container" [group "DL-DCCH-Message" []], word "Execute Duplication" "true", list "PC5 RLC Channel Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Confirmed to Be Modified List" [[num "MRB ID" 7]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7]], num "Cause" 7] },
  does 5 5 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "triggers a PDCP data recovery", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION CONFIRM", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]]]]] },
  finds 7 7 "gNB-DU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the list has two items", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] },
  does 8 8 "gNB-DU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "uses them, with the DL UP TNL Information of its request, for the packet duplication by CA inside the gNB-DU or by multi-path relay, as in TS 38.470", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  finds 10 10 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it can perform at least one of the changes that are asked for", yes := false },
  sends 11 11 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REFUSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] },
  knows 12 12 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
  knows 13 13 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the EN-DC case" },
  knows 14 14 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the NGEN-DC or the NE-DC case" },
  knows 15 15 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], place := [1, 1] },
  knows 16 16 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the RLC has been re-established at the gNB-DU", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] },
  knows 17 17 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] },
  knows 18 18 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication", ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], place := [1] },
  knows 19 19 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"], place := [1] },
  knows 20 20 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Required to be Modified List", "Remote UE Local ID"], place := [1] },
  knows 21 21 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Required to be Released List", "Remote UE Local ID"], place := [1] },
  knows 22 22 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Required to be Released List", "Remote UE Local ID"], place := [1] },
  sends 23 23 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "SgNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Required to Be Modified List" [[num "DRB ID" 7, list "DL UP TNL Information to be setup List" [[num "DL UP TNL Information" 7]], num "RLC Status" 7, list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7, num "BH Information" 7]]]], num "Cause" 7, list "PC5 RLC Channel Required to be Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "PC5 RLC Channel Required to be Released List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Required to Be Modified List" [[num "MRB ID" 7, word "MRB type reconfiguration" "true", num "MRB Reconfigured RLC mode" 7]], list "LTM Configurations to Modify List" [[num "Candidate Cell ID" 7, group "TCI States Configurations List" [group "LTM-TCI-Info" []]]]] },
  knows 24 24 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "duplication is configured for the UE" },
  knows 25 25 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
  knows 26 26 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "this is the EN-DC case" },
  knows 27 27 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "this is the NGEN-DC or the NE-DC case" },
  knows 28 28 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the modification was successful" },
  knows 29 29 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "these DRBs are modified", ie := ["DRB Modified List"] },
  knows 30 30 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], place := [1, 1] },
  knows 31 31 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] },
  knows 32 32 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the gNB-CU has received the MeNB Resource Coordination Information of TS 36.423", ie := ["Resource Coordination Transfer Container"] },
  knows 33 33 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Resource Coordination Transfer Container"] },
  knows 34 34 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the gNB-CU has received the MR-DC Resource Coordination Information of TS 38.423", ie := ["Resource Coordination Transfer Container"] },
  knows 35 35 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the F1AP IDs are those of a U2N Relay UE", ie := ["PC5 RLC Channel Modified List", "Remote UE Local ID"], place := [1] },
  knows 36 36 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the relay has a single hop, or the channel is between the U2N Remote UE and the first U2N Relay UE", ie := ["PC5 RLC Channel Modified List", "Remote UE Local ID"], place := [1] },
  knows 37 37 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the request has two DL UP TNL Information for this DRB, which had already the duplication by CA or by multi-path relay", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] },
  knows 38 38 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the list has two items", ie := ["DRB Modified List", "UL UP TNL Information to be setup List"], place := [1] },
  knows 39 39 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the request has one or two Additional PDCP Duplication UP TNL Information for this DRB, which had already the duplication, and the gNB-CU supports it", ie := ["DRB Modified List"] },
  knows 40 40 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the item of the DRB has one or two Additional PDCP Duplication UP TNL Information", ie := ["DRB Modified List"] },
  knows 41 41 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "it is what the gNB-CU has received, passed on as it came", ie := ["Resource Coordination Transfer Container"] },
  knows 42 42 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the request has for an MRB the MRB type reconfiguration \"true\"", ie := ["UE Multicast MRB Confirmed to Be Modified List"] },
  knows 43 43 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the item of this MRB has the MBS PTP Retransmission Tunnel Required", ie := ["UE Multicast MRB Confirmed to Be Modified List"] },
  sends 44 44 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION CONFIRM", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Resource Coordination Transfer Container" [group "MeNB Resource Coordination Information" [], group "MR-DC Resource Coordination Information" []], list "DRB Modified List" [[num "DRB ID" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7, num "DRB Mapping Info" 7]], list "Additional PDCP Duplication TNL List" [[num "Additional PDCP Duplication UP TNL Information" 7]]]], group "RRC-Container" [group "DL-DCCH-Message" []], word "Execute Duplication" "true", list "PC5 RLC Channel Modified List" [[num "PC5 RLC Channel ID" 7, num "Remote UE Local ID" 7, word "Peer UE ID" "000000000000000000000000"]], list "UE Multicast MRB Confirmed to Be Modified List" [[num "MRB ID" 7]]] }]
def ueContextModificationRequiredGnbDuInitiatedProcedureSubject : Subject where
  title := "F1AP: UE Context Modification Required (gNB-DU initiated)"
  members := [⟨ueContextModificationRequiredSignallingInGeneral.watch⟩, ⟨ueContextModificationRequiredPasses.watch⟩, ⟨ueContextModificationRequiredHandling.watch⟩, ⟨ueContextModificationRequiredHandlingAllowed.watch⟩, ⟨ueContextModificationRequiredIncludes.watch⟩, ⟨ueContextModificationConfirmTells.watch⟩, ⟨ueContextModificationConfirmHandling.watch⟩, ⟨ueContextModificationConfirmIncludes.watch⟩, ⟨ueContextModificationRequiredHandlingUnsuccessfully.watch⟩]
  scenario := ueContextModificationRequiredGnbDuInitiatedProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def ueContextModificationRequiredGnbDuInitiatedProcedure2Course : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7, list "Candidate Cells To Be Cancelled List" [[num "Target Cell ID" 7]]] },
  finds 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the cell was prepared over the same UE-associated signalling connection", yes := false, ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  does 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "ignores this candidate cell", ie := ["Candidate Cells To Be Cancelled List", "Target Cell ID"], place := [1] },
  knows 4 4 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REFUSE" { what := "the modification of the UE context was unsuccessful" },
  knows 5 5 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REFUSE" { what := "it tells why none of the changes is performed", ie := ["Cause"] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REFUSE", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7] }]
def ueContextModificationRequiredGnbDuInitiatedProcedure2Subject : Subject where
  title := "F1AP: UE Context Modification Required (gNB-DU initiated), part 2"
  members := [⟨ueContextModificationRefuseTellsUnsuccessfully.watch⟩, ⟨ueContextModificationRequiredHandlingAbnormally.watch⟩]
  scenario := ueContextModificationRequiredGnbDuInitiatedProcedure2Course
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem ueContextReleaseRequestHandlingOrUeContextReleaseRequestHandlingAllowed : Apart ueContextReleaseRequestHandling ueContextReleaseRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextReleaseRequestHandlingOrUeContextReleaseRequestHandlingAbnormally : Apart ueContextReleaseRequestHandling ueContextReleaseRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextReleaseRequestHandlingAllowedOrUeContextReleaseRequestHandlingAbnormally : Apart ueContextReleaseRequestHandlingAllowed ueContextReleaseRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

def ueContextReleaseCommandAllowedOccasionsOrUeContextReleaseCommandOccasions : Agree ueContextReleaseCommandAllowedOccasions ueContextReleaseCommandOccasions := ⟨{ node := "gNB-CU", known := [{ what := "the setup of the context of the UE is to come, and an older UE-associated logical F1-connection and its resources are to be released first" }, { what := "the gNB-CU rejects the access of the UE" }], sent := true }, by decide +kernel⟩

theorem ueContextReleaseCommandHandlingOrUeContextReleaseCommandHandlingAbnormally : Apart ueContextReleaseCommandHandling ueContextReleaseCommandHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextReleaseCompleteHandlingOrUeContextReleaseCompleteHandlingAllowed : Apart ueContextReleaseCompleteHandling ueContextReleaseCompleteHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingOrUeContextModificationRequiredHandlingAllowed : Apart ueContextModificationRequiredHandling ueContextModificationRequiredHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingOrUeContextModificationRequiredHandlingUnsuccessfully : Apart ueContextModificationRequiredHandling ueContextModificationRequiredHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingOrUeContextModificationRequiredHandlingAbnormally : Apart ueContextModificationRequiredHandling ueContextModificationRequiredHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingAllowedOrUeContextModificationRequiredHandlingUnsuccessfully : Apart ueContextModificationRequiredHandlingAllowed ueContextModificationRequiredHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingAllowedOrUeContextModificationRequiredHandlingAbnormally : Apart ueContextModificationRequiredHandlingAllowed ueContextModificationRequiredHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem ueContextModificationRequiredHandlingUnsuccessfullyOrUeContextModificationRequiredHandlingAbnormally : Apart ueContextModificationRequiredHandlingUnsuccessfully ueContextModificationRequiredHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
