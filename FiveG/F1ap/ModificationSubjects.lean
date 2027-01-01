import FiveG.F1ap.Modification

/-! F1AP, modification of the UE context: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def ueContextModificationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "this is an NG-RAN case" },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "duplication is configured for the UE" },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 4 4 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] },
    knows 5 5 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "for a handover, this is the target cell", ie := ["SpCell ID"] },
    knows 6 6 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    knows 7 7 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 ueContextModificationRequestExample.message,
    does 9 9 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] },
    does 10 10 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["DRB to Be Setup List", "Duplication Activation"], place := [1] },
    does 11 11 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], place := [1] },
    does 12 12 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["DRB to Be Modified List", "Duplication Activation"], place := [1] },
    knows 13 13 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    knows 14 14 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the EN-DC case" },
    knows 15 15 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 16 16 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "the UE context is modified" },
    knows 17 17 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "these DRBs are established", ie := ["DRB Setup List"] },
    knows 18 18 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] },
    knows 19 19 "gNB-DU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Modified List", "LCID"], place := [1] },
    sends 20 20 "gNB-DU1" "gNB-CU1" 1 ueContextModificationResponseExample.message,
    does 21 21 "gNB-CU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "uses the IE", yes := false, ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] },
    does 22 22 "gNB-CU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "uses the IE", yes := false, ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] },
    does 23 23 "gNB-CU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Setup List", "Peer UE ID"], place := [1] },
    does 24 24 "gNB-CU1" 1 "UE CONTEXT MODIFICATION RESPONSE" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Failed to be Setup List", "Peer UE ID"], place := [1] },
    sends 25 25 "gNB-CU1" "gNB-DU1" 1 ueContextModificationRequestExample.message,
    knows 26 26 "gNB-DU1" 1 "UE CONTEXT MODIFICATION FAILURE" { what := "the modification of the UE context has failed" },
    knows 27 27 "gNB-DU1" 1 "UE CONTEXT MODIFICATION FAILURE" { what := "this is the Special Cell that the UE CONTEXT MODIFICATION REQUEST message gave", ie := ["Requested Target Cell ID"] },
    sends 28 28 "gNB-DU1" "gNB-CU1" 1 ueContextModificationFailureExample.message]
def ueContextModificationRequestSubject : Subject where
  title := "F1AP: UE CONTEXT MODIFICATION REQUEST, UE CONTEXT MODIFICATION RESPONSE, UE CONTEXT MODIFICATION FAILURE"
  members := [⟨ueContextModificationRequestPassage.watch⟩, ⟨ueContextModificationRequestComposition.watch⟩, ⟨ueContextModificationRequestIesInTheirCase.watch⟩, ⟨ueContextModificationRequestIesAllowed.watch⟩, ⟨ueContextModificationRequestContentAsSaid.watch⟩, ⟨ueContextModificationRequestContentAsAdvised.watch⟩, ⟨ueContextModificationRequestAtMostEightDrbs.watch⟩, ⟨ueContextModificationRequestSaysWhatIsSo.watch⟩, ⟨ueContextModificationRequestUse.watch⟩, ⟨ueContextModificationResponsePassage.watch⟩, ⟨ueContextModificationResponseComposition.watch⟩, ⟨ueContextModificationResponseIesInTheirCase.watch⟩, ⟨ueContextModificationResponseContentAsSaid.watch⟩, ⟨ueContextModificationResponseSaysWhatIsSo.watch⟩, ⟨ueContextModificationResponseUse.watch⟩, ⟨ueContextModificationResponseAnswers.watch⟩, ⟨ueContextModificationFailurePassage.watch⟩, ⟨ueContextModificationFailureComposition.watch⟩, ⟨ueContextModificationFailureSaysWhatIsSo.watch⟩, ⟨ueContextModificationFailureAnswers.watch⟩]
  scenario := ueContextModificationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def ueContextModificationRequiredCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    knows 2 2 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the EN-DC case" },
    knows 3 3 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 4 4 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "DL UP TNL Information to be setup List", "DL UP TNL Information"], place := [1, 1] },
    knows 5 5 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the RLC has been re-established at the gNB-DU", ie := ["DRB Required to Be Modified List", "RLC Status"], place := [1] },
    knows 6 6 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of DL PDUs", ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] },
    knows 7 7 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "this is the L2 ID of the parent UE, or of a child UE, in multi-hop relay communication", ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], place := [1] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 ueContextModificationRequiredExample.message,
    does 9 9 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "uses the IE", yes := false, ie := ["DRB Required to Be Modified List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] },
    does 10 10 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Required to be Modified List", "Peer UE ID"], place := [1] },
    does 11 11 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Required to be Released List", "Peer UE ID"], place := [1] },
    knows 12 12 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "duplication is configured for the UE" },
    knows 13 13 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the two F1AP IDs are associated with an L2 U2N Relay UE in multi-hop relay communication" },
    knows 14 14 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "this is the EN-DC case" },
    knows 15 15 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 16 16 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "the modification was successful" },
    knows 17 17 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "these DRBs are modified", ie := ["DRB Modified List"] },
    knows 18 18 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "it is the gNB-CU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "UL UP TNL Information"], place := [1, 1] },
    knows 19 19 "gNB-CU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "it is the gNB-DU endpoint of the F1 transport bearer, for the delivery of UL PDUs", ie := ["DRB Modified List", "Additional PDCP Duplication TNL List", "Additional PDCP Duplication UP TNL Information"], place := [1, 1] },
    sends 20 20 "gNB-CU1" "gNB-DU1" 1 ueContextModificationConfirmExample.message,
    does 21 21 "gNB-DU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "uses the IE", yes := false, ie := ["DRB Modified List", "UL UP TNL Information to be setup List", "DRB Mapping Info"], place := [1, 1] },
    does 22 22 "gNB-DU1" 1 "UE CONTEXT MODIFICATION CONFIRM" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Modified List", "Peer UE ID"], place := [1] },
    sends 23 23 "gNB-DU1" "gNB-CU1" 1 ueContextModificationRequiredExample.message,
    knows 24 24 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REFUSE" { what := "the modification of the UE context was unsuccessful" },
    sends 25 25 "gNB-CU1" "gNB-DU1" 1 ueContextModificationRefuseExample.message]
def ueContextModificationRequiredSubject : Subject where
  title := "F1AP: UE CONTEXT MODIFICATION REQUIRED, UE CONTEXT MODIFICATION CONFIRM, UE CONTEXT MODIFICATION REFUSE"
  members := [⟨ueContextModificationRequiredPassage.watch⟩, ⟨ueContextModificationRequiredComposition.watch⟩, ⟨ueContextModificationRequiredIesInTheirCase.watch⟩, ⟨ueContextModificationRequiredContentAsSaid.watch⟩, ⟨ueContextModificationRequiredSaysWhatIsSo.watch⟩, ⟨ueContextModificationRequiredUse.watch⟩, ⟨ueContextModificationConfirmPassage.watch⟩, ⟨ueContextModificationConfirmComposition.watch⟩, ⟨ueContextModificationConfirmIesInTheirCase.watch⟩, ⟨ueContextModificationConfirmContentAsSaid.watch⟩, ⟨ueContextModificationConfirmSaysWhatIsSo.watch⟩, ⟨ueContextModificationConfirmUse.watch⟩, ⟨ueContextModificationConfirmAnswers.watch⟩, ⟨ueContextModificationRefusePassage.watch⟩, ⟨ueContextModificationRefuseComposition.watch⟩, ⟨ueContextModificationRefuseSaysWhatIsSo.watch⟩, ⟨ueContextModificationRefuseAnswers.watch⟩]
  scenario := ueContextModificationRequiredCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
