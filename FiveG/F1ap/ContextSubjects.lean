import FiveG.F1ap.Context

/-! F1AP, setup and release of the UE context: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def ueContextSetupRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is an NG-RAN case" },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the SA case" },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 4 4 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the Special Cell of TS 38.321", ie := ["SpCell ID"] },
    knows 5 5 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "for a handover, this is the target cell", ie := ["SpCell ID"] },
    knows 6 6 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this is the Special Cell of TS 38.321", ie := ["Candidate SpCell List", "Candidate SpCell ID"], place := [1] },
    knows 7 7 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "this identifies an SCell in the gNB", ie := ["SCell To Be Setup List", "SCell ID"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 ueContextSetupRequestExample.message,
    does 9 9 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "uses the IE", yes := false, ie := ["SRB to Be Setup List", "Duplication Indication"], place := [1] },
    does 10 10 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "uses the IE", yes := false, ie := ["DRB to Be Setup List", "Duplication Activation"], place := [1] },
    does 11 11 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "uses the IE", yes := false, ie := ["DRB to Be Setup List", "DC Based Duplication Activation"], place := [1] },
    does 12 12 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "enforces the bit rate", ie := ["gNB-DU UE Aggregate Maximum Bit Rate Uplink"] },
    knows 13 13 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB" },
    knows 14 14 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the EN-DC case" },
    knows 15 15 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the NGEN-DC or the NE-DC case" },
    knows 16 16 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the UE context is set up" },
    knows 17 17 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
    knows 18 18 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "these DRBs are established", ie := ["DRB Setup List"] },
    knows 19 19 "gNB-DU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "this is the LCID of the primary path, or of the split secondary path to fall back to a split bearer, if PDCP duplication applies", ie := ["DRB Setup List", "LCID"], place := [1] },
    sends 20 20 "gNB-DU1" "gNB-CU1" 1 ueContextSetupResponseExample.message,
    does 21 21 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["DRB Setup List", "Additional PDCP Duplication TNL List", "BH Information"], place := [1, 1] },
    does 22 22 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["Uu RLC Channel Setup List"] },
    does 23 23 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["Uu RLC Channel Failed to be Setup List"] },
    does 24 24 "gNB-CU1" 1 "UE CONTEXT SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel Setup List", "Remote UE Local ID"], place := [1] },
    sends 25 25 "gNB-CU1" "gNB-DU1" 1 ueContextSetupRequestExample.message,
    knows 26 26 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "the setup of the UE context was unsuccessful" },
    knows 27 27 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "this is the Special Cell of TS 38.321", ie := ["Potential SpCell List", "Potential SpCell ID"], place := [1] },
    knows 28 28 "gNB-DU1" 1 "UE CONTEXT SETUP FAILURE" { what := "this is the Special Cell that the UE CONTEXT SETUP REQUEST message gave", ie := ["Requested Target Cell ID"] },
    sends 29 29 "gNB-DU1" "gNB-CU1" 1 ueContextSetupFailureExample.message]
def ueContextSetupRequestSubject : Subject where
  title := "F1AP: UE CONTEXT SETUP REQUEST, UE CONTEXT SETUP RESPONSE, UE CONTEXT SETUP FAILURE"
  members := [⟨ueContextSetupRequestPassage.watch⟩, ⟨ueContextSetupRequestComposition.watch⟩, ⟨ueContextSetupRequestIesInTheirCase.watch⟩, ⟨ueContextSetupRequestContentAsSaid.watch⟩, ⟨ueContextSetupRequestContentAsAdvised.watch⟩, ⟨ueContextSetupRequestAtMostEightDrbs.watch⟩, ⟨ueContextSetupRequestSaysWhatIsSo.watch⟩, ⟨ueContextSetupRequestUse.watch⟩, ⟨ueContextSetupResponsePassage.watch⟩, ⟨ueContextSetupResponseComposition.watch⟩, ⟨ueContextSetupResponseIesInTheirCase.watch⟩, ⟨ueContextSetupResponseContentAsSaid.watch⟩, ⟨ueContextSetupResponseSaysWhatIsSo.watch⟩, ⟨ueContextSetupResponseUse.watch⟩, ⟨ueContextSetupResponseAnswers.watch⟩, ⟨ueContextSetupFailurePassage.watch⟩, ⟨ueContextSetupFailureComposition.watch⟩, ⟨ueContextSetupFailureSaysWhatIsSo.watch⟩, ⟨ueContextSetupFailureAnswers.watch⟩]
  scenario := ueContextSetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def ueContextReleaseRequestCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 ueContextReleaseRequestExample.message]
def ueContextReleaseRequestSubject : Subject where
  title := "F1AP: UE CONTEXT RELEASE REQUEST"
  members := [⟨ueContextReleaseRequestPassage.watch⟩, ⟨ueContextReleaseRequestComposition.watch⟩]
  scenario := ueContextReleaseRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def ueContextReleaseCommandCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "an RRCReestablishmentRequest is not accepted" },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "duplication is configured for the UE" },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    knows 4 4 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 ueContextReleaseCommandExample.message,
    does 6 6 "gNB-DU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "sends the RRC message on this SRB", ie := ["SRB ID"] },
    knows 7 7 "gNB-DU1" 1 "UE CONTEXT RELEASE COMPLETE" { what := "the release asked for is done" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 ueContextReleaseCompleteExample.message]
def ueContextReleaseCommandSubject : Subject where
  title := "F1AP: UE CONTEXT RELEASE COMMAND, UE CONTEXT RELEASE COMPLETE"
  members := [⟨ueContextReleaseCommandPassage.watch⟩, ⟨ueContextReleaseCommandComposition.watch⟩, ⟨ueContextReleaseCommandIesInTheirCase.watch⟩, ⟨ueContextReleaseCommandContentAsSaid.watch⟩, ⟨ueContextReleaseCommandSaysWhatIsSo.watch⟩, ⟨ueContextReleaseCommandUse.watch⟩, ⟨ueContextReleaseCompletePassage.watch⟩, ⟨ueContextReleaseCompleteComposition.watch⟩, ⟨ueContextReleaseCompleteSaysWhatIsSo.watch⟩, ⟨ueContextReleaseCompleteAnswers.watch⟩]
  scenario := ueContextReleaseCommandCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
