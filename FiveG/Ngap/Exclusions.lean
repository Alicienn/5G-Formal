import FiveG.Ngap.Mobility
import FiveG.Ngap.Results
import FiveG.Ngap.Handling

/-! What the text of 38.413 leaves out, as well as what it asks for, in the PDU sessions and the mobility of the UE: an optional IE that a condition keeps out of a response (8.2.1.2, 8.2.3.2), what the source NG-RAN node does not do with a HANDOVER COMMAND or a HANDOVER PREPARATION FAILURE that comes after it cancelled the handover (8.4.1.3),
the No PDU Session Indication IE for a UE that is not a mobile IAB-MT (9.2.3.4), and the two IEs of 9.2 whose presence is conditional, left out when their condition fails (9.2.2.1, 9.2.3.2). -/
namespace FiveG.Ngap

/-! ## 8.2.1.2, 8.2.3.2: the AN Packet Delay Budget Uplink -/

/-- Without a Burst Arrival Time for the QoS flow in the request, the response gives no AN Packet Delay Budget Uplink for it: the text allows this IE only when there is one, and 4.1 keeps out of a response the optional IEs that the text does not call for. -/
abbrev omitsDelayBudgetWithoutBurst : Rule DelayBudgetReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.burstArrivalTime = false
  demands x := x.included = false
  respected := ⟨setup.response, false, false⟩
  broken := ⟨setup.response, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The QoS flows set up or modified with success, as `mayReportAnDelayBudget` reads them. -/
def omitsDelayBudgetWithoutBurst.watch : Watch omitsDelayBudgetWithoutBurst where read := mayReportAnDelayBudget.watch.read

/-! ## 8.4.1.3: after the cancellation of the handover -/

/-- What the source NG-RAN node does upon a HANDOVER COMMAND only when it did not cancel the handover before, asked here for the case where it did. -/
def cancelledActions : List ActionCase :=
  ((mobilityActions ++ advisedActions).filter fun c => c.message == handoverCommand && c.when_.contains .notCancelled).map fun c => { c with when_ := [.cancelled] }

/-- A HANDOVER COMMAND that comes after the source started the Handover Cancel procedure is ignored: the source does none of what the command would call for, such as stopping TNGRELOCprep, starting TNGRELOCOverall or forwarding data. -/
abbrev ignoresCommandAfterCancel : Rule Doing where
  sources := [⟨"38.413", "8.4.1.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (∃ c ∈ cancelledActions, c.covers x = true) ∧ Occasion.notCancelled ∉ x.holds
  demands x := x.done = false
  respected := ⟨handoverCommand, [], none, [.cancelled], "stops the timer TNGRELOCprep", false⟩
  broken := ⟨handoverCommand, [], none, [.cancelled], "starts the timer TNGRELOCOverall", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCommandAfterCancel.watch : Watch ignoresCommandAfterCancel where read := doingsOf cancelledActions

/-- The IEs of a HANDOVER COMMAND that the source uses only when it did not cancel the handover before: ignored otherwise. -/
def cancelledUses : List IgnoreCase :=
  (mobilityUseCases.filter fun c => c.message == handoverCommand && c.when_.contains .notCancelled).map fun c => ⟨c.message, c.path, some .notCancelled⟩

/-- The source uses nothing of a HANDOVER COMMAND that comes after it started the Handover Cancel procedure. -/
abbrev ignoresCommandIesAfterCancel : Rule Use where
  sources := [⟨"38.413", "8.4.1.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ cancelledUses, c.covers x = true
  demands x := x.used = none
  respected := ⟨handoverCommand, ["NAS Security Parameters from NG-RAN"], [], raw "NAS Security Parameters from NG-RAN" [1], "TS 33.501", none⟩
  broken := ⟨handoverCommand, ["NAS Security Parameters from NG-RAN"], [], raw "NAS Security Parameters from NG-RAN" [1], "TS 33.501", some (raw "NAS Security Parameters from NG-RAN" [1])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCommandIesAfterCancel.watch : Watch ignoresCommandIesAfterCancel where read := usesToIgnore cancelledUses ueUseCases

/-- The Cell CAG Information of a HANDOVER PREPARATION FAILURE that comes after the source started the Handover Cancel procedure is not stored: the message is ignored. -/
abbrev keepsCagAfterCancel : Rule Storing where
  sources := [⟨"38.413", "8.4.1.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message = preparationFailure ∧ x.path = inFailureContainer ["Cell CAG Information"] ∧ Circumstance.notCancelled ∉ x.holds
  demands x := x.stored ≠ some x.received
  respected := ⟨preparationFailure, inFailureContainer ["Cell CAG Information"], [.supported], num "Cell CAG Information" 4, none⟩
  broken := ⟨preparationFailure, inFailureContainer ["Cell CAG Information"], [.supported], num "Cell CAG Information" 4, some (num "Cell CAG Information" 4)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsCagAfterCancel.watch : Watch keepsCagAfterCancel where read := storingsOf [⟨preparationFailure, inFailureContainer ["Cell CAG Information"], [.supported, .notCancelled]⟩]

/-! ## 9.2.3.4: the No PDU Session Indication IE -/

def notIabMtCases : List IgnoreCase := [⟨handoverRequest, ["No PDU Session Indication"], some .mobileIabMt⟩]

/-- The No PDU Session Indication IE of a HANDOVER REQUEST counts only for a mobile IAB-MT: for another UE the target NG-RAN node does not use it. -/
abbrev ignoresNoSessionIndicationOtherwise : Rule Use where
  sources := [⟨"38.413", "9.2.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ notIabMtCases, c.covers x = true
  demands x := x.used = none
  respected := ⟨handoverRequest, ["No PDU Session Indication"], [], word "No PDU Session Indication" "true", "mobile IAB-MT without PDU sessions", none⟩
  broken := ⟨handoverRequest, ["No PDU Session Indication"], [], word "No PDU Session Indication" "true", "mobile IAB-MT without PDU sessions", some (word "No PDU Session Indication" "true")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresNoSessionIndicationOtherwise.watch : Watch ignoresNoSessionIndicationOtherwise where read := usesToIgnore notIabMtCases ueUseCases

/-! ## 9.2.2.1, 9.2.3.2: IEs whose condition fails -/

/-- The IEs of 9.2 with the presence C, the message, and the occasion on which their condition fails. -/
def conditionsUnmet : List (String × String × String) := [
  ("INITIAL CONTEXT SETUP REQUEST", "no PDU Session Resource Setup Request List", "UE Aggregate Maximum Bit Rate"),
  ("HANDOVER COMMAND", "handover neither to EPS nor to UTRA", "NAS Security Parameters from NG-RAN")]

/-- An IE whose presence is conditional is left out when its condition is not met: the UE Aggregate Maximum Bit Rate of an INITIAL CONTEXT SETUP REQUEST without PDU sessions to set up, and the NAS Security Parameters from NG-RAN of a HANDOVER COMMAND for a handover that goes neither to EPS nor to UTRA. -/
abbrev omitsWhatItsConditionExcludes : Rule IeOnOccasion where
  sources := [⟨"38.413", "9.1.1"⟩, ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ d ∈ conditionsUnmet, d.1 = x.message ∧ d.2.1 = x.occasion ∧ d.2.2 = x.ie
  demands x := x.included = false
  respected := ⟨handoverCommand, "handover neither to EPS nor to UTRA", "NAS Security Parameters from NG-RAN", true, false⟩
  broken := ⟨contextSetup.request, "no PDU Session Resource Setup Request List", "UE Aggregate Maximum Bit Rate", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def omitsWhatItsConditionExcludes.watch : Watch omitsWhatItsConditionExcludes where
  read := observe fun m =>
    (match m.sending contextSetup.request with
      | some s => if has s.message.ies "PDU Session Resource Setup Request List" then [] else [⟨contextSetup.request, "no PDU Session Resource Setup Request List", "UE Aggregate Maximum Bit Rate", true, has s.message.ies "UE Aggregate Maximum Bit Rate"⟩]
      | none => []) ++
    match m.sending handoverCommand with
      | some s => if ["5GStoEPS", "5GStoUTRA"].any (some · == wordIn s.message.ies "Handover Type") then [] else
          [⟨handoverCommand, "handover neither to EPS nor to UTRA", "NAS Security Parameters from NG-RAN", true, has s.message.ies "NAS Security Parameters from NG-RAN"⟩]
      | none => []

end FiveG.Ngap
