import FiveG.Security.ClauseAdditions

/-! What the first readings of 33.501 6.1.3.2.2, 6.1.5.2, 6.8.1.1.2.1 and 6.9.2.3.2 found missing: what the conditions of these clauses exclude. -/
namespace FiveG.Security

def suciIsNotAskedForAgainCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the UE used its SUCI in the initial NAS message"], no := ["the AUSF indicates success", "the UE used its 5G-GUTI in the initial NAS message"], deeds := ["starts an identification procedure"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its SUCI in the initial NAS message"], no := ["HRES* and HXRES* are equal", "the UE used its 5G-GUTI in the initial NAS message"], deeds := ["starts an identification procedure"] }]

/-- A UE that had named itself with its SUCI, and whose RES* was found wrong, is rejected: the SEAF has the SUCI already, so it does not start an identification procedure to get it. That procedure is for a UE that used its 5G-GUTI. -/
abbrev suciIsNotAskedForAgain : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase suciIsNotAskedForAgainCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its SUCI in the initial NAS message", true), ("the AUSF indicates success", false), ("the UE used its 5G-GUTI in the initial NAS message", false)], deed := "starts an identification procedure", done := false }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its SUCI in the initial NAS message", true), ("the AUSF indicates success", false), ("the UE used its 5G-GUTI in the initial NAS message", false)], deed := "starts an identification procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciIsNotAskedForAgain.watch : Watch suciIsNotAskedForAgain where read := onOccasion "receives the result of an authentication from the AUSF" suciIsNotAskedForAgainCases

def ownFailureWaitsForTheAusfCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["HRES* and HXRES* are equal", "the AUSF has answered"], deeds := ["sends an AUTHENTICATION REJECT", "starts an identification procedure"] }]

/-- Also when its own comparison fails, the SEAF first passes RES* on and waits for the answer of the AUSF: on the response of the UE alone it neither rejects it nor asks for its identity. -/
abbrev ownFailureWaitsForTheAusf : Rule (SecurityStep "receives RES* from the UE") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase ownFailureWaitsForTheAusfCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("HRES* and HXRES* are equal", false), ("the AUSF has answered", false)], deed := "sends an AUTHENTICATION REJECT", done := false }
  broken := { roles := ["SEAF"], facts := [("HRES* and HXRES* are equal", false), ("the AUSF has answered", false)], deed := "sends an AUTHENTICATION REJECT", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownFailureWaitsForTheAusf.watch : Watch ownFailureWaitsForTheAusf where read := onOccasion "receives RES* from the UE" ownFailureWaitsForTheAusfCases

def noTriggerDuringAnAuthenticationCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["a primary authentication of the UE is ongoing"], deeds := ["triggers a primary authentication", "sends the AMF a Nudm_UECM_Re-AuthenticationNotification"] }]

/-- While a primary authentication of the UE goes on, the UDM does not trigger another one, and sends the AMF no notification for it. -/
abbrev noTriggerDuringAnAuthentication : Rule (SecurityStep "has an event that can call for an authentication") where
  sources := [⟨"33.501", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase noTriggerDuringAnAuthenticationCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("a primary authentication of the UE is ongoing", true)], deed := "triggers a primary authentication", done := false }
  broken := { roles := ["UDM"], facts := [("a primary authentication of the UE is ongoing", true)], deed := "triggers a primary authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTriggerDuringAnAuthentication.watch : Watch noTriggerDuringAnAuthentication where read := onOccasion "has an event that can call for an authentication" noTriggerDuringAnAuthenticationCases

def memoryIsNotUsedBesideTheUsimCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports RM parameters storage"], deeds := ["retrieves the native context from its non-volatile memory"] }]

/-- A ME whose USIM can store the RM parameters takes the stored context from the USIM only, and not from its own non-volatile memory. -/
abbrev memoryIsNotUsedBesideTheUsim : Rule (SecurityStep "starts to leave RM-DEREGISTERED in order to register") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase memoryIsNotUsedBesideTheUsimCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true)], deed := "retrieves the native context from its non-volatile memory", done := false }
  broken := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true)], deed := "retrieves the native context from its non-volatile memory", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memoryIsNotUsedBesideTheUsim.watch : Watch memoryIsNotUsedBesideTheUsim where read := onProtectedOccasion "starts to leave RM-DEREGISTERED in order to register" memoryIsNotUsedBesideTheUsimCases

def keySetChangeNeedsTheIndicatorCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the message has the NSCI", "it has another reason to announce a change of the key set"], deeds := ["sets keySetChangeIndicator to true in further handovers"] }]

/-- An acknowledgement without the NSCI gives the target node no reason to set keySetChangeIndicator to true in the handovers that follow. A node that knows of another reason, such as a new KgNB that it got since from a UE context modification, is not judged. -/
abbrev keySetChangeNeedsTheIndicator : Rule (SecurityStep "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase keySetChangeNeedsTheIndicatorCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the message has the NSCI", false), ("it has another reason to announce a change of the key set", false)], deed := "sets keySetChangeIndicator to true in further handovers", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the message has the NSCI", false), ("it has another reason to announce a change of the key set", false)], deed := "sets keySetChangeIndicator to true in further handovers", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keySetChangeNeedsTheIndicator.watch : Watch keySetChangeNeedsTheIndicator where read := onProtectedOccasion "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE" keySetChangeNeedsTheIndicatorCases

/-! ## With the rules on the same occasion -/

theorem anotherAttemptMayFollow_or_suciIsNotAskedForAgain : Apart anotherAttemptMayFollow suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failedAuthenticationActivatesNothing_or_suciIsNotAskedForAgain : Apart failedAuthenticationActivatesNothing suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureGivesNoKamf_or_suciIsNotAskedForAgain : Apart failureGivesNoKamf suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureIsAnswered_or_suciIsNotAskedForAgain : Apart failureIsAnswered suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem gutiIsNotRejectedAtOnce_or_suciIsNotAskedForAgain : Apart gutiIsNotRejectedAtOnce suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem rejectionNeedsAFailure_or_suciIsNotAskedForAgain : Apart rejectionNeedsAFailure suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem seafMakesKamf_or_suciIsNotAskedForAgain : Apart seafMakesKamf suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem securityModeFollowsSuccess_or_suciIsNotAskedForAgain : Apart securityModeFollowsSuccess suciIsNotAskedForAgain := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem seafChecksTheResponse_or_ownFailureWaitsForTheAusf : Apart seafChecksTheResponse ownFailureWaitsForTheAusf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem seafDoesNotMistakeTheResponse_or_ownFailureWaitsForTheAusf : Apart seafDoesNotMistakeTheResponse ownFailureWaitsForTheAusf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem seafForwardsTheResponse_or_ownFailureWaitsForTheAusf : Apart seafForwardsTheResponse ownFailureWaitsForTheAusf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem udmDoesNotNotifyTwo_or_noTriggerDuringAnAuthentication : Apart udmDoesNotNotifyTwo noTriggerDuringAnAuthentication := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem udmMayTrigger_or_noTriggerDuringAnAuthentication : Apart udmMayTrigger noTriggerDuringAnAuthentication := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem udmNotifiesTheAmf_or_noTriggerDuringAnAuthentication : Apart udmNotifiesTheAmf noTriggerDuringAnAuthentication := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem udmSelectsOneAmf_or_noTriggerDuringAnAuthentication : Apart udmSelectsOneAmf noTriggerDuringAnAuthentication := ⟨fun _ => casesApart (by decide +kernel)⟩
def currentContextIsKept_with_memoryIsNotUsedBesideTheUsim : Agree currentContextIsKept memoryIsNotUsedBesideTheUsim := ⟨{ roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("a current 5G NAS security context is available in the ME", true)], deed := "retrieves the native context from its non-volatile memory", done := false }, (by show (_ ∧ _) ∧ _ ∧ _; exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩)⟩
theorem invalidContextIsNotRetrieved_or_memoryIsNotUsedBesideTheUsim : Apart invalidContextIsNotRetrieved memoryIsNotUsedBesideTheUsim := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem storedContextBecomesInvalid_or_memoryIsNotUsedBesideTheUsim : Apart storedContextBecomesInvalid memoryIsNotUsedBesideTheUsim := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem storedContextIsRetrieved_or_memoryIsNotUsedBesideTheUsim : Apart storedContextIsRetrieved memoryIsNotUsedBesideTheUsim := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem newContextIsUsedAtOnce_or_keySetChangeNeedsTheIndicator : Apart newContextIsUsedAtOnce keySetChangeNeedsTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem targetKeepsTheLatestPair_or_keySetChangeNeedsTheIndicator : Apart targetKeepsTheLatestPair keySetChangeNeedsTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩

def furtherConditionsSubject : Subject where
  title := "5G security: what the conditions of an authentication, a registration and a path switch exclude (33.501)"
  members := [⟨suciIsNotAskedForAgain.watch⟩, ⟨ownFailureWaitsForTheAusf.watch⟩, ⟨noTriggerDuringAnAuthentication.watch⟩, ⟨memoryIsNotUsedBesideTheUsim.watch⟩, ⟨keySetChangeNeedsTheIndicator.watch⟩]
  scenario := securityCourse 1 suciIsNotAskedForAgain.respected ++
    securityCourse 2 ownFailureWaitsForTheAusf.respected ++
    securityCourse 3 noTriggerDuringAnAuthentication.respected ++
    securityCourse 4 memoryIsNotUsedBesideTheUsim.respected ++
    securityCourse 5 keySetChangeNeedsTheIndicator.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
