import FiveG.Ausf.Pairs

/-! What the AUSF and its consumers do not do outside the cases that 29.509 names: the removal of the result of an authentication (5.2.2.2.5, 5.2.2.2.6, 5.2.2.4.2), and the keys and the identity in the answer to an authentication that did not succeed (6.1.6.2.7, 6.1.6.2.8). -/
namespace FiveG.Ausf
open FiveG.Sbi

/-! ## The removal of a result -/

/-- None of the cases in which the AMF asks for this removal holds: for the subresource of a UE, neither the purge of the data of the subscriber after a deregistration nor a failure of the NAS security mode control after the authentication; for "prose-auth", no failed authentication of a 5G ProSe UE. -/
def removalWithoutCause (x : AusfDecided .removesResult) : Bool :=
  (x.isNot .purgedAfterDeregistration && x.isNot .securityModeFailed && (x.about == "5g-aka-confirmation" || x.about == "eap-session")) || (x.isNot .proseAuthenticationFailed && x.about == "prose-auth")

/-- The AMF asks the AUSF to have the result of an authentication removed in the cases that the text names, and in no other: a result that is still of use stays in the UDM. -/
abbrev resultIsNotRemovedWithoutCause : Rule (AusfDecided .removesResult) where
  sources := [⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.kind = .nf ∧ x.nfType = "AMF" ∧ removalWithoutCause x = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "eap-session", told := [(.purgedAfterDeregistration, false), (.securityModeFailed, false)], done := false }
  broken := { nfType := "AMF", about := "5g-aka-confirmation", told := [(.purgedAfterDeregistration, false), (.securityModeFailed, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultIsNotRemovedWithoutCause.watch : Watch resultIsNotRemovedWithoutCause where read := ausfDecided .removesResult

/-- The AUSF sends the UDM the DELETE of the result of an authentication after the DELETE of its consumer: not of its own accord, nor for a DELETE that it did not accept. -/
abbrev udmRemovalFollowsARequest : Rule (AusfDecided .removesResultAtUdm) where
  sources := [⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.isNot .removalAccepted = true
  demands x := x.done = false
  respected := { nfType := "AUSF", told := [(.removalAccepted, false)], done := false }
  broken := { nfType := "AUSF", told := [(.removalAccepted, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmRemovalFollowsARequest.watch : Watch udmRemovalFollowsARequest where read := ausfDecided .removesResultAtUdm

/-! ## The answer to an authentication without success -/

/-- The AUSF knows that it did not authenticate the UE, or its answer says that the authentication failed or still goes on. -/
def withoutSuccess {a : String} (x : AusfSent a) : Bool := x.isNot .ueAuthenticated || resultOf x == some "AUTHENTICATION_FAILURE" || resultOf x == some "AUTHENTICATION_ONGOING"

/-- K_SEAF, the MSK and the SUPI are in the answer to a confirmation of 5G AKA, or in an EAP session, for a successful authentication only: when it failed, or is not over, the answer has none of them. -/
abbrev noKeysWithoutSuccess : Rule (AusfSent "keys without a success") where
  sources := [⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.givesStatus [.confirmAka, .continueEap] 200 = true ∧ withoutSuccess x = true
  demands x := ∀ n ∈ ["kseaf", "kSeaf", "msk", "supi"], x.json.has n = false
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 "{\"authResult\":\"AUTHENTICATION_FAILURE\"}", told := [(.ueAuthenticated, false)] }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 ("{\"authResult\":\"AUTHENTICATION_FAILURE\",\"kseaf\":\"" ++ sampleKey ++ "\"}"), told := [(.ueAuthenticated, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noKeysWithoutSuccess.watch : Watch noKeysWithoutSuccess where read := ausfMessages "keys without a success"

/-! ## Together -/

def ausfExclusionsSubject : Subject where
  title := "5G AUSF: what is done in the named cases only"
  members := [⟨resultIsNotRemovedWithoutCause.watch⟩, ⟨udmRemovalFollowsARequest.watch⟩, ⟨noKeysWithoutSuccess.watch⟩]
  scenario := ausfCourseOf 1 resultIsNotRemovedWithoutCause.respected ++ ausfCourseOf 2 udmRemovalFollowsARequest.respected ++ ausfCourseOfMessage 3 noKeysWithoutSuccess.respected
  together := Or.inr (by decide +kernel)

/-- The same subresource is not in a case that asks for its removal and in none. -/
theorem removalHasOneCase {x : AusfDecided .removesResult} (h : removalDue x = true) (g : removalWithoutCause x = true) : False := by
  simp only [removalDue, removalWithoutCause, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h g
  rcases h with ⟨a | a, b⟩ | ⟨a, b⟩ <;> rcases g with ⟨⟨c, d⟩, e⟩ | ⟨c, e⟩
  · exact ausfNeverBoth a c
  · rw [e] at b; exact absurd b (by decide)
  · exact ausfNeverBoth a d
  · rw [e] at b; exact absurd b (by decide)
  · rw [b] at e; exact absurd e (by decide)
  · exact ausfNeverBoth a c
theorem amfRemovesTheResult_or_resultIsNotRemovedWithoutCause : Apart amfRemovesTheResult resultIsNotRemovedWithoutCause := ⟨fun _ h k => removalHasOneCase h.2.2 k.2.2⟩
theorem ausfRemovesTheResultAtTheUdm_or_udmRemovalFollowsARequest : Apart ausfRemovesTheResultAtTheUdm udmRemovalFollowsARequest := ⟨fun _ h k => ausfNeverBoth h.2 k.2⟩

end FiveG.Ausf
