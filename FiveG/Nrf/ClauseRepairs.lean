import FiveG.Nrf.BootstrapApi
import FiveG.Nrf.Requests

/-! What the first readings of 29.510 found missing: the heart-beat that modifies nothing (5.2.2.3.2), and the identities of the NRF in the bootstrapping information (5.5.1). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-- A heart-beat that leaves every attribute of the profile as it is has no If-Match header. 5.2.2.3.2 says so of this heart-beat only. -/
abbrev emptyHeartBeatHasNoPrecondition : Rule (NrfSent "precondition of a heart-beat that modifies nothing") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.heartBeat] = true ∧ x.is .nothingModified = true
  demands x := x.header "if-match" = none
  respected := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]", told := [(.nothingModified, true)] }
  broken := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]" (headers := [("if-match", "7")]), told := [(.nothingModified, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyHeartBeatHasNoPrecondition.watch : Watch emptyHeartBeatHasNoPrecondition where read := nrfMessages "precondition of a heart-beat that modifies nothing"

/-- Beside the links to its services, the answer of an NRF to a bootstrapping request may tell who the NRF is: its NF instance identity and, when it belongs to an NRF set, the identity of this set. The table of the bootstrapping information leaves both optional. -/
abbrev bootstrappingMayTellWhoTheNrfIs : Rule (NrfSent "identities of the nrf in bootstrapping") where
  sources := [⟨"29.510", "5.5.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.byNrf = true ∧ x.status = 200
  demands x := (textAt x.json "nrfInstanceId").isSome = true ∧ (x.is .nrfInSet = true → (textAt x.json "nrfSetId").isSome = true)
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"nrfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nrfSetId\":\"set1.nrfset.5gc.mnc012.mcc345\"}", told := [(.nrfInSet, true)] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"nrfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}", told := [(.nrfInSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrappingMayTellWhoTheNrfIs.watch : Watch bootstrappingMayTellWhoTheNrfIs where read := nrfMessages "identities of the nrf in bootstrapping"

/-- A consumer sends a heart-beat that changes nothing; the NRF tells who it is in its bootstrapping information. -/
def nrfRepairSubject : Subject where
  title := "5G NRF: an empty heart-beat, and who the NRF is"
  members := [⟨emptyHeartBeatHasNoPrecondition.watch⟩, ⟨bootstrappingMayTellWhoTheNrfIs.watch⟩]
  scenario := nrfCourseOfMessage 1 emptyHeartBeatHasNoPrecondition.respected ++ nrfCourseOfMessage 2 bootstrappingMayTellWhoTheNrfIs.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
