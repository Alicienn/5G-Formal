import FiveG.Nrf.ClauseAdditions
import FiveG.Nrf.DiscoverySelection

/-! What the first readings of 29.510 6.2.3.2.3.1 found missing: the area session of an MBS session, and the PLMN that an SMF gives for a CHF. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-- With `area-session-id`, the NRF returns an MB-SMF that serves the MBS session in this area session now, and no other; when no MB-SMF does, the result is empty. -/
abbrev mbSmfServesTheAreaSession : Rule (NrfSent "MB-SMF of an area session") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "area-session-id" = true ∧ considers x "mbs-session-id-list" = true
  demands x := (∀ p ∈ returnedOnes x, ∀ s ∈ itemsAsked x "mbs-session-id-list", mbsServed x.query p s ≠ some false) ∧
    (candidates x ≠ [] → returnedIds x.json ≠ []) ∧ ((registered x).all (fun p => (itemsAsked x "mbs-session-id-list").all fun s => mbsServed x.query p s == some false) = true → returnedIds x.json = [])
  respected := { sent := finds "MB_SMF" [("mbs-session-id-list", "[{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}}]"), ("area-session-id", "7")] [(profileText instanceOne "MB_SMF" "'mbSmfInfo':{'mbsSessionList':{'1':{'mbsSessionId':{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}},'mbsAreaSessions':{'7':{}}}}}")] (profileText instanceOne "MB_SMF") }
  broken := { sent := finds "MB_SMF" [("mbs-session-id-list", "[{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}}]"), ("area-session-id", "7")] [(profileText instanceOne "MB_SMF" "'mbSmfInfo':{'mbsSessionList':{'1':{'mbsSessionId':{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}},'mbsAreaSessions':{'8':{}}}}}")] (profileText instanceOne "MB_SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfServesTheAreaSession.watch : Watch mbSmfServesTheAreaSession where read := nrfMessages "MB-SMF of an area session"

/-- An SMF that looks for a CHF for a PDU session gives in `chf-supported-plmn` the PLMN that TS 32.255 makes it take. The SMF tells this PLMN as it has found it: the fact "PLMN for the CHF of a PDU session, by TS 32.255 5.1.9.2", as an object with mcc and mnc. Without this fact, the discovery is not for a PDU session or TS 32.255 gives no PLMN. -/
abbrev smfGivesThePlmnOfTheChf : Rule (NrfSent "PLMN that a CHF supports") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ x.sent.sender.nfType = "SMF" ∧ targetIs x ["CHF"] = true ∧ x.known "PLMN for the CHF of a PDU session, by TS 32.255 5.1.9.2" ≠ []
  demands x := ∀ p ∈ x.known "PLMN for the CHF of a PDU session, by TS 32.255 5.1.9.2", ∃ v ∈ x.asked "chf-supported-plmn", sameValue v p = true
  respected := { sent := seeks "CHF" [("chf-supported-plmn", "{'mcc':'123','mnc':'45'}")] [.known "PLMN for the CHF of a PDU session, by TS 32.255 5.1.9.2" (quotes "{'mcc':'123','mnc':'45'}")] { aConsumer with nfType := "SMF" } }
  broken := { sent := seeks "CHF" [] [.known "PLMN for the CHF of a PDU session, by TS 32.255 5.1.9.2" (quotes "{'mcc':'123','mnc':'45'}")] { aConsumer with nfType := "SMF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfGivesThePlmnOfTheChf.watch : Watch smfGivesThePlmnOfTheChf where read := nrfMessages "PLMN that a CHF supports"

def furtherNrfSubject : Subject where
  title := "NRF: discovery of an MB-SMF by area session and of a CHF by PLMN"
  members := [⟨mbSmfServesTheAreaSession.watch⟩, ⟨smfGivesThePlmnOfTheChf.watch⟩]
  scenario := nrfCourseOfMessage 1 mbSmfServesTheAreaSession.respected ++ nrfCourseOfMessage 2 smfGivesThePlmnOfTheChf.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
