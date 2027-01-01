import FiveG.Nrf.Requests
import FiveG.Nrf.BootstrapApi

/-! Two rules beside those of `Requests.lean` and `BootstrapApi.lean`: the services of a SEPP (29.510 5.2.2.1, 5.3.2.1) and what the NRF says of its use of OAuth 2.0 (6.4.6.2.2). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-- The profile of a SEPP has no NF services. The only exception is the mapping of telescopic FQDNs, nsepp-telescopic, which 6.1.6.3.11 and annex D give to the SEPP (problem 29.510/1). -/
abbrev seppHasNoOtherServices : Rule (NrfSent "services of a SEPP") where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.asksFor [.putProfile] = true ∧ x.sent.sender.kind = .sepp ∧ x.relays = none
  demands x := ∀ s ∈ elementsAt x.json "nfServices" ++ elementsAt x.json "nfServiceList", textAt s "serviceName" = some "nsepp-telescopic"
  respected := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SEPP\",\"nfStatus\":\"REGISTERED\"}" (sender := { nrfScp with kind := .sepp, nfType := "SEPP" }) }
  broken := { sent := nrfAsk .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"SEPP\",\"nfStatus\":\"REGISTERED\",\"nfServices\":[{\"serviceName\":\"nsepp-n32\"}]}" (sender := { nrfScp with kind := .sepp, nfType := "SEPP" }) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppHasNoOtherServices.watch : Watch seppHasNoOtherServices where read := nrfMessages "services of a SEPP"

/-- In the bootstrapping information, `oauth2Required` says true for a service of the NRF that requires an authorization based on OAuth 2.0, and false for one that does not. The NRF knows which service does, from the facts "NRF service that requires OAuth 2.0 authorization" and "NRF service that does not require OAuth 2.0 authorization". -/
abbrev oauth2RequirementIsTrue : Rule (NrfSent "truth of the OAuth 2.0 requirement") where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.byNrf = true ∧ x.status = 200 ∧ x.json.has "oauth2Required" = true
  demands x := ∀ m ∈ x.json.values "oauth2Required", ∀ s ∈ (entriesOf m).map (·.1),
    (s ∈ x.known "NRF service that requires OAuth 2.0 authorization" → isTrue m s = true) ∧ (s ∈ x.known "NRF service that does not require OAuth 2.0 authorization" → isTrue m s = false)
  respected := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"oauth2Required\":{\"nnrf-disc\":true}}" [("cache-control", "max-age=3600")] [.known "NRF service that requires OAuth 2.0 authorization" "nnrf-disc"] }
  broken := { sent := nrfReply .bootstrap 200 "{\"_links\":{\"self\":{\"href\":\"https://nrf1.example.com/bootstrapping\"}},\"oauth2Required\":{\"nnrf-disc\":false}}" [("cache-control", "max-age=3600")] [.known "NRF service that requires OAuth 2.0 authorization" "nnrf-disc"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oauth2RequirementIsTrue.watch : Watch oauth2RequirementIsTrue where read := nrfMessages "truth of the OAuth 2.0 requirement"

end FiveG.Nrf
