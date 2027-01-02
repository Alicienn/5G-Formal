import FiveG.Sbi.ClauseAdditions
import FiveG.Sbi.IndirectAnswers
import FiveG.Sbi.Scenarios

/-! What the first readings of 29.500 found missing: that SCPs and SEPPs too can process the standard headers, and the values of two attributes in the error that an SCP sends when it got no suitable access token. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

/-- An SCP and a SEPP too can process the standard headers of tables 5.2.2.2-1 and 5.2.2.2-2: these are for every service based interface. The custom headers are not meant here. -/
abbrev relaysProcessTheStandardHeaders : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ ∃ h ∈ x.capability.header?, h.1 ∈ (if h.2 then standardRequestHeaders else standardResponseHeaders)
  demands x := x.has = true
  respected := ⟨.scp, .processesHeader "via" true, true⟩
  broken := ⟨.sepp, .processesHeader "retry-after" false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysProcessTheStandardHeaders.watch : Watch relaysProcessTheStandardHeaders where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- What makes a rule about a capability say nothing of a header: its condition fails for each header. -/
theorem relays_apart {r : Rule CapabilityTold} (h : ∀ k n q b, ¬ r.applies ⟨k, .processesHeader n q, b⟩) : Apart r relaysProcessTheStandardHeaders :=
  ⟨fun x a b => by
    obtain ⟨k, c, t⟩ := x
    cases c <;> first | exact h _ _ _ _ a | (obtain ⟨_, _, e, _⟩ := b; simp [SbiCapability.header?] at e)⟩
theorem connectionsAreSupported_or_relays : Apart connectionsAreSupported relaysProcessTheStandardHeaders := relays_apart (by simp [isRequiredForConnections])
theorem pushAndServerTestsAreOptional_or_relays : Apart pushAndServerTestsAreOptional relaysProcessTheStandardHeaders := relays_apart (by simp)
theorem cacheDirectivesAreSupported_or_relays : Apart cacheDirectivesAreSupported relaysProcessTheStandardHeaders := relays_apart (by simp [SbiCapability.directive?])
theorem relayForwardsStatusCodes_or_relays : Apart relayForwardsStatusCodes relaysProcessTheStandardHeaders := relays_apart (by simp [SbiCapability.forwarded?])
theorem relayGeneratesStatusCodes_or_relays : Apart relayGeneratesStatusCodes relaysProcessTheStandardHeaders := relays_apart (by simp [SbiCapability.generated?])
theorem scpSupportsTheFactors_or_relays : Apart scpSupportsTheFactors relaysProcessTheStandardHeaders :=
  ⟨fun _ ⟨_, h, hm, hr, hf⟩ ⟨_, k, km, ks⟩ => by
    cases Option.mem_unique hm km
    rw [ite_eq_left hr] at ks
    exact (by decide +kernel : ∀ n ∈ scpFactors, n ∉ standardRequestHeaders) _ hf ks⟩

/-- The values of this attribute of the ProblemDetails. -/
def detailValues (x : SbiSent) (name : String) : List Json := match x.response with | some r => r.json.values name | none => []

/-- With ACCESS_TOKEN_DENIED, accessTokenRequest is the content of the request that the SCP sent to the NRF, and nrfId the FQDN of the NRF that refused, each when it is there. That they are optional is in `tokenRequestMayBeShown`. -/
abbrev tokenRequestIsShownAsItWas : Rule (About "values in the details of the access token request") where
  sources := [⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.cause = some "ACCESS_TOKEN_DENIED" ∧
    (detailValues x.sent "accessTokenRequest" ≠ [] ∧ x.known "content of the access token request to the NRF" ≠ [] ∨ detailValues x.sent "nrfId" ≠ [] ∧ x.known "FQDN of the NRF that refused the access token" ≠ [])
  demands x := (∀ v ∈ detailValues x.sent "accessTokenRequest", ∀ t ∈ x.known "content of the access token request to the NRF", (Json.read (ascii t)).any (Json.same v) = true) ∧
    ∀ v ∈ detailValues x.sent "nrfId", ∀ t ∈ x.known "FQDN of the NRF that refused the access token", v.string? = some t
  respected := { sent := reply anScp 403 [("server", "SCP-scp1.example.com")] [.holds .tokenLacksScopes true, .known "content of the access token request to the NRF" "{\"scope\":\"nudm-sdm\"}", .known "FQDN of the NRF that refused the access token" "nrf1.example.com"] none .delegated "{\"cause\":\"ACCESS_TOKEN_DENIED\",\"accessTokenRequest\":{\"scope\":\"nudm-sdm\"},\"nrfId\":\"nrf1.example.com\"}" }
  broken := { sent := reply anScp 403 [("server", "SCP-scp1.example.com")] [.holds .tokenLacksScopes true, .known "content of the access token request to the NRF" "{\"scope\":\"nudm-sdm\"}", .known "FQDN of the NRF that refused the access token" "nrf1.example.com"] none .delegated "{\"cause\":\"ACCESS_TOKEN_DENIED\",\"nrfId\":\"scp1.example.com\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestIsShownAsItWas.watch : Watch tokenRequestIsShownAsItWas where read := about "values in the details of the access token request"

def furtherServiceSubject : Subject where
  title := "5G services: standard headers at an SCP or a SEPP, and the values in an error about an access token"
  members := [⟨relaysProcessTheStandardHeaders.watch⟩, ⟨tokenRequestIsShownAsItWas.watch⟩]
  scenario := [say 1 1 "SCP" (SbiAct.configured anScp), say 2 2 "SCP" (SbiAct.can (.processesHeader "via" true) true)] ++ courseOfMessage 2 tokenRequestIsShownAsItWas.respected
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
