import FiveG.Eir.Check
import FiveG.Sbi.Confined

/-! What the first readings of 29.511 found missing: the media type of a redirection, `supported-features` once at most, and the URI that an SCP gives. -/
namespace FiveG.Eir
open FiveG.Sbi
open FiveG.Nrf (textAt)

/-- A body in an answer 307 or 308 of the 5G-EIR has the Content-Type "application/json" when it is a RedirectResponse, which its attributes `targetScp` or `targetSepp` show. Any other JSON body has this type, or "application/problem+json" for problem details: 29.500 gives these to a client without the feature for redirections. -/
abbrev redirectionBodyHasItsMediaType : Rule (EirSent "media type of the body of a redirection") where
  sources := [⟨"29.511", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := eirSendsElsewhere x = true ∧ x.sent.body ≠ []
  demands x := (x.header "content-type").map Nssf.mediaTypeOf = some "application/json" ∨
    (x.json.has "targetScp" = false ∧ x.json.has "targetSepp" = false ∧ (x.header "content-type").map Nssf.mediaTypeOf = some "application/problem+json")
  respected := { sent := eirAnswer eirAsk 307 "{\"targetSepp\":\"https://sepp2.example.com\"}" [("location", otherEir)] }
  broken := { sent := { eirAnswer eirAsk 307 with response := some { status := 307, headers := [("content-type", "text/plain"), ("location", otherEir)], body := ascii "{\"targetSepp\":\"https://sepp2.example.com\"}" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionBodyHasItsMediaType.watch : Watch redirectionBodyHasItsMediaType where read := eirMessages "media type of the body of a redirection"

/-- A check has `supported-features` once at most. When it has to be there, or not, is in `eirFeaturesAreTold` and in the rule for a consumer without features. -/
abbrev featuresAreGivenOnce : Rule (EirSent "number of supported-features in a check") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksCheck = true
  demands x := (x.parameter "supported-features").length ≤ 1
  respected := { sent := eirAsk ("pei=" ++ samplePei ++ "&supported-features=1") }
  broken := { sent := eirAsk ("pei=" ++ samplePei ++ "&supported-features=1&supported-features=2") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresAreGivenOnce.watch : Watch featuresAreGivenOnce where read := eirMessages "number of supported-features in a check"

/-- An SCP that redirects a check, other than to another SCP (cause "SCP_REDIRECTION"), gives in Location the URI of `equipment-status` at another service instance, in the same 5G-EIR or in its set. The fact "the new URI is in the same 5G-EIR or its set" is "false" when the SCP knows that it is not. -/
abbrev scpGivesAUriOfTheSet : Rule (EirSent "URI of a check that an SCP redirects") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.isRequest = false ∧ x.isOfCheck = true ∧ x.sent.originates = true ∧ x.sent.sender.kind = .scp ∧ (x.status = 307 ∨ x.status = 308) ∧ textAt x.json "cause" ≠ some "SCP_REDIRECTION"
  demands x := x.sent.denies "the new URI is in the same 5G-EIR or its set" = false ∧ ((x.header "location").any fun l => (Http.Uri.read l).any fun u =>
    !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && isCheck { x.request with path := u.path }) = true
  respected := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)] [] Nrf.nrfScp }
  broken := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)] [.known "the new URI is in the same 5G-EIR or its set" "false"] Nrf.nrfScp }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpGivesAUriOfTheSet.watch : Watch scpGivesAUriOfTheSet where read := eirMessages "URI of a check that an SCP redirects"

def furtherCheckSubject : Subject where
  title := "5G-EIR: form of a check and of its redirections"
  members := [⟨redirectionBodyHasItsMediaType.watch⟩, ⟨featuresAreGivenOnce.watch⟩, ⟨scpGivesAUriOfTheSet.watch⟩]
  scenario := eirCourseOfMessage 1 redirectionBodyHasItsMediaType.respected ++ eirCourseOfMessage 2 featuresAreGivenOnce.respected ++ eirCourseOfMessage 3 scpGivesAUriOfTheSet.respected
  together := Or.inr (by decide +kernel)

end FiveG.Eir
