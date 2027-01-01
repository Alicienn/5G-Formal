import FiveG.Sbi.Confined
import FiveG.Sbi.Values

/-! Rules on single sentences of 29.500 that the other files of this folder do not state: where some headers are not to be, the characters of a token, the service instance that an SCP selected, the use of an access token that came back, and the UE named in a response.
As in `Confined.lean`, a sender that knows that a circumstance does not hold says so with a fact `known` and the value "false": here "the request is a callback" and "the request creates a subscription". Without such a fact nothing counts against a message. -/
namespace FiveG.Sbi

/-- The tokens in the custom headers of a message, as they are written: lists with "&" or ";" are taken apart. -/
def writtenTokens (x : SbiSent) : List (List Char) :=
  (customHeaders x).flatMap fun h => h.tokens.flatMap fun t => ((cutOutside ';' t.toList false []).flatMap (cutOutside '&' · false [])).map Http.trim

/-- The access tokens that earlier service responses gave to the sender and that are valid for this request. -/
def tokensFromResponses {h : String} (x : About h) : List String := x.known "access token of an earlier service response, valid for the request"

/-- The Via header is put in by a proxy, or by an SCP or a SEPP that relays the message: a node that sends a message of its own, a request or a response, does not have it there. -/
abbrev viaNeedsARelay : Rule (About "Via of an original message") where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.originates = true
  demands x := x.sent.hasHeader "via" = false
  respected := { sent := asksFor anAmf aGet [] }
  broken := { sent := asksFor anAmf (aGet [("via", "2.0 amf1.example.com")]) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def viaNeedsARelay.watch : Watch viaNeedsARelay where read := about "Via of an original message"

/-- In a value defined with `token` or `tchar`, no character that these exclude, such as a space, a quotation mark or a brace, stands as it is: it is percent-encoded. -/
abbrev charactersOutsideTokensAreEncoded : Rule (About "characters of the tokens in custom headers") where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := writtenTokens x.sent ≠ []
  demands x := ∀ t ∈ writtenTokens x.sent, ∀ l ∈ decodeMarked t, ∀ p ∈ l, p.2 = false → goesPlain p.1 = true
  respected := { sent := asksFor anAmf (aGet [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set%201.smfset")]) [] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set 1.smfset")]) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def charactersOutsideTokensAreEncoded.watch : Watch charactersOutsideTokensAreEncoded where read := about "characters of the tokens in custom headers"

/-- 3gpp-Sbi-Target-apiRoot in a request is meant for an SCP or a SEPP. A request that goes to the HTTP server itself does not have it. -/
abbrev apiRootIsForScpsAndSepps : Rule (About "3gpp-sbi-target-apiroot towards the HTTP server") where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.3.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.sent.nextIs .nf = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = false
  respected := { sent := asksFor anAmf aGet [.communication .direct] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-target-apiroot", "https://udm1.example.com")]) [.communication .direct] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apiRootIsForScpsAndSepps.watch : Watch apiRootIsForScpsAndSepps where read := about "3gpp-sbi-target-apiroot towards the HTTP server"

/-- 3gpp-Sbi-Callback says that the message is a callback, so a request that its sender knows to be none does not have it. -/
abbrev callbackHeaderIsForCallbacks : Rule (About "3gpp-sbi-callback in a request that is none") where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.sent.isCallbackRequest = false ∧ x.sent.denies "the request is a callback" = true
  demands x := x.sent.hasHeader "3gpp-sbi-callback" = false
  respected := { sent := asksFor anAmf aGet [.known "the request is a callback" "false"] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-callback", "Nudm_SDM_Notification; apiversion=2")]) [.known "the request is a callback" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackHeaderIsForCallbacks.watch : Watch callbackHeaderIsForCallbacks where read := about "3gpp-sbi-callback in a request that is none"

/-- 3gpp-Sbi-Lci goes from the NF service producer to the consumer. An NF has it neither in a service request that it makes nor in its answer to a callback, for there it is the consumer. An SCP or a SEPP may add its own load to any message, by 6.3.3.1. -/
abbrev consumerSendsNoLoad : Rule (About "3gpp-sbi-lci from a consumer") where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.sent.originates = true ∧ (x.sent.isRequest = true ∧ x.sent.isCallbackRequest = false ∧ x.sent.denies "the request is a callback" = true ∨ x.sent.isRequest = false ∧ (callbackOf x.sent.asked).isSome = true)
  demands x := x.sent.hasHeader "3gpp-sbi-lci" = false
  respected := { sent := asksFor anAmf aGet [.known "the request is a callback" "false"] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-lci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Instance: " ++ instanceA)]) [.known "the request is a callback" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerSendsNoLoad.watch : Watch consumerSendsNoLoad where read := about "3gpp-sbi-lci from a consumer"

/-- 3gpp-Sbi-Binding-Indication-Notify-Restricted speaks of the notifications of a subscription that the request creates. A request that its sender knows to create none does not have it. -/
abbrev restrictionIsForSubscriptions : Rule (About "3gpp-sbi-binding-indication-notify-restricted without subscription") where
  sources := [⟨"29.500", "5.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.sent.denies "the request creates a subscription" = true
  demands x := x.sent.hasHeader "3gpp-sbi-binding-indication-notify-restricted" = false
  respected := { sent := asksFor anAmf aGet [.known "the request creates a subscription" "false"] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-binding-indication-notify-restricted", "true")]) [.known "the request creates a subscription" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionIsForSubscriptions.watch : Watch restrictionIsForSubscriptions where read := about "3gpp-sbi-binding-indication-notify-restricted without subscription"

/-- 3gpp-Sbi-Alternate-Chf-Id is in a response only, and comes from the CHF, or from an SCP not known not to have selected the CHF; otherwise it was in the response that the sender carries on. -/
abbrev alternateChfComesFromAChf : Rule (About "sender of the identity of the alternate CHF") where
  sources := [⟨"29.500", "6.10.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.hasHeader "3gpp-sbi-alternate-chf-id" = true
  demands x := x.sent.isRequest = false ∧ (x.kind = .nf ∧ x.nfType = "CHF" ∨ x.kind = .scp ∧ x.sent.denies "the SCP selected the server" = false ∨ (x.sent.receivedHeader "3gpp-sbi-alternate-chf-id").isSome = true)
  respected := { sent := reply anScp 201 [("3gpp-sbi-alternate-chf-id", "nfinst=" ++ instanceA ++ "; secondary")] [.selected] (some []) }
  broken := { sent := reply aUdm 201 [("3gpp-sbi-alternate-chf-id", "nfinst=" ++ instanceA ++ "; secondary")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternateChfComesFromAChf.watch : Watch alternateChfComesFromAChf where read := about "sender of the identity of the alternate CHF"

/-- Without delegated discovery, the 3gpp-Sbi-Producer-Id of an SCP that reselected the target has both the NF Instance ID and the NF Service Instance ID of the producer, in a 2xx response and in an error that has context-transferred set to true, unless the header is already there. In 6.10.3.4 the second identity is only recommended. -/
abbrev selectedServiceInstanceIsNamed : Rule (About "service instance of the producer named by an SCP") where
  sources := [⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "3gpp-sbi-producer-id" = none ∧ routeOf x.sent.asked = some .indirect
  demands x := producerIds x.sent "nfinst" ≠ [] ∧ producerIds x.sent "nfservinst" ≠ []
  respected := { sent := reply anScp 200 (named "; nfservinst=xyz") [.selected] (some []) .indirect }
  broken := { sent := reply anScp 200 (named) [.selected] (some []) .indirect }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedServiceInstanceIsNamed.watch : Watch selectedServiceInstanceIsNamed where read := about "service instance of the producer named by an SCP"

/-- A consumer that got an access token in a service response uses it in its later service requests for which it is valid: the Authorization header has it. That it stores the token is in `returnedTokenIsKept`. -/
abbrev returnedTokenIsUsed : Rule (About "access token of an earlier service response") where
  sources := [⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.sent.originates = true ∧ x.kind = .nf ∧ tokensFromResponses x ≠ []
  demands x := ∃ t ∈ tokensFromResponses x, x.sent.header "authorization" = some ("Bearer " ++ t)
  respected := { sent := asksFor anAmf (aGet [("authorization", "Bearer abc.def.ghi")]) [.known "access token of an earlier service response, valid for the request" "abc.def.ghi"] }
  broken := { sent := asksFor anAmf aGet [.known "access token of an earlier service response, valid for the request" "abc.def.ghi"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedTokenIsUsed.watch : Watch returnedTokenIsUsed where read := about "access token of an earlier service response"

/-- When the request had 3gpp-Sbi-Correlation-Info and the response has it too, the response gives the UE identity of the request and no other. -/
abbrev responseNamesNoOtherUe : Rule (About "UE named in a response") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = false ∧ x.sent.originates = true ∧ (headerIn x.sent.request.headers "3gpp-sbi-correlation-info").isSome = true ∧ x.sent.hasHeader "3gpp-sbi-correlation-info" = true
  demands x := ∀ i ∈ identifiersIn (x.sent.header "3gpp-sbi-correlation-info"), i ∈ identifiersIn (headerIn x.sent.request.headers "3gpp-sbi-correlation-info")
  respected := { sent := answersTo (aGet (aboutUe supi)) 200 (aboutUe supi) [] }
  broken := { sent := answersTo (aGet (aboutUe supi)) 200 (aboutUe "imsi-345012123123124") [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseNamesNoOtherUe.watch : Watch responseNamesNoOtherUe where read := about "UE named in a response"

def clauseServiceSubject : Subject where
  title := "5G services: what single sentences of 29.500 add on headers, tokens and responses"
  members := [⟨viaNeedsARelay.watch⟩, ⟨charactersOutsideTokensAreEncoded.watch⟩, ⟨apiRootIsForScpsAndSepps.watch⟩, ⟨callbackHeaderIsForCallbacks.watch⟩, ⟨consumerSendsNoLoad.watch⟩, ⟨restrictionIsForSubscriptions.watch⟩, ⟨alternateChfComesFromAChf.watch⟩, ⟨selectedServiceInstanceIsNamed.watch⟩, ⟨returnedTokenIsUsed.watch⟩, ⟨responseNamesNoOtherUe.watch⟩]
  scenario := courseOfMessage 1 viaNeedsARelay.respected ++
    courseOfMessage 2 charactersOutsideTokensAreEncoded.respected ++
    courseOfMessage 3 apiRootIsForScpsAndSepps.respected ++
    courseOfMessage 4 callbackHeaderIsForCallbacks.respected ++
    courseOfMessage 5 consumerSendsNoLoad.respected ++
    courseOfMessage 6 restrictionIsForSubscriptions.respected ++
    courseOfMessage 7 alternateChfComesFromAChf.respected ++
    courseOfMessage 8 selectedServiceInstanceIsNamed.respected ++
    courseOfMessage 9 returnedTokenIsUsed.respected ++
    courseOfMessage 10 responseNamesNoOtherUe.respected
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
