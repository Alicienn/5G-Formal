import FiveG.Sbi.IndirectSelection

/-! Responses, errors, redirections and loops with indirect communication (29.500 6.10.3.4, 6.10.3.5, 6.10.4, 6.10.8, 6.10.9, 6.10.10, 6.10.11.2.2). -/
namespace FiveG.Sbi

/-! ## Responses through an SCP -/

/-- The target was reached although the response is an error: it has context-transferred set to true. -/
def contextTransferred (headers : List (String × String)) : Bool := valuesOf (parametersIn headers "3gpp-sbi-response-info") "context-transferred" == ["true"]
/-- The response was a success, or an error of a server that has taken the context. -/
def SbiSent.servedByTarget (x : SbiSent) : Bool := x.status / 100 == 2 || x.isError && x.carried.any contextTransferred
/-- A response that an SCP forwards after it selected or reselected the server of the request. -/
def SbiSent.afterSelection (x : SbiSent) : Bool := !x.isRequest && x.from_ .scp && x.relayed && x.facts.contains .selected
def producerIds (x : SbiSent) (name : String) : List String := valuesOf (x.parameters "3gpp-sbi-producer-id") name
/-- The headers in which an SCP names the producer, or the other CHF, and that it does not add again. -/
def namingHeaders : List String := ["3gpp-sbi-producer-id", "3gpp-sbi-target-nf-group-id", "3gpp-sbi-alternate-chf-id"]
def isAbsolute (u : String) : Bool := startsWith u "http://" || startsWith u "https://"
def responseInfo? (headers : List (String × String)) (name : String) : List String := valuesOf (parametersIn headers "3gpp-sbi-response-info") name

/-- The response to a request sent with indirect communication. -/
def reply (sender : SbiNode) (status : Nat) (headers : List (String × String)) (facts : List SbiFact := []) (received : Option (List (String × String)) := none) (route : SbiRoute := .delegated) (body : String := "") (asked : List (String × String) := []) : SbiSent :=
  { sender := sender, next := some anAmf, request := aGet asked, asked := [.communication route], response := some (aResponse status headers body), facts := facts, carried := received }
def named (more : String := "") : List (String × String) := [("3gpp-sbi-producer-id", "nfinst=" ++ instanceB ++ more)]

/-- The Via header that an SCP or a SEPP inserts in an error response that it forwards has the protocol "HTTP/2.0" or "2.0", then "SCP-" or "SEPP-" and its FQDN. -/
abbrev relayedErrorNamesTheRelay : Rule RelayedMessage where
  sources := [⟨"29.500", "6.10.8.3"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.relay.kind = .scp ∨ x.relay.kind = .sepp) ∧ x.sent.isError = true
  demands x := viaNamesTheRelay.demands x
  respected := scpAnswers 404 [] [("via", "2.0 SCP-scp1.example.com")]
  broken := scpAnswers 404 [] [("via", "2.0 scp1.example.com")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayedErrorNamesTheRelay.watch : Watch relayedErrorNamesTheRelay where read := inMessages relayedMessages

/-! ## Errors of an SCP or a SEPP -/

/-- A reason for which an SCP, or a SEPP, cannot serve a request, and the response that follows: `codes`, `causes`; `invalid`: with invalidParams. No code: any 4xx; no cause: any one.
From: 29.500 6.10.3.2, 29.500 6.10.6, 29.500 6.10.8.2, 29.500 6.10.10.2, 29.500 6.10.10.3, 29.500 6.10.11.2.2, 29.500 6.10.11.2.2A -/
structure RelayFailure where
  reason : SbiCondition
  node : SbiNodeKind := .scp
  codes : List Nat
  causes : List String
  invalid : Bool := false
  /-- The text requires the Server header for it. -/
  named : Bool := false
/-- * No NF profile matches the major version of the request URI. No producer with the required features, or no producer at all, is discovered.
* Neither the target nor another NF that the SCP tried to select is reachable. A SEPP received "encBlockIndex" from an NF.
* The NRF is not reachable; it rejected the discovery with 5xx or 429; it rejected it with another 4xx code.
* No hop is left. The SCP finds itself in the Via header.
* Information is missing for the access token request. The NRF refused the access token; it gave one that does not grant all the scopes required. -/
def relayFailures : List RelayFailure := [
  { reason := .noProfileForVersion, codes := [400], causes := ["INVALID_API"] },
  { reason := .noProducerWithFeatures, codes := [400], causes := ["NF_DISCOVERY_FAILURE"] },
  { reason := .noProducerFound, codes := [400], causes := ["NF_DISCOVERY_FAILURE"], named := true },
  { reason := .noTargetReachable, codes := [504], causes := ["TARGET_NF_NOT_REACHABLE"], named := true },
  { reason := .encBlockIndexReceived, node := .sepp, codes := [400], causes := ["MANDATORY_IE_INCORRECT", "OPTIONAL_IE_INCORRECT"], invalid := true, named := true },
  { reason := .nrfNotReachable, codes := [504], causes := ["NRF_NOT_REACHABLE"], named := true },
  { reason := .nrfFailedDiscovery, codes := [502], causes := ["NF_DISCOVERY_ERROR"], named := true },
  { reason := .nrfRejectedDiscovery, codes := [], causes := [], named := true },
  { reason := .hopsExhausted, codes := [502], causes := ["MAX_SCP_HOPS_REACHED"] },
  { reason := .ownNameInVia, codes := [400], causes := ["MSG_LOOP_DETECTED"] },
  { reason := .tokenInfoMissing, codes := [400], causes := ["MISSING_ACCESS_TOKEN_INFO"], invalid := true, named := true },
  { reason := .nrfRefusedToken, codes := [403], causes := ["ACCESS_TOKEN_DENIED"], named := true },
  { reason := .tokenLacksScopes, codes := [403], causes := ["ACCESS_TOKEN_DENIED"], named := true }]
/-- The failures of this message: those that the node knows, when it answers itself or sends the request on. -/
def failuresIn (x : SbiSent) : List RelayFailure := relayFailures.filter fun f => x.from_ f.node && x.holds f.reason && (x.isRequest || x.originates)
/-- The message is the rejection for this failure. -/
def rejectsFor (x : SbiSent) (f : RelayFailure) : Bool :=
  let cause := x.response.bind causeOf
  (if f.codes.isEmpty then x.status / 100 == 4 else f.codes.contains x.status) && (if f.causes.isEmpty then cause.isSome else cause.any f.causes.contains) && (!f.invalid || x.response.any fun r => !(invalidParams r).isEmpty)
def details (x : SbiSent) (name : String) : Bool := x.response.any fun r => r.json.has name
def ownError (status : Nat) (cause : String) (reason : SbiCondition) (server : List (String × String) := [("server", "SCP-scp1.example.com")]) (more : String := "") : SbiSent :=
  reply anScp status server [.holds reason true] none .delegated ("{\"cause\":\"" ++ cause ++ "\"" ++ more ++ "}")
def relayRedirection (cause target : String) (location : List (String × String) := [("location", "https://scp2.example.com/")]) (sender : SbiNode := anScp) : SbiSent :=
  reply sender 307 location [] none .indirect ("{\"cause\":\"" ++ cause ++ "\"" ++ target ++ "}")
/-- The response sends the client to another SCP or SEPP: the attribute that then designates it. -/
def redirectionTarget (x : SbiSent) : Option String := match x.response.bind causeOf with | some "SCP_REDIRECTION" => some "targetScp" | some "SEPP_REDIRECTION" => some "targetSepp" | _ => none
/-- The number in 3gpp-Sbi-Max-Forward-Hops with the node type "scp". -/
def hopsLeft (headers : List (String × String)) : Option Nat := let ps := parametersIn headers "3gpp-sbi-max-forward-hops"; if valuesOf ps "nodetype" == ["scp"] then ps.head?.bind fun p => decimalNumber p.1.toList else none

/-! ## Rules on messages -/

/-- An SCP that selected or reselected the producer includes 3gpp-Sbi-Producer-Id with its NF Instance ID in the 2xx response that it forwards to the consumer, and in a 4xx or 5xx response that has context-transferred set to true, unless the header is already there. Without delegated discovery the header has the NF Service Instance ID too. -/
abbrev producerIsNamed : Rule (About "producer named by an SCP") where
  sources := [⟨"29.500", "6.10.3.4"⟩, ⟨"29.500", "6.10.5.1"⟩, ⟨"29.531", "6.1.10"⟩, ⟨"29.531", "6.2.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "3gpp-sbi-producer-id" = none ∧ isIndirect x.sent.asked = true
  demands x := producerIds x.sent "nfinst" ≠ [] ∧ (routeOf x.sent.asked = some .indirect → producerIds x.sent "nfservinst" ≠ [])
  respected := { sent := reply anScp 200 (named "; nfservinst=xyz") [.selected] (some []) .indirect }
  broken := { sent := reply anScp 200 (named) [.selected] (some []) .indirect }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerIsNamed.watch : Watch producerIsNamed where read := about "producer named by an SCP"

/-- 3gpp-Sbi-Producer-Id of an SCP contains the NF Service Instance ID of the producer selected and, if this pertains to an NF set or an NF service set, its NF Set ID or NF Service Set ID. -/
abbrev producerIsNamedInDetail : Rule (About "producer named in detail") where
  sources := [⟨"29.500", "6.10.3.4"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "3gpp-sbi-producer-id" = none ∧ (x.known "producer NF service instance" ≠ [] ∨ x.known "producer NF set" ≠ [] ∨ x.known "producer NF service set" ≠ [])
  demands x := ∀ p ∈ [("nfservinst", "producer NF service instance"), ("nfset", "producer NF set"), ("nfserviceset", "producer NF service set")], x.known p.2 ≠ [] → producerIds x.sent p.1 ≠ []
  respected := { sent := reply anScp 200 (named "; nfservinst=xyz") [.selected, .known "producer NF service instance" "xyz"] (some []) }
  broken := { sent := reply anScp 200 (named) [.selected, .known "producer NF set" "set1.udmset"] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerIsNamedInDetail.watch : Watch producerIsNamedInDetail where read := about "producer named in detail"

/-- With delegated discovery, if the producer selected by the SCP pertains to an NF group, the same responses have 3gpp-Sbi-Target-Nf-Group-Id with its NF Group ID. -/
abbrev groupIsNamed : Rule (About "NF group named by an SCP") where
  sources := [⟨"29.500", "6.10.3.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ routeOf x.sent.asked = some .delegated ∧ x.sent.receivedHeader "3gpp-sbi-target-nf-group-id" = none ∧ x.known "producer NF group" ≠ []
  demands x := ∃ v ∈ valuesOf (x.sent.parameters "3gpp-sbi-target-nf-group-id") "nfgid", v ∈ x.known "producer NF group"
  respected := { sent := reply anScp 200 (("3gpp-sbi-target-nf-group-id", "nfgid=udm-1") :: named) [.selected, .known "producer NF group" "udm-1"] (some []) }
  broken := { sent := reply anScp 200 (named) [.selected, .known "producer NF group" "udm-1"] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIsNamed.watch : Watch groupIsNamed where read := about "NF group named by an SCP"

/-- If the request had 3gpp-Sbi-Retry-Info set to "no-retries" and the SCP, having forwarded it once, received no successful response, its 4xx or 5xx response has 3gpp-Sbi-Producer-Id with the NF or service instance that it had selected. -/
abbrev onlyTryIsNamed : Rule (About "producer named after one try") where
  sources := [⟨"29.500", "6.10.3.4"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.isServiceResponse = true ∧ x.sent.isError = true ∧ SbiFact.selected ∈ x.sent.facts ∧ headerIn x.sent.request.headers "3gpp-sbi-retry-info" = some "no-retries"
  demands x := x.sent.hasHeader "3gpp-sbi-producer-id" = true
  respected := { sent := reply anScp 504 (named) [.selected] none .delegated "" [("3gpp-sbi-retry-info", "no-retries")] }
  broken := { sent := reply anScp 504 [] [.selected] none .delegated "" [("3gpp-sbi-retry-info", "no-retries")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTryIsNamed.watch : Watch onlyTryIsNamed where read := about "producer named after one try"

/-- If 3gpp-Sbi-Producer-Id, 3gpp-Sbi-Target-Nf-Group-Id or 3gpp-Sbi-Alternate-Chf-Id is already in the response, the SCP forwards it unmodified and adds no other one. -/
abbrev namesAreForwardedAsTheyAre : Rule (About "names already in the response") where
  sources := [⟨"29.500", "6.10.3.4"⟩, ⟨"29.500", "6.10.3.5"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ ∃ h ∈ namingHeaders, (x.sent.receivedHeader h).isSome = true
  demands x := ∀ h ∈ namingHeaders, (x.sent.receivedHeader h).isSome = true → x.sent.header h = x.sent.receivedHeader h
  respected := { sent := reply anScp 200 (named) [] (some (named)) }
  broken := { sent := reply anScp 200 [("3gpp-sbi-producer-id", "nfinst=" ++ instanceA)] [.selected] (some (named)) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namesAreForwardedAsTheyAre.watch : Watch namesAreForwardedAsTheyAre where read := about "names already in the response"

/-- A CHF may give in a response the identity of the alternate CHF instance: the secondary one of a primary, or the primary one of a secondary. So may an SCP that selected the CHF instance. -/
abbrev alternateChfMayBeNamed : Rule (About "alternate CHF") where
  sources := [⟨"29.500", "6.10.3.5"⟩]
  strength := .may
  actors := ["NF service producer", "SCP"]
  applies x := x.sent.isRequest = false ∧ (x.nfType = "CHF" ∧ x.sent.originates = true ∨ x.sent.afterSelection = true ∧ x.known "NF type of the producer" = ["CHF"] ∧ x.sent.receivedHeader "3gpp-sbi-alternate-chf-id" = none)
  demands x := x.sent.hasHeader "3gpp-sbi-alternate-chf-id" = true
  respected := { sent := reply { aUdm with nfType := "CHF" } 201 [("3gpp-sbi-alternate-chf-id", "nfinst=" ++ instanceA ++ "; secondary")] }
  broken := { sent := reply { aUdm with nfType := "CHF" } 201 [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternateChfMayBeNamed.watch : Watch alternateChfMayBeNamed where read := about "alternate CHF"

/-- If the producer gives a relative URI in the Location header of a response that creates a resource, the SCP resolves it with the target URI of the request that it sent to the producer, and returns an absolute URI, unless it had not changed the target URI. -/
abbrev locationIsMadeAbsolute : Rule (About "Location through an SCP") where
  sources := [⟨"29.500", "6.10.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.status = 201 ∧ x.is .targetUriChanged = true ∧ ∃ l ∈ x.sent.receivedHeader "location", isAbsolute l = false
  demands x := ∃ l ∈ x.sent.header "location", isAbsolute l = true ∧ ∀ u ∈ x.known "absolute URI of the created resource", l = u
  respected := { sent := reply anScp 201 [("location", "https://smf1.example.com/a/7")] [.holds .targetUriChanged true, .known "absolute URI of the created resource" "https://smf1.example.com/a/7"] (some [("location", "/a/7")]) }
  broken := { sent := reply anScp 201 [("location", "/a/7")] [.holds .targetUriChanged true] (some [("location", "/a/7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationIsMadeAbsolute.watch : Watch locationIsMadeAbsolute where read := about "Location through an SCP"

/-- If the SCP changed the target URI, also to follow a 3xx redirection, and the response has no Location, it includes 3gpp-Sbi-Target-apiRoot with the apiRoot of the target server in the 2xx response that it forwards, and in a 4xx or 5xx response with context-transferred set to true. -/
abbrev newTargetIsTold : Rule (About "apiRoot in a response") where
  sources := [⟨"29.500", "6.10.4"⟩, ⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.relayed = true ∧ x.is .targetUriChanged = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "location" = none
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = true ∧ ∀ r ∈ x.known "target apiRoot", x.sent.header "3gpp-sbi-target-apiroot" = some r
  respected := { sent := reply anScp 200 [("3gpp-sbi-target-apiroot", udmRoot)] [.holds .targetUriChanged true, .known "target apiRoot" udmRoot] (some []) }
  broken := { sent := reply anScp 200 [] [.holds .targetUriChanged true] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTargetIsTold.watch : Watch newTargetIsTold where read := about "apiRoot in a response"

/-- If the SCP tried to send the request to another HTTP server instance, its error response has 3gpp-Sbi-Response-Info with request-retransmitted set to "true". -/
abbrev retransmissionIsTold : Rule (About "retransmission told by an SCP") where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.isError = true ∧ x.known "SCP tried other servers" = ["true"]
  demands x := responseInfo? x.sent.headers "request-retransmitted" = ["true"]
  respected := { sent := reply anScp 504 [("3gpp-sbi-response-info", "request-retransmitted=true")] [.known "SCP tried other servers" "true"] }
  broken := { sent := reply anScp 504 [] [.known "SCP tried other servers" "true"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionIsTold.watch : Watch retransmissionIsTold where read := about "retransmission told by an SCP"

/-- An SCP that did not try to send the request to another HTTP server instance may say so in its error response, with request-retransmitted set to "false". -/
abbrev noRetransmissionMayBeTold : Rule (About "absence of retransmission") where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.isError = true ∧ x.known "SCP tried other servers" = ["false"]
  demands x := responseInfo? x.sent.headers "request-retransmitted" = ["false"]
  respected := { sent := reply anScp 504 [("3gpp-sbi-response-info", "request-retransmitted=false")] [.known "SCP tried other servers" "false"] }
  broken := { sent := reply anScp 504 [] [.known "SCP tried other servers" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetransmissionMayBeTold.watch : Watch noRetransmissionMayBeTold where read := about "absence of retransmission"

/-- An SCP forwards an error response with no-retry set to "true" with its 3gpp-Sbi-Response-Info header. A SEPP, or an SCP that does not reselect the target, forwards this header unmodified if request-retransmitted is "true". -/
abbrev responseInfoIsForwarded : Rule (About "response information that is forwarded") where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.sent.isError = true ∧ x.sent.relayed = true ∧ ∃ l ∈ x.sent.carried, x.kind = .sepp ∧ responseInfo? l "request-retransmitted" = ["true"] ∨ x.kind = .scp ∧ (responseInfo? l "no-retry" = ["true"] ∨ responseInfo? l "request-retransmitted" = ["true"] ∧ x.isNot .reselectsItself = true)
  demands x := x.sent.hasHeader "3gpp-sbi-response-info" = true ∧ ((∃ l ∈ x.sent.carried, responseInfo? l "request-retransmitted" = ["true"]) ∧ (x.kind = .sepp ∨ x.isNot .reselectsItself = true) → x.sent.header "3gpp-sbi-response-info" = x.sent.receivedHeader "3gpp-sbi-response-info")
  respected := { sent := reply anScp 504 [("3gpp-sbi-response-info", "request-retransmitted=true")] [.holds .reselectsItself false] (some [("3gpp-sbi-response-info", "request-retransmitted=true")]) }
  broken := { sent := reply aSepp 504 [] [] (some [("3gpp-sbi-response-info", "request-retransmitted=true")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseInfoIsForwarded.watch : Watch responseInfoIsForwarded where read := about "response information that is forwarded"

/-- An SCP, or a SEPP for "encBlockIndex", that cannot serve a request for one of these reasons rejects it with the status code and the cause of the reason, and with invalidParams where the text asks for it (`relayFailures`). Its own name in Via is a reason only if loop detection through the Via header is enabled. If there are several reasons, the response is that for one of them. -/
abbrev failureGetsItsRejection : Rule (About "rejection by an SCP or a SEPP") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.6"⟩, ⟨"29.500", "6.10.8.2"⟩, ⟨"29.500", "6.10.10.2"⟩, ⟨"29.500", "6.10.10.3"⟩, ⟨"29.500", "6.10.11.2.2"⟩, ⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := ∃ f ∈ failuresIn x.sent, f.reason = .ownNameInVia → x.is .loopDetectionEnabled = true
  demands x := ∃ f ∈ failuresIn x.sent, (f.reason = .ownNameInVia → x.is .loopDetectionEnabled = true) ∧ rejectsFor x.sent f = true
  respected := { sent := ownError 504 "TARGET_NF_NOT_REACHABLE" .noTargetReachable }
  broken := { sent := ownError 400 "MISSING_ACCESS_TOKEN_INFO" .tokenInfoMissing }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureGetsItsRejection.watch : Watch failureGetsItsRejection where read := about "rejection by an SCP or a SEPP"

/-- An SCP that rejects a request because of 3gpp-Sbi-Discovery headers that it does not support answers 400 with INVALID_DISCOVERY_PARAM. -/
abbrev refusedFactorIsNamed : Rule (About "rejection of an unsupported factor") where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.is .unsupportedFactorReceived = true ∧ x.is .rejectsTheRequest = true
  demands x := x.sent.status = 400 ∧ x.cause = some "INVALID_DISCOVERY_PARAM"
  respected := { sent := reply anScp 400 [] [.holds .unsupportedFactorReceived true, .holds .rejectsTheRequest true] none .delegated "{\"cause\":\"INVALID_DISCOVERY_PARAM\"}" }
  broken := { sent := reply anScp 400 [] [.holds .unsupportedFactorReceived true, .holds .rejectsTheRequest true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedFactorIsNamed.watch : Watch refusedFactorIsNamed where read := about "rejection of an unsupported factor"

/-- The rejection has a Server header with the FQDN of the SCP or SEPP when no target is reachable, for the errors related to the NRF or to the access token, and for "encBlockIndex". -/
abbrev rejectingRelayIsNamed : Rule (About "Server header of an SCP or a SEPP") where
  sources := [⟨"29.500", "6.10.8.2"⟩, ⟨"29.500", "6.10.11.2.2"⟩, ⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.sent.isError = true ∧ ∃ f ∈ failuresIn x.sent, f.named = true ∧ rejectsFor x.sent f = true
  demands x := ∃ v ∈ x.sent.header "server", sameText v ((if x.kind = .scp then "SCP-" else "SEPP-") ++ x.sent.sender.fqdn) = true
  respected := { sent := ownError 504 "NRF_NOT_REACHABLE" .nrfNotReachable }
  broken := { sent := ownError 504 "NRF_NOT_REACHABLE" .nrfNotReachable [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectingRelayIsNamed.watch : Watch rejectingRelayIsNamed where read := about "Server header of an SCP or a SEPP"

/-- When the NRF refused the access token, the ProblemDetails has accessTokenError with the content of the error received from the NRF. -/
abbrev tokenErrorIsPassedOn : Rule (About "access token error") where
  sources := [⟨"29.500", "6.10.11.2.2"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.is .nrfRefusedToken = true ∧ x.cause = some "ACCESS_TOKEN_DENIED"
  demands x := details x.sent "accessTokenError" = true
  respected := { sent := ownError 403 "ACCESS_TOKEN_DENIED" .nrfRefusedToken (more := ",\"accessTokenError\":{\"error\":\"invalid_client\"}") }
  broken := { sent := ownError 403 "ACCESS_TOKEN_DENIED" .nrfRefusedToken }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenErrorIsPassedOn.watch : Watch tokenErrorIsPassedOn where read := about "access token error"

/-- With ACCESS_TOKEN_DENIED, the ProblemDetails may have accessTokenRequest with the content of the request sent to the NRF, and nrfId with the FQDN of the NRF. -/
abbrev tokenRequestMayBeShown : Rule (About "details of the access token request") where
  sources := [⟨"29.500", "6.10.11.2.2"⟩, ⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ (x.is .nrfRefusedToken = true ∨ x.is .tokenLacksScopes = true) ∧ x.cause = some "ACCESS_TOKEN_DENIED"
  demands x := details x.sent "accessTokenRequest" = true ∨ details x.sent "nrfId" = true
  respected := { sent := ownError 403 "ACCESS_TOKEN_DENIED" .tokenLacksScopes (more := ",\"nrfId\":\"nrf1.example.com\"") }
  broken := { sent := ownError 403 "ACCESS_TOKEN_DENIED" .tokenLacksScopes }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestMayBeShown.watch : Watch tokenRequestMayBeShown where read := about "details of the access token request"

/-- With INVALID_API, an SCP may give in the ProblemDetails the major versions that producers of the service are known to support. -/
abbrev versionsMayBeTold : Rule (About "versions known to the SCP") where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.is .noProfileForVersion = true ∧ x.cause = some "INVALID_API"
  demands x := details x.sent "supportedApiVersions" = true
  respected := { sent := ownError 400 "INVALID_API" .noProfileForVersion (more := ",\"supportedApiVersions\":[\"2\"]") }
  broken := { sent := ownError 400 "INVALID_API" .noProfileForVersion }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionsMayBeTold.watch : Watch versionsMayBeTold where read := about "versions known to the SCP"

/-- When no producer with the required features can be discovered, the ProblemDetails may have noProfileMatchInfo with the reason. -/
abbrev noMatchMayBeExplained : Rule (About "reason of a failed discovery") where
  sources := [⟨"29.500", "6.10.6"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.is .noProducerWithFeatures = true ∧ x.cause = some "NF_DISCOVERY_FAILURE"
  demands x := details x.sent "noProfileMatchInfo" = true
  respected := { sent := ownError 400 "NF_DISCOVERY_FAILURE" .noProducerWithFeatures (more := ",\"noProfileMatchInfo\":{\"reason\":\"QUERY_PARAMS_COMBINATION_NO_MATCH\"}") }
  broken := { sent := ownError 400 "NF_DISCOVERY_FAILURE" .noProducerWithFeatures }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMatchMayBeExplained.watch : Watch noMatchMayBeExplained where read := about "reason of a failed discovery"

/-- A server or an SCP that redirects a request to another target NF service instance answers 307 or 308 with the URI of this instance in the Location header. -/
abbrev redirectionGivesTheTarget : Rule (About "URI of a redirection") where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = false ∧ x.is .redirectsToOtherTarget = true
  demands x := (x.sent.status = 307 ∨ x.sent.status = 308) ∧ x.sent.hasHeader "location" = true ∧ ∀ u ∈ x.known "URI of the new target", x.sent.header "location" = some u
  respected := { sent := reply aUdm 307 [("location", "https://udm2.example.com/a")] [.holds .redirectsToOtherTarget true, .known "URI of the new target" "https://udm2.example.com/a"] }
  broken := { sent := reply aUdm 307 [] [.holds .redirectsToOtherTarget true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionGivesTheTarget.watch : Watch redirectionGivesTheTarget where read := about "URI of a redirection"

/-- A 307 or 308 response that redirects to another NF instance has 3gpp-Sbi-Target-Nf-Id with the NF or service instance ID of the new target. -/
abbrev newInstanceIsNamed : Rule (About "instance of a redirection") where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = false ∧ x.is .redirectsToOtherTarget = true ∧ x.is .otherNfInstance = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-nf-id" = true
  respected := { sent := reply aUdm 307 [("location", "https://udm2.example.com/a"), ("3gpp-sbi-target-nf-id", "nfinst=" ++ instanceA)] [.holds .redirectsToOtherTarget true, .holds .otherNfInstance true] }
  broken := { sent := reply aUdm 307 [] [.holds .redirectsToOtherTarget true, .holds .otherNfInstance true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newInstanceIsNamed.watch : Watch newInstanceIsNamed where read := about "instance of a redirection"

/-- A response that redirects to another NF service instance of the same NF instance may have 3gpp-Sbi-Target-Nf-Id. -/
abbrev newServiceInstanceMayBeNamed : Rule (About "instance of a redirection") where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = false ∧ x.is .redirectsToOtherTarget = true ∧ x.isNot .otherNfInstance = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-nf-id" = true
  respected := { sent := reply aUdm 307 [("location", "https://udm2.example.com/a"), ("3gpp-sbi-target-nf-id", "nfinst=" ++ instanceA)] [.holds .redirectsToOtherTarget true, .holds .otherNfInstance false] }
  broken := { sent := reply aUdm 307 [] [.holds .redirectsToOtherTarget true, .holds .otherNfInstance false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newServiceInstanceMayBeNamed.watch : Watch newServiceInstanceMayBeNamed where read := about "instance of a redirection"

/-- An SCP that redirects a request to another SCP, or a SEPP to another SEPP over another interface than N32, answers 307 or 308 with a RedirectResponse whose targetScp or targetSepp gives the apiRoot of the other one, and with a Location header. -/
abbrev relayRedirectionIsComplete : Rule (About "redirection to another relay") where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.sent.originates = true ∧ (x.kind = .scp ∧ x.cause = some "SCP_REDIRECTION" ∨ x.kind = .sepp ∧ x.cause = some "SEPP_REDIRECTION" ∧ x.sent.nextIs .sepp = false)
  demands x := (x.sent.status = 307 ∨ x.sent.status = 308) ∧ x.sent.hasHeader "location" = true ∧ ∃ n ∈ redirectionTarget x.sent, ∃ r ∈ x.sent.response, ∃ v ∈ (r.json.values n).filterMap Json.string?, apiRoot.accepts v = true
  respected := { sent := relayRedirection "SCP_REDIRECTION" ",\"targetScp\":\"https://scp2.example.com\"" }
  broken := { sent := relayRedirection "SCP_REDIRECTION" ",\"targetScp\":\"https://scp2.example.com\"" [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRedirectionIsComplete.watch : Watch relayRedirectionIsComplete where read := about "redirection to another relay"

/-- If Message Forwarding Depth Control is enabled, the client, or the SCP that received a request without it, includes 3gpp-Sbi-Max-Forward-Hops with the node type "scp" and the number of intermediate SCPs allowed. -/
abbrev hopLimitIsSet : Rule (About "hops allowed for a request") where
  sources := [⟨"29.500", "6.10.10.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.throughScp = true ∧ x.is .depthControlEnabled = true ∧ (x.kind = .nf ∧ x.sent.originates = true ∨ x.kind = .scp ∧ x.sent.relayed = true ∧ x.sent.receivedHeader "3gpp-sbi-max-forward-hops" = none)
  demands x := (hopsLeft x.sent.headers).isSome = true
  respected := { sent := firstHop [.holds .depthControlEnabled true] |> fun x => { x with request := { x.request with headers := x.request.headers ++ [("3gpp-sbi-max-forward-hops", "5; nodetype=scp")] } } }
  broken := { sent := firstHop [.holds .depthControlEnabled true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hopLimitIsSet.watch : Watch hopLimitIsSet where read := about "hops allowed for a request"

/-- An SCP forwards to a next hop SCP a request with 3gpp-Sbi-Max-Forward-Hops and the node type "scp" only if the value is not zero, and decrements it by 1. -/
abbrev hopsAreCounted : Rule (About "hops left of a request") where
  sources := [⟨"29.500", "6.10.10.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.toNextScp = true ∧ ∃ l ∈ x.sent.carried, (hopsLeft l).isSome = true
  demands x := ∃ l ∈ x.sent.carried, ∃ n ∈ hopsLeft l, n ≠ 0 ∧ hopsLeft x.sent.headers = some (n - 1)
  respected := { sent := middleHop [("3gpp-sbi-max-forward-hops", "4; nodetype=scp")] [] [("3gpp-sbi-max-forward-hops", "5; nodetype=scp")] }
  broken := { sent := middleHop [("3gpp-sbi-max-forward-hops", "0; nodetype=scp")] [] [("3gpp-sbi-max-forward-hops", "0; nodetype=scp")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hopsAreCounted.watch : Watch hopsAreCounted where read := about "hops left of a request"

/-- An SCP that obtained an access token from the NRF for a service request may include it in the response to the consumer with 3gpp-Sbi-Access-Token, also when it rejects the request because the token does not grant all the scopes required. -/
abbrev tokenMayBeReturned : Rule (About "access token in a response") where
  sources := [⟨"29.500", "6.10.11.2.1"⟩, ⟨"29.500", "6.10.11.2.2A"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.sent.isRequest = false ∧ x.kind = .scp ∧ x.sent.isServiceResponse = true ∧ x.known "access token obtained from the NRF" ≠ []
  demands x := x.sent.hasHeader "3gpp-sbi-access-token" = true
  respected := { sent := reply anScp 200 [("3gpp-sbi-access-token", "Bearer abc")] [.known "access token obtained from the NRF" "abc"] (some []) }
  broken := { sent := reply anScp 200 [] [.known "access token obtained from the NRF" "abc"] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenMayBeReturned.watch : Watch tokenMayBeReturned where read := about "access token in a response"

/-! ## Decisions -/

/-- A client that receives an error response is able to tell where the request failed: at its next hop SCP or SEPP, or at the HTTP server. -/
abbrev clientCanTellWhereItFailed : Rule (Decided .tellsWhichHopFailed) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .indirectCommunication = true ∧ x.is .errorReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.errorReceived, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.errorReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientCanTellWhereItFailed.watch : Watch clientCanTellWhereItFailed where read := decided .tellsWhichHopFailed

/-- When a request was rejected because of insufficient resources, the client may send it again, or send its next requests, through another SCP or SEPP if an SCP or SEPP rejected it, or to another HTTP server if the server did. -/
abbrev refusedRequestMayGoElsewhere : Rule (Decided .sendsByAnotherPath) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .rejectedForResources = true
  demands x := x.done = true
  respected := { circumstances := [(.rejectedForResources, true)], done := true }
  broken := { circumstances := [(.rejectedForResources, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedRequestMayGoElsewhere.watch : Watch refusedRequestMayGoElsewhere where read := decided .sendsByAnotherPath

/-- An SCP or a client that receives an error response with no-retry set to true considers that the request cannot be served anywhere. -/
abbrev noRetryMeansNowhere : Rule (Decided .considersRequestUnservable) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .noRetryReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.noRetryReceived, true)], done := true }
  broken := { circumstances := [(.noRetryReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetryMeansNowhere.watch : Watch noRetryMeansNowhere where read := decided .considersRequestUnservable

/-- An SCP or a client that receives an error response with no-retry set to true does not retry the request, neither at the original HTTP server instance nor at another one. -/
abbrev noRetryIsObeyed : Rule (Decided .retriesAtAnyServer) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .noRetryReceived = true
  demands x := x.done = false
  respected := { circumstances := [(.noRetryReceived, true)], done := false }
  broken := { circumstances := [(.noRetryReceived, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetryIsObeyed.watch : Watch noRetryIsObeyed where read := decided .retriesAtAnyServer

/-- A client that receives an error response is able to tell whether the SCP tried to send the request to another HTTP server instance. -/
abbrev clientCanTellIfTheScpRetried : Rule (Decided .tellsWhetherScpRetried) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .indirectCommunication = true ∧ x.is .errorReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.errorReceived, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.errorReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientCanTellIfTheScpRetried.watch : Watch clientCanTellIfTheScpRetried where read := decided .tellsWhetherScpRetried

/-- A client may use request-retransmitted to determine whether it may send the request to another HTTP server instance. -/
abbrev retransmissionInfoMayDecide : Rule (Decided .decidesRetryByResponseInfo) where
  sources := [⟨"29.500", "6.10.8.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .retransmissionInfoReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.retransmissionInfoReceived, true)], done := true }
  broken := { circumstances := [(.retransmissionInfoReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionInfoMayDecide.watch : Watch retransmissionInfoMayDecide where read := decided .decidesRetryByResponseInfo

/-- Set to the next hop SCP or SEPP, or to the HTTP server, a Server header tells the client that this entity is the originator of the error. -/
abbrev serverHeaderNamesTheOrigin : Rule (Decided .takesServerHeaderForOrigin) where
  sources := [⟨"29.500", "6.10.8.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := (x.is .serverNamesNextHop = true ∨ x.is .serverNamesHttpServer = true)
  demands x := x.done = true
  respected := { circumstances := [(.serverNamesNextHop, true)], done := true }
  broken := { circumstances := [(.serverNamesNextHop, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverHeaderNamesTheOrigin.watch : Watch serverHeaderNamesTheOrigin where read := decided .takesServerHeaderForOrigin

/-- A Via header set to the next hop SCP or SEPP in an error response tells the client that this SCP or SEPP is not the originator of the error. -/
abbrev viaHeaderExcludesTheRelay : Rule (Decided .rulesOutTheRelayAsOrigin) where
  sources := [⟨"29.500", "6.10.8.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .viaNamesNextHop = true
  demands x := x.done = true
  respected := { circumstances := [(.viaNamesNextHop, true)], done := true }
  broken := { circumstances := [(.viaNamesNextHop, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def viaHeaderExcludesTheRelay.watch : Watch viaHeaderExcludesTheRelay where read := decided .rulesOutTheRelayAsOrigin

/-- A SEPP forwards unmodified the HTTP status codes and the application errors that it receives. -/
abbrev seppKeepsCodesAndErrors : Rule (Decided .forwardsErrorUnmodified) where
  sources := [⟨"29.500", "6.10.8.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .errorReceived = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.errorReceived, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.errorReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppKeepsCodesAndErrors.watch : Watch seppKeepsCodesAndErrors where read := decided .forwardsErrorUnmodified

/-- A client that is redirected to another target NF service instance sends the request to it, through the same or another SCP. -/
abbrev redirectedRequestIsSentAgain : Rule (Decided .followsRedirectionToNewTarget) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .redirectedToOtherTarget = true
  demands x := x.done = true
  respected := { circumstances := [(.redirectedToOtherTarget, true)], done := true }
  broken := { circumstances := [(.redirectedToOtherTarget, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedRequestIsSentAgain.watch : Watch redirectedRequestIsSentAgain where read := decided .followsRedirectionToNewTarget

/-- An SCP forwards a 3xx redirection towards the client if the URI in Location has another path than the request that was sent to the server. -/
abbrev newPathIsToldToTheClient : Rule (Decided .forwardsRedirection) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.status / 100 = 3 ∧ x.is .pathOfLocationDiffers = true
  demands x := x.done = true
  respected := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, true)], done := true }
  broken := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPathIsToldToTheClient.watch : Watch newPathIsToldToTheClient where read := decided .forwardsRedirection

/-- If the path is the same, an SCP may, by local policy, send the request to the new target NF service instance instead of forwarding the 307 or 308 response. -/
abbrev scpMayFollowTheRedirection : Rule (Decided .sendsToNewTargetItself) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 307 ∨ x.status = 308) ∧ x.isNot .pathOfLocationDiffers = true ∧ x.is .localConfigurationAllows = true
  demands x := x.done = true
  respected := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, false), (.localConfigurationAllows, true)], done := true }
  broken := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, false), (.localConfigurationAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayFollowTheRedirection.watch : Watch scpMayFollowTheRedirection where read := decided .sendsToNewTargetItself

/-- An SCP does not follow itself, instead of forwarding it, a redirection to a URI with another path. -/
abbrev pathChangeIsNotFollowed : Rule (Decided .sendsToNewTargetItself) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ (x.status = 307 ∨ x.status = 308) ∧ x.is .pathOfLocationDiffers = true
  demands x := x.done = false
  respected := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, true)], done := false }
  broken := { kind := .scp, status := 307, circumstances := [(.pathOfLocationDiffers, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangeIsNotFollowed.watch : Watch pathChangeIsNotFollowed where read := decided .sendsToNewTargetItself

/-- A client that receives a 307 or 308 with SCP_REDIRECTION or SEPP_REDIRECTION sends the request to the target NF service instance through the SCP or SEPP that the response indicates. -/
abbrev indicatedRelayIsTaken : Rule (Decided .sendsThroughIndicatedRelay) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .redirectedToOtherRelay = true
  demands x := x.done = true
  respected := { circumstances := [(.redirectedToOtherRelay, true)], done := true }
  broken := { circumstances := [(.redirectedToOtherRelay, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatedRelayIsTaken.watch : Watch indicatedRelayIsTaken where read := decided .sendsThroughIndicatedRelay

/-- When it sends the request again after SCP_REDIRECTION or SEPP_REDIRECTION, the client ignores the Location header. -/
abbrev locationOfTheRelayIsIgnored : Rule (Decided .ignoresLocationHeader) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .redirectedToOtherRelay = true ∧ x.is .resendsTheRequest = true
  demands x := x.done = true
  respected := { circumstances := [(.redirectedToOtherRelay, true), (.resendsTheRequest, true)], done := true }
  broken := { circumstances := [(.redirectedToOtherRelay, true), (.resendsTheRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationOfTheRelayIsIgnored.watch : Watch locationOfTheRelayIsIgnored where read := decided .ignoresLocationHeader

/-- When it sends the request again after SCP_REDIRECTION or SEPP_REDIRECTION, the client uses the apiRoot in targetScp or targetSepp as the apiRoot of the request URI. -/
abbrev apiRootOfTheRelayIsUsed : Rule (Decided .usesApiRootOfIndicatedRelay) where
  sources := [⟨"29.500", "6.10.9.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .redirectedToOtherRelay = true ∧ x.is .resendsTheRequest = true
  demands x := x.done = true
  respected := { circumstances := [(.redirectedToOtherRelay, true), (.resendsTheRequest, true)], done := true }
  broken := { circumstances := [(.redirectedToOtherRelay, true), (.resendsTheRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apiRootOfTheRelayIsUsed.watch : Watch apiRootOfTheRelayIsUsed where read := decided .usesApiRootOfIndicatedRelay

/-- An SCP for which loop detection through the Via header is enabled checks, for each request received, whether "SCP-" and its own FQDN is in the Via headers. -/
abbrev viaIsCheckedForLoops : Rule (Decided .looksForItselfInVia) where
  sources := [⟨"29.500", "6.10.10.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .loopDetectionEnabled = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.loopDetectionEnabled, true)], done := true }
  broken := { kind := .scp, circumstances := [(.loopDetectionEnabled, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def viaIsCheckedForLoops.watch : Watch viaIsCheckedForLoops where read := decided .looksForItselfInVia

/-- An SCP that forwards to a next hop SCP a request with 3gpp-Sbi-Max-Forward-Hops and the node type "scp" first checks whether the value is zero. -/
abbrev hopsAreChecked : Rule (Decided .checksHopsLeft) where
  sources := [⟨"29.500", "6.10.10.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .hopLimitReceived = true ∧ x.is .addressesNextScp = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.hopLimitReceived, true), (.addressesNextScp, true)], done := true }
  broken := { kind := .scp, circumstances := [(.hopLimitReceived, true), (.addressesNextScp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hopsAreChecked.watch : Watch hopsAreChecked where read := decided .checksHopsLeft

end FiveG.Sbi
