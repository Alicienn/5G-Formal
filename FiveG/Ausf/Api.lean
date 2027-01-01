import FiveG.Ausf.Authentication
import FiveG.Ausf.Protection
import FiveG.Sbi.Statuses
import FiveG.Sbi.Notifications
import FiveG.Sbi.IndirectAnswers
import FiveG.Nssf.Api

/-! What the three APIs of the AUSF have in common: methods and URIs, status codes, errors, redirections, media types, scopes and features (29.509 6.1, 6.2, 6.3, with what clause 5 asks of the same messages). -/
namespace FiveG.Ausf
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)

/-! ## Methods and URIs -/

def ausfApis : List String := ["nausf-auth", "nausf-sorprotection", "nausf-upuprotection"]
/-- The versions that come after the name of an API of the AUSF in a path. -/
def versionsAfterApis (path : List String) : List (Option String) := ausfApis.filterMap fun api => (afterSegment api path).map (·.head?)
/-- The request has the method and the URI of this operation. -/
def fitsAusfOperation {a : String} (x : AusfSent a) (o : AusfOp) : Bool := x.request.method == o.row.method && o.row.hasPath x.request.path

/-- A request for an operation of the AUSF has its method and the URI of its resource (`ausfRows`): POST on `ue-authentications` to start an authentication and on `ue-authentications/deregister` to clear a context; PUT and DELETE on `5g-aka-confirmation`, POST and DELETE on `eap-session` of a context; POST on `rg-authentications` and on `prose-authentications`, POST and DELETE on `prose-auth` of a context; POST on `ue-sor` and on `ue-upu` after the SUPI. -/
abbrev requestsHaveTheirMethodAndUri : Rule (AusfSent "method and URI of an operation") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩,
    ⟨"29.509", "5.2.2.4.2"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.1"⟩, ⟨"29.509", "6.1.3.1"⟩, ⟨"29.509", "6.1.3.2.2"⟩, ⟨"29.509", "6.1.3.2.4.1"⟩, ⟨"29.509", "6.1.3.3.2"⟩,
    ⟨"29.509", "6.1.3.4.2"⟩, ⟨"29.509", "6.1.3.5.2"⟩, ⟨"29.509", "6.1.3.6.2"⟩, ⟨"29.509", "6.1.3.7.2"⟩, ⟨"29.509", "6.2.1"⟩, ⟨"29.509", "6.2.3.1"⟩, ⟨"29.509", "6.2.3.2.2"⟩, ⟨"29.509", "6.2.3.2.4.1"⟩,
    ⟨"29.509", "6.3.1"⟩, ⟨"29.509", "6.3.3.1"⟩, ⟨"29.509", "6.3.3.2.2"⟩, ⟨"29.509", "6.3.3.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ x.intent.isSome = true
  demands x := ∀ o ∈ x.intent, fitsAusfOperation x o = true
  respected := { sent := ausfAsk .removeEapResult, intent := some .removeEapResult }
  broken := { sent := ausfAsk .confirmAka "{\"resStar\":null}", intent := some .continueEap }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsHaveTheirMethodAndUri.watch : Watch requestsHaveTheirMethodAndUri where read := ausfMessages "method and URI of an operation"

/-- A request on an API of the AUSF is one of its operations: the resource of the SUPI, in SoRProtection and UPUProtection, takes no standard method, only its custom operation. -/
abbrev onlyTheDefinedOperations : Rule (AusfSent "operations of the resources") where
  sources := [⟨"29.509", "6.1.3.1"⟩, ⟨"29.509", "6.2.3.1"⟩, ⟨"29.509", "6.2.3.2.3"⟩, ⟨"29.509", "6.3.3.1"⟩, ⟨"29.509", "6.3.3.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ versionsAfterApis x.request.path ≠ []
  demands x := (ausfOpOf x.request).isSome = true
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false}" }
  broken := { sent := { ausfAsk .protectSor with request := { ausfRequest .protectSor with method := "GET", path := ["nausf-sorprotection", "v1", "imsi-123450000000001"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheDefinedOperations.watch : Watch onlyTheDefinedOperations where read := ausfMessages "operations of the resources"

/-- In the URI of a request, the name of an API of the AUSF is followed by its version "v1". -/
abbrev ausfApiVersionIsV1 : Rule (AusfSent "version in the URI") where
  sources := [⟨"29.509", "6.1.1"⟩, ⟨"29.509", "6.2.1"⟩, ⟨"29.509", "6.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ versionsAfterApis x.request.path ≠ []
  demands x := ∀ v ∈ versionsAfterApis x.request.path, v = some "v1"
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false}" }
  broken := { sent := { ausfAsk .protectUpu with request := { ausfRequest .protectUpu with path := ["nausf-upuprotection", "v2", "imsi-123450000000001", "ue-upu"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfApiVersionIsV1.watch : Watch ausfApiVersionIsV1 where read := ausfMessages "version in the URI"

/-- The body is empty in a DELETE that removes the result of an authentication, and in an answer 204. -/
abbrev removalsHaveNoBody : Rule (AusfSent "messages without body") where
  sources := [⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.4.2"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩]
  strength := .must
  actors := ["AMF", "AUSF"]
  applies x := x.byNf = true ∧ (x.asksFor [.removeAkaResult, .removeEapResult, .removeProseResult] = true ∨ x.op.isSome = true ∧ x.isRequest = false ∧ x.status = 204)
  demands x := x.sent.body = []
  respected := { sent := ausfAsk .removeProseResult }
  broken := { sent := ausfAnswer (ausfAsk .removeAkaResult) 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalsHaveNoBody.watch : Watch removalsHaveNoBody where read := ausfMessages "messages without body"

/-! ## Status codes -/

/-- The status codes of a success. For a 5G ProSe UE, 201 when the request gave the SUCI and 200 when it gave the CP-PRUK ID. -/
def ausfCodesOfSuccess {a : String} (x : AusfSent a) : List Nat := match x.op with
  | some .authenticate | some .authenticateRg => [201]
  | some .authenticateProse => let suci := x.askedJson.has "supiOrSuci"; let pruk := x.askedJson.has "5gPrukId"; if suci && !pruk then [201] else if pruk && !suci then [200] else [200, 201]
  | some .confirmAka | some .continueEap | some .continueProse | some .protectSor | some .protectUpu => [200]
  | some .deregister | some .removeAkaResult | some .removeEapResult | some .removeProseResult => [204]
  | none => []

/-- A request that succeeds is answered with the code of its operation (`ausfCodesOfSuccess`): 201 to the start of the authentication of a UE or of an FN-RG, and of a 5G ProSe UE with its SUCI; 200 to a 5G ProSe UE with its CP-PRUK ID, to the confirmation of 5G AKA, in an EAP session and to the protections; 204 to the clearing of a context and to the removals of results. -/
abbrev ausfSuccessHasItsCode : Rule (AusfSent "code of a success") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩,
    ⟨"29.509", "5.2.2.4.2"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩,
    ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩,
    ⟨"29.509", "6.3.3.2.4.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.op.isSome = true ∧ x.isRequest = false ∧ x.byAusf = true ∧ (x.is .succeeded = true ∨ x.succeeds = true)
  demands x := x.status ∈ ausfCodesOfSuccess x
  respected := { sent := ausfAnswer (ausfAsk .authenticateProse "{\"5gPrukId\":\"pruk-7@example.com\",\"relayServiceCode\":7,\"nonce1\":\"AQID\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}") 200 "{\"knrProSe\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\"nonce2\":\"AQID\"}" }
  broken := { sent := ausfAnswer (ausfAsk .authenticateProse "{\"5gPrukId\":\"pruk-7@example.com\",\"relayServiceCode\":7,\"nonce1\":\"AQID\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}") 201 "{\"knrProSe\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\"nonce2\":\"AQID\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfSuccessHasItsCode.watch : Watch ausfSuccessHasItsCode where read := ausfMessages "code of a success"

/-- A reason for which a request fails, with the operations concerned, the status code, the application error, and whether the text demands to give this error as `cause` or only allows it.
From: 29.509 6.1.3, 29.509 6.1.7.3, 29.509 6.2.3.2.4.2.2, 29.509 6.2.7.3, 29.509 6.3.3.2.4.2.2, 29.509 6.3.7.3
Differs: FiveG.Nssf.NssfFailure, the failures of another service -/
structure AusfFailure where
  reason : AusfCondition
  ops : List AusfOp
  status : Nat
  cause : String
  causeDue : Bool

/-- The operations of the UEAuthentication API that may fail for an error of their input or of the server. -/
def startsAndSteps : List AusfOp := [.authenticate, .confirmAka, .continueEap, .authenticateRg, .authenticateProse, .continueProse]
def authenticationOps : List AusfOp := [.authenticate, .deregister, .confirmAka, .removeAkaResult, .continueEap, .removeEapResult, .authenticateRg, .authenticateProse, .continueProse, .removeProseResult]
def ausfFailures : List AusfFailure := [
  ⟨.badInput, startsAndSteps, 400, "", false⟩, ⟨.notAllowed, [.authenticate, .authenticateRg, .authenticateProse], 403, "", false⟩,
  ⟨.servingNetworkNotAuthorized, [.authenticate], 403, "SERVING_NETWORK_NOT_AUTHORIZED", true⟩, ⟨.authenticationRejected, [.authenticate, .authenticateRg, .authenticateProse], 403, "AUTHENTICATION_REJECTED", false⟩,
  ⟨.invalidKeyIdentifier, [.authenticate, .authenticateProse], 403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER", false⟩, ⟨.invalidSchemeOutput, [.authenticate, .authenticateRg, .authenticateProse], 403, "INVALID_SCHEME_OUTPUT", false⟩,
  ⟨.userUnknown, [.authenticate, .authenticateRg, .authenticateProse], 404, "USER_NOT_FOUND", false⟩, ⟨.internalError, [.authenticate, .confirmAka, .continueEap, .authenticateProse, .continueProse], 500, "", false⟩,
  ⟨.avGenerationProblem, [.authenticate, .authenticateProse], 500, "AV_GENERATION_PROBLEM", true⟩, ⟨.schemeUnsupported, [.authenticate], 501, "UNSUPPORTED_PROTECTION_SCHEME", false⟩,
  ⟨.contextUnknown, [.deregister], 404, "CONTEXT_NOT_FOUND", false⟩, ⟨.noUpstreamAnswer, authenticationOps, 504, "UPSTREAM_SERVER_ERROR", false⟩, ⟨.networkFailure, authenticationOps, 504, "NETWORK_FAILURE", false⟩,
  ⟨.counterAboutToWrap, [.protectSor, .protectUpu], 503, "COUNTER_WRAP", true⟩]
/-- The rows of the reasons that the answering node knows to hold. -/
def ausfFailuresOf {a : String} (x : AusfSent a) : List AusfFailure := ausfFailures.filter fun f => x.opIn f.ops && x.is f.reason
/-- It answers a request that fails for a reason of the table, and does not send its client elsewhere. -/
def failsForItsReason {a : String} (x : AusfSent a) : Bool := !x.isRequest && x.byAusf && !(ausfFailuresOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- A request that fails for a reason of the tables is answered with the status code of the reason (`ausfFailures`). 400: an error in the input parameters. 403: the UE may not be authenticated, the serving network is not authorized, the user cannot be authenticated with this method, the identifier of the public key is not valid, the SUCI cannot be decrypted. 404: the user is unknown; for the clearing of a context, the AUSF finds no resource for the URI. 500: an internal error, or the UDM could not generate the vector. 501: the protection scheme is not supported. 504: no answer from a peer such as the UDM, or a problem of the network. 503: the counter of SoR or UPU protection is about to wrap around. For several reasons, the code of one of them. -/
abbrev ausfReasonHasItsCode : Rule (AusfSent "code of a failure") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩,
    ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.7.3"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.2.7.3"⟩,
    ⟨"29.509", "6.3.3.2.4.2.2"⟩, ⟨"29.509", "6.3.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := failsForItsReason x = true
  demands x := x.status ∈ (ausfFailuresOf x).map (·.status)
  respected := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 503 "{\"cause\":\"COUNTER_WRAP\"}", told := [(.counterAboutToWrap, true)] }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 500 "{\"cause\":\"COUNTER_WRAP\"}", told := [(.counterAboutToWrap, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfReasonHasItsCode.watch : Watch ausfReasonHasItsCode where read := ausfMessages "code of a failure"

/-- The causes of the rows of the failure whose status code is the one of this answer, and whose cause has to be given, or may be. -/
def ausfCausesFor {a : String} (x : AusfSent a) (due : Bool) : List String := ((ausfFailuresOf x).filter fun f => f.causeDue == due && f.cause != "" && f.status == x.status).map (·.cause)

/-- The AUSF gives as `cause` SERVING_NETWORK_NOT_AUTHORIZED when it refuses an authentication because the serving network is not authorized; AV_GENERATION_PROBLEM when it fails because the UDM could not generate the authentication vector; COUNTER_WRAP when the counter of SoR or UPU protection is about to wrap around. -/
abbrev ausfCauseIsGiven : Rule (AusfSent "cause that is due") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = false ∧ x.byAusf = true ∧ ausfCausesFor x true ≠ []
  demands x := ∃ c ∈ ausfCausesFor x true, textAt x.json "cause" = some c
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 403 "{\"cause\":\"SERVING_NETWORK_NOT_AUTHORIZED\"}", told := [(.servingNetworkNotAuthorized, true)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 403 "{\"cause\":\"AUTHENTICATION_REJECTED\"}", told := [(.servingNetworkNotAuthorized, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCauseIsGiven.watch : Watch ausfCauseIsGiven where read := ausfMessages "cause that is due"

/-- For the other reasons, an answer 4xx or 5xx may give the application error of its reason as `cause`: AUTHENTICATION_REJECTED, INVALID_HN_PUBLIC_KEY_IDENTIFIER, INVALID_SCHEME_OUTPUT, USER_NOT_FOUND, UNSUPPORTED_PROTECTION_SCHEME, CONTEXT_NOT_FOUND, UPSTREAM_SERVER_ERROR, NETWORK_FAILURE. -/
abbrev ausfCauseMayBeGiven : Rule (AusfSent "cause that is allowed") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩,
    ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.7.3"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.isRequest = false ∧ x.byAusf = true ∧ ausfCausesFor x false ≠ []
  demands x := ∃ c ∈ ausfCausesFor x false, textAt x.json "cause" = some c
  respected := { sent := ausfAnswer (ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}") 404 "{\"cause\":\"CONTEXT_NOT_FOUND\"}", told := [(.contextUnknown, true)] }
  broken := { sent := ausfAnswer (ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}") 404 "", told := [(.contextUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCauseMayBeGiven.watch : Watch ausfCauseMayBeGiven where read := ausfMessages "cause that is allowed"

/-- The rows of the application error that an answer gives, for its operation. -/
def rowsOfItsCause {a : String} (x : AusfSent a) : List AusfFailure := ausfFailures.filter fun f => x.opIn f.ops && f.cause != "" && textAt x.json "cause" == some f.cause

/-- An answer with an application error of the AUSF services has the status code of this error (`ausfFailures`), and gives it only when its reason holds. -/
abbrev ausfErrorMeansWhatItSays : Rule (AusfSent "application error of an answer") where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.7.3"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.2.7.3"⟩,
    ⟨"29.509", "6.3.3.2.4.2.2"⟩, ⟨"29.509", "6.3.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = false ∧ x.byAusf = true ∧ x.succeeds = false ∧ rowsOfItsCause x ≠ []
  demands x := ∃ f ∈ rowsOfItsCause x, x.status = f.status ∧ x.isNot f.reason = false
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 404 "{\"cause\":\"USER_NOT_FOUND\"}" }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 403 "{\"cause\":\"USER_NOT_FOUND\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfErrorMeansWhatItSays.watch : Watch ausfErrorMeansWhatItSays where read := ausfMessages "application error of an answer"

/-- An answer with an error of the AUSF services may give as `cause` one of the errors that all services share, those of Table 5.2.7.2-1 of 29.500. -/
abbrev ausfCommonErrorsMayBeUsed : Rule (AusfSent "common application errors") where
  sources := [⟨"29.509", "6.1.7.3"⟩, ⟨"29.509", "6.2.7.3"⟩, ⟨"29.509", "6.3.7.3"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.op.isSome = true ∧ x.isRequest = false ∧ x.byAusf = true ∧ x.sent.isError = true
  demands x := ((textAt x.json "cause").bind (causeRow .nf)).isSome = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 400 "{\"cause\":\"MANDATORY_IE_MISSING\"}" }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 403 "{\"cause\":\"AUTHENTICATION_REJECTED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCommonErrorsMayBeUsed.watch : Watch ausfCommonErrorsMayBeUsed where read := ausfMessages "common application errors"

/-- The codes beside those of success that the table of an operation lists. -/
def ausfCodesListed (o : AusfOp) : List Nat := [307, 308] ++ match o with
  | .authenticate => [400, 403, 404, 500, 501]
  | .authenticateRg => [400, 403, 404]
  | .authenticateProse => [400, 403, 404, 500]
  | .confirmAka | .continueEap | .continueProse => [400, 500]
  | .deregister => [404]
  | .removeAkaResult | .removeEapResult | .removeProseResult => []
  | .protectSor | .protectUpu => [503]

/-- The AUSF answers a request that it does not fulfil with a code that the table of its operation lists (`ausfCodesListed`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev ausfFailureHasAListedCode : Rule (AusfSent "listed codes") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩,
    ⟨"29.509", "5.2.2.4.2"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩,
    ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩,
    ⟨"29.509", "6.3.3.2.4.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = false ∧ x.byAusf = true ∧ x.op.isSome = true ∧ 300 ≤ x.status
  demands x := ∀ o ∈ x.op, x.status ∈ ausfCodesListed o ∨ (400 ≤ x.status ∧ supportOf x.status x.request.method = some .mandatory)
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 501 "{\"cause\":\"UNSUPPORTED_PROTECTION_SCHEME\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 409 "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfFailureHasAListedCode.watch : Watch ausfFailureHasAListedCode where read := ausfMessages "listed codes"

/-! ## Redirections -/

/-- The answer of the AUSF that sends its client elsewhere. -/
def ausfSendsElsewhere {a : String} (x : AusfSent a) : Bool := !x.isRequest && x.op.isSome && x.byAusf && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request, of the same resource. -/
def ausfGivesAnotherUri {a : String} (x : AusfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && x.op.any fun o => o.row.hasPath u.path

/-- A request may be redirected, with 307 or 308, to another service instance of the same AUSF, or to another AUSF of its set. -/
abbrev ausfRedirectionMayBeUsed : Rule (AusfSent "use of redirections") where
  sources := [⟨"29.509", "6.1.10"⟩, ⟨"29.509", "6.2.10"⟩, ⟨"29.509", "6.3.10"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.isRequest = false ∧ x.byAusf = true ∧ x.op.isSome = true ∧ x.is .redirects = true
  demands x := x.status = 307 ∨ x.status = 308
  respected := { sent := ausfAnswer (ausfAsk .removeAkaResult) 307 "" [("location", "https://ausf2.example.com/nausf-auth/v1/ue-authentications/ctx-7/5g-aka-confirmation")], told := [(.redirects, true)] }
  broken := { sent := ausfAnswer (ausfAsk .removeAkaResult) 500 "", told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfRedirectionMayBeUsed.watch : Watch ausfRedirectionMayBeUsed where read := ausfMessages "use of redirections"

/-- An answer 307 or 308 of the AUSF has a Location header with a URI of the same resource at another service instance of the same AUSF or of its set, not the URI of the request. A redirection by an SCP is left to 29.500. -/
abbrev ausfRedirectionGivesAnotherUri : Rule (AusfSent "URI of a redirected request") where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩,
    ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.3.3.2.4.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := ausfSendsElsewhere x = true
  demands x := ausfGivesAnotherUri x = true
  respected := { sent := ausfRedirectionMayBeUsed.respected.sent }
  broken := { sent := ausfAnswer (ausfAsk .removeAkaResult) 307 "" [("location", "https://ausf1.example.com/nausf-auth/v1/ue-authentications/ctx-7/5g-aka-confirmation")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfRedirectionGivesAnotherUri.watch : Watch ausfRedirectionGivesAnotherUri where read := ausfMessages "URI of a redirected request"

/-- When an AUSF of an AUSF set redirects a request to another AUSF of the set with 307 or 308, the header 3gpp-Sbi-Target-Nf-Id gives the identity of this other AUSF. -/
abbrev newAusfIsNamed : Rule (AusfSent "new AUSF of a redirected request") where
  sources := [⟨"29.509", "6.1.10"⟩, ⟨"29.509", "6.2.10"⟩, ⟨"29.509", "6.3.10"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := ausfSendsElsewhere x = true ∧ x.is .toAnotherOfTheSet = true
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := ausfAnswer (ausfAsk .removeAkaResult) 307 "" [("location", "https://ausf2.example.com/nausf-auth/v1/ue-authentications/ctx-7/5g-aka-confirmation"), ("3gpp-sbi-target-nf-id", "nfinst=7c1d2e3f-2222-4bc1-b9da-47c9c5d14b02")], told := [(.toAnotherOfTheSet, true)] }
  broken := { sent := ausfAnswer (ausfAsk .removeAkaResult) 307 "" [("location", "https://ausf2.example.com/nausf-auth/v1/ue-authentications/ctx-7/5g-aka-confirmation")], told := [(.toAnotherOfTheSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAusfIsNamed.watch : Watch newAusfIsNamed where read := ausfMessages "new AUSF of a redirected request"

/-- Any other answer 307 or 308 of the AUSF may have the header 3gpp-Sbi-Target-Nf-Id, with the NF instance or the service instance to which the request is redirected. -/
abbrev ausfTargetMayBeNamed : Rule (AusfSent "new target of a redirected request") where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩,
    ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.3.3.2.4.2.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := ausfSendsElsewhere x = true ∧ x.is .toAnotherOfTheSet = false
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := newAusfIsNamed.respected.sent }
  broken := { sent := ausfRedirectionMayBeUsed.respected.sent }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfTargetMayBeNamed.watch : Watch ausfTargetMayBeNamed where read := ausfMessages "new target of a redirected request"

/-- An SCP may answer a request of the AUSF services with 307 or 308 and a RedirectResponse of its own, which leads to another SCP. -/
abbrev scpMayRedirectAusfRequests : Rule (AusfSent "redirection by an SCP") where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩,
    ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.3.3.2.4.2.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.isRequest = false ∧ x.op.isSome = true ∧ x.sent.originates = true ∧ x.is .redirects = true ∧ x.sent.sender.kind = .scp
  demands x := (x.status = 307 ∨ x.status = 308) ∧ x.json.has "targetScp" = true
  respected := { sent := ausfAnswer (ausfAsk .removeAkaResult) 307 "{\"cause\":\"SCP_REDIRECTION\",\"targetScp\":\"https://scp2.example.com\"}" [("location", "https://scp2.example.com/")] [] Nrf.nrfScp, told := [(.redirects, true)] }
  broken := { sent := ausfAnswer (ausfAsk .removeAkaResult) 504 "" [] [] Nrf.nrfScp, told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayRedirectAusfRequests.watch : Watch scpMayRedirectAusfRequests where read := ausfMessages "redirection by an SCP"

/-- An SCP that selected or reselected the AUSF for a request of the AUSF services names the new AUSF in 3gpp-Sbi-Producer-Id of the response that it forwards, as 29.500 6.10.3.4 says: with its NF Instance ID, and without delegated discovery with its NF Service Instance ID too; the response is a success or an error with the context transferred, and does not have the header yet. -/
abbrev scpNamesTheNewAusf : Rule (About "AUSF named by an SCP") where
  sources := [⟨"29.509", "6.1.10"⟩, ⟨"29.509", "6.2.10"⟩, ⟨"29.509", "6.3.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.request.path.head? ∈ ausfApis.map some ∧ x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "3gpp-sbi-producer-id" = none ∧
    isIndirect x.sent.asked = true
  demands x := producerIds x.sent "nfinst" ≠ [] ∧ (routeOf x.sent.asked = some .indirect → producerIds x.sent "nfservinst" ≠ [])
  respected := { sent := { reply anScp 200 (named "; nfservinst=xyz") [.selected] (some []) .indirect with request := ausfRequest .removeAkaResult } }
  broken := { sent := { reply anScp 200 (named) [.selected] (some []) .indirect with request := ausfRequest .removeAkaResult } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheNewAusf.watch : Watch scpNamesTheNewAusf where read := about "AUSF named by an SCP"

/-! ## Media types -/

/-- The media type of the body of a message: Problem Details for an error, the 3GPP hypermedia format for an answer with links, JSON otherwise. -/
def ausfMediaTypeDue {a : String} (x : AusfSent a) : String := if x.isRequest then "application/json" else typeOfAnswer x.status (String.ofList (x.sent.body.map fun b => Char.ofNat b.toNat))

/-- A body in the messages of the AUSF services, beside a redirection, has the Content-Type "application/json"; the problem details of an error have "application/problem+json", and an answer with hypermedia links, in the UEAuthentication API, has "application/3gppHal+json". -/
abbrev ausfBodiesHaveTheirMediaType : Rule (AusfSent "media type of a body") where
  sources := [⟨"29.509", "6.1.2.2.2"⟩, ⟨"29.509", "6.2.2.2.2"⟩, ⟨"29.509", "6.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := x.op.isSome = true ∧ x.byNf = true ∧ x.sent.body ≠ [] ∧ ¬(300 ≤ x.status ∧ x.status < 400)
  demands x := (x.header "content-type").map Nssf.mediaTypeOf = some (Http.lower (ausfMediaTypeDue x).toList |> String.ofList)
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 eapContext [("location", contextUri)] }
  broken := { sent := { ausfAnswer (ausfAsk .authenticate authenticationBody) 201 eapContext [("location", contextUri)] with response := some { status := 201, headers := [("content-type", "application/json"), ("location", contextUri)], body := ascii eapContext } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfBodiesHaveTheirMediaType.watch : Watch ausfBodiesHaveTheirMediaType where read := ausfMessages "media type of a body"

/-! ## Features told -/

/-- The messages whose body has `supportedFeatures`: the requests of all operations but the removals, and the answers of the AUSF in an EAP session and to a 5G ProSe UE. -/
def ausfFeaturesDue {a : String} (x : AusfSent a) : Bool :=
  x.asksFor [.authenticate, .deregister, .confirmAka, .continueEap, .authenticateRg, .authenticateProse, .continueProse, .protectSor, .protectUpu] ||
  (x.byAusf && (x.givesStatus [.continueEap, .continueProse, .authenticateProse] 200 || x.givesStatus [.authenticateProse] 201))

/-- A node that supports at least one feature of the API tells its supported features in `supportedFeatures`: a consumer in the body of each request but the removals; the AUSF in the EAP session answers and in the answers to a 5G ProSe UE. -/
abbrev ausfFeaturesAreTold : Rule (AusfSent "features told") where
  sources := [⟨"29.509", "6.1.6.2.2"⟩, ⟨"29.509", "6.1.6.2.6"⟩, ⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.9"⟩, ⟨"29.509", "6.1.6.2.11"⟩, ⟨"29.509", "6.1.6.2.12"⟩, ⟨"29.509", "6.1.6.2.13"⟩,
    ⟨"29.509", "6.1.6.2.14"⟩, ⟨"29.509", "6.1.6.2.16"⟩, ⟨"29.509", "6.2.6.2.2"⟩, ⟨"29.509", "6.3.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := ausfFeaturesDue x = true ∧ x.is .supportsSomeFeature = true
  demands x := x.json.has "supportedFeatures" = true
  respected := { sent := ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\",\"supportedFeatures\":\"1\"}", told := [(.supportsSomeFeature, true)] }
  broken := { sent := ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}", told := [(.supportsSomeFeature, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfFeaturesAreTold.watch : Watch ausfFeaturesAreTold where read := ausfMessages "features told"

/-! ## Scopes -/

/-- The scopes of the APIs of the AUSF: the whole UEAuthentication API, or its UE, FN-RG and ProSe authentications; SoRProtection and UPUProtection, each with the name of its service only. -/
def ausfScopes : List String := ["nausf-auth", "nausf-auth:ue-authentications", "nausf-auth:rg-authentications", "nausf-auth:prose-authentications", "nausf-sorprotection", "nausf-upuprotection"]

/-- A token request that asks for a scope of an API of the AUSF names one that the API defines (`ausfScopes`). -/
abbrev ausfScopesAreTheDefinedOnes : Rule (Nrf.NrfSent "scopes of the AUSF") where
  sources := [⟨"29.509", "6.1.8"⟩, ⟨"29.509", "6.2.8"⟩, ⟨"29.509", "6.3.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ (Nrf.scopesAsked x).any (Nrf.startsWithText · "nausf-") = true
  demands x := ∀ s ∈ Nrf.scopesAsked x, Nrf.startsWithText s "nausf-" = true → s ∈ ausfScopes
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nausf-auth:ue-authentications" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nausf-sorprotection:ue-sor" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfScopesAreTheDefinedOnes.watch : Watch ausfScopesAreTheDefinedOnes where read := Nrf.nrfMessages "scopes of the AUSF"

end FiveG.Ausf
