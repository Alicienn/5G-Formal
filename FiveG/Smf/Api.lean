import FiveG.Smf.Service
import FiveG.Nssf.Api
import FiveG.Amf.Api

/-! What all the messages of the PDU session service of the SMF have in common: operations with their methods and URIs, bodies, success, and redirections (29.502 6.1.1, 6.1.3, 6.1.5, 6.1.10). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)
open FiveG.SmPolicy (feature)

/-! ## Operations, methods and URIs -/

/-- What a node wants, and the operation that serves it.
From: 29.502 6.1.3, 29.502 6.1.5.1 -/
def sessionPurposes : List (String × SmfOp) := [
  ("an SM context has to be created in the SMF, or in the V-SMF for home routed roaming", .createContext), ("an SM context has to be fetched from the SMF, the V-SMF or the I-SMF that has it", .retrieveContext),
  ("an SM context has to be updated, or the SMF has to receive N1 or N2 information from the UE or the access network", .updateContext), ("an SM context has to be released", .releaseContext), ("data that the UE sent over NAS have to reach the SMF, the V-SMF or the I-SMF", .sendMoData),
  ("a PDU session has to be created in the H-SMF, or in the SMF behind an I-SMF", .createSession), ("a PDU session has to be updated in the H-SMF or the SMF, or this SMF has to receive what the UE said in N1 signalling", .updateSession), ("a PDU session has to be released in the H-SMF or the SMF", .releaseSession),
  ("information on a PDU session has to be fetched from the H-SMF or the SMF", .retrieveSession), ("data that the UE sent and that came from the AMF have to reach the H-SMF or the SMF", .transferMoData),
  ("the V-SMF or the I-SMF has to learn a change of the status of the PDU session", .notifyStatus), ("the PDU session has to be modified in the V-SMF or the I-SMF", .updateVisited), ("data for the UE that came from the NEF have to reach the V-SMF or the I-SMF", .transferMtData),
  ("the consumer has to learn a change of the status of the SM context", .notifyContextStatus)]
example : sessionPurposes.map (·.2) = SmfOp.all := by decide +kernel
def sessionPurposesOf {a : String} (x : AmfSent a) : List (String × SmfOp) := sessionPurposes.filter fun (c, _) => x.is c

/-- A request of the PDU session service is for the operation that serves what the node wants (`sessionPurposes`): one operation each to create, fetch, update and release an SM context and to send data of the UE on it; to create, update, release and read a PDU session in the anchor SMF and to send it data of the UE; and, from the anchor SMF, to tell a status, to modify the PDU session in the V-SMF or the I-SMF and to send it data for the UE; and to tell the consumer the status of its SM context. -/
abbrev sessionOperationsServeTheirPurpose : Rule (AmfSent "session operations serve their purpose") where
  sources := [⟨"29.502", "6.1.3.1"⟩, ⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩,
    ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩,
    ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.3.1"⟩, ⟨"29.502", "6.1.5.1"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && x.byNf && (opIn x).isSome && !(sessionPurposesOf x).isEmpty
  demands x := (sessionPurposesOf x).any fun (_, o) => isAbout x [o]
  respected := { sent := sessionAsk .releaseContext, told := [("an SM context has to be released", true)] }
  broken := { sent := sessionAsk .updateContext "{}", told := [("an SM context has to be released", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOperationsServeTheirPurpose.watch : Watch sessionOperationsServeTheirPurpose where read := amfMessages "session operations serve their purpose"

/-- Where a node gave the URI of a request that comes back to it: the operation that comes back, the operation of the exchange before, and the attribute of its request.
From: 29.502 6.1.3.7.2, 29.502 6.1.5.2.2 -/
def givenUris : List (List SmfOp × List SmfOp × List String) := [([.notifyContextStatus], [.createContext, .updateContext], ["smContextStatusUri"]), (onVisited, [.createSession, .updateSession], ["vsmfPduSessionUri", "ismfPduSessionUri"])]
/-- The operation of the exchange on which this one rests. -/
def opBefore {a : String} (x : AmfSent a) : Option SmfOp := x.follows.bind fun t => (sessionService.opOf t.request []).bind SmfOp.ofName
/-- The URIs that the receiver gave for this operation in the exchange before. -/
def urisGivenFor {a : String} (x : AmfSent a) (o : SmfOp) : List String := givenUris.flatMap fun (l, b, k) => if l.contains o && (opBefore x).any b.contains then k.filterMap fun n => x.follows.bind fun t => textAt (Nrf.rootJson t.request.headers t.request.body) n else []
/-- The request has the method of its operation and the path of its resource. Towards a URI that was given, it has the path of this URI, when it is known, with the name of the custom operation behind it. -/
def fitsSmfOp {a : String} (x : AmfSent a) (o : SmfOp) : Bool := x.request.method == o.row.method && if o.isCallback then
  (urisGivenFor x o).isEmpty || (urisGivenFor x o).any fun u => (Http.Uri.read u).any fun v => v.path ++ o.tail == x.request.path else sessionService.hasPath o.row x.request.path

/-- A request of the service has the method and the URI of its operation (`sessionRows`, `fitsSmfOp`): POST on a path behind `nsmf-pdusession` and the version, which is that of the collection of SM contexts or of PDU sessions, or that of one of their elements with the name of the custom operation. A notification of the status of an SM context is a POST on `smContextStatusUri`, and one of the status of a PDU session on `vsmfPduSessionUri` or `ismfPduSessionUri`; `/modify` and `/transfer-mt-data` stand behind this last URI for the two custom operations. -/
abbrev sessionOperationsHaveTheirMethodAndUri : Rule (AmfSent "session operations have their method and uri") where
  sources := [⟨"29.502", "6.1.1"⟩, ⟨"29.502", "6.1.3.1"⟩, ⟨"29.502", "6.1.3.2.2"⟩, ⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.2"⟩, ⟨"29.502", "6.1.3.3.4.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩,
    ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.2"⟩, ⟨"29.502", "6.1.3.6.4.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.1"⟩,
    ⟨"29.502", "6.1.3.7.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.1"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && x.byNf && (x.intent.bind SmfOp.ofName).isSome
  demands x := (x.intent.bind SmfOp.ofName).any (fitsSmfOp x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", intent := some "Notify SM Context Status", follows := some (sessionTurn .createContext "{\"smContextStatusUri\":\"https://amf1.example.com/cb/7\"}" 201 "{}") }
  broken := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", intent := some "Notify SM Context Status", follows := some (sessionTurn .createContext "{\"smContextStatusUri\":\"https://amf1.example.com/cb/8\"}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOperationsHaveTheirMethodAndUri.watch : Watch sessionOperationsHaveTheirMethodAndUri where read := amfMessages "session operations have their method and uri"

/-- The request goes to a URI that its receiver gave before, such as that of the PDU session in a V-SMF: its sender says so, or the exchange before has a URI with which the path begins. This URI may well stand under the name of the API.
From: 29.502 6.1.3.7.2, 29.502 6.1.5.2.2 -/
def goesToAGivenUri {a : String} (x : AmfSent a) : Bool := (callbackOf x.sent.asked).isSome || (opIn x).any SmfOp.isCallback ||
  (urisGivenFor x .notifyStatus ++ urisGivenFor x .notifyContextStatus).any fun u => (Http.Uri.read u).any fun v => v.path.isPrefixOf x.request.path

/-- A request to the service is for a method or a custom operation that the tables give for its resource (`sessionRows`): POST on the two collections, which have no custom operation, and the custom operations on an SM context or a PDU session, which have no standard method in the SMF; there is no custom operation without a resource. OPTIONS is left aside, since 29.500 has a use for it that is common to all services, and so are the requests to a URI that the receiver gave, which have other tables (`goesToAGivenUri`). -/
abbrev sessionResourcesHaveOnlyTheirOperations : Rule (AmfSent "session resources have only their operations") where
  sources := [⟨"29.502", "6.1.3.1"⟩, ⟨"29.502", "6.1.3.2.4"⟩, ⟨"29.502", "6.1.3.3.3"⟩, ⟨"29.502", "6.1.3.3.4.1"⟩, ⟨"29.502", "6.1.3.5.4.1"⟩, ⟨"29.502", "6.1.3.6.3"⟩, ⟨"29.502", "6.1.3.6.4.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && x.byNf && (afterSegment sessionService.api x.request.path).isSome && x.request.method != "OPTIONS" && !goesToAGivenUri x
  demands x := (sessionService.opOf x.request []).isSome
  respected := { sent := sessionAsk .releaseContext }
  broken := { sent := { sessionAsk .releaseContext with request := { (sessionAsk .releaseContext).request with method := "DELETE", path := ["nsmf-pdusession", "v1", "sm-contexts", "r7"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionResourcesHaveOnlyTheirOperations.watch : Watch sessionResourcesHaveOnlyTheirOperations where read := amfMessages "session resources have only their operations"

/-- In the URI of a request to this service, the name `nsmf-pdusession` is followed by the version `v1`. -/
abbrev sessionApiHasItsVersion : Rule (AmfSent "session api has its version") where
  sources := [⟨"29.502", "6.1.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && x.byNf && (afterSegment sessionService.api x.request.path).isSome
  demands x := (afterSegment sessionService.api x.request.path).any fun r => r.head? == some "v1"
  respected := { sent := sessionAsk .releaseContext }
  broken := { sent := { sessionAsk .releaseContext with request := { (sessionAsk .releaseContext).request with path := ["nsmf-pdusession", "v2", "sm-contexts", "r7", "release"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionApiHasItsVersion.watch : Watch sessionApiHasItsVersion where read := amfMessages "session api has its version"

/-- The requests to create an SM context or a PDU session, and the two notifications of a status, have no query parameters. -/
abbrev someSessionRequestsHaveNoQuery : Rule (AmfSent "some session requests have no query") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := asksFor x [.createContext, .createSession, .notifyStatus, .notifyContextStatus] && x.byNf
  demands x := x.request.query.isNone
  respected := { sent := sessionAsk .createContext "{}" }
  broken := { sent := { sessionAsk .createContext with request := { (sessionAsk .createContext).request with query := some "all=true" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someSessionRequestsHaveNoQuery.watch : Watch someSessionRequestsHaveNoQuery where read := amfMessages "some session requests have no query"

/-- The collection and the reference in a path of the service. -/
def referenceIn (path : List String) : Option (List String) := (afterSegment sessionService.api path).map fun r => (r.drop 1).take 2

/-- A request on an SM context or on a PDU session has in its URI the reference that the SMF assigned when it created this resource: the `smContextRef` or the `pduSessionRef` of the Location header in the answer to its creation. The authority and what stands before the name of the API may be others. -/
abbrev sessionResourceIsAddressedByItsReference : Rule (AmfSent "session resource is addressed by its reference") where
  sources := [⟨"29.502", "6.1.3.3.2"⟩, ⟨"29.502", "6.1.3.6.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := asksFor x (onContexts.drop 1 ++ onSessions.drop 1) && x.byNf && (opBefore x).any [SmfOp.createContext, SmfOp.createSession].contains && ((FiveG.Amf.placeBefore x).bind referenceIn).isSome
  demands x := (FiveG.Amf.placeBefore x).bind referenceIn == referenceIn x.request.path
  respected := { sent := sessionAsk .releaseContext, follows := some (sessionTurn .createContext "{}" 201 "{}" [("location", "https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) }
  broken := { sent := sessionAsk .releaseContext, follows := some (sessionTurn .createContext "{}" 201 "{}" [("location", "https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r8")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionResourceIsAddressedByItsReference.watch : Watch sessionResourceIsAddressedByItsReference where read := amfMessages "session resource is addressed by its reference"

/-- The resources of the service with their archetype of 29.501: a document (C.1) or a collection (C.2). -/
def sessionArchetypes : List (String × String) := [("SM contexts collection", "collection"), ("Individual SM context", "document"), ("PDU sessions collection (H-SMF or SMF)", "collection"), ("Individual PDU session (H-SMF or SMF)", "document"), ("Individual PDU session (V-SMF or I-SMF)", "document")]

/-- Each resource of the service is built as its archetype of 29.501 says (`sessionArchetypes`): the SM contexts and the PDU sessions of an SMF as collections, 29.501 C.2; one SM context and one PDU session, also that of a V-SMF or an I-SMF, as documents, 29.501 C.1. `about`: the resource; `known`: the archetype that the SMF gives it. -/
abbrev sessionResourcesFollowTheirArchetype : Rule (AmfDeed "session resources follow their archetype") where
  sources := [⟨"29.502", "6.1.3.2.1"⟩, ⟨"29.502", "6.1.3.3.1"⟩, ⟨"29.502", "6.1.3.5.1"⟩, ⟨"29.502", "6.1.3.6.1"⟩, ⟨"29.502", "6.1.3.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == "builds a resource by an archetype of 29.501" && x.done && sessionArchetypes.any (·.1 == x.about) && !(x.knows "archetype").isEmpty
  demands x := (x.knows "archetype").all fun t => sessionArchetypes.contains (x.about, t)
  respected := { nfType := "SMF", deed := "builds a resource by an archetype of 29.501", about := "Individual SM context", known := [("archetype", "document")], done := true }
  broken := { nfType := "SMF", deed := "builds a resource by an archetype of 29.501", about := "Individual SM context", known := [("archetype", "collection")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionResourcesFollowTheirArchetype.watch : Watch sessionResourcesFollowTheirArchetype where read := amfDeeds "session resources follow their archetype"

/-! ## Bodies -/

/-- The body is of a data type that the table of its operation has for it (`sessionBodies`). -/
def hasItsBody {a : String} (x : AmfSent a) : Bool := (opIn x).any fun o => (bodyOf o x.status).any fun b => b.types.any fun t => sessionBook.fitsType t x.json
/-- The row for the body of a request or of a success. -/
def bodyRow {a : String} (x : AmfSent a) : Option SessionBody := if x.status < 300 then (opIn x).bind (bodyOf · x.status) else none

/-- A request or a success of the service that has to have a body has the one that the table of its operation asks for (`plainBodies`), alone or as the JSON part of a multipart message. -/
abbrev sessionMessagesHaveTheirBody : Rule (AmfSent "session messages have their body") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.byNf && (bodyRow x).any (!·.optional)
  demands x := hasItsBody x
  respected := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"d1\"}}" }
  broken := { sent := sessionAsk .sendMoData }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMessagesHaveTheirBody.watch : Watch sessionMessagesHaveTheirBody where read := amfMessages "session messages have their body"

/-- When a request to release an SM context or a PDU session, or to fetch an SM context, has a body, this is a SmContextReleaseData, a ReleaseData or a SmContextRetrieveData object. -/
abbrev optionalSessionBodyHasItsType : Rule (AmfSent "optional session body has its type") where
  sources := [⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.byNf && (bodyRow x).any (·.optional) && !x.sent.body.isEmpty
  demands x := hasItsBody x
  respected := { sent := sessionAsk .releaseContext "{\"cause\":\"REL_DUE_TO_HO\"}" }
  broken := { sent := sessionAsk .releaseContext "[]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSessionBodyHasItsType.watch : Watch optionalSessionBodyHasItsType where read := amfMessages "optional session body has its type"

/-- A request to fetch an SM context may come without a body. -/
abbrev fetchMayGoWithoutParameters : Rule (AmfSent "fetch may go without parameters") where
  sources := [⟨"29.502", "6.1.3.3.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := asksFor x [.retrieveContext] && x.byNf
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAsk .retrieveContext }
  broken := { sent := sessionAsk .retrieveContext "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fetchMayGoWithoutParameters.watch : Watch fetchMayGoWithoutParameters where read := amfMessages "fetch may go without parameters"

/-- A request to fetch an SM context may have a body, a SmContextRetrieveData object with such parameters as the capabilities of the target MME or the type of SM context that is wanted. -/
abbrev fetchMayHaveParameters : Rule (AmfSent "fetch may have parameters") where
  sources := [⟨"29.502", "6.1.3.3.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := asksFor x [.retrieveContext] && x.byNf
  demands x := !x.sent.body.isEmpty && hasItsBody x
  respected := { sent := sessionAsk .retrieveContext "{\"smContextType\":\"SM_CONTEXT\"}" }
  broken := { sent := sessionAsk .retrieveContext }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fetchMayHaveParameters.watch : Watch fetchMayHaveParameters where read := amfMessages "fetch may have parameters"

/-- There is no body in an answer 204 of this service. -/
abbrev answers204HaveNoBody : Rule (AmfSent "answers204 have no body") where
  sources := [⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩,
    ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.byNf && (opIn x).isSome && x.status == 204
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .releaseContext 204 }
  broken := { sent := sessionAnswer .releaseContext 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answers204HaveNoBody.watch : Watch answers204HaveNoBody where read := amfMessages "answers204 have no body"

/-! ## Success -/

/-- The status codes of a success. -/
def SmfOp.successCodes : SmfOp → List Nat
  | .createContext | .createSession => [201] | .retrieveContext | .retrieveSession => [200] | .updateContext | .updateSession | .updateVisited | .releaseContext | .releaseSession => [200, 204]
  | .sendMoData | .transferMoData | .transferMtData | .notifyStatus | .notifyContextStatus => [204]

/-- A request that succeeds is answered with a code of its operation (`successCodes`): 201 when an SM context or a PDU session is created, 200 when one is read, 204 for data of the UE and for notifications, and 200 or 204 for an update or a release. -/
abbrev sessionSuccessHasItsCode : Rule (AmfSent "session success has its code") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && (x.succeeds || x.is "the request is fulfilled")
  demands x := (opIn x).any fun o => o.successCodes.contains x.status
  respected := { sent := sessionAnswer .retrieveSession 200 "{}" }
  broken := { sent := sessionAnswer .createContext 200 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionSuccessHasItsCode.watch : Watch sessionSuccessHasItsCode where read := amfMessages "session success has its code"

def toReturn : String := "there is information to return"

/-- An update or a release that succeeds is answered with 200 when the SMF has information to return, and with 204 otherwise. -/
abbrev updateAnswerHasABodyWhenNeeded : Rule (AmfSent "update answer has abody when needed") where
  sources := [⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := grants x [.updateContext, .updateSession, .updateVisited, .releaseContext, .releaseSession] && x.byNf && (x.is toReturn || x.isNot toReturn)
  demands x := x.status == if x.is toReturn then 200 else 204
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"DEACTIVATED\"}", told := [(toReturn, true)] }
  broken := { sent := sessionAnswer .updateContext 204, told := [(toReturn, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateAnswerHasABodyWhenNeeded.watch : Watch updateAnswerHasABodyWhenNeeded where read := amfMessages "update answer has abody when needed"

/-- The features that let a release have information in its answer: those of the attributes of its body.
From: 29.502 6.1.6.2.45, 29.502 6.1.6.2.46 -/
def featuresOfReleases : List (SmfOp × List String) := [(.releaseContext, ["CIOT"]), (.releaseSession, ["CIOT", "DTSSA"])]

/-- A release is not answered with 200 when none of the features is in use that have information for this answer (`featuresOfReleases`): cellular IoT for an SM context, cellular IoT or the service areas of SMFs for a PDU session. -/
abbrev releaseReturnsNothingWithoutItsFeature : Rule (AmfSent "release returns nothing without its feature") where
  sources := [⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := grants x [.releaseContext, .releaseSession] && x.byNf && featuresOfReleases.any fun (o, l) => isAbout x [o] && l.all fun f => x.isNot (feature f)
  demands x := (x.status == 200) == false
  respected := { sent := sessionAnswer .releaseContext 204, told := [((feature "CIOT"), false)] }
  broken := { sent := sessionAnswer .releaseContext 200 "{}", told := [((feature "CIOT"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseReturnsNothingWithoutItsFeature.watch : Watch releaseReturnsNothingWithoutItsFeature where read := amfMessages "release returns nothing without its feature"

/-- The collection in which an operation creates a resource. -/
def collectionOf (o : SmfOp) : Option String := if o == .createContext then some "sm-contexts" else if o == .createSession then some "pdu-sessions" else none

/-- The answer 201 to the creation of an SM context or of a PDU session has a Location header with the URI of the new resource: `nsmf-pdusession/v1/sm-contexts/` or `nsmf-pdusession/v1/pdu-sessions/`, and its reference. -/
abbrev createdSessionResourceIsAtItsUri : Rule (AmfSent "created session resource is at its uri") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.createContext, .createSession] && x.byNf && x.status == 201
  demands x := ((x.header "location").bind Http.Uri.read).any fun u => match afterSegment sessionService.api u.path with | some ["v1", c, r] => (opIn x).any (collectionOf · == some c) && r != "" | _ => false
  respected := { sent := sessionAnswer .createContext 201 "{}" (headers := [("location", "https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) }
  broken := { sent := sessionAnswer .createContext 201 "{}" (headers := [("location", "https://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionResourceIsAtItsUri.watch : Watch createdSessionResourceIsAtItsUri where read := amfMessages "created session resource is at its uri"

/-! ## Redirections -/

/-- An NF sends its client elsewhere. -/
def sendsElsewhere {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && (opIn x).isSome && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request; for a request to a resource of the SMF, one of the same resource. -/
def leadsElsewhere {a : String} (x : AmfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && (opIn x).any fun o => o.isCallback || (sessionService.hasPath o.row u.path && afterSegment sessionService.api u.path == afterSegment sessionService.api x.request.path)
/-- Where the new target may be. -/
def nearTargets : List String := ["the new target is in the same SMF", "the new target is in the same SMF set or service set"]

/-- A request of any operation may be answered with 307 or 308, which sends it to another service instance of the same SMF, of its SMF set or of its service set; a notification of the status of an SM context goes to another endpoint of its consumer. -/
abbrev sessionRequestsMayBeRedirected : Rule (AmfSent "session requests may be redirected") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩, ⟨"29.502", "6.1.10"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.is FiveG.Amf.anotherInstance
  demands x := x.status == 307 || x.status == 308
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]), told := [(FiveG.Amf.anotherInstance, true)] }
  broken := { sent := sessionAnswer .releaseContext 500, told := [(FiveG.Amf.anotherInstance, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRequestsMayBeRedirected.watch : Watch sessionRequestsMayBeRedirected where read := amfMessages "session requests may be redirected"

/-- An answer 307 or 308 of an NF has a Location header. It gives another URI of the same resource, at another instance of the service; for a notification or for a request that the anchor SMF starts, the endpoint to which this request is to go. Only when an SCP leads to the same target over another one does 29.500 6.10.9.1 apply instead. -/
abbrev sessionRedirectionGivesAnotherUri : Rule (AmfSent "session redirection gives another uri") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := sendsElsewhere x
  demands x := leadsElsewhere x
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRedirectionGivesAnotherUri.watch : Watch sessionRedirectionGivesAnotherUri where read := amfMessages "session redirection gives another uri"

/-- The instance to which an SMF sends a request with 307 or 308 is in the same SMF, or in the same SMF set or SMF service set. -/
abbrev sessionRedirectionStaysInTheSet : Rule (AmfSent "session redirection stays in the set") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := sendsElsewhere x && !isAbout x [.notifyContextStatus] && nearTargets.all (fun c => x.is c || x.isNot c)
  demands x := nearTargets.any x.is
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]), told := [("the new target is in the same SMF", false), ("the new target is in the same SMF set or service set", true)] }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]), told := [("the new target is in the same SMF", false), ("the new target is in the same SMF set or service set", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRedirectionStaysInTheSet.watch : Watch sessionRedirectionStaysInTheSet where read := amfMessages "session redirection stays in the set"

/-- An answer 307 or 308 may have the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev newSessionTargetMayBeNamed : Rule (AmfSent "new session target may be named") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := sendsElsewhere x
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionTargetMayBeNamed.watch : Watch newSessionTargetMayBeNamed where read := amfMessages "new session target may be named"

/-- The header 3gpp-Sbi-Target-Nf-Id of an answer 307 or 308 gives the identity of the instance, NF or service, to which the request is sent. -/
abbrev newSessionTargetIsTrue : Rule (AmfSent "new session target is true") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := sendsElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a08")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionTargetIsTrue.watch : Watch newSessionTargetIsTrue where read := amfMessages "new session target is true"

/-- An SMF of a set that sends a request with 307 or 308 to a different SMF of the set names this SMF in the header 3gpp-Sbi-Target-Nf-Id, as 29.500 6.10.9.1 says. -/
abbrev otherSmfOfTheSetIsNamed : Rule (AmfSent "other smf of the set is named") where
  sources := [⟨"29.502", "6.1.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := sendsElsewhere x && isSentBy x "SMF" && x.is "the new target is a different SMF of the SMF set"
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]), told := [("the new target is a different SMF of the SMF set", true)] }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]), told := [("the new target is a different SMF of the SMF set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSmfOfTheSetIsNamed.watch : Watch otherSmfOfTheSetIsNamed where read := amfMessages "other smf of the set is named"

/-- For these operations the text lets only an SCP insert the RedirectResponse, and not a SEPP: those of the AMF on its SM contexts, and what comes back to the AMF. -/
def insertedByScpOnly : List SmfOp := [.createContext, .updateContext, .releaseContext, .sendMoData, .notifyContextStatus]

/-- An answer 307 or 308 may have a RedirectResponse as its body. An SCP may be the one that inserts it, and a SEPP too, but for the operations of `insertedByScpOnly`. -/
abbrev sessionRedirectionMayHaveABody : Rule (AmfSent "session redirection may have abody") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SCP", "SEPP"]
  applies x := !x.isRequest && (opIn x).isSome && (x.status == 307 || x.status == 308) && (x.byNf || x.sent.sender.kind == .scp || x.sent.sender.kind == .sepp && !isAbout x insertedByScpOnly)
  demands x := !x.sent.body.isEmpty && sessionBook.fitsType "RedirectResponse" x.json
  respected := { sent := sessionAnswer .releaseContext 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release"), ("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .releaseContext 307 (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRedirectionMayHaveABody.watch : Watch sessionRedirectionMayHaveABody where read := amfMessages "session redirection may have abody"

/-- The body of an answer 307 or 308 of an NF, if there is one, is a RedirectResponse. -/
abbrev bodyOfASessionRedirectionHasItsType : Rule (AmfSent "body of asession redirection has its type") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := sendsElsewhere x && !x.sent.body.isEmpty
  demands x := sessionBook.fitsType "RedirectResponse" x.json
  respected := { sent := sessionAnswer .releaseContext 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  broken := { sent := sessionAnswer .releaseContext 307 "{\"cause\":5}" (headers := [("location", "https://smf9.example.com/nsmf-pdusession/v1/sm-contexts/r7/release")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfASessionRedirectionHasItsType.watch : Watch bodyOfASessionRedirectionHasItsType where read := amfMessages "body of asession redirection has its type"

/-- An SCP that chooses another SMF instance for a request gives the identity of this instance in the header 3gpp-Sbi-Producer-Id, as 29.500 6.10.3.4 says. -/
abbrev scpNamesTheReselectedSmf : Rule (AmfDeed "scp names the reselected smf") where
  sources := [⟨"29.502", "6.1.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "gives the identity of the SMF instance that it reselected in 3gpp-Sbi-Producer-Id"
  demands x := x.done
  respected := { kind := .scp, deed := "gives the identity of the SMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := true }
  broken := { kind := .scp, deed := "gives the identity of the SMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheReselectedSmf.watch : Watch scpNamesTheReselectedSmf where read := amfDeeds "scp names the reselected smf"

end FiveG.Smf
