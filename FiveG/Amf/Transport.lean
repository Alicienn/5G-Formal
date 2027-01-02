import FiveG.Amf.Communication
import FiveG.Sbi.Statuses
import FiveG.Nssf.Api
import FiveG.Nrf.TokenApi

/-! How the messages of the communication service of the AMF are carried: media types, multipart messages with their binary parts, headers, what the service leaves to the common clauses, and who may use it (29.518 6.1.2, 6.1.6.4, 6.1.7, 6.1.9). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt contentIdsIn bareId multipartWellFormed mediaParameters objectsIn)
open FiveG.Nssf (mediaTypeOf)
open FiveG.CommonData

/-! ## Media types and multipart messages -/

/-- The error types that the service has beside ProblemDetails. Their media type is JSON, as for its other data types. -/
def serviceErrorTypes : List String := ["UeContextCreateError", "AssignEbiError", "N1N2MessageTransferError", "N2InformationTransferError"]
/-- The media type of a body that is not multipart: Problem Details for a ProblemDetails object in an error, JSON otherwise. -/
def commMediaType {a : String} (x : AmfSent a) : String := if x.status < 400 || serviceErrorTypes.any (commBook.fitsType · x.json) then "application/json" else "application/problem+json"

/-- A body in the messages of the service is JSON with the Content-Type `application/json`, or a multipart message with `multipart/related`; a ProblemDetails object has `application/problem+json`. -/
abbrev commBodiesHaveTheirMediaType : Rule (AmfSent "comm bodies have their media type") where
  sources := [⟨"29.518", "6.1.2.2.2"⟩, ⟨"29.518", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && !x.sent.body.isEmpty && (x.status < 300 || 400 ≤ x.status)
  demands x := x.isMultipart || ((x.header "content-type").map mediaTypeOf == some (commMediaType x) && (Json.read x.sent.body).isSome)
  respected := { sent := commAnswer .unsubscribeStatus 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  broken := { sent := commAnswer .unsubscribeStatus 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commBodiesHaveTheirMediaType.watch : Watch commBodiesHaveTheirMediaType where read := amfMessages "comm bodies have their media type"

/-- A multipart message of the service has one JSON part, which is the root and comes first, and one binary part or more. Its `type` parameter is "application/json". Each binary part has a Content-ID header, and an attribute of the JSON part has the value of this header as `contentId`. -/
abbrev commMultipartIsWellFormed : Rule (AmfSent "comm multipart is well formed") where
  sources := [⟨"29.518", "6.1.2.2.2"⟩, ⟨"29.518", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && x.isMultipart
  demands x := multipartWellFormed x.sent.headers x.sent.body && ((x.parts.drop 1).all fun (h, _) => (Http.mediaType h) != some "application/json")
  respected := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commMultipartIsWellFormed.watch : Watch commMultipartIsWellFormed where read := amfMessages "comm multipart is well formed"

/-- When the JSON of a message refers to binary data with a `contentId`, the message is multipart and has a binary part whose Content-ID is this one. -/
abbrev binaryDataComeInTheirPart : Rule (AmfSent "binary data come in their part") where
  sources := [⟨"29.518", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && !(contentIdsIn x.json).isEmpty
  demands x := x.isMultipart && (contentIdsIn x.json).all fun i => (x.parts.drop 1).any fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i
  respected := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := commAsk .transferMessage "{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def binaryDataComeInTheirPart.watch : Watch binaryDataComeInTheirPart where read := amfMessages "binary data come in their part"

/-- A multipart message may leave out the `start` parameter, since its root is the first part. -/
abbrev rootNeedsNoStartParameter : Rule (AmfSent "root needs no start parameter") where
  sources := [⟨"29.518", "6.1.2.4"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && x.isMultipart
  demands x := (x.header "content-type").any fun v => (mediaParameters v).all (·.1 != "start")
  respected := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"; start=\"<r>\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rootNeedsNoStartParameter.watch : Watch rootNeedsNoStartParameter where read := amfMessages "root needs no start parameter"

/-- The media type of the binary data to which each attribute refers: N1 messages and mobile terminated data, N2 information, and GTP-C messages.
From: 29.518 6.1.6.4.1, 29.518 6.1.2.2.2 -/
def binaryAttributes : List (String × String) := [("n1MessageContent", "application/vnd.3gpp.5gnas"), ("mtData", "application/vnd.3gpp.5gnas"), ("ngapData", "application/vnd.3gpp.ngap"), ("forwardRelocationRequest", "application/vnd.3gpp.gtpc"), ("relocationCancelRequest", "application/vnd.3gpp.gtpc")]
/-- The binary parts of a message that an attribute of this table refers to, each with the media type that it has to have and the one that it has. -/
def binaryPartsOf {a : String} (x : AmfSent a) : List (String × Option String) := (objectsIn 16 x.json).flatMap fun o => binaryAttributes.flatMap fun (k, t) => match textUnder o [k, "contentId"] with
  | some i => ((x.parts.drop 1).filter fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i).map fun (h, _) => (t, Http.mediaType h)
  | none => []

/-- A binary part has the content type of its data (`binaryAttributes`): `vnd.3gpp.5gnas` for an N1 message and for mobile terminated data, `vnd.3gpp.ngap` for N2 information, `vnd.3gpp.gtpc` for a GTP-C message. -/
abbrev binaryPartsHaveTheirSubtype : Rule (AmfSent "binary parts have their subtype") where
  sources := [⟨"29.518", "6.1.2.2.2"⟩, ⟨"29.518", "6.1.6.4.1"⟩, ⟨"29.518", "6.1.6.4.2"⟩, ⟨"29.518", "6.1.6.4.3.1"⟩, ⟨"29.518", "6.1.6.4.4"⟩, ⟨"29.518", "6.1.6.4.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && !(binaryPartsOf x).isEmpty
  demands x := (binaryPartsOf x).all fun (due, has) => has == some due
  respected := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := commAsk .transferMessage "--b\r\nContent-Type: application/json\r\n\r\n{\"n1MessageContainer\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def binaryPartsHaveTheirSubtype.watch : Watch binaryPartsHaveTheirSubtype where read := amfMessages "binary parts have their subtype"

/-- The content types that are supported: those of the messages, and those of the binary parts. -/
def commContentTypes : List String := ["application/json", "application/problem+json", "multipart/related", "application/vnd.3gpp.ngap", "application/vnd.3gpp.5gnas", "application/vnd.3gpp.gtpc"]
/-- The operations with multipart messages: the requests, and the answers too where the text names them. -/
def multipartOps : List (String × List CommOp) := [("request", [.transferMessage, .transferNonUe, .notifyN1, .notifyN2, .notifyNonUe, .transferContext, .createContext]), ("response", [.transferMessage, .transferNonUe])]

/-- The AMF and its consumers support JSON, Problem Details and multipart messages, and the binary parts of N1 messages, N2 information, mobile terminated data and GTP-C messages (`commContentTypes`). `about`: the content type. -/
abbrev commContentTypesAreSupported : Rule (AmfDeed "comm content types are supported") where
  sources := [⟨"29.518", "6.1.2.2.2"⟩, ⟨"29.518", "6.1.2.4"⟩, ⟨"29.518", "6.1.6.4.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a content type" && commContentTypes.contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a content type", about := "multipart/related", done := true }
  broken := { nfType := "AMF", deed := "supports a content type", about := "application/vnd.3gpp.ngap", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commContentTypesAreSupported.watch : Watch commContentTypesAreSupported where read := amfDeeds "comm content types are supported"

/-- Multipart messages are supported, to carry N1 and N2 information, in the requests to transfer messages of a UE or N2 information of no UE, to transfer and to create the context of a UE, in the notifications of N1 messages and of N2 information, and in the answers to the two transfers of messages (`multipartOps`). `about`: the operation; `known`: request or response. -/
abbrev multipartIsSupportedWhereNeeded : Rule (AmfDeed "multipart is supported where needed") where
  sources := [⟨"29.518", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports multipart messages in an operation" && multipartOps.any fun (m, l) => x.knows "message" == [m] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "NonUeN2MessageTransfer", known := [("message", "response")], done := true }
  broken := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "CreateUEContext", known := [("message", "request")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipartIsSupportedWhereNeeded.watch : Watch multipartIsSupportedWhereNeeded where read := amfDeeds "multipart is supported where needed"

/-- What the binary data of each sort encodes. -/
def binaryContents : List CommonDuty := [
  ⟨"encodes a 5GS NAS message of the class given, as 24.501 says", [["the binary part is an N1 message"]]⟩, ⟨"encodes NGAP information elements in ASN.1, as 38.413 9.4 says", [["the binary part is N2 information"]]⟩,
  ⟨"encodes the user data for the UE as the contents of a payload container from octet 4 on, as 24.501 9.11.3.39 says", [["the binary part is mobile terminated data"]]⟩,
  ⟨"encodes a GTP-C message of the type given, as 29.274 says", [["the binary part is a GTP-C message"]]⟩, ⟨"puts the UDP and IP headers of the message in it", [["the binary part is a GTP-C message"]]⟩]

/-- A binary part encodes what its sort says (`binaryContents`): an N1 message a 5GS NAS message of 24.501 of the class given; N2 information the NGAP information elements of 38.413 in ASN.1; mobile terminated data the contents of a payload container from octet 4 on; a GTP-C message a message of 29.274, with its UDP and IP headers. -/
abbrev binaryDataEncodeWhatTheyAre : Rule (AmfDeed "binary data encode what they are") where
  sources := [⟨"29.518", "6.1.6.4.2"⟩, ⟨"29.518", "6.1.6.4.3.1"⟩, ⟨"29.518", "6.1.6.4.4"⟩, ⟨"29.518", "6.1.6.4.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.isDue binaryContents
  demands x := x.done
  respected := { nfType := "AMF", deed := "puts the UDP and IP headers of the message in it", told := [("the binary part is a GTP-C message", true)], done := true }
  broken := { nfType := "AMF", deed := "puts the UDP and IP headers of the message in it", told := [("the binary part is a GTP-C message", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def binaryDataEncodeWhatTheyAre.watch : Watch binaryDataEncodeWhatTheyAre where read := amfDeeds "binary data encode what they are"

/-- The NAS messages that an N1 message may encode, as the text gives them for each class. The list is one of examples.
From: 29.518 6.1.6.4.2 -/
def nasOfClasses : List (String × List String) := [("SM", ["PDU Session Modification Command", "PDU Session Release Command", "PDU Session Establishment Accept"]), ("LPP", ["UE positioning request"]), ("5GMM", ["REGISTRATION REQUEST"]),
  ("UPDP", ["MANAGE UE POLICY COMMAND", "MANAGE UE POLICY COMPLETE", "MANAGE UE POLICY REJECT", "UE STATE INDICATION", "UE POLICY PROVISIONING REQUEST", "UE POLICY PROVISIONING REJECT"]),
  ("LCS", ["lcs-PeriodicTriggeredInvoke", "lcs-EventReport", "lcs-CancelDeferredLocation", "message of a PRU association or disassociation"]), ("SMS", ["CP-DATA", "CP-ACK", "CP-ERROR"]), ("UPP-CM", ["UPP-CM message"])]
/-- The GTP-C messages that the text gives as examples. -/
def gtpcExamples : List String := ["Forward Relocation Request", "Relocation Cancel Request"]

/-- An N1 message of a class may encode one of the NAS messages that the text gives for this class (`nasOfClasses`). `about`: the class; `known`: the message. -/
abbrev n1MessagesMayEncodeTheseMessages : Rule (AmfDeed "n 1 messages may encode these messages") where
  sources := [⟨"29.518", "6.1.6.4.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "encodes a NAS message in an N1 message" && nasOfClasses.any fun (c, l) => c == x.about && (x.knows "message").any l.contains
  demands x := x.done
  respected := { nfType := "AMF", deed := "encodes a NAS message in an N1 message", about := "5GMM", known := [("message", "REGISTRATION REQUEST")], done := true }
  broken := { nfType := "AMF", deed := "encodes a NAS message in an N1 message", about := "5GMM", known := [("message", "REGISTRATION REQUEST")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1MessagesMayEncodeTheseMessages.watch : Watch n1MessagesMayEncodeTheseMessages where read := amfDeeds "n 1 messages may encode these messages"

/-- The GTP-C message may be a Forward Relocation Request or, when the handover is cancelled, a Relocation Cancel Request, in a handover from EPS to 5GS with a change of the AMF. `about`: the message. -/
abbrev gtpcMessagesMayBeThese : Rule (AmfDeed "gtpc messages may be these") where
  sources := [⟨"29.518", "6.1.6.4.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "encodes a GTP-C message in a binary part" && gtpcExamples.contains x.about && x.holds [epsHandoverNewAmf] && (x.about != "Relocation Cancel Request" || x.holds ["the handover is cancelled"])
  demands x := x.done
  respected := { nfType := "AMF", deed := "encodes a GTP-C message in a binary part", about := "Forward Relocation Request", told := [(epsHandoverNewAmf, true)], done := true }
  broken := { nfType := "AMF", deed := "encodes a GTP-C message in a binary part", about := "Forward Relocation Request", told := [(epsHandoverNewAmf, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gtpcMessagesMayBeThese.watch : Watch gtpcMessagesMayBeThese where read := amfDeeds "gtpc messages may be these"

/-! ## Headers, data structures and common clauses -/

/-- The service has no custom header of its own: every header of a message of the service whose name begins with `3gpp-sbi-` is one that 29.500 5.2.3 defines. -/
abbrev noCustomHeaderOfTheService : Rule (AmfSent "no custom header of the service") where
  sources := [⟨"29.518", "6.1.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.op.isSome && x.byNf && x.sent.headers.any fun (n, _) => isCustom n
  demands x := x.sent.headers.all fun (n, _) => !isCustom n || isDiscovery n || mandatoryCustomHeaders.contains n || optionalCustomHeaders.contains n
  respected := { sent := commAsk .unsubscribeStatus (headers := [("3gpp-sbi-message-priority", "10")]) }
  broken := { sent := commAsk .unsubscribeStatus (headers := [("3gpp-sbi-namf-comm", "10")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCustomHeaderOfTheService.watch : Watch noCustomHeaderOfTheService where read := amfMessages "no custom header of the service"

/-- The clauses to which the service sends: the structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), the custom headers (29.500 5.2.3), JSON (29.500 5.4), the OpenAPI file (29.518 A), the handling of errors (29.500 5.2.4) and protocol errors (29.500 5.2.7.2). -/
def commCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.4", "29.518 A", "29.500 5.2.4", "29.500 5.2.7.2"]

/-- The AMF and its consumers use this API as the clauses say to which it sends (`commCommonClauses`): the structure of the URIs and `{apiRoot}`, HTTP/2 and its transport, the standard and the custom headers, JSON, the OpenAPI file, the handling of errors and of protocol errors. `about`: the clause. -/
abbrev commApiFollowsTheCommonClauses : Rule (AmfDeed "comm api follows the common clauses") where
  sources := [⟨"29.518", "6.1.1"⟩, ⟨"29.518", "6.1.2.1"⟩, ⟨"29.518", "6.1.2.2.1"⟩, ⟨"29.518", "6.1.2.2.2"⟩, ⟨"29.518", "6.1.2.3.1"⟩, ⟨"29.518", "6.1.7.1"⟩, ⟨"29.518", "6.1.7.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "follows a common clause" && commCommonClauses.contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "follows a common clause", about := "29.500 5", done := true }
  broken := { nfType := "SMF", deed := "follows a common clause", about := "29.500 5.2.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commApiFollowsTheCommonClauses.watch : Watch commApiFollowsTheCommonClauses where read := amfDeeds "comm api follows the common clauses"

/-- The Namf_Communication service is offered and used through the Namf_Communication API. -/
abbrev communicationUsesItsApi : Rule (AmfDeed "communication uses its api") where
  sources := [⟨"29.518", "6.1.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "uses the Namf_Communication API for the Namf_Communication service"
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses the Namf_Communication API for the Namf_Communication service", done := true }
  broken := { nfType := "SMF", deed := "uses the Namf_Communication API for the Namf_Communication service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def communicationUsesItsApi.watch : Watch communicationUsesItsApi where read := amfDeeds "communication uses its api"

/-- What the table of an operation has for the bodies: the types of `commBodies`, and RedirectResponse with 307 and 308. -/
def messageName (status : Nat) : String := if status == 0 then "request" else toString status
def isInTheTables (op type message : String) : Bool := (commBodies.any fun b => b.op == op && messageName b.status == message && b.forms.any fun f => match f with | .ofType t => t == type | _ => false) ||
  (type == "RedirectResponse" && (message == "307" || message == "308") && (CommOp.ofName op).isSome)

/-- The AMF and its consumers support the data structures that the tables give for the request and for each status code of each operation (`commBodies`). `about`: the operation; `known`: the type, and `request` or the status code. -/
abbrev commDataStructuresAreSupported : Rule (AmfDeed "comm data structures are supported") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a data structure in an operation" && (x.knows "type").any fun t => (x.knows "message").any fun m => isInTheTables x.about t m
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a data structure in an operation", about := "EBIAssignment", known := [("type", "AssignEbiError"), ("message", "409")], done := true }
  broken := { nfType := "AMF", deed := "supports a data structure in an operation", about := "EBIAssignment", known := [("type", "AssignEbiData"), ("message", "request")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commDataStructuresAreSupported.watch : Watch commDataStructuresAreSupported where read := amfDeeds "comm data structures are supported"

/-- The AMF and its consumers support the simple data types of the service (`commSimpleTypes`). `about`: the type. -/
abbrev commSimpleTypesAreSupported : Rule (AmfDeed "comm simple types are supported") where
  sources := [⟨"29.518", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a simple data type" && commSimpleTypes.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a simple data type", about := "Ppi", done := true }
  broken := { nfType := "AMF", deed := "supports a simple data type", about := "EpsBearerId", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commSimpleTypesAreSupported.watch : Watch commSimpleTypesAreSupported where read := amfDeeds "comm simple types are supported"

/-- A data type that the service takes from another specification than 29.571 is the one of the specification that the table names (`commTypesFromElsewhere`). `about`: the type; `known`: the specification. -/
abbrev reusedTypesComeFromTheirSpecification : Rule (AmfDeed "reused types come from their specification") where
  sources := [⟨"29.518", "6.1.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && commTypesFromElsewhere.any (·.1 == x.about) && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => commTypesFromElsewhere.any fun (t, p, _) => t == x.about && p == s
  respected := { nfType := "AMF", deed := "takes a data type from a specification", about := "TaiRange", known := [("specification", "29.510")], done := true }
  broken := { nfType := "AMF", deed := "takes a data type from a specification", about := "TaiRange", known := [("specification", "29.571")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedTypesComeFromTheirSpecification.watch : Watch reusedTypesComeFromTheirSpecification where read := amfDeeds "reused types come from their specification"

/-- The variables in the URIs of the resources, with the resources that have them. -/
def uriVariables : List (String × List CommOp) := [("apiRoot", CommOp.all.filter (!·.isNotification)), ("apiVersion", CommOp.all.filter (!·.isNotification)),
  ("ueContextId", [.createContext, .releaseContext, .assignEbi, .transferContext, .updateRegistration, .relocateContext, .cancelRelocation, .transferMessage, .subscribeMessages, .unsubscribeMessages]),
  ("subscriptionId", [.unsubscribeMessages, .replaceStatus, .unsubscribeStatus]), ("n2NotifySubscriptionId", [.unsubscribeNonUe]), ("n2NotifyCallbackUri", [.notifyNonUe])]

/-- The AMF and its consumers support the variables in the URI of each resource (`uriVariables`), and in the callback URI of the notification of N2 information of no UE. `about`: the operation; `known`: the variable. -/
abbrev uriVariablesAreSupported : Rule (AmfDeed "uri variables are supported") where
  sources := [⟨"29.518", "6.1.3.2.2"⟩, ⟨"29.518", "6.1.3.3.2"⟩, ⟨"29.518", "6.1.3.4.2"⟩, ⟨"29.518", "6.1.3.5.2"⟩, ⟨"29.518", "6.1.3.6.2"⟩, ⟨"29.518", "6.1.3.7.2"⟩, ⟨"29.518", "6.1.3.8.2"⟩, ⟨"29.518", "6.1.3.9.2"⟩,
    ⟨"29.518", "6.1.3.10.2"⟩, ⟨"29.518", "6.1.5.3.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a variable in the URI of an operation" && uriVariables.any fun (v, l) => x.knows "variable" == [v] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a variable in the URI of an operation", about := "AMFStatusChangeUnSubscribe", known := [("variable", "subscriptionId")], done := true }
  broken := { nfType := "AMF", deed := "supports a variable in the URI of an operation", about := "EBIAssignment", known := [("variable", "ueContextId")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriVariablesAreSupported.watch : Watch uriVariablesAreSupported where read := amfDeeds "uri variables are supported"

/-! ## Security -/

/-- Access to the communication service may be authorized with OAuth 2.0, with the client credentials grant, and with the NRF as the authorization server. -/
abbrev commAccessMayBeAuthorized : Rule (AmfDeed "comm access may be authorized") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server"
  demands x := x.done
  respected := { nfType := "AMF", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := true }
  broken := { nfType := "AMF", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commAccessMayBeAuthorized.watch : Watch commAccessMayBeAuthorized where read := amfDeeds "comm access may be authorized"

/-- How OAuth 2.0 is used for this service, if it is. -/
def commOauthDeeds : List String := ["uses the client credentials grant", "takes the NRF as authorization server"]

/-- When OAuth 2.0 authorizes the access, the grant is that of the client credentials, and the authorization server is the NRF (`commOauthDeeds`). -/
abbrev commOauthIsUsedAsSaid : Rule (AmfDeed "comm oauth is used as said") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && commOauthDeeds.contains x.deed && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the NRF as authorization server", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "SMF", deed := "uses the client credentials grant", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commOauthIsUsedAsSaid.watch : Watch commOauthIsUsedAsSaid where read := amfDeeds "comm oauth is used as said"

/-- When OAuth 2.0 is used, a consumer obtains an access token from the authorization server before it uses the service, with the Access Token Request service of 29.510 5.4.2.2. -/
abbrev commTokenIsObtainedFirst : Rule (AmfDeed "comm token is obtained first") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service" && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "SMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commTokenIsObtainedFirst.watch : Watch commTokenIsObtainedFirst where read := amfDeeds "comm token is obtained first"

/-- The scopes of the API, with the operations to which each gives access: the first one to all.
From: 29.518 6.1.9 -/
def commScopes : List (String × List CommOp) := [("namf-comm", CommOp.all), ("namf-comm:ue-contexts:mobility", [.transferContext, .updateRegistration, .createContext, .releaseContext, .relocateContext, .cancelRelocation]), ("namf-comm:ue-contexts:assign-ebi", [.assignEbi]),
  ("namf-comm:n1-n2-messages", [.subscribeMessages, .unsubscribeMessages, .transferMessage, .notifyN1, .notifyN2]), ("namf-comm:non-ue-n2-messages", [.transferNonUe, .subscribeNonUe, .unsubscribeNonUe, .notifyNonUe])]
def scopeCovers (scope op : String) : Bool := commScopes.any fun (s, l) => s == scope && l.any (·.name == op)
def scopeOfComm (s : String) : Bool := Nrf.startsWithText s "namf-comm"

/-- A token request that asks for a scope of this API names one that the API defines (`commScopes`). -/
abbrev commScopesAreTheDefinedOnes : Rule (Nrf.NrfSent "comm scopes are the defined ones") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] && (Nrf.scopesAsked x).any scopeOfComm
  demands x := (Nrf.scopesAsked x).all fun s => !scopeOfComm s || commScopes.any (·.1 == s)
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-comm:n1-n2-messages" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-comm:subscriptions" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commScopesAreTheDefinedOnes.watch : Watch commScopesAreTheDefinedOnes where read := Nrf.nrfMessages "comm scopes are the defined ones"

/-- A scope of the API gives access to its operations (`commScopes`): `namf-comm` to the whole API; `namf-comm:ue-contexts:mobility` to the transfer, the status of the registration, the creation, the release, the relocation and its cancellation; `namf-comm:ue-contexts:assign-ebi` to the assignment of EPS bearer identities; `namf-comm:n1-n2-messages` to the messages of a UE, their subscriptions and their notifications; `namf-comm:non-ue-n2-messages` to those of no UE. `about`: the operation; `known`: the only scope of the token. -/
abbrev scopeGivesItsOperations : Rule (AmfDeed "scope gives its operations") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (x.knows "scope").any (scopeCovers · x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "EBIAssignment", known := [("scope", "namf-comm:ue-contexts:assign-ebi")], done := true }
  broken := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "N1N2MessageTransfer", known := [("scope", "namf-comm")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeGivesItsOperations.watch : Watch scopeGivesItsOperations where read := amfDeeds "scope gives its operations"

/-- A scope of the API gives no access to an operation of this service that is not one of its own (`commScopes`). -/
abbrev scopeGivesNothingElse : Rule (AmfDeed "scope gives nothing else") where
  sources := [⟨"29.518", "6.1.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (CommOp.ofName x.about).isSome && (x.knows "scope").any (fun s => commScopes.any (·.1 == s)) && (x.knows "scope").all (!scopeCovers · x.about)
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "EBIAssignment", known := [("scope", "namf-comm:n1-n2-messages")], done := false }
  broken := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "EBIAssignment", known := [("scope", "namf-comm:n1-n2-messages")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeGivesNothingElse.watch : Watch scopeGivesNothingElse where read := amfDeeds "scope gives nothing else"

end FiveG.Amf
