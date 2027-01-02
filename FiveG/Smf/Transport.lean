import FiveG.Smf.Service
import FiveG.Sbi.Headers
import FiveG.Sbi.Statuses
import FiveG.Nssf.Api
import FiveG.Nrf.TokenApi

/-! How the messages of the PDU session service of the SMF are carried: media types, multipart messages with their binary parts and what these encode, the timestamp of the origination, retries, what the service leaves to the common clauses, and who may use it (29.502 6.1.2, 6.1.6.4, 6.1.7, 6.1.9, C). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt contentIdsIn bareId multipartWellFormed mediaParameters objectsIn)
open FiveG.Nssf (mediaTypeOf)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Media types and multipart messages -/

/-- The error types that the service has beside Problem Details. Their media type is JSON, as for its other data types. -/
def sessionErrorTypes : List String := ["SmContextCreateError", "SmContextUpdateError", "PduSessionCreateError", "HsmfUpdateError", "VsmfUpdateError"]
/-- The media type of a body that is not multipart: Problem Details for a ProblemDetails object in an error, also with attributes of this service beside its own, and JSON otherwise. -/
def sessionMediaType {a : String} (x : AmfSent a) : String := if x.status < 400 || sessionErrorTypes.any (sessionBook.fitsType · x.json) then "application/json" else "application/problem+json"

/-- A body in the messages of the service is JSON with the Content-Type `application/json`, or a multipart message with `multipart/related`; Problem Details have `application/problem+json`. -/
abbrev sessionBodiesHaveTheirMediaType : Rule (AmfSent "session bodies have their media type") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && !x.sent.body.isEmpty && (x.status < 300 || 400 ≤ x.status)
  demands x := x.isMultipart || ((x.header "content-type").map mediaTypeOf == some (sessionMediaType x) && (Json.read x.sent.body).isSome)
  respected := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"TARGET_MME_CAPABILITY\"}" }
  broken := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"TARGET_MME_CAPABILITY\"}" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionBodiesHaveTheirMediaType.watch : Watch sessionBodiesHaveTheirMediaType where read := amfMessages "session bodies have their media type"

/-- A multipart message of the service has one JSON part, which is the root and comes first, and one binary part or more. Its `type` parameter is "application/json". Each binary part has a Content-ID header, and an attribute of the JSON part has the value of this header as `contentId`. -/
abbrev sessionMultipartIsWellFormed : Rule (AmfSent "session multipart is well formed") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && x.isMultipart
  demands x := multipartWellFormed x.sent.headers x.sent.body && ((x.parts.drop 1).all fun (h, _) => (Http.mediaType h) != some "application/json")
  respected := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMultipartIsWellFormed.watch : Watch sessionMultipartIsWellFormed where read := amfMessages "session multipart is well formed"

/-- When the JSON of a message refers to binary data with a `contentId`, the message is multipart and has a binary part whose Content-ID is this one. -/
abbrev sessionBinaryDataComeInTheirPart : Rule (AmfSent "session binary data come in their part") where
  sources := [⟨"29.502", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && !(contentIdsIn x.json).isEmpty
  demands x := x.isMultipart && (contentIdsIn x.json).all fun i => (x.parts.drop 1).any fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i
  respected := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := sessionAsk .updateContext "{\"n1SmMsg\":{\"contentId\":\"n1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionBinaryDataComeInTheirPart.watch : Watch sessionBinaryDataComeInTheirPart where read := amfMessages "session binary data come in their part"

/-- A multipart message may leave out the `start` parameter, since its root is the first part. -/
abbrev sessionRootNeedsNoStart : Rule (AmfSent "session root needs no start") where
  sources := [⟨"29.502", "6.1.2.4"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && x.isMultipart
  demands x := (x.header "content-type").any fun v => (mediaParameters v).all (·.1 != "start")
  respected := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"; start=\"<root>\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRootNeedsNoStart.watch : Watch sessionRootNeedsNoStart where read := amfMessages "session root needs no start"

/-- How many binary parts of a media type a message has. -/
def partsOfType {a : String} (x : AmfSent a) (t : String) : Nat := ((x.parts.drop 1).filter fun (h, _) => Http.mediaType h == some t).length
/-- The most binary parts of each media type: between an AMF and an SMF one N1 and two N2 payloads, and no N4 one; between two SMFs two N1 and three N4 payloads, and no N2 one.
From: 29.502 6.1.2.4 -/
def mostParts : List (List SmfOp × List (String × Nat)) := [([.createContext, .updateContext, .releaseContext], [("application/vnd.3gpp.5gnas", 1), ("application/vnd.3gpp.ngap", 2), ("application/vnd.3gpp.pfcp", 0)]),
  ([.createSession, .updateSession, .updateVisited], [("application/vnd.3gpp.5gnas", 2), ("application/vnd.3gpp.ngap", 0), ("application/vnd.3gpp.pfcp", 3)])]

/-- One or two binary parts, or three N4 payloads, each of a media type that carries N1, N2 or N4 information.
From: 29.502 6.1.2.4, 29.502 6.1.2.2.2 -/
def hasAllowedParts {a : String} (x : AmfSent a) : Bool :=
  let n := (x.parts.drop 1).length
  1 ≤ n && (n ≤ 2 || (n == 3 && partsOfType x "application/vnd.3gpp.pfcp" == n)) && partsOfType x "application/vnd.3gpp.5gnas" + partsOfType x "application/vnd.3gpp.ngap" + partsOfType x "application/vnd.3gpp.pfcp" == n

/-- A multipart message has the payloads that its interface takes (`mostParts`): over N11 one N1 payload, one or two N2 payloads, or some of both; over N16 and N16a one or two N1 payloads, and over N16a one to three N4 payloads. There are one or two binary parts in all, and three only when all of them are N4 payloads; each has one of the three media types. -/
abbrev multipartHasThePayloadsOfItsInterface : Rule (AmfSent "multipart has the payloads of its interface") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.2.4"⟩, ⟨"29.502", "6.1.6.4.5"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.byNf && x.isMultipart && mostParts.any (fun (l, _) => isAbout x l)
  demands x := hasAllowedParts x && mostParts.any fun (l, m) => isAbout x l && m.all fun (t, n) => partsOfType x t ≤ n
  respected := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"},\"n2SmInfo\":{\"contentId\":\"n2\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipartHasThePayloadsOfItsInterface.watch : Watch multipartHasThePayloadsOfItsInterface where read := amfMessages "multipart has the payloads of its interface"

/-- The media type of the binary data to which each attribute refers.
From: 29.502 6.1.6.4.1, 29.502 6.1.2.2.2 -/
def sessionBinaries : List (String × String) := [("n1SmMsg", "application/vnd.3gpp.5gnas"), ("n1SmInfoFromUe", "application/vnd.3gpp.5gnas"), ("n1SmInfoToUe", "application/vnd.3gpp.5gnas"), ("unknownN1SmInfo", "application/vnd.3gpp.5gnas"), ("moData", "application/vnd.3gpp.5gnas"),
  ("mtData", "application/vnd.3gpp.5gnas"), ("n2SmInfo", "application/vnd.3gpp.ngap"), ("n2SmInfoExt1", "application/vnd.3gpp.ngap"), ("n4MessagePayload", "application/vnd.3gpp.pfcp")]
/-- The binary parts to which an attribute of this table refers, each with the media type that it has to have and the one that it has. -/
def sessionPartsOf {a : String} (x : AmfSent a) : List (String × Option String) := (objectsIn 16 x.json).flatMap fun o => sessionBinaries.flatMap fun (k, t) => match (o.values k).head?.bind (textAt · "contentId") with
  | some i => ((x.parts.drop 1).filter fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i).map fun (h, _) => (t, Http.mediaType h)
  | none => []

/-- A binary part has the content type of its data (`sessionBinaries`): `vnd.3gpp.5gnas` for an N1 SM message, for information elements of N1 and for data of the UE in either direction, `vnd.3gpp.ngap` for N2 information, `vnd.3gpp.pfcp` for an N4 message. -/
abbrev sessionBinaryPartsHaveTheirSubtype : Rule (AmfSent "session binary parts have their subtype") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.6.4.1"⟩, ⟨"29.502", "6.1.6.4.2"⟩, ⟨"29.502", "6.1.6.4.3"⟩, ⟨"29.502", "6.1.6.4.4"⟩, ⟨"29.502", "6.1.6.4.5"⟩, ⟨"29.502", "6.1.6.4.6"⟩,
    ⟨"29.502", "6.1.6.4.7"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && !(sessionPartsOf x).isEmpty
  demands x := (sessionPartsOf x).all fun (due, has) => has == some due
  respected := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := sessionAsk .updateContext "--b\r\nContent-Type: application/json\r\n\r\n{\"n1SmMsg\":{\"contentId\":\"n1\"}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n1\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionBinaryPartsHaveTheirSubtype.watch : Watch sessionBinaryPartsHaveTheirSubtype where read := amfMessages "session binary parts have their subtype"

/-- The content types that are supported: those of the messages, and those of the binary parts. -/
def sessionContentTypes : List String := ["application/json", "application/problem+json", "multipart/related", "application/vnd.3gpp.ngap", "application/vnd.3gpp.5gnas", "application/vnd.3gpp.pfcp"]
/-- The operations with multipart messages, in the request and in the answer. -/
def sessionMultipartOps : List (String × List SmfOp) := [("request", [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .updateVisited]), ("response", [.createContext, .updateContext, .createSession, .updateSession, .updateVisited])]

/-- The SMF and its consumers support JSON, Problem Details and multipart messages, and the binary parts of N1, N2 and N4 (`sessionContentTypes`). `about`: the content type. -/
abbrev sessionContentTypesAreSupported : Rule (AmfDeed "session content types are supported") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.2.4"⟩, ⟨"29.502", "6.1.6.4.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports a content type" && sessionContentTypes.contains x.about
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports a content type", about := "multipart/related", done := true }
  broken := { nfType := "SMF", deed := "supports a content type", about := "multipart/related", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionContentTypesAreSupported.watch : Watch sessionContentTypesAreSupported where read := amfDeeds "session content types are supported"

/-- Multipart messages are supported, to carry N1, N2 or N4 payloads, in the requests and the answers that create or update an SM context or a PDU session, and in the request to release an SM context (`sessionMultipartOps`). `about`: the operation; `known`: request or response. -/
abbrev sessionMultipartIsSupportedWhereNeeded : Rule (AmfDeed "session multipart is supported where needed") where
  sources := [⟨"29.502", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports multipart messages in an operation" && sessionMultipartOps.any fun (m, l) => x.knows "message" == [m] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports multipart messages in an operation", about := "Create", known := [("message", "response")], done := true }
  broken := { nfType := "SMF", deed := "supports multipart messages in an operation", about := "Create", known := [("message", "response")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMultipartIsSupportedWhereNeeded.watch : Watch sessionMultipartIsSupportedWhereNeeded where read := amfDeeds "session multipart is supported where needed"

/-! ## What the binary data encode -/

/-- What the binary data of each sort encodes.
From: 29.502 6.1.6.4, 29.502 6.1.2.2.2 -/
def sessionBinaryContents : List CommonDuty := [
  ⟨"encodes a 5GS NAS SM message, as 24.501 says", [["the binary part is an N1 SM message"]]⟩, ⟨"encodes NGAP information elements in ASN.1, as 38.413 9.3 says", [["the binary part is N2 SM information"]]⟩,
  ⟨"encodes one or more NAS SM information elements, each with its type and its length, as 24.501 says", [["the binary part is n1SmInfoFromUe, n1SmInfoToUe or unknownN1SmInfo"]]⟩,
  ⟨"puts the message type as the first information element", [["the binary part is n1SmInfoFromUe, n1SmInfoToUe or unknownN1SmInfo"]]⟩,
  ⟨"puts in the elements that 29.502 5.2.3.1 names for this payload", [["the binary part is n1SmInfoFromUe, n1SmInfoToUe or unknownN1SmInfo"]]⟩,
  ⟨"encodes a message of PFCP on a session, as 29.244 says", [["the binary part is an N4 message"]]⟩, ⟨"puts the PFCP header of the message in it", [["the binary part is an N4 message"]]⟩,
  ⟨"encodes the data contents of a CIoT small data container, octet 4 and those behind it, or the contents of a payload container from octet 4 on, as 24.501 says", [["the binary part is mobile originated data"]]⟩,
  ⟨"encodes the contents of a payload container from octet 4 on, as 24.501 says", [["the binary part is mobile terminated data"]]⟩]

/-- A binary part encodes what its sort says (`sessionBinaryContents`): an N1 SM message a NAS SM message of 24.501; N2 information the NGAP elements of 38.413 in ASN.1; the three attributes for N1 information one or more NAS elements with type and length, those of 29.502 5.2.3.1, and the message type before all others; an N4 message a PFCP message on a session, with its PFCP header; data of the UE the data contents of a small data container or of a payload container. -/
abbrev sessionBinaryDataEncodeWhatTheyAre : Rule (AmfDeed "session binary data encode what they are") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.6.4.2"⟩, ⟨"29.502", "6.1.6.4.3"⟩, ⟨"29.502", "6.1.6.4.4"⟩, ⟨"29.502", "6.1.6.4.5"⟩, ⟨"29.502", "6.1.6.4.6"⟩, ⟨"29.502", "6.1.6.4.7"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue sessionBinaryContents
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the PFCP header of the message in it", told := [("the binary part is an N4 message", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the PFCP header of the message in it", told := [("the binary part is an N4 message", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionBinaryDataEncodeWhatTheyAre.watch : Watch sessionBinaryDataEncodeWhatTheyAre where read := amfDeeds "session binary data encode what they are"

/-- What an N4 message leaves out. -/
def transportHeaders : List CommonDuty := [
  ⟨"puts an IP or a UDP header in the binary part", [["the binary part is an N4 message"]]⟩]

/-- The binary part of an N4 message has no IP header and no UDP header. -/
abbrev n4MessageHasNoTransportHeader : Rule (AmfDeed "n4 message has no transport header") where
  sources := [⟨"29.502", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue transportHeaders
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "puts an IP or a UDP header in the binary part", told := [("the binary part is an N4 message", true)], done := false }
  broken := { nfType := "SMF", deed := "puts an IP or a UDP header in the binary part", told := [("the binary part is an N4 message", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n4MessageHasNoTransportHeader.watch : Watch n4MessageHasNoTransportHeader where read := amfDeeds "n4 message has no transport header"

/-- The NAS SM messages that an N1 SM message may encode, each with its clause of 24.501. -/
def nasSessionMessages : List (String × String) := [
  ("PDU session establishment request", "8.3.1"), ("PDU session establishment accept", "8.3.2"), ("PDU session establishment reject", "8.3.3"), ("PDU session authentication command", "8.3.4"),
  ("PDU session authentication complete", "8.3.5"), ("PDU session authentication result", "8.3.6"), ("PDU session modification request", "8.3.7"), ("PDU session modification reject", "8.3.8"),
  ("PDU session modification command", "8.3.9"), ("PDU session modification complete", "8.3.10"), ("PDU session modification command reject", "8.3.11"), ("PDU session release request", "8.3.12"),
  ("PDU session release reject", "8.3.13"), ("PDU session release command", "8.3.14"), ("PDU session release complete", "8.3.15"), ("5GSM status", "8.3.16"), ("Service-level authentication command", "8.3.17"),
  ("Service-level authentication complete", "8.3.18"), ("Remote UE Report", "8.3.19"), ("Remote UE Report Response", "8.3.20")]

/-- The NGAP elements that N2 SM information may encode: the element, its clause of 38.413, the NGAP messages to which it belongs. -/
def ngapSessionElements : List (String × String × List String) := [
  ("PDU Session Resource Setup Request Transfer", "9.3.4.1", ["PDU SESSION RESOURCE SETUP REQUEST", "INITIAL CONTEXT SETUP REQUEST", "HANDOVER REQUEST"]),
  ("PDU Session Resource Setup Response Transfer", "9.3.4.2", ["PDU SESSION RESOURCE SETUP RESPONSE", "INITIAL CONTEXT SETUP RESPONSE"]),
  ("PDU Session Resource Setup Unsuccessful Transfer", "9.3.4.16", ["PDU SESSION RESOURCE SETUP RESPONSE", "INITIAL CONTEXT SETUP RESPONSE"]),
  ("PDU Session Resource Release Command Transfer", "9.3.4.12", ["PDU SESSION RESOURCE RELEASE COMMAND"]),
  ("PDU Session Resource Release Response Transfer", "9.3.4.21", ["PDU SESSION RESOURCE RELEASE RESPONSE", "UE CONTEXT RELEASE COMPLETE"]),
  ("PDU Session Resource Modify Request Transfer", "9.3.4.3", ["PDU SESSION RESOURCE MODIFY REQUEST"]), ("PDU Session Resource Modify Response Transfer", "9.3.4.4", ["PDU SESSION RESOURCE MODIFY RESPONSE"]),
  ("PDU Session Resource Modify Unsuccessful Transfer", "9.3.4.17", ["PDU SESSION RESOURCE MODIFY RESPONSE"]), ("PDU Session Resource Notify Transfer", "9.3.4.5", ["PDU SESSION RESOURCE NOTIFY"]),
  ("PDU Session Resource Notify Released Transfer", "9.3.4.13", ["PDU SESSION RESOURCE NOTIFY"]), ("PDU Session Resource Modify Indication Transfer", "9.3.4.6", ["PDU SESSION RESOURCE MODIFY INDICATION"]),
  ("PDU Session Resource Modify Confirm Transfer", "9.3.4.7", ["PDU SESSION RESOURCE MODIFY CONFIRM"]),
  ("PDU Session Resource Modify Indication Unsuccessful Transfer", "9.3.4.22", ["PDU SESSION RESOURCE MODIFY CONFIRM"]), ("Path Switch Request Transfer", "9.3.4.8", ["PATH SWITCH REQUEST"]),
  ("Path Switch Request Setup Failed Transfer", "9.3.4.15", ["PATH SWITCH REQUEST"]), ("Path Switch Request Acknowledge Transfer", "9.3.4.9", ["PATH SWITCH REQUEST ACKNOWLEDGE"]),
  ("Path Switch Request Unsuccessful Transfer", "9.3.4.20", ["PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE"]), ("Handover Required Transfer", "9.3.4.14", ["HANDOVER REQUIRED"]),
  ("Handover Request Acknowledge Transfer", "9.3.4.11", ["HANDOVER REQUEST ACKNOWLEDGE"]), ("Handover Resource Allocation Unsuccessful Transfer", "9.3.4.19", ["HANDOVER REQUEST ACKNOWLEDGE"]),
  ("Handover Command Transfer", "9.3.4.10", ["HANDOVER COMMAND"]), ("Handover Preparation Unsuccessful Transfer", "9.3.4.18", ["HANDOVER COMMAND"]),
  ("Secondary RAT Data Usage Report Transfer", "9.3.4.23", ["SECONDARY RAT DATA USAGE REPORT"]), ("UE Context Resume Request Transfer", "9.3.4.24", ["UE CONTEXT RESUME REQUEST"]),
  ("UE Context Resume Response Transfer", "9.3.4.25", ["UE CONTEXT RESUME RESPONSE"]), ("UE Context Suspend Request Transfer", "9.3.4.26", ["UE CONTEXT SUSPEND REQUEST"])]

/-- The NAS elements that n1SmInfoFromUe may encode: the element, its clause of 24.501, the NAS messages from which it comes, or none for all of them. -/
def elementsFromTheUe : List (String × String × List String) := [
  ("Message type", "9.7", []), ("PDU session type", "9.11.4.11", ["PDU Session Establishment Request"]), ("SSC mode", "9.11.4.16", ["PDU Session Establishment Request"]),
  ("Maximum number of supported packet filters", "9.11.4.9", ["PDU Session Establishment Request", "PDU Session Modification Request"]),
  ("Integrity protection maximum data rate", "9.11.4.7", ["PDU Session Modification Request"]), ("SM PDU DN request container", "9.11.4.15", ["PDU Session Establishment Request"]),
  ("Extended protocol configuration options", "9.11.4.6", ["PDU Session Establishment Request", "PDU Session Authentication Complete", "PDU Session Modification Request", "PDU Session Modification Complete", "PDU Session Modification Command Reject", "PDU Session Release Request", "PDU Session Release Complete"]),
  ("EAP message", "9.11.2.2", ["PDU Session Authentication Complete"]), ("Requested QoS rules", "9.11.4.13", ["PDU Session Modification Request"]),
  ("Requested QoS flow descriptions", "9.11.4.12", ["PDU Session Modification Request"]),
  ("5GSM cause", "9.11.4.2", ["PDU Session Modification Request", "PDU Session Release Request", "PDU Session Release Complete"]),
  ("5GSM capability", "9.11.4.1", ["PDU Session Establishment Request", "PDU Session Modification Request"]), ("Mapped EPS bearer contexts", "9.11.4.8", ["PDU Session Modification Request"]),
  ("Remote UE context connected", "9.11.4.29", ["Remote UE Report"]), ("Remote UE context disconnected", "9.11.4.29", ["Remote UE Report"]),
  ("Non-3GPP delay budget", "9.11.4.37", ["PDU Session Modification Request"]), ("URSP rule enforcement reports", "9.11.4.38", ["PDU Session Establishment Request", "PDU Session Modification Request"]),
  ("Non-3GPP device information", "9.11.4.41", ["PDU Session Modification Request"]), ("Service-level-AA container", "9.11.2.10", ["PDU Session Establishment Request", "PDU Session Modification Request"])]

/-- The NAS elements that n1SmInfoToUe may encode: the element, its clause of 24.501, the NAS messages for which it is meant, or none for all of them. -/
def elementsToTheUe : List (String × String × List String) := [
  ("Message type", "9.7", []), ("RQ timer value", "9.11.2.3", ["PDU Session Establishment Accept", "PDU Session Modification Command"]),
  ("EAP message", "9.11.2.2", ["PDU Session Establishment Accept", "PDU Session Establishment Reject", "PDU Session Authentication Command", "PDU Session Authentication Result", "PDU Session Release Command"]),
  ("Allowed SSC mode", "9.11.4.5", ["PDU Session Establishment Reject"]),
  ("Extended protocol configuration options", "9.11.4.6", ["PDU Session Establishment Accept", "PDU Session Establishment Reject", "PDU Session Authentication Command", "PDU Session Authentication Result", "PDU Session Modification Reject", "PDU Session Modification Command", "PDU Session Release Reject", "PDU Session Release Command"]),
  ("5GSM cause", "9.11.4.2", ["PDU Session Establishment Accept", "PDU Session Modification Command"]),
  ("Mapped EPS bearer contexts", "9.11.4.8", ["PDU Session Establishment Accept", "PDU Session Modification Command"]),
  ("ATSSS container", "9.11.4.22", ["PDU Session Establishment Accept", "PDU Session Modification Command", "PDU Session Establishment Reject"]),
  ("N3QAI", "9.11.4.36", ["PDU Session Establishment Accept", "PDU Session Modification Command"]),
  ("Service-level-AA container", "9.11.2.10", ["PDU Session Establishment Accept", "PDU Session Establishment Reject", "PDU Session Modification Command", "PDU Session Release Command"])]

/-- An N1 SM message may encode any of the NAS SM messages of the table (`nasSessionMessages`). `about`: the message. -/
abbrev n1SmMessagesMayBeThese : Rule (AmfDeed "n1 sm messages may be these") where
  sources := [⟨"29.502", "6.1.6.4.2"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "encodes a NAS message in an N1 SM message" && nasSessionMessages.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "SMF", deed := "encodes a NAS message in an N1 SM message", about := "5GSM status", done := true }
  broken := { nfType := "SMF", deed := "encodes a NAS message in an N1 SM message", about := "5GSM status", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1SmMessagesMayBeThese.watch : Watch n1SmMessagesMayBeThese where read := amfDeeds "n1 sm messages may be these"

/-- N2 SM information may encode any of the NGAP elements of the table (`ngapSessionElements`), from an NGAP message to which it belongs. `about`: the element; `known`: the NGAP message. -/
abbrev n2SmInformationMayBeThese : Rule (AmfDeed "n2 sm information may be these") where
  sources := [⟨"29.502", "6.1.6.4.3"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "encodes an NGAP element in N2 SM information" && ngapSessionElements.any fun (e, _, l) => e == x.about && (x.knows "message").any l.contains
  demands x := x.done
  respected := { nfType := "SMF", deed := "encodes an NGAP element in N2 SM information", about := "Handover Command Transfer", known := [("message", "HANDOVER COMMAND")], done := true }
  broken := { nfType := "SMF", deed := "encodes an NGAP element in N2 SM information", about := "Handover Command Transfer", known := [("message", "HANDOVER COMMAND")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n2SmInformationMayBeThese.watch : Watch n2SmInformationMayBeThese where read := amfDeeds "n2 sm information may be these"

/-- The attribute n1SmInfoFromUe may encode the NAS elements of its table, from the NAS messages that the table names (`elementsFromTheUe`), and n1SmInfoToUe those of its own (`elementsToTheUe`). `about`: the element; `known`: the attribute, and the NAS message. -/
abbrev n1InformationMayHaveTheseElements : Rule (AmfDeed "n1 information may have these elements") where
  sources := [⟨"29.502", "6.1.6.4.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.deed == "encodes a NAS element of a message in an attribute for N1 information" && ((x.knows "attribute" == ["n1SmInfoFromUe"] && elementsFromTheUe.any (fun (e, _, l) => e == x.about && (l.isEmpty || (x.knows "message").any l.contains))) || (x.knows "attribute" == ["n1SmInfoToUe"] && elementsToTheUe.any (fun (e, _, l) => e == x.about && (l.isEmpty || (x.knows "message").any l.contains))))
  demands x := x.done
  respected := { nfType := "SMF", deed := "encodes a NAS element of a message in an attribute for N1 information", about := "SSC mode", known := [("attribute", "n1SmInfoFromUe"), ("message", "PDU Session Establishment Request")], done := true }
  broken := { nfType := "SMF", deed := "encodes a NAS element of a message in an attribute for N1 information", about := "SSC mode", known := [("attribute", "n1SmInfoFromUe"), ("message", "PDU Session Establishment Request")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1InformationMayHaveTheseElements.watch : Watch n1InformationMayHaveTheseElements where read := amfDeeds "n1 information may have these elements"

/-- How some NAS elements go between two SMFs. An element that a NAS message has without its type cannot stand among elements that have theirs, and has an attribute of its own. -/
def elementDuties : List CommonDuty := [
  ⟨"encodes the 5GSM capability as it came from the UE", [["it is a V-SMF or an I-SMF", "n1SmInfoFromUe has the 5GSM capability"]]⟩,
  ⟨"encodes the 5GSM cause as it came from the UE", [["it is a V-SMF or an I-SMF", "n1SmInfoFromUe has the 5GSM cause"]]⟩,
  ⟨"gives the 5GSM cause in the attribute for it, n1SmCause", [["it is a V-SMF or an I-SMF", "the NAS message of the UE has the 5GSM cause without a type field"], ["it is an H-SMF or an SMF behind an I-SMF", "the NAS message to the UE has the 5GSM cause without a type field"]]⟩,
  ⟨"gives the maximum data rate in the attributes for it", [["it is a V-SMF or an I-SMF", "the NAS message of the UE has the maximum data rate for integrity protection without a type field"]]⟩,
  ⟨"gives the service-level-AA container in the attribute serviceLevelAaContainer", [["it is a V-SMF or an I-SMF", "the service-level-AA container comes in a Service-level authentication complete message"], ["it is an H-SMF or an SMF behind an I-SMF", "the service-level-AA container is for a Service-level authentication command message"]]⟩,
  ⟨"sends the 5GSM cause of n1SmInfoToUe to the UE without an interpretation", [["it is a V-SMF or an I-SMF", "n1SmInfoToUe has the 5GSM cause"]]⟩]

/-- A V-SMF or an I-SMF gives the 5GSM capability and the 5GSM cause of the UE as they came, and sends the 5GSM cause of n1SmInfoToUe to the UE without an interpretation. A 5GSM cause, a maximum data rate for integrity protection or a service-level-AA container that the NAS message has without its type goes in the attribute for it (`elementDuties`). -/
abbrev nasElementsGoAsSaid : Rule (AmfDeed "nas elements go as said") where
  sources := [⟨"29.502", "6.1.6.4.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.isDue elementDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the maximum data rate in the attributes for it", told := [("it is a V-SMF or an I-SMF", true), ("the NAS message of the UE has the maximum data rate for integrity protection without a type field", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the maximum data rate in the attributes for it", told := [("it is a V-SMF or an I-SMF", true), ("the NAS message of the UE has the maximum data rate for integrity protection without a type field", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasElementsGoAsSaid.watch : Watch nasElementsGoAsSaid where read := amfDeeds "nas elements go as said"

/-- What does not go into n1SmInfoFromUe or n1SmInfoToUe. -/
def elementsKeptOut : List CommonDuty := [
  ⟨"puts the 5GSM cause in n1SmInfoFromUe or n1SmInfoToUe", [["the NAS message of the UE has the 5GSM cause without a type field"], ["the NAS message to the UE has the 5GSM cause without a type field"]]⟩,
  ⟨"puts the maximum data rate for integrity protection in n1SmInfoFromUe", [["the NAS message of the UE has the maximum data rate for integrity protection without a type field"]]⟩,
  ⟨"puts the service-level-AA container in n1SmInfoFromUe or n1SmInfoToUe", [["the service-level-AA container comes in a Service-level authentication complete message"], ["the service-level-AA container is for a Service-level authentication command message"]]⟩]

/-- A 5GSM cause, a maximum data rate for integrity protection or a service-level-AA container that the NAS message has without its type is not put into n1SmInfoFromUe or n1SmInfoToUe (`elementsKeptOut`). -/
abbrev elementsWithoutTypeStayOut : Rule (AmfDeed "elements without type stay out") where
  sources := [⟨"29.502", "6.1.6.4.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.isDue elementsKeptOut
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "puts the maximum data rate for integrity protection in n1SmInfoFromUe", told := [("the NAS message of the UE has the maximum data rate for integrity protection without a type field", true)], done := false }
  broken := { nfType := "SMF", deed := "puts the maximum data rate for integrity protection in n1SmInfoFromUe", told := [("the NAS message of the UE has the maximum data rate for integrity protection without a type field", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsWithoutTypeStayOut.watch : Watch elementsWithoutTypeStayOut where read := amfDeeds "elements without type stay out"

/-- A V-SMF or an I-SMF may interpret and use capabilities of the UE that the 5GSM capability has; others it only sends on. -/
abbrev capabilityMayBeUsedOnTheWay : Rule (AmfDeed "capability may be used on the way") where
  sources := [⟨"29.502", "6.1.6.4.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == "interprets and uses a capability of the UE in the 5GSM capability" && x.holds ["it is a V-SMF or an I-SMF"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "interprets and uses a capability of the UE in the 5GSM capability", told := [("it is a V-SMF or an I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "interprets and uses a capability of the UE in the 5GSM capability", told := [("it is a V-SMF or an I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityMayBeUsedOnTheWay.watch : Watch capabilityMayBeUsedOnTheWay where read := amfDeeds "capability may be used on the way"

/-! ## Headers and retries -/

/-- The header of this service, which gives the time of the request. -/
def originationTimestamp : String := "3gpp-sbi-origination-timestamp"

/-- The header 3gpp-Sbi-Origination-Timestamp has the form of the date of RFC 9110, with three digits for the milliseconds behind the seconds: the same form as 3gpp-Sbi-Sender-Timestamp. -/
abbrev originationTimestampHasItsForm : Rule (AmfSent "origination timestamp has its form") where
  sources := [⟨"29.502", "6.1.2.3.2"⟩, ⟨"29.502", "C.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && (x.header originationTimestamp).isSome
  demands x := (x.header originationTimestamp).any senderTimestamp.accepts
  respected := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")]) }
  broken := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37 GMT")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originationTimestampHasItsForm.watch : Watch originationTimestampHasItsForm where read := amfMessages "origination timestamp has its form"

/-- The header 3gpp-Sbi-Origination-Timestamp gives the date and the time, to the millisecond, at which the entity that originated the request started it. -/
abbrev originationTimestampIsTrue : Rule (AmfSent "origination timestamp is true") where
  sources := [⟨"29.502", "6.1.2.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && (opIn x).isSome && x.byNf && (x.header originationTimestamp).isSome && !(x.known "time at which the originating entity started the request").isEmpty
  demands x := (x.known "time at which the originating entity started the request").any fun t => x.header originationTimestamp == some t
  respected := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")]) (facts := [.known "time at which the originating entity started the request" "Sun, 04 Aug 2019 08:49:37.845 GMT"]) }
  broken := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:38.845 GMT")]) (facts := [.known "time at which the originating entity started the request" "Sun, 04 Aug 2019 08:49:37.845 GMT"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originationTimestampIsTrue.watch : Watch originationTimestampIsTrue where read := amfMessages "origination timestamp is true"

def addedHeader : String := "custom header that the service adds to those of 29.500"
/-- A custom header that a node takes for one of those that this service adds to the ones of 29.500 5.2.3 is 3gpp-Sbi-Origination-Timestamp: the service specifies no other. Custom headers from elsewhere are not ruled out. `known`: the name of the header that is meant to be one of this service. -/
abbrev noOtherCustomHeader : Rule (AmfSent "no other custom header") where
  sources := [⟨"29.502", "6.1.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (opIn x).isSome && x.byNf && !(x.known addedHeader).isEmpty
  demands x := (x.known addedHeader).all fun n => sameText n originationTimestamp
  respected := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")]) (facts := [.known addedHeader "3gpp-Sbi-Origination-Timestamp"]) }
  broken := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-session", "5")]) (facts := [.known addedHeader "3gpp-Sbi-Session"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherCustomHeader.watch : Watch noOtherCustomHeader where read := amfMessages "no other custom header"

def sentAgain : String := "this is a request that failed before and that is sent again"
/-- A timestamp of a request that is sent again is not that of the request on which it rests. -/
def isRenewed {a : String} (x : AmfSent a) (name : String) : Bool := x.follows.any fun t => x.header name != headerIn t.request.headers name

/-- When the AMF sends the same request again, each of the headers 3gpp-Sbi-Origination-Timestamp and 3gpp-Sbi-Sender-Timestamp that is there gives the time at which it sends this message, and so not that of the first request. -/
abbrev repeatedRequestHasNewTimestamps : Rule (AmfSent "repeated request has new timestamps") where
  sources := [⟨"29.502", "6.1.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isRequest && x.byAmf && (opIn x).isSome && x.is sentAgain && x.follows.isSome && [originationTimestamp, "3gpp-sbi-sender-timestamp"].any x.sent.hasHeader
  demands x := [originationTimestamp, "3gpp-sbi-sender-timestamp"].all fun n => !x.sent.hasHeader n || isRenewed x n
  respected := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:38.845 GMT")]), told := [(sentAgain, true)], follows := some (⟨sessionRequest .createContext "{}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")], none⟩) }
  broken := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")]), told := [(sentAgain, true)], follows := some (⟨sessionRequest .createContext "{}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")], none⟩) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatedRequestHasNewTimestamps.watch : Watch repeatedRequestHasNewTimestamps where read := amfMessages "repeated request has new timestamps"

/-- A request of this service has no header that makes it conditional, since the service does not support conditional requests in this version. -/
abbrev sessionRequestsAreNotConditional : Rule (AmfSent "session requests are not conditional") where
  sources := [⟨"29.502", "6.1.2.5"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isRequest && (opIn x).isSome && x.byNf
  demands x := (x.sent.headers.any fun (n, _) => ["if-match", "if-none-match", "if-modified-since", "if-unmodified-since", "if-range"].any (sameText n)) == false
  respected := { sent := sessionAsk .updateContext "{}" }
  broken := { sent := sessionAsk .updateContext "{}" (headers := [("if-match", "\"5\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRequestsAreNotConditional.watch : Watch sessionRequestsAreNotConditional where read := amfMessages "session requests are not conditional"

/-- When a consumer sends a request again, and how it finds where to send it. -/
def retryDuties : List CommonDuty := [
  ⟨"sends the same request again over a new TCP connection to an endpoint, the same or another, of the same NF instance, NF service instance or set", [["the SMF did not process the stream of the request, as 29.500 5.2.8 says", "the procedure that gives rise to the request allows a retry"], ["the SMF rejected the request with a code for a temporary failure, such as 429, 500 or 503", "the procedure that gives rise to the request allows a retry"], ["no response came before the timer of the consumer ran out", "the procedure that gives rise to the request allows a retry"]]⟩,
  ⟨"determines the other service instance as 23.527 6.5 says: with the binding indication if it is supported and there, otherwise with the set or the service persistency of the NF profile", [["it sends a request again to another service instance"]]⟩]

/-- A consumer of the service sends a request again, over a new TCP connection to the same or another endpoint of the same NF instance, service instance or set, when the SMF did not process it, when the SMF rejected it with a code for a temporary failure, and when no response came in time, if the procedure allows it, such as before the end of the N1 or N2 procedure. It finds another service instance as 23.527 6.5 says (`retryDuties`). -/
abbrev failedRequestIsSentAgain : Rule (AmfDeed "failed request is sent again") where
  sources := [⟨"29.502", "6.1.2.5"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue retryDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the same request again over a new TCP connection to an endpoint, the same or another, of the same NF instance, NF service instance or set", told := [("no response came before the timer of the consumer ran out", true), ("the procedure that gives rise to the request allows a retry", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the same request again over a new TCP connection to an endpoint, the same or another, of the same NF instance, NF service instance or set", told := [("no response came before the timer of the consumer ran out", true), ("the procedure that gives rise to the request allows a retry", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRequestIsSentAgain.watch : Watch failedRequestIsSentAgain where read := amfDeeds "failed request is sent again"

/-- What a consumer should look at when it chooses the other instance. -/
def retryAdvice : List CommonDuty := [
  ⟨"takes account of the load control and the overload control information in its choice, as 29.500 6.3 and 6.4 say", [["it sends a request again to another service instance", "it has load control or overload control information"]]⟩]

/-- A consumer that chooses another service instance for its retry should take account of the load and overload control information that it has. -/
abbrev loadGuidesTheRetry : Rule (AmfDeed "load guides the retry") where
  sources := [⟨"29.502", "6.1.2.5"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue retryAdvice
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes account of the load control and the overload control information in its choice, as 29.500 6.3 and 6.4 say", told := [("it sends a request again to another service instance", true), ("it has load control or overload control information", true)], done := true }
  broken := { nfType := "AMF", deed := "takes account of the load control and the overload control information in its choice, as 29.500 6.3 and 6.4 say", told := [("it sends a request again to another service instance", true), ("it has load control or overload control information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadGuidesTheRetry.watch : Watch loadGuidesTheRetry where read := amfDeeds "load guides the retry"

/-- The SMF supports requests that are sent again several times, and handles them with success. -/
abbrev smfHandlesRepeatedRetries : Rule (AmfDeed "smf handles repeated retries") where
  sources := [⟨"29.502", "6.1.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == "handles a request that is sent again, several times if need be, with success"
  demands x := x.done
  respected := { nfType := "SMF", deed := "handles a request that is sent again, several times if need be, with success", done := true }
  broken := { nfType := "SMF", deed := "handles a request that is sent again, several times if need be, with success", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHandlesRepeatedRetries.watch : Watch smfHandlesRepeatedRetries where read := amfDeeds "smf handles repeated retries"

/-! ## Data structures and common clauses -/

/-- The clauses to which the service sends: the structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), the custom headers (29.500 5.2.3), JSON (29.500 5.4), retries with the changes of this service (29.500 5.2.8), the OpenAPI file (29.502 A), notifications (29.500 6.2), errors (29.500 5.2.4) and protocol errors (29.500 5.2.7). -/
def sessionCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.4", "29.500 5.2.8", "29.502 A", "29.500 6.2", "29.500 5.2.4", "29.500 5.2.7"]

/-- The SMF and its consumers use this API as the clauses say to which it sends (`sessionCommonClauses`): the structure of the URIs and `{apiRoot}`, HTTP/2 and its transport, the standard and the custom headers, JSON, retries, the OpenAPI file, notifications, errors and protocol errors. `about`: the clause. -/
abbrev sessionApiFollowsTheCommonClauses : Rule (AmfDeed "session api follows the common clauses") where
  sources := [⟨"29.502", "6.1.1"⟩, ⟨"29.502", "6.1.2.1"⟩, ⟨"29.502", "6.1.2.2.1"⟩, ⟨"29.502", "6.1.2.2.2"⟩, ⟨"29.502", "6.1.2.3.1"⟩, ⟨"29.502", "6.1.2.5"⟩, ⟨"29.502", "6.1.5.1"⟩,
    ⟨"29.502", "6.1.7.1"⟩, ⟨"29.502", "6.1.7.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "follows a common clause" && sessionCommonClauses.contains x.about
  demands x := x.done
  respected := { nfType := "SMF", deed := "follows a common clause", about := "29.500 5", done := true }
  broken := { nfType := "SMF", deed := "follows a common clause", about := "29.500 5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionApiFollowsTheCommonClauses.watch : Watch sessionApiFollowsTheCommonClauses where read := amfDeeds "session api follows the common clauses"

/-- The Nsmf_PDUSession service is offered and used through the Nsmf_PDUSession API. -/
abbrev sessionServiceUsesItsApi : Rule (AmfDeed "session service uses its api") where
  sources := [⟨"29.502", "6.1.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "uses the Nsmf_PDUSession API for the Nsmf_PDUSession service"
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the Nsmf_PDUSession API for the Nsmf_PDUSession service", done := true }
  broken := { nfType := "SMF", deed := "uses the Nsmf_PDUSession API for the Nsmf_PDUSession service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionServiceUsesItsApi.watch : Watch sessionServiceUsesItsApi where read := amfDeeds "session service uses its api"

/-- What the table of an operation has for the bodies of the request, which is `request`, or of a status code. -/
def inSessionTables (op type message : String) : Bool := sessionBodies.any fun b => b.op.name == op && (if b.status == 0 then "request" else toString b.status) == message && b.types.contains type

/-- The SMF and its consumers support the data structures that the tables give for the request and for each status code of each operation, errors and redirections included (`sessionBodies`). `about`: the operation; `known`: the type, and `request` or the status code. -/
abbrev sessionDataStructuresAreSupported : Rule (AmfDeed "session data structures are supported") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports a data structure in an operation" && (x.knows "type").any fun t => (x.knows "message").any fun m => inSessionTables x.about t m
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports a data structure in an operation", about := "Create", known := [("type", "PduSessionCreateError"), ("message", "403")], done := true }
  broken := { nfType := "SMF", deed := "supports a data structure in an operation", about := "Create", known := [("type", "PduSessionCreateError"), ("message", "403")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionDataStructuresAreSupported.watch : Watch sessionDataStructuresAreSupported where read := amfDeeds "session data structures are supported"

/-- The SMF and its consumers support the simple data types of the service (`sessionSimpleTypes`). `about`: the type. -/
abbrev sessionSimpleTypesAreSupported : Rule (AmfDeed "session simple types are supported") where
  sources := [⟨"29.502", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports a simple data type" && sessionSimpleTypes.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports a simple data type", about := "Teid", done := true }
  broken := { nfType := "SMF", deed := "supports a simple data type", about := "Teid", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionSimpleTypesAreSupported.watch : Watch sessionSimpleTypesAreSupported where read := amfDeeds "session simple types are supported"

/-- A data type that the service takes from another specification than 29.571 is the one of the specification that the table names (`sessionTypesFromElsewhere`). `about`: the type; `known`: the specification. -/
abbrev sessionTypesComeFromTheirSpecification : Rule (AmfDeed "session types come from their specification") where
  sources := [⟨"29.502", "6.1.6.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && sessionTypesFromElsewhere.any (·.1 == x.about) && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => sessionTypesFromElsewhere.any fun (t, p, _) => t == x.about && p == s
  respected := { nfType := "SMF", deed := "takes a data type from a specification", about := "IpIndex", known := [("specification", "29.519")], done := true }
  broken := { nfType := "SMF", deed := "takes a data type from a specification", about := "IpIndex", known := [("specification", "29.571")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionTypesComeFromTheirSpecification.watch : Watch sessionTypesComeFromTheirSpecification where read := amfDeeds "session types come from their specification"

/-- The variables in the URIs of the resources, with the operations that have them. -/
def sessionVariables : List (String × List SmfOp) := [("apiRoot", onContexts ++ onSessions), ("apiVersion", onContexts ++ onSessions), ("smContextRef", onContexts.drop 1), ("pduSessionRef", onSessions.drop 1), ("vsmfPduSessionUri", onVisited), ("ismfPduSessionUri", onVisited), ("smContextStatusUri", [.notifyContextStatus])]

/-- The SMF and its consumers support the variables in the URI of each resource, and in the callback URIs (`sessionVariables`). `about`: the operation; `known`: the variable. -/
abbrev sessionVariablesAreSupported : Rule (AmfDeed "session variables are supported") where
  sources := [⟨"29.502", "6.1.3.2.2"⟩, ⟨"29.502", "6.1.3.3.2"⟩, ⟨"29.502", "6.1.3.5.2"⟩, ⟨"29.502", "6.1.3.6.2"⟩, ⟨"29.502", "6.1.3.7.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports a variable in the URI of an operation" && sessionVariables.any fun (v, l) => x.knows "variable" == [v] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports a variable in the URI of an operation", about := "Release", known := [("variable", "pduSessionRef")], done := true }
  broken := { nfType := "SMF", deed := "supports a variable in the URI of an operation", about := "Release", known := [("variable", "pduSessionRef")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionVariablesAreSupported.watch : Watch sessionVariablesAreSupported where read := amfDeeds "session variables are supported"

/-- The grammar of annex C may be given to existing tools, to help to parse the header. -/
abbrev grammarMayFeedATool : Rule (AmfDeed "grammar may feed atool") where
  sources := [⟨"29.502", "C.1"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "gives the grammar of annex C to a tool that helps to parse the header of the service"
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the grammar of annex C to a tool that helps to parse the header of the service", done := true }
  broken := { nfType := "SMF", deed := "gives the grammar of annex C to a tool that helps to parse the header of the service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def grammarMayFeedATool.watch : Watch grammarMayFeedATool where read := amfDeeds "grammar may feed atool"

/-! ## Security -/

/-- Access to the service may be authorized with OAuth 2.0, as the local configuration says, with the client credentials grant and with the NRF as the authorization server. -/
abbrev sessionAccessMayBeAuthorized : Rule (AmfDeed "session access may be authorized") where
  sources := [⟨"29.502", "6.1.9"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server"
  demands x := x.done
  respected := { nfType := "SMF", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := true }
  broken := { nfType := "SMF", deed := "authorizes the access to the service with OAuth 2.0, client credentials and the NRF as authorization server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAccessMayBeAuthorized.watch : Watch sessionAccessMayBeAuthorized where read := amfDeeds "session access may be authorized"

/-- How OAuth 2.0 is used for this service, if it is. -/
def sessionOauthDuties : List CommonDuty := [
  ⟨"uses the client credentials grant", [["OAuth 2.0 authorization is used"]]⟩, ⟨"takes the NRF as authorization server", [["OAuth 2.0 authorization is used"]]⟩,
  ⟨"obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", [["OAuth 2.0 authorization is used"]]⟩]

/-- When OAuth 2.0 authorizes the access, the grant is that of the client credentials, the authorization server is the NRF, and a consumer obtains an access token from it with the Access Token Request service of 29.510 5.4.2.2 before it uses the service (`sessionOauthDuties`). -/
abbrev sessionOauthIsUsedAsSaid : Rule (AmfDeed "session oauth is used as said") where
  sources := [⟨"29.502", "6.1.9"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue sessionOauthDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "AMF", deed := "obtains an access token with the Access Token Request service of 29.510 5.4.2.2 before it uses the service", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOauthIsUsedAsSaid.watch : Watch sessionOauthIsUsedAsSaid where read := amfDeeds "session oauth is used as said"

/-- A token request that asks for a scope whose name begins as that of this API asks for `nsmf-pdusession`, the only one that the API defines. -/
abbrev sessionScopeIsTheOnlyOne : Rule (Nrf.NrfSent "session scope is the only one") where
  sources := [⟨"29.502", "6.1.9"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.asksFor [.getToken] && (Nrf.scopesAsked x).any (Nrf.startsWithText · "nsmf-pdusession")
  demands x := (Nrf.scopesAsked x).all fun s => !Nrf.startsWithText s "nsmf-pdusession" || s == "nsmf-pdusession"
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nsmf-pdusession" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nsmf-pdusession:sm-contexts" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionScopeIsTheOnlyOne.watch : Watch sessionScopeIsTheOnlyOne where read := Nrf.nrfMessages "session scope is the only one"

/-- The scope `nsmf-pdusession` gives access to every operation of the service. `about`: the operation; `known`: the scope of the token. -/
abbrev sessionScopeGivesTheWholeService : Rule (AmfDeed "session scope gives the whole service") where
  sources := [⟨"29.502", "6.1.9"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && x.knows "scope" == ["nsmf-pdusession"] && (SmfOp.ofName x.about).isSome
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the scope of a token as enough for an operation", about := "Release", known := [("scope", "nsmf-pdusession")], done := true }
  broken := { nfType := "SMF", deed := "takes the scope of a token as enough for an operation", about := "Release", known := [("scope", "nsmf-pdusession")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionScopeGivesTheWholeService.watch : Watch sessionScopeGivesTheWholeService where read := amfDeeds "session scope gives the whole service"

end FiveG.Smf
