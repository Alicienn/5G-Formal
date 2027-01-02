import FiveG.Amf.ExposureErrors
import FiveG.Amf.Transport

/-! Headers, media types, multipart messages, the use of the APIs and security, for the five other services of the AMF (29.518 6.2 to 6.6). Each rule is over the list of services, with the names and the values of each. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt contentIdsIn bareId multipartWellFormed mediaParameters)
open FiveG.CommonData
open FiveG.Nssf (mediaTypeOf)

/-! ## Media types and multipart messages -/

/-- The operations whose messages may be multipart, because they carry N2 information: all those of the broadcast service but the release, and the transfer of the multicast service.
From: 29.518 6.5.2.4, 29.518 6.6.2.4 -/
def n2Ops : List NamfOp := [.createBroadcast, .updateBroadcast, .notifyBroadcast, .transferMulticast]
/-- The media type of a body that is not multipart: JSON Patch for the change of a subscription to events, Problem Details in an error, JSON otherwise. -/
def namfMediaType {a : String} (x : AmfSent a) : String := if x.wants [.modify, .modifySet] then "application/json-patch+json" else if x.status < 400 then "application/json" else "application/problem+json"

/-- A body in the messages of the five services is JSON with the Content-Type `application/json`; `application/json-patch+json` for the change of a subscription to events; `application/problem+json` for the ProblemDetails of an error. Only the operations that carry N2 information (`n2Ops`) have multipart messages, with `multipart/related`. -/
abbrev namfBodiesHaveTheirMediaType : Rule (AmfSent "namf bodies have their media type") where
  sources := [⟨"29.518", "6.2.2.2.2"⟩, ⟨"29.518", "6.3.2.2.2"⟩, ⟨"29.518", "6.4.2.2.2"⟩, ⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.6.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.namf.isSome && x.byNf && !x.sent.body.isEmpty && (x.status < 300 || 400 ≤ x.status)
  demands x := if x.isMultipart then x.namfIn n2Ops else (x.header "content-type").map mediaTypeOf == some (namfMediaType x) && (Json.read x.sent.body).isSome
  respected := { sent := namfAsk .modify "[]" (headers := [("content-type", "application/json-patch+json")]) }
  broken := { sent := namfAsk .modify "[]" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfBodiesHaveTheirMediaType.watch : Watch namfBodiesHaveTheirMediaType where read := amfMessages "namf bodies have their media type"

/-- A multipart message of the broadcast or of the multicast service has one JSON part, which is the root and comes first, and binary parts: one or more for broadcast, exactly one for multicast. Its `type` parameter is "application/json". Each binary part has a Content-ID header, and an attribute of the JSON part has the value of this header as `contentId`. -/
abbrev mbsMultipartIsWellFormed : Rule (AmfSent "mbs multipart is well formed") where
  sources := [⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.2.4"⟩, ⟨"29.518", "6.6.2.2.2"⟩, ⟨"29.518", "6.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.namfIn n2Ops && x.byNf && x.isMultipart
  demands x := multipartWellFormed x.sent.headers x.sent.body && (x.parts.drop 1).all (fun (h, _) => Http.mediaType h != some "application/json") && (!x.namfIn multicastOps || x.parts.length == 2)
  respected := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMultipartIsWellFormed.watch : Watch mbsMultipartIsWellFormed where read := amfMessages "mbs multipart is well formed"

/-- When the JSON of a message of the broadcast or of the multicast service refers to binary data with a `contentId`, the message is multipart and has a binary part whose Content-ID is this one. -/
abbrev mbsBinaryDataComeInTheirPart : Rule (AmfSent "mbs binary data come in their part") where
  sources := [⟨"29.518", "6.5.2.4"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.6.2.4"⟩, ⟨"29.518", "6.6.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.namfIn n2Ops && x.byNf && !(contentIdsIn x.json).isEmpty
  demands x := x.isMultipart && (contentIdsIn x.json).all fun i => (x.parts.drop 1).any fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i
  respected := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n3\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBinaryDataComeInTheirPart.watch : Watch mbsBinaryDataComeInTheirPart where read := amfMessages "mbs binary data come in their part"

/-- A multipart message of the broadcast or of the multicast service may leave out the `start` parameter, since its root is the first part. -/
abbrev mbsRootNeedsNoStartParameter : Rule (AmfSent "mbs root needs no start parameter") where
  sources := [⟨"29.518", "6.5.2.4"⟩, ⟨"29.518", "6.6.2.4"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.namfIn n2Ops && x.byNf && x.isMultipart
  demands x := (x.header "content-type").any fun v => (mediaParameters v).all (·.1 != "start")
  respected := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"; start=root")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsRootNeedsNoStartParameter.watch : Watch mbsRootNeedsNoStartParameter where read := amfMessages "mbs root needs no start parameter"

/-- A binary part in a message of the broadcast or of the multicast service has the content type `application/vnd.3gpp.ngap`. -/
abbrev mbsBinaryPartsAreNgap : Rule (AmfSent "mbs binary parts are ngap") where
  sources := [⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.6.4.1"⟩, ⟨"29.518", "6.5.6.4.2.1"⟩, ⟨"29.518", "6.6.2.2.2"⟩, ⟨"29.518", "6.6.6.4.1"⟩, ⟨"29.518", "6.6.6.4.2.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.namfIn n2Ops && x.byNf && x.isMultipart && !(x.parts.drop 1).isEmpty
  demands x := (x.parts.drop 1).all fun (h, _) => Http.mediaType h == some "application/vnd.3gpp.ngap"
  respected := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  broken := { sent := namfAsk .transferMulticast "--b\r\nContent-Type: application/json\r\n\r\n{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0A0B0C\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}},\"n2MbsSmInfo\":{\"ngapIeType\":\"MBS_SES_UPD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}\r\n--b\r\nContent-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n2\r\n\r\n0\r\n--b--" (headers := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBinaryPartsAreNgap.watch : Watch mbsBinaryPartsAreNgap where read := amfMessages "mbs binary parts are ngap"

/-- The content types that each service supports. -/
def namfContentTypes (service : String) : List String := ["application/json", "application/problem+json"] ++ if service == exposureService.callbackApi then ["application/json-patch+json"] else
  if [broadcastService.callbackApi, multicastService.callbackApi].contains service then ["multipart/related", "application/vnd.3gpp.ngap"] else []

/-- The AMF and its consumers support the content types of each of the five services (`namfContentTypes`): JSON and Problem Details for all; JSON Patch for Namf_EventExposure; multipart messages and NGAP data for the broadcast and the multicast service. `about`: the content type; `known`: the service. -/
abbrev namfContentTypesAreSupported : Rule (AmfDeed "namf content types are supported") where
  sources := [⟨"29.518", "6.2.2.2.2"⟩, ⟨"29.518", "6.3.2.2.2"⟩, ⟨"29.518", "6.4.2.2.2"⟩, ⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.6.4.1"⟩, ⟨"29.518", "6.6.2.2.2"⟩, ⟨"29.518", "6.6.6.4.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a content type of a service" && (x.knows "service").any fun s => (serviceNamed s).isSome && (namfContentTypes s).contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a content type of a service", about := "application/json-patch+json", known := [("service", "Namf_EventExposure")], done := true }
  broken := { nfType := "AMF", deed := "supports a content type of a service", about := "application/json-patch+json", known := [("service", "Namf_EventExposure")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfContentTypesAreSupported.watch : Watch namfContentTypesAreSupported where read := amfDeeds "namf content types are supported"

/-- Multipart messages are supported, to carry N2 information, in the requests and the answers of the creation and the update of a broadcast context and of the notification of its status, and in those of the transfer of N2 information of a multicast session (`n2Ops`). `about`: the operation; `known`: request or response. -/
abbrev mbsMultipartIsSupportedWhereNeeded : Rule (AmfDeed "mbs multipart is supported where needed") where
  sources := [⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.2.4"⟩, ⟨"29.518", "6.6.2.2.2"⟩, ⟨"29.518", "6.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports multipart messages in an operation" && [["request"], ["response"]].contains (x.knows "message") && n2Ops.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "Namf_MBSBroadcast_ContextUpdate", known := [("message", "response")], done := true }
  broken := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "Namf_MBSBroadcast_ContextUpdate", known := [("message", "response")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMultipartIsSupportedWhereNeeded.watch : Watch mbsMultipartIsSupportedWhereNeeded where read := amfDeeds "mbs multipart is supported where needed"

/-- The NGAP elements of each value of `ngapIeType`, with the service, the clause of 38.413, and the NGAP messages to which they belong.
From: 29.518 6.5.6.3.4, 29.518 6.5.6.4.2.2, 29.518 6.6.6.3.3, 29.518 6.6.6.4.2.2 -/
def mbsElements : List (String × String × String × List String) := [
  ("MBS_SES_REQ", "MBS Session Setup or Modification Request Transfer", "9.3.5.3", ["BROADCAST SESSION SETUP REQUEST", "BROADCAST SESSION MODIFICATION REQUEST"]), ("MBS_SES_RSP", "MBS Session Setup or Modification Response Transfer", "9.3.5.5", ["BROADCAST SESSION SETUP RESPONSE", "BROADCAST SESSION MODIFICATION RESPONSE"]),
  ("MBS_SES_FAIL", "MBS Session Setup or Modification Failure Transfer", "9.3.5.6", ["BROADCAST SESSION SETUP FAILURE", "BROADCAST SESSION MODIFICATION FAILURE"]), ("MBS_SES_REL_RSP", "MBS Session Release Response Transfer", "9.3.5.14", ["BROADCAST SESSION RELEASE RESPONSE"]),
  ("BC_TRA_REQ", "Broadcast Transport Request Transfer", "9.3.5.15", ["BROADCAST SESSION TRANSPORT REQUEST"]), ("BC_TRA_RSP", "Broadcast Transport Response Transfer", "9.3.5.16", ["BROADCAST SESSION TRANSPORT RESPONSE"]), ("BC_TRA_FAIL", "Broadcast Transport Failure Transfer", "9.3.5.17", ["BROADCAST SESSION TRANSPORT FAILURE"]),
  ("MBS_SES_ACT_REQ", "Multicast Session Activation Request Transfer", "9.3.5.11", ["MULTICAST SESSION ACTIVATION REQUEST"]), ("MBS_SES_DEACT_REQ", "Multicast Session Deactivation Request Transfer", "9.3.5.12", ["MULTICAST SESSION DEACTIVATION REQUEST"]),
  ("MBS_SES_UPD_REQ", "Multicast Session Update Request Transfer", "9.3.5.13", ["MULTICAST SESSION UPDATE REQUEST"])]

/-- A binary part encodes in ASN.1 the NGAP element that its `ngapIeType` names, as the clause of 38.413 says that the table gives for it, from an NGAP message to which this element belongs (`mbsElements`). `about`: the `ngapIeType`; `known`: the element, its clause, its NGAP message and the encoding. -/
abbrev mbsBinaryPartHasItsElement : Rule (AmfDeed "mbs binary part has its element") where
  sources := [⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.6.2.7"⟩, ⟨"29.518", "6.5.6.3.4"⟩, ⟨"29.518", "6.5.6.4.2.1"⟩, ⟨"29.518", "6.5.6.4.2.2"⟩, ⟨"29.518", "6.6.2.2.2"⟩, ⟨"29.518", "6.6.6.2.4"⟩,
    ⟨"29.518", "6.6.6.3.3"⟩, ⟨"29.518", "6.6.6.4.2.1"⟩, ⟨"29.518", "6.6.6.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "encodes the binary part of an ngapIeType" && x.done && mbsElements.any (·.1 == x.about)
  demands x := mbsElements.any fun (t, e, c, l) => t == x.about && (x.knows "element").all (· == e) && (x.knows "clause of 38.413").all (· == c) && (x.knows "NGAP message").all l.contains && (x.knows "encoding").all (· == "ASN.1")
  respected := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "MBS_SES_UPD_REQ", known := [("element", "Multicast Session Update Request Transfer"), ("clause of 38.413", "9.3.5.13"), ("NGAP message", "MULTICAST SESSION UPDATE REQUEST"), ("encoding", "ASN.1")], done := true }
  broken := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "MBS_SES_UPD_REQ", known := [("element", "Multicast Session Update Request Transfer"), ("clause of 38.413", "9.3.5.12"), ("NGAP message", "MULTICAST SESSION UPDATE REQUEST"), ("encoding", "ASN.1")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsBinaryPartHasItsElement.watch : Watch mbsBinaryPartHasItsElement where read := amfDeeds "mbs binary part has its element"

/-- The N2 information of the broadcast and of the multicast service may be each of the NGAP elements of the tables (`mbsElements`). `about`: the `ngapIeType`. -/
abbrev n2InformationMayBeThese : Rule (AmfDeed "n2 information may be these") where
  sources := [⟨"29.518", "6.5.6.4.2.2"⟩, ⟨"29.518", "6.6.6.4.2.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "encodes the binary part of an ngapIeType" && mbsElements.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "BC_TRA_REQ", done := true }
  broken := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "BC_TRA_REQ", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n2InformationMayBeThese.watch : Watch n2InformationMayBeThese where read := amfDeeds "n2 information may be these"

/-- When the release response goes to the MB-SMF. -/
def releaseWithUnicast : List String := ["the NG-RAN required the release of the broadcast MBS session", "unicast transport applies over N3mb"]

/-- The AMF sends an MBS Session Release Response Transfer to the MB-SMF only in the procedure where the NG-RAN requires the release of a broadcast session, and when unicast transport applies over N3mb: it gives the tunnel endpoint of the NG-RAN node to which the delivery of the data has to stop. -/
abbrev releaseResponseGoesOnlyAfterARequiredRelease : Rule (AmfDeed "release response goes only after a required release") where
  sources := [⟨"29.518", "6.5.6.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "encodes the binary part of an ngapIeType" && x.about == "MBS_SES_REL_RSP" && releaseWithUnicast.any fun c => x.told.contains (c, false)
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "MBS_SES_REL_RSP", told := [("unicast transport applies over N3mb", false)], done := false }
  broken := { nfType := "AMF", deed := "encodes the binary part of an ngapIeType", about := "MBS_SES_REL_RSP", told := [("unicast transport applies over N3mb", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseResponseGoesOnlyAfterARequiredRelease.watch : Watch releaseResponseGoesOnlyAfterARequiredRelease where read := amfDeeds "release response goes only after a required release"

/-! ## Headers -/

/-- None of the five services has a custom header of its own: every header of their messages whose name begins with `3gpp-sbi-` is one that 29.500 5.2.3 defines. -/
abbrev noCustomHeaderOfTheNamfServices : Rule (AmfSent "no custom header of the namf services") where
  sources := [⟨"29.518", "6.2.2.3.1"⟩, ⟨"29.518", "6.3.2.3.1"⟩, ⟨"29.518", "6.4.2.3.1"⟩, ⟨"29.518", "6.5.2.3.1"⟩, ⟨"29.518", "6.6.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.namf.isSome && x.byNf && x.sent.headers.any fun (n, _) => isCustom n
  demands x := x.sent.headers.all fun (n, _) => !isCustom n || isDiscovery n || mandatoryCustomHeaders.contains n || optionalCustomHeaders.contains n
  respected := { sent := namfAsk .unsubscribe (headers := [("3gpp-sbi-message-priority", "10")]) }
  broken := { sent := namfAsk .unsubscribe (headers := [("3gpp-sbi-namf-mt", "1")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCustomHeaderOfTheNamfServices.watch : Watch noCustomHeaderOfTheNamfServices where read := amfMessages "no custom header of the namf services"

/-! ## The APIs and their data -/

/-- The clauses to which each of the five services sends: the structure of the URIs and `{apiRoot}` (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), the custom headers (29.500 5.2.3), JSON (29.500 5.4), the OpenAPI file (29.518 A), errors (29.500 5.2.4) and protocol errors (29.500 5.2.7). -/
def namfCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.4", "29.518 A", "29.500 5.2.4", "29.500 5.2.7"]

/-- The AMF and its consumers use the APIs of the five services as the clauses say to which each of them sends (`namfCommonClauses`): the structure of the URIs and `{apiRoot}`, HTTP/2 and its transport, the standard and the custom headers, JSON, the OpenAPI file, the handling of errors and of protocol errors. `about`: the clause; `known`: the service. -/
abbrev namfApisFollowTheCommonClauses : Rule (AmfDeed "namf apis follow the common clauses") where
  sources := [⟨"29.518", "6.2.1"⟩, ⟨"29.518", "6.2.2.1"⟩, ⟨"29.518", "6.2.2.2.1"⟩, ⟨"29.518", "6.2.2.2.2"⟩, ⟨"29.518", "6.2.2.3.1"⟩, ⟨"29.518", "6.2.7.1"⟩, ⟨"29.518", "6.2.7.2"⟩, ⟨"29.518", "6.3.1"⟩,
    ⟨"29.518", "6.3.2.1"⟩, ⟨"29.518", "6.3.2.2.1"⟩, ⟨"29.518", "6.3.2.2.2"⟩, ⟨"29.518", "6.3.2.3.1"⟩, ⟨"29.518", "6.3.7.1"⟩, ⟨"29.518", "6.3.7.2"⟩, ⟨"29.518", "6.4.1"⟩, ⟨"29.518", "6.4.2.1"⟩,
    ⟨"29.518", "6.4.2.2.1"⟩, ⟨"29.518", "6.4.2.2.2"⟩, ⟨"29.518", "6.4.2.3.1"⟩, ⟨"29.518", "6.4.7.1"⟩, ⟨"29.518", "6.4.7.2"⟩, ⟨"29.518", "6.5.1"⟩, ⟨"29.518", "6.5.2.1"⟩, ⟨"29.518", "6.5.2.2.1"⟩,
    ⟨"29.518", "6.5.2.2.2"⟩, ⟨"29.518", "6.5.2.3.1"⟩, ⟨"29.518", "6.5.7.1"⟩, ⟨"29.518", "6.5.7.2"⟩, ⟨"29.518", "6.6.1"⟩, ⟨"29.518", "6.6.2.1"⟩, ⟨"29.518", "6.6.2.2.1"⟩, ⟨"29.518", "6.6.2.2.2"⟩,
    ⟨"29.518", "6.6.2.3.1"⟩, ⟨"29.518", "6.6.7.1"⟩, ⟨"29.518", "6.6.7.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "follows a common clause for a service" && namfCommonClauses.contains x.about && (x.knows "service").any fun s => (serviceNamed s).isSome
  demands x := x.done
  respected := { nfType := "AMF", deed := "follows a common clause for a service", about := "29.500 5", known := [("service", "Namf_MT")], done := true }
  broken := { nfType := "AMF", deed := "follows a common clause for a service", about := "29.500 5", known := [("service", "Namf_MT")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfApisFollowTheCommonClauses.watch : Watch namfApisFollowTheCommonClauses where read := amfDeeds "namf apis follow the common clauses"

/-- Each of the five services is offered and used through the API of the same name. `about`: the service. -/
abbrev namfServicesUseTheirApi : Rule (AmfDeed "namf services use their api") where
  sources := [⟨"29.518", "6.2.1"⟩, ⟨"29.518", "6.3.1"⟩, ⟨"29.518", "6.4.1"⟩, ⟨"29.518", "6.5.1"⟩, ⟨"29.518", "6.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "uses the API of the same name for a service" && (serviceNamed x.about).isSome
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses the API of the same name for a service", about := "Namf_Location", done := true }
  broken := { nfType := "AMF", deed := "uses the API of the same name for a service", about := "Namf_Location", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfServicesUseTheirApi.watch : Watch namfServicesUseTheirApi where read := amfDeeds "namf services use their api"

/-- What the table of an operation has for the bodies: the types of `namfBodies`, RedirectResponse with 307 and 308, and ProblemDetails with the other codes of `failures` that have no type of the service. -/
def isInNamfTables (op type message : String) : Bool := (NamfOp.ofName op).any fun o => (namfBodies.any fun (p, s, l) => p == o && messageName s == message && l.any fun f => match f with | .ofType t | .listFrom _ _ (.ofType t) => t == type | _ => false) ||
  o.failures.any fun s => messageName s == message && type == if s < 400 then "RedirectResponse" else if namfBodies.any (fun (p, t, _) => p == o && t == s) then "" else "ProblemDetails"

/-- The AMF and its consumers support the data structures that the tables give for the request and for each status code of each operation of the five services (`isInNamfTables`). `about`: the operation; `known`: the type, and `request` or the status code. -/
abbrev namfDataStructuresAreSupported : Rule (AmfDeed "namf data structures are supported") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a data structure in an operation" && (x.knows "type").any fun t => (x.knows "message").any fun m => isInNamfTables x.about t m
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a data structure in an operation", about := "Namf_MT_EnableUEReachability", known := [("type", "ProblemDetailsEnableUeReachability"), ("message", "504")], done := true }
  broken := { nfType := "AMF", deed := "supports a data structure in an operation", about := "Namf_MT_EnableUEReachability", known := [("type", "ProblemDetailsEnableUeReachability"), ("message", "504")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfDataStructuresAreSupported.watch : Watch namfDataStructuresAreSupported where read := amfDeeds "namf data structures are supported"

/-- The data types that the services take from other specifications, or from another service of 29.518, with their specification. -/
def namfTypesFromElsewhere : List (String × String) := (exposureTypesFromElsewhere ++ locationTypesFromElsewhere).map (fun (t, s, _) => (t, s)) ++ ["UeReachability", "Ppi", "N2InformationTransferResult"].map (·, "29.518") ++ [
  "Supi", "GroupId", "DurationSec", "Gpsi", "Uri", "Pei", "UserLocation", "Tai", "TimeZone", "AccessType", "Ecgi", "Ncgi", "NfInstanceId", "ProblemDetails", "SupportedFeatures", "DateTime", "NgApCause", "PresenceInfo", "PresenceState", "Dnn", "Snssai",
  "DddTrafficDescriptor", "SamplingRatio", "RedirectResponse", "NotificationFlag", "ExtSnssai", "N3gaLocation", "SnssaiDnnItem", "NfSignallingInfo", "MutingExceptionInstructions", "MutingNotificationsSettings", "Float", "RatType", "IpAddr", "DiameterIdentity",
  "Tmgi", "PduSessionId", "MbsServiceAreaInfo", "Qfi", "Uint16", "MbsServiceArea", "MbsSessionId", "AreaSessionId", "RefToBinaryData", "GlobalRanNodeId", "AssociatedSessionId"].map (·, "29.571")

/-- A data type that one of the five services does not define itself is the one of the specification that its table names (`namfTypesFromElsewhere`): 29.571 for the common types, 29.572 or 29.515 for most types of Namf_Location, another service of 29.518 for three types. `about`: the type; `known`: the specification. -/
abbrev reusedNamfTypesComeFromTheirSpecification : Rule (AmfDeed "reused namf types come from their specification") where
  sources := [⟨"29.518", "6.2.6.1"⟩, ⟨"29.518", "6.3.6.1"⟩, ⟨"29.518", "6.4.6.1"⟩, ⟨"29.518", "6.5.6.1"⟩, ⟨"29.518", "6.6.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && namfTypesFromElsewhere.any (·.1 == x.about) && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => namfTypesFromElsewhere.contains (x.about, s)
  respected := { nfType := "AMF", deed := "takes a data type from a specification", about := "LocationQoS", known := [("specification", "29.572")], done := true }
  broken := { nfType := "AMF", deed := "takes a data type from a specification", about := "LocationQoS", known := [("specification", "29.515")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedNamfTypesComeFromTheirSpecification.watch : Watch reusedNamfTypesComeFromTheirSpecification where read := amfDeeds "reused namf types come from their specification"

/-- The variables in the URIs of the resources and of the notifications, with the operations that have them. -/
def namfVariables : List (String × List NamfOp) := [("apiRoot", NamfOp.all.filter (!·.isNotification)), ("apiVersion", NamfOp.all.filter (!·.isNotification)), ("subscriptionId", [.modify, .unsubscribe, .modifySet, .unsubscribeSet]),
  ("ueContextId", [.enableReachability, .provideDomain, .providePosition, .provideLocation, .cancelLocation]), ("mbsContextRef", [.updateBroadcast, .releaseBroadcast]), ("notifyUri", [.notifyBroadcast, .notifyMulticast])]

/-- The AMF and its consumers support the variables in the URI of each resource of the five services (`namfVariables`), and in the callback URI of the notifications of the broadcast and of the multicast service. `about`: the operation; `known`: the variable. -/
abbrev namfVariablesAreSupported : Rule (AmfDeed "namf variables are supported") where
  sources := [⟨"29.518", "6.2.3.2.2"⟩, ⟨"29.518", "6.2.3.3.2"⟩, ⟨"29.518", "6.2.3.4.2"⟩, ⟨"29.518", "6.2.3.5.2"⟩, ⟨"29.518", "6.3.3.2.2"⟩, ⟨"29.518", "6.3.3.3.2"⟩, ⟨"29.518", "6.3.3.4.2"⟩,
    ⟨"29.518", "6.4.3.2.2"⟩, ⟨"29.518", "6.5.3.2.2"⟩, ⟨"29.518", "6.5.3.3.2"⟩, ⟨"29.518", "6.5.5.2.2"⟩, ⟨"29.518", "6.6.3.1.2"⟩, ⟨"29.518", "6.6.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a variable in the URI of an operation" && namfVariables.any fun (v, l) => x.knows "variable" == [v] && l.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a variable in the URI of an operation", about := "Namf_MT_EnableUEReachability", known := [("variable", "ueContextId")], done := true }
  broken := { nfType := "AMF", deed := "supports a variable in the URI of an operation", about := "Namf_MT_EnableUEReachability", known := [("variable", "ueContextId")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfVariablesAreSupported.watch : Watch namfVariablesAreSupported where read := amfDeeds "namf variables are supported"

/-! ## Security -/

/-- Access to each of the five APIs may be authorized with OAuth 2.0; for the broadcast service, the local configuration says whether it is. `about`: the service. -/
abbrev namfAccessMayBeAuthorized : Rule (AmfDeed "namf access may be authorized") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "authorizes the access to an API with OAuth 2.0" && (serviceNamed x.about).isSome
  demands x := x.done
  respected := { nfType := "AMF", deed := "authorizes the access to an API with OAuth 2.0", about := "Namf_Location", done := true }
  broken := { nfType := "AMF", deed := "authorizes the access to an API with OAuth 2.0", about := "Namf_Location", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfAccessMayBeAuthorized.watch : Watch namfAccessMayBeAuthorized where read := amfDeeds "namf access may be authorized"

/-- How OAuth 2.0 is used for the five services, if it is. -/
def namfOauthDeeds : List String := ["uses the client credentials grant for a service", "takes the NRF as authorization server of a service"]

/-- When OAuth 2.0 authorizes the access to one of the five APIs, the grant is that of the client credentials, and the authorization server is the NRF (`namfOauthDeeds`). `about`: the service. -/
abbrev namfOauthIsUsedAsSaid : Rule (AmfDeed "namf oauth is used as said") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && namfOauthDeeds.contains x.deed && (serviceNamed x.about).isSome && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the NRF as authorization server of a service", about := "Namf_MT", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the NRF as authorization server of a service", about := "Namf_MT", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfOauthIsUsedAsSaid.watch : Watch namfOauthIsUsedAsSaid where read := amfDeeds "namf oauth is used as said"

/-- When OAuth 2.0 is used, a consumer obtains an access token from the authorization server before it uses one of the five services, with the Access Token Request service of 29.510 5.4.2.2. `about`: the service. -/
abbrev namfTokenIsObtainedFirst : Rule (AmfDeed "namf token is obtained first") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "obtains an access token for a service as 29.510 5.4.2.2 says before it uses the service" && (serviceNamed x.about).isSome && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "obtains an access token for a service as 29.510 5.4.2.2 says before it uses the service", about := "Namf_MT", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "SMF", deed := "obtains an access token for a service as 29.510 5.4.2.2 says before it uses the service", about := "Namf_MT", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfTokenIsObtainedFirst.watch : Watch namfTokenIsObtainedFirst where read := amfDeeds "namf token is obtained first"

/-- The scopes of the five APIs, with the operations to which each gives access: the one with the name of the API to all of its service; Namf_MT alone has two others.
From: 29.518 6.2.9, 29.518 6.3.9, 29.518 6.4.9, 29.518 6.5.9, 29.518 6.6.9 -/
def namfScopes : List (String × List NamfOp) := [("namf-evts", eventOps), ("namf-mt", reachOps), ("namf-mt:ue-reachind", [.enableReachability]), ("namf-mt:enable-group-reachability", [.enableGroup]), ("namf-loc", locationOps), ("namf-mbs-bc", broadcastOps), ("namf-mbs-comm", multicastOps)]
def namfScopeCovers (scope op : String) : Bool := namfScopes.any fun (s, l) => s == scope && l.any (·.name == op)
/-- The text is a scope of one of these APIs, by its first part. -/
def scopeOfNamf (s : String) : Bool := namfServices.any fun v => s == v.api || Nrf.startsWithText s (v.api ++ ":")

/-- A token request that asks for a scope of one of the five APIs names one that the API defines (`namfScopes`): the name of the API, and for Namf_MT also `namf-mt:ue-reachind` and `namf-mt:enable-group-reachability`. The other four have no scope for a resource or an operation. -/
abbrev namfScopesAreTheDefinedOnes : Rule (Nrf.NrfSent "namf scopes are the defined ones") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] && (Nrf.scopesAsked x).any scopeOfNamf
  demands x := (Nrf.scopesAsked x).all fun s => !scopeOfNamf s || namfScopes.any (·.1 == s)
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-mt:ue-reachind" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-loc:provide-pos-info" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfScopesAreTheDefinedOnes.watch : Watch namfScopesAreTheDefinedOnes where read := Nrf.nrfMessages "namf scopes are the defined ones"

/-- A scope of the five APIs gives access to its operations (`namfScopes`): the name of the API to the whole API; `namf-mt:ue-reachind` to the request to make a UE reachable, and `namf-mt:enable-group-reachability` to that for a group. `about`: the operation; `known`: the only scope of the token. -/
abbrev namfScopeGivesItsOperations : Rule (AmfDeed "namf scope gives its operations") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (x.knows "scope").any (namfScopeCovers · x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "Namf_MT_EnableUEReachability", known := [("scope", "namf-mt:ue-reachind")], done := true }
  broken := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "Namf_MT_EnableUEReachability", known := [("scope", "namf-mt:ue-reachind")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfScopeGivesItsOperations.watch : Watch namfScopeGivesItsOperations where read := amfDeeds "namf scope gives its operations"

/-- A scope of the five APIs gives no access to an operation of these services that is not one of its own (`namfScopes`). -/
abbrev namfScopeGivesNothingElse : Rule (AmfDeed "namf scope gives nothing else") where
  sources := [⟨"29.518", "6.2.9"⟩, ⟨"29.518", "6.3.9"⟩, ⟨"29.518", "6.4.9"⟩, ⟨"29.518", "6.5.9"⟩, ⟨"29.518", "6.6.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && (NamfOp.ofName x.about).isSome && (x.knows "scope").any (fun s => namfScopes.any (·.1 == s)) && (x.knows "scope").all (!namfScopeCovers · x.about)
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "Namf_MT_EnableUEReachability", known := [("scope", "namf-mt:enable-group-reachability")], done := false }
  broken := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "Namf_MT_EnableUEReachability", known := [("scope", "namf-mt:enable-group-reachability")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfScopeGivesNothingElse.watch : Watch namfScopeGivesNothingElse where read := amfDeeds "namf scope gives nothing else"

end FiveG.Amf
