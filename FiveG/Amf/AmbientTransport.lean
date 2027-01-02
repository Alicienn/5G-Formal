import FiveG.Amf.AmbientApi

/-! Headers, media types, multipart messages, binary data, the use of the API and its security, for Namf_AIoT (29.518 6.7.1, 6.7.2, 6.7.6.5 and 6.7.7 to 6.7.9). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Nrf (contentIdsIn bareId multipartWellFormed mediaParameters)
open FiveG.Nssf (mediaTypeOf)

/-! ## Media types and multipart messages -/

/-- A body in the messages of this service is JSON with the Content-Type `application/json`, or `application/problem+json` for the ProblemDetails of an error, or it is a multipart message with `multipart/related`. -/
abbrev aiotBodiesHaveTheirMediaType : Rule (AmfSent "aiot bodies have their media type") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.aiotOp.isSome && x.byNf && !x.sent.body.isEmpty && (x.status < 300 || 400 ≤ x.status)
  demands x := x.isMultipart || ((x.header "content-type").map mediaTypeOf == some (if x.status < 400 then "application/json" else "application/problem+json") && (Json.read x.sent.body).isSome)
  respected := { sent := aiotAnswer deliveryOfAiot 504 "{}" }
  broken := { sent := aiotAnswer deliveryOfAiot 504 "{}" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotBodiesHaveTheirMediaType.watch : Watch aiotBodiesHaveTheirMediaType where read := amfMessages "aiot bodies have their media type"

/-- A multipart message of this service has two parts. The first one is JSON and is the root; the `type` parameter says "application/json". The second one is binary and has a Content-ID header, whose value an attribute of the JSON part has as its `contentId`. -/
abbrev aiotMultipartIsWellFormed : Rule (AmfSent "aiot multipart is well formed") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.aiotOp.isSome && x.byNf && x.isMultipart
  demands x := multipartWellFormed x.sent.headers x.sent.body && x.parts.length == 2 && (x.parts.drop 1).all fun (h, _) => Http.mediaType h != some "application/json"
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery "Content-Type: application/vnd.3gpp.ngap") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotMultipartIsWellFormed.watch : Watch aiotMultipartIsWellFormed where read := amfMessages "aiot multipart is well formed"

/-- A multipart message of this service may leave out the `start` parameter. -/
abbrev aiotRootNeedsNoStartParameter : Rule (AmfSent "aiot root needs no start parameter") where
  sources := [⟨"29.518", "6.7.2.4"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.aiotOp.isSome && x.byNf && x.isMultipart
  demands x := (x.header "content-type").any fun v => (mediaParameters v).all (·.1 != "start")
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) [("content-type", "multipart/related; boundary=b; type=\"application/json\"; start=root")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRootNeedsNoStartParameter.watch : Watch aiotRootNeedsNoStartParameter where read := amfMessages "aiot root needs no start parameter"

/-- When the JSON of a message of this service refers to binary data with a `contentId`, the message is multipart and has a binary part with this Content-ID. -/
abbrev aiotBinaryDataComeInTheirPart : Rule (AmfSent "aiot binary data come in their part") where
  sources := [⟨"29.518", "6.7.2.4"⟩, ⟨"29.518", "6.7.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.aiotOp.isSome && x.byNf && !(contentIdsIn x.json).isEmpty
  demands x := x.isMultipart && (contentIdsIn x.json).all fun i => (x.parts.drop 1).any fun (h, _) => (Http.header h "content-id").any fun c => bareId c == i
  respected := { sent := aiotAsk notificationOfAiot (inTwoParts aReport) }
  broken := { sent := aiotAsk notificationOfAiot aReport [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotBinaryDataComeInTheirPart.watch : Watch aiotBinaryDataComeInTheirPart where read := amfMessages "aiot binary data come in their part"

/-- The binary part of a message of this service has the content type `application/vnd.3gpp.ngap`. -/
abbrev aiotBinaryPartIsNgap : Rule (AmfSent "aiot binary part is ngap") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.6.5.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.aiotOp.isSome && x.byNf && x.isMultipart && !(x.parts.drop 1).isEmpty
  demands x := (x.parts.drop 1).all fun (h, _) => Http.mediaType h == some "application/vnd.3gpp.ngap"
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery "Content-Type: application/vnd.3gpp.5gnas\r\nContent-Id: n2") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotBinaryPartIsNgap.watch : Watch aiotBinaryPartIsNgap where read := amfMessages "aiot binary part is ngap"

/-- What both sides support so that the messages can be read: the content types, and multipart messages in the request and the response of a delivery and in a notification. -/
def aiotFormats : List (String × String) := ["application/json", "application/problem+json", "multipart/related", "application/vnd.3gpp.ngap"].map (("supports a content type for Namf_AIoT", ·)) ++ ["MessageDelivery request", "MessageDelivery response", "Notify"].map (("supports multipart messages for Namf_AIoT", ·))

/-- The AMF and its consumers support the content types of this service, JSON, Problem Details, multipart messages and NGAP data, and multipart messages with N2 information in the request and the response of MessageDelivery and in Notify (`aiotFormats`). `about`: the content type, or the message. -/
abbrev aiotFormatsAreSupported : Rule (AmfDeed "aiot formats are supported") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.2.4"⟩, ⟨"29.518", "6.7.6.5.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && aiotFormats.contains (x.deed, x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports multipart messages for Namf_AIoT", about := "MessageDelivery response", done := true }
  broken := { nfType := "AMF", deed := "supports multipart messages for Namf_AIoT", about := "MessageDelivery response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotFormatsAreSupported.watch : Watch aiotFormatsAreSupported where read := amfDeeds "aiot formats are supported"

/-- The binary part for a kind of AIoT message encodes in ASN.1 the NGAP element of this kind, as the clause of 38.413 says that the table gives for it, from the NGAP message to which it belongs (`aiotMessageKinds`). `about`: the value of AiotMessageType; `known`: the element, its clause, its NGAP message and the encoding. -/
abbrev aiotBinaryPartHasItsElement : Rule (AmfDeed "aiot binary part has its element") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.6.2.4"⟩, ⟨"29.518", "6.7.6.5.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "encodes the binary part of an AIoT message" && x.done && (kindOfAiot x.about).isSome
  demands x := (kindOfAiot x.about).any fun k => (x.knows "element").all (· == k.element) && (x.knows "clause of 38.413").all (· == k.clause) && (x.knows "NGAP message").all (· == k.message) && (x.knows "encoding").all (· == "ASN.1")
  respected := { nfType := "AMF", deed := "encodes the binary part of an AIoT message", about := "INVENTORY_REPORT", known := [("element", "Inventory Report Transfer"), ("clause of 38.413", "9.3.6.4"), ("NGAP message", "INVENTORY REPORT"), ("encoding", "ASN.1")], done := true }
  broken := { nfType := "AMF", deed := "encodes the binary part of an AIoT message", about := "INVENTORY_REPORT", known := [("element", "Inventory Response Transfer"), ("encoding", "ASN.1")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotBinaryPartHasItsElement.watch : Watch aiotBinaryPartHasItsElement where read := amfDeeds "aiot binary part has its element"

/-! ## The API and its data -/

/-- The AMF and its consumers support, in this API, the mandatory custom headers of 29.500 5.2.3.2. `about`: the name of the header in lower case, for the discovery headers its beginning. -/
abbrev mandatoryHeadersOfAiotAreSupported : Rule (AmfDeed "mandatory headers of aiot are supported") where
  sources := [⟨"29.518", "6.7.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a custom header for Namf_AIoT" && mandatoryCustomHeaders.contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a custom header for Namf_AIoT", about := "3gpp-sbi-callback", done := true }
  broken := { nfType := "AMF", deed := "supports a custom header for Namf_AIoT", about := "3gpp-sbi-callback", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryHeadersOfAiotAreSupported.watch : Watch mandatoryHeadersOfAiotAreSupported where read := amfDeeds "mandatory headers of aiot are supported"

/-- They may support the optional custom headers of 29.500 5.2.3.3. `about`: the name of the header in lower case. -/
abbrev optionalHeadersOfAiotMayBeSupported : Rule (AmfDeed "optional headers of aiot may be supported") where
  sources := [⟨"29.518", "6.7.2.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a custom header for Namf_AIoT" && optionalCustomHeaders.contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a custom header for Namf_AIoT", about := "3gpp-sbi-max-rsp-time", done := true }
  broken := { nfType := "AMF", deed := "supports a custom header for Namf_AIoT", about := "3gpp-sbi-max-rsp-time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalHeadersOfAiotMayBeSupported.watch : Watch optionalHeadersOfAiotMayBeSupported where read := amfDeeds "optional headers of aiot may be supported"

/-- The clauses to which this service sends: the structure of the URIs and `{apiRoot}` (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), JSON (29.500 5.4), the OpenAPI file (29.518 A.8), notifications (29.500 6.2 and 29.501 4.6.2.3), errors (29.501 4.8), and the negotiation of features (29.500 6.6). -/
def aiotCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.4", "29.518 A.8", "29.500 6.2", "29.501 4.6.2.3", "29.501 4.8", "29.500 6.6"]

/-- The AMF and its consumers use this API as the clauses say to which it sends (`aiotCommonClauses`): the structure of the URIs, HTTP/2 and its transport, the standard headers, JSON, the OpenAPI file, notifications, error responses, and the negotiation of features. `about`: the clause. -/
abbrev aiotApiFollowsTheCommonClauses : Rule (AmfDeed "aiot api follows the common clauses") where
  sources := [⟨"29.518", "6.7.1"⟩, ⟨"29.518", "6.7.2.1"⟩, ⟨"29.518", "6.7.2.2.1"⟩, ⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.5.1"⟩, ⟨"29.518", "6.7.7.1"⟩, ⟨"29.518", "6.7.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "follows a common clause for Namf_AIoT" && aiotCommonClauses.contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "follows a common clause for Namf_AIoT", about := "29.500 6.2", done := true }
  broken := { nfType := "AMF", deed := "follows a common clause for Namf_AIoT", about := "29.500 6.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotApiFollowsTheCommonClauses.watch : Watch aiotApiFollowsTheCommonClauses where read := amfDeeds "aiot api follows the common clauses"

/-- The service Namf_AIoT is offered and used through the API Namf_AIoT. -/
abbrev aiotServiceUsesItsApi : Rule (AmfDeed "aiot service uses its api") where
  sources := [⟨"29.518", "6.7.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "uses the API Namf_AIoT for the service Namf_AIoT"
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses the API Namf_AIoT for the service Namf_AIoT", done := true }
  broken := { nfType := "AMF", deed := "uses the API Namf_AIoT for the service Namf_AIoT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotServiceUsesItsApi.watch : Watch aiotServiceUsesItsApi where read := amfDeeds "aiot service uses its api"

/-- The rows of the tables of both operations: the operation, `request` or the status code, and the data type. An answer 204 has none. -/
def aiotStructures : List (String × String × String) := [(deliveryOfAiot, "request", "AiotMessageReq"), (deliveryOfAiot, "307", "RedirectResponse"), (deliveryOfAiot, "308", "RedirectResponse"), (deliveryOfAiot, "504", "ProblemDetails"),
  (notificationOfAiot, "request", "AiotInfoNotification"), (notificationOfAiot, "307", "RedirectResponse"), (notificationOfAiot, "308", "RedirectResponse")]

/-- The AMF and its consumers support the data structures that the tables give for the request and for each status code of both operations (`aiotStructures`). `about`: the operation; `known`: `request` or the status code, and the type. -/
abbrev aiotStructuresAreSupported : Rule (AmfDeed "aiot structures are supported") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a data structure for Namf_AIoT" && (x.knows "message").any fun m => (x.knows "type").any fun t => aiotStructures.contains (x.about, m, t)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a data structure for Namf_AIoT", about := "AIoT MessageDelivery", known := [("message", "504"), ("type", "ProblemDetails")], done := true }
  broken := { nfType := "AMF", deed := "supports a data structure for Namf_AIoT", about := "AIoT MessageDelivery", known := [("message", "504"), ("type", "ProblemDetails")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotStructuresAreSupported.watch : Watch aiotStructuresAreSupported where read := amfDeeds "aiot structures are supported"

/-- They support the answers 204, 307 and 308 for both operations, and 504 for a delivery. `about`: the operation; `known`: the code. -/
abbrev aiotAnswerCodesAreSupported : Rule (AmfDeed "aiot answer codes are supported") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports an answer for Namf_AIoT" && ((aiotStructures.any fun (o, m, _) => o == x.about && m != "request" && x.knows "code" == [m]) || (aiotService.rows.any (·.op == x.about) && x.knows "code" == ["204"]))
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports an answer for Namf_AIoT", about := "AIoT Notify", known := [("code", "204")], done := true }
  broken := { nfType := "AMF", deed := "supports an answer for Namf_AIoT", about := "AIoT Notify", known := [("code", "204")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotAnswerCodesAreSupported.watch : Watch aiotAnswerCodesAreSupported where read := amfDeeds "aiot answer codes are supported"

/-- The data types that this service does not define itself are those of 29.571. `about`: the type; `known`: the specification. -/
abbrev reusedAiotTypesComeFromTheirSpecification : Rule (AmfDeed "reused aiot types come from their specification") where
  sources := [⟨"29.518", "6.7.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "takes a data type for Namf_AIoT from a specification" && x.done && ["GlobalRanNodeId", "RefToBinaryData", "SupportedFeatures", "Uint16", "Uinteger", "Uri"].contains x.about && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all (· == "29.571")
  respected := { nfType := "AMF", deed := "takes a data type for Namf_AIoT from a specification", about := "GlobalRanNodeId", known := [("specification", "29.571")], done := true }
  broken := { nfType := "AMF", deed := "takes a data type for Namf_AIoT from a specification", about := "GlobalRanNodeId", known := [("specification", "29.413")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedAiotTypesComeFromTheirSpecification.watch : Watch reusedAiotTypesComeFromTheirSpecification where read := amfDeeds "reused aiot types come from their specification"

/-- The AMF and its consumers support the data types that the two tables of this service name. `about`: the type. -/
abbrev aiotTypesAreSupported : Rule (AmfDeed "aiot types are supported") where
  sources := [⟨"29.518", "6.7.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a data type of Namf_AIoT" && ["AiotMessageReq", "AiotInfoNotification", "AiotMessage", "AiotMessageType", "GlobalRanNodeId", "RefToBinaryData", "SupportedFeatures", "Uint16", "Uinteger", "Uri"].contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a data type of Namf_AIoT", about := "AiotMessage", done := true }
  broken := { nfType := "AMF", deed := "supports a data type of Namf_AIoT", about := "AiotMessage", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotTypesAreSupported.watch : Watch aiotTypesAreSupported where read := amfDeeds "aiot types are supported"

/-! ## Security -/

/-- Access to this API may be authorized with OAuth 2.0, as the local configuration says. -/
abbrev aiotAccessMayBeAuthorized : Rule (AmfDeed "aiot access may be authorized") where
  sources := [⟨"29.518", "6.7.9"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "authorizes the access to Namf_AIoT with OAuth 2.0"
  demands x := x.done
  respected := { nfType := "AMF", deed := "authorizes the access to Namf_AIoT with OAuth 2.0", done := true }
  broken := { nfType := "AMF", deed := "authorizes the access to Namf_AIoT with OAuth 2.0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotAccessMayBeAuthorized.watch : Watch aiotAccessMayBeAuthorized where read := amfDeeds "aiot access may be authorized"

/-- How OAuth 2.0 is used for this service, if it is. -/
def aiotOauthDeeds : List String := ["uses the client credentials grant for Namf_AIoT", "takes the NRF as authorization server of Namf_AIoT"]

/-- When OAuth 2.0 authorizes this access, the grant is that of the client credentials, and the authorization server is the NRF. -/
abbrev aiotOauthIsUsedAsSaid : Rule (AmfDeed "aiot oauth is used as said") where
  sources := [⟨"29.518", "6.7.9"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && aiotOauthDeeds.contains x.deed && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the NRF as authorization server of Namf_AIoT", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the NRF as authorization server of Namf_AIoT", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotOauthIsUsedAsSaid.watch : Watch aiotOauthIsUsedAsSaid where read := amfDeeds "aiot oauth is used as said"

/-- When OAuth 2.0 is used, a consumer obtains an access token from the authorization server before it uses this service, with the Access Token Request service of 29.510 5.4.2.2. -/
abbrev aiotTokenIsObtainedFirst : Rule (AmfDeed "aiot token is obtained first") where
  sources := [⟨"29.518", "6.7.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "obtains an access token as 29.510 5.4.2.2 says before it uses Namf_AIoT" && x.holds ["OAuth 2.0 authorization is used"]
  demands x := x.done
  respected := { nfType := "AIOTF", deed := "obtains an access token as 29.510 5.4.2.2 says before it uses Namf_AIoT", told := [("OAuth 2.0 authorization is used", true)], done := true }
  broken := { nfType := "AIOTF", deed := "obtains an access token as 29.510 5.4.2.2 says before it uses Namf_AIoT", told := [("OAuth 2.0 authorization is used", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotTokenIsObtainedFirst.watch : Watch aiotTokenIsObtainedFirst where read := amfDeeds "aiot token is obtained first"

/-- A token request for this API names its only scope, `namf-aiot`. There is none for a resource or an operation. -/
abbrev aiotHasOneScope : Rule (Nrf.NrfSent "aiot has one scope") where
  sources := [⟨"29.518", "6.7.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] && (Nrf.scopesAsked x).any fun s => s == "namf-aiot" || Nrf.startsWithText s "namf-aiot:"
  demands x := (Nrf.scopesAsked x).all fun s => !Nrf.startsWithText s "namf-aiot:"
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-aiot" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=namf-aiot:transfer" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotHasOneScope.watch : Watch aiotHasOneScope where read := Nrf.nrfMessages "aiot has one scope"

/-- The scope `namf-aiot` gives access to the whole service. `about`: the operation; `known`: the only scope of the token. -/
abbrev aiotScopeGivesTheWholeService : Rule (AmfDeed "aiot scope gives the whole service") where
  sources := [⟨"29.518", "6.7.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && x.deed == "takes the scope of a token as enough for an operation" && aiotService.rows.any (·.op == x.about) && x.knows "scope" == ["namf-aiot"]
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "AIoT MessageDelivery", known := [("scope", "namf-aiot")], done := true }
  broken := { nfType := "AMF", deed := "takes the scope of a token as enough for an operation", about := "AIoT MessageDelivery", known := [("scope", "namf-aiot")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotScopeGivesTheWholeService.watch : Watch aiotScopeGivesTheWholeService where read := amfDeeds "aiot scope gives the whole service"

end FiveG.Amf
