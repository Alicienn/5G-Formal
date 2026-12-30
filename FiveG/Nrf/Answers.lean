import FiveG.Nrf.Requests

/-! What the NRF answers, and a consumer when it is notified: status codes, headers and content of successes, failures and redirections (29.510 5.2.2, 5.3.2, 5.4.2, 5.5.2). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Multipart messages -/

/-- The bytes of a body, one character for each. -/
def bodyChars (b : List UInt8) : List Char := b.map fun u => Char.ofNat u.toNat
/-- The first list starts with the second. -/
def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, d :: ds => c == d && startsWithChars cs ds
/-- The pieces of a text between the occurrences of a delimiter. `fuel`: the length of the text. -/
def cutAt (d : List Char) : (fuel : Nat) → List Char → List Char → List (List Char)
  | 0, _, piece => [piece.reverse]
  | _ + 1, [], piece => [piece.reverse]
  | fuel + 1, c :: cs, piece => if !d.isEmpty && startsWithChars (c :: cs) d then piece.reverse :: cutAt d fuel ((c :: cs).drop d.length) [] else cutAt d fuel cs (c :: piece)
/-- What stands before the first occurrence of a delimiter, and what comes after it. -/
def splitFirst (d : List Char) : (fuel : Nat) → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, c :: cs, before => if startsWithChars (c :: cs) d then some (before.reverse, (c :: cs).drop d.length) else splitFirst d fuel cs (c :: before)
def crlf : List Char := ['\r', '\n']
/-- A value without the quotes around it. -/
def unquoted (cs : List Char) : List Char := if cs.head? == some '\x22' then ((cs.drop 1).reverse.dropWhile (· == '\x22')).reverse else cs
/-- The parameters of a media type, such as `boundary`, with their names in lower case and their values without quotes. -/
def mediaParameters (v : String) : List (String × String) := ((Http.pieces ';' v.toList []).drop 1).map fun p =>
  let t := Http.trim p.toList
  (String.ofList (Http.lower (t.takeWhile (· != '='))), String.ofList (unquoted ((t.dropWhile (· != '=')).drop 1)))
/-- A body part: its headers, names in lower case, and its content. -/
def bodyPart (p : List Char) : List (String × String) × List Char :=
  let p := if startsWithChars p crlf then p.drop 2 else p
  match splitFirst (crlf ++ crlf) p.length p [] with
  | some (h, c) => (((cutAt crlf h.length h []).filter (· != [])).map (fun l => (String.ofList (Http.lower (l.takeWhile (· != ':'))), String.ofList (Http.trim ((l.dropWhile (· != ':')).drop 1)))),
      if startsWithChars c.reverse ['\n', '\r'] then (c.reverse.drop 2).reverse else c)
  | none => ([], p)
/-- The body parts of a multipart message whose headers have these values; none if it is not multipart. -/
def multipartParts (headers : List (String × String)) (body : List UInt8) : List (List (String × String) × List Char) :=
  match (Http.header headers "content-type"), (Http.mediaType headers) with
  | some v, some "multipart/related" => match ((mediaParameters v).find? (·.1 == "boundary")).map (·.2) with
    | some b => let cs := bodyChars body; (((cutAt ('-' :: '-' :: b.toList) cs.length cs []).drop 1).filter fun q => !startsWithChars q ['-', '-']).map bodyPart
    | none => []
  | _, _ => []
/-- The JSON value of a message: its body, or the first body part of a multipart message. -/
def rootJson (headers : List (String × String)) (body : List UInt8) : Json := match multipartParts headers body with
  | (_, c) :: _ => (Json.read (c.map fun ch => ch.toNat.toUInt8)).getD .null
  | [] => (Json.read body).getD .null
example : (multipartParts [("content-type", "multipart/related; boundary=b; type=\"application/json\"")] (ascii "--b\r\nContent-Type: application/json\r\n\r\n{\"x509Cert\":{\"contentId\":\"c1\"}}\r\n--b\r\nContent-Type: application/pkix-cert\r\nContent-ID: <c1>\r\n\r\n0\r\n--b--")).map (·.1) =
  [[("content-type", "application/json")], [("content-type", "application/pkix-cert"), ("content-id", "<c1>")]] := by decide +kernel

/-! ## Success -/

/-- The status codes with which the success of an operation is told; `known`: whether the resource existed before. -/
def successCodes (o : NrfOp) (known : Option Bool) : List Nat := match o with
  | .putProfile => match known with | some true => [200] | some false => [201] | none => [200, 201]
  | .putSharedData => match known with | some true => [200, 204] | some false => [201] | none => [200, 201, 204]
  | .updateProfile | .updateSharedData | .heartBeat | .updateSubscription => [200, 204]
  | .deregister | .deregisterSharedData | .unsubscribe | .unsubscribeRoutingInfo | .notifyStatus | .notifyRoutingInfo => [204]
  | .subscribe | .subscribeRoutingInfo => [201]
  | .listInstances | .retrieveProfile | .retrieveSharedData | .retrieveSharedDataList | .discover | .getRoutingInfo | .getToken | .retrieveKey | .bootstrap => [200]
  | .checkCapabilities => [200, 204]

/-- A success is told with the status code of its operation. 201: a profile, shared data or a subscription is created. 200: a profile is replaced; a list, a profile, shared data, a discovery result, routing information, a token, a key or bootstrapping information is given. 200 or 204: shared data are replaced, a profile, shared data or a subscription is updated, a heart-beat is accepted. 204: a profile, shared data or a subscription is removed, a notification is received. To OPTIONS: 200 with the options, or 204. -/
abbrev successHasItsStatus : Rule (NrfSent "status of a success") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.4.2.3.1"⟩, ⟨"29.510", "5.5.2.2.1"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := x.isRequest = false ∧ x.op ≠ none ∧ (x.succeeds = true ∨ x.is .succeeded = true)
  demands x := ∀ o ∈ x.op, x.status ∈ successCodes o (nrfSays x.told .alreadyRegistered)
  respected := { sent := nrfReply .putProfile 201 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"heartBeatTimer\":60}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")], told := [(.alreadyRegistered, false)] }
  broken := { sent := nrfReply .putProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}", told := [(.alreadyRegistered, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successHasItsStatus.watch : Watch successHasItsStatus where read := nrfMessages "status of a success"

/-- The mandatory attributes of a profile are there. -/
def hasBasics (j : Json) : Bool := ["nfInstanceId", "nfType", "nfStatus"].all fun n => j.one n Json.isString
/-- The content that the answer to an operation has to have when it succeeds. A response 204 has none. -/
def successContent {a : String} (x : NrfSent a) (o : NrfOp) : Bool :=
  if x.status == 204 then x.sent.body.isEmpty else
  let created := x.status != 201 || (x.header "location").isSome
  match o with
  | .putProfile => created && hasBasics x.json
  | .putSharedData => created && x.json.isObject
  | .updateProfile | .heartBeat => hasBasics x.json
  | .updateSharedData => x.json.isObject
  | .subscribe => created && x.json.one "validityTime" Json.isDateTime
  | .subscribeRoutingInfo => created && x.json.one "validityTime" Json.isDateTime
  | .updateSubscription => x.json.one "validityTime" Json.isDateTime
  | .listInstances => x.json.isObject
  | .retrieveProfile => hasBasics x.json && (textAt x.json "nfInstanceId").any (sameText · x.resource)
  | .retrieveSharedData => x.json.isObject
  | .retrieveSharedDataList => (Json.read x.sent.body).any fun | .array _ => true | _ => false
  | .discover => x.json.one "validityPeriod" Json.isInteger && (x.json.has "nfInstances" || x.json.has "nfInstanceList" || isTrue x.json "indComWithDelDiscReq")
  | .getRoutingInfo => x.json.one "scpDomainList" Json.isObject
  | .getToken => x.json.one "access_token" Json.isString && textAt x.json "token_type" == some "Bearer"
  | .retrieveKey => ["rawPubKey", "x509Cert", "certChain"].any (rootJson x.sent.headers x.sent.body).has
  | .checkCapabilities => x.json.isObject
  | .bootstrap => x.json.one "_links" Json.isObject
  | _ => true

/-- What the answer to a request that succeeds contains. What is created, a profile, shared data or a subscription, is given with its URI in the Location header. A profile created, replaced or given back after an update or a heart-beat has its mandatory attributes. A subscription created or changed has its validity time. The profile that is read is that of the instance in the URI; shared data are an object, or a list of them. A discovery result has its validity period and NF instances, in an array or in a map, unless the producer is to be selected in the target domain with delegated discovery. Routing information has the map of SCP domains. A token has the type "Bearer". A key is a raw public key, a certificate or a chain of them. Bootstrapping information has its links. A response 204, as to every removal, has an empty body. The answer 200 to OPTIONS has an object. A key may also come as the first body part of a multipart message. -/
abbrev successHasItsContent : Rule (NrfSent "content of a success") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.4.2.3.1"⟩, ⟨"29.510", "5.5.2.2.1"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.3.7.3.1"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.3.5.2.3"⟩, ⟨"29.510", "6.3.5.2.8"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := x.isRequest = false ∧ x.op ≠ none ∧ x.succeeds = true
  demands x := ∀ o ∈ x.op, successContent x o = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiJpIiwic3ViIjoicyIsImF1ZCI6IlVETSIsInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjl9.c2ln\",\"token_type\":\"Bearer\",\"expires_in\":3600}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"mac\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successHasItsContent.watch : Watch successHasItsContent where read := nrfMessages "content of a success"

/-! ## Profiles that are registered or updated -/

/-- When the NRF accepts all the changes of a partial update, or a heart-beat, it answers 204. -/
abbrev acceptedUpdateNeedsNoContent : Rule (NrfSent "success of an update") where
  sources := [⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.updateProfile, .updateSharedData, .heartBeat] = true ∧ x.succeeds = true ∧ x.known "new heart-beat interval" = []
  demands x := x.status = 204
  respected := { sent := nrfReply .updateProfile 204 }
  broken := { sent := nrfReply .updateProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedUpdateNeedsNoContent.watch : Watch acceptedUpdateNeedsNoContent where read := nrfMessages "success of an update"

/-- In place of 204, the NRF may answer a partial update, or a heart-beat, with 200 and the resource as it is now; for a heart-beat this is the whole profile, as when it changed much since the last one. -/
abbrev updateMayBeAnsweredWithTheResult : Rule (NrfSent "result of an update") where
  sources := [⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.updateProfile, .updateSharedData, .heartBeat] = true ∧ x.succeeds = true
  demands x := x.status = 200 ∧ x.json.isObject = true
  respected := { sent := nrfReply .updateProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" }
  broken := { sent := nrfReply .updateProfile 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayBeAnsweredWithTheResult.watch : Watch updateMayBeAnsweredWithTheResult where read := nrfMessages "result of an update"

/-- The profile that the NRF gives back when it registered, replaced or updated one has the mandatory attributes, and those that the NRF added or changed. -/
abbrev changedAttributesAreShown : Rule (NrfSent "profile given back") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile, .updateProfile] = true ∧ (x.status = 200 ∨ x.status = 201)
  demands x := hasBasics x.json = true ∧ ∀ n ∈ x.known "attribute added or changed by the NRF", x.json.has n = true
  respected := { sent := nrfReply .putProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"priority\":3}" [] [.known "attribute added or changed by the NRF" "priority"] }
  broken := { sent := nrfReply .putProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" [] [.known "attribute added or changed by the NRF" "priority"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAttributesAreShown.watch : Watch changedAttributesAreShown where read := nrfMessages "profile given back"

/-- An attribute of the profile that was sent is not in the profile given back. -/
def leavesSomethingOut {a : String} (x : NrfSent a) : Bool := match x.request.json with | .object l => l.any fun (n, _) => !x.json.has n | _ => false

/-- The profile that the NRF gives back for a registration or a replacement may be without attributes that the NRF did not add or change, unless they are mandatory; it may also be complete. -/
abbrev unchangedAttributesMayBeLeftOut : Rule (NrfSent "reduced profile") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile] = true ∧ (x.status = 200 ∨ x.status = 201)
  demands x := leavesSomethingOut x = true
  respected := { sent := nrfReply .putProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" (request := nrfRequest .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"capacity\":100}") }
  broken := { sent := nrfReply .putProfile 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"capacity\":100}" (request := nrfRequest .putProfile "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"capacity\":100}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedAttributesMayBeLeftOut.watch : Watch unchangedAttributesMayBeLeftOut where read := nrfMessages "reduced profile"

/-- The answer to a successful registration has the heart-beat timer: the number of seconds expected between two heart-beats of the NF. -/
abbrev heartBeatIntervalIsGiven : Rule (NrfSent "interval at registration") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile] = true ∧ x.status = 201
  demands x := x.json.one "heartBeatTimer" Json.isInteger = true
  respected := { sent := nrfReply .putProfile 201 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"heartBeatTimer\":60}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] }
  broken := { sent := nrfReply .putProfile 201 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatIntervalIsGiven.watch : Watch heartBeatIntervalIsGiven where read := nrfMessages "interval at registration"

/-- When the NRF has a new heart-beat interval for an NF, it gives it in the answer to the next heart-beat of this NF. -/
abbrev newIntervalIsToldAtTheHeartBeat : Rule (NrfSent "new interval") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.heartBeat] = true ∧ x.succeeds = true ∧ x.known "new heart-beat interval" ≠ []
  demands x := x.status = 200 ∧ ∃ n ∈ x.known "new heart-beat interval", ((x.json.values "heartBeatTimer").filterMap Json.integer?).map toString = [n]
  respected := { sent := nrfReply .heartBeat 200 "{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"AMF\",\"nfStatus\":\"REGISTERED\",\"heartBeatTimer\":90}" (facts := [.known "new heart-beat interval" "90"]), intent := some .heartBeat }
  broken := { sent := nrfReply .heartBeat 204 (facts := [.known "new heart-beat interval" "90"]), intent := some .heartBeat }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newIntervalIsToldAtTheHeartBeat.watch : Watch newIntervalIsToldAtTheHeartBeat where read := nrfMessages "new interval"

/-- A heart-beat that modifies no attribute does not get a new entity tag for the profile. -/
abbrev entityTagStaysTheSame : Rule (NrfSent "entity tag after a heart-beat") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.heartBeat] = true ∧ x.succeeds = true ∧ x.is .nothingModified = true ∧ x.known "entity tag of the profile" ≠ []
  demands x := ∀ t ∈ x.header "etag", t ∈ x.known "entity tag of the profile"
  respected := { sent := nrfReply .heartBeat 204 "" [("etag", "7")] [.known "entity tag of the profile" "7"], intent := some .heartBeat, told := [(.nothingModified, true)] }
  broken := { sent := nrfReply .heartBeat 204 "" [("etag", "8")] [.known "entity tag of the profile" "7"], intent := some .heartBeat, told := [(.nothingModified, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entityTagStaysTheSame.watch : Watch entityTagStaysTheSame where read := nrfMessages "entity tag after a heart-beat"

/-! ## Subscriptions -/

/-- The validity time that an update of a subscription suggests. -/
def suggestedValidity {a : String} (x : NrfSent a) : Option String := ((patchItems x.request.json).filterMap fun (_, p, v) => if p == "/validityTime" then v.string? else none).head?

/-- When the NRF prolongs a subscription with the validity time that the consumer suggested, it answers 204; when it assigns another one, 200 with the subscription and this validity time. -/
abbrev newValidityIsTold : Rule (NrfSent "validity after an update") where
  sources := [⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.updateSubscription] = true ∧ x.succeeds = true ∧ x.known "validity time assigned" ≠ []
  demands x := ∃ t ∈ x.known "validity time assigned", if suggestedValidity x = some t then x.status = 204 else x.status = 200 ∧ textAt x.json "validityTime" = some t
  respected := { sent := nrfReply .updateSubscription 200 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/n\",\"validityTime\":\"2026-12-30T12:00:00Z\"}" (facts := [.known "validity time assigned" "2026-12-30T12:00:00Z"]) (request := nrfRequest .updateSubscription "[{\"op\":\"replace\",\"path\":\"/validityTime\",\"value\":\"2026-12-30T23:20:50Z\"}]") }
  broken := { sent := nrfReply .updateSubscription 204 (facts := [.known "validity time assigned" "2026-12-30T12:00:00Z"]) (request := nrfRequest .updateSubscription "[{\"op\":\"replace\",\"path\":\"/validityTime\",\"value\":\"2026-12-30T23:20:50Z\"}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newValidityIsTold.watch : Watch newValidityIsTold where read := nrfMessages "validity after an update"

/-! ## Lists and shared data -/

/-- The URIs in a list of NF instances. -/
def listedUris (j : Json) : List String := ((j.values "_links").flatMap (elementsAt · "item")).filterMap (textAt · "href")

/-- The list of the registered NF instances has the URI of each instance that satisfies the criteria, and of no other; it is empty when there is none. Only a limit, or a page, that the request sets leaves some out. -/
abbrev listHasEveryMatch : Rule (NrfSent "instances of a list") where
  sources := [⟨"29.510", "5.2.2.8.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances] = true ∧ x.status = 200 ∧ (x.known "URI of a matching instance" ≠ [] ∨ x.is .nothingMatches = true)
  demands x := (∀ u ∈ listedUris x.json, u ∈ x.known "URI of a matching instance") ∧ (x.asked "limit" = [] ∧ x.asked "page-number" = [] → ∀ u ∈ x.known "URI of a matching instance", u ∈ listedUris x.json)
  respected := { sent := nrfReply .listInstances 200 "{\"_links\":{\"item\":[{\"href\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}]},\"totalItemCount\":1}" [] [.known "URI of a matching instance" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] }
  broken := { sent := nrfReply .listInstances 200 "{\"_links\":{}}" [] [.known "URI of a matching instance" "https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listHasEveryMatch.watch : Watch listHasEveryMatch where read := nrfMessages "instances of a list"

/-- The answer to a request for the list of NF instances has the total number of instances that satisfy the criteria. -/
abbrev listHasItsCount : Rule (NrfSent "size of a list") where
  sources := [⟨"29.510", "5.2.2.8.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.listInstances] = true ∧ x.status = 200
  demands x := x.json.one "totalItemCount" Json.isInteger = true
  respected := { sent := nrfReply .listInstances 200 "{\"_links\":{},\"totalItemCount\":0}" }
  broken := { sent := nrfReply .listInstances 200 "{\"_links\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listHasItsCount.watch : Watch listHasItsCount where read := nrfMessages "size of a list"

/-- When the NRF has, or can get from an NRF of a higher level, only some of the shared data that are asked for, it still answers 200, with these. -/
abbrev availableSharedDataAreGiven : Rule (NrfSent "part of the shared data") where
  sources := [⟨"29.510", "5.2.2.11"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.retrieveSharedDataList] = true ∧ x.known "available shared data ID" ≠ []
  demands x := x.status = 200 ∧ ∀ i ∈ x.known "available shared data ID", i ∈ textsIn 32 x.json
  respected := { sent := nrfReply .retrieveSharedDataList 200 "[{\"sharedDataId\":\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"}]" [] [.known "available shared data ID" "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"] }
  broken := { sent := nrfReply .retrieveSharedDataList 404 "{}" [] [.known "available shared data ID" "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableSharedDataAreGiven.watch : Watch availableSharedDataAreGiven where read := nrfMessages "part of the shared data"

/-- The map of SCP domains in the routing information of a message: the body itself, or the part of a notification. -/
def scpDomains {a : String} (x : NrfSent a) : List (List (String × Json)) := ((x.json :: x.json.values "routingInfo").flatMap (·.values "scpDomainList")).filterMap fun | .object l => some l | _ => none

/-- SCP domain routing information has an empty map when no SCP domain is registered, in the network or, for local information, in the producer NRF, and only then. -/
abbrev emptyMapMeansNoDomain : Rule (NrfSent "routing information without domains") where
  sources := [⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.5"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := (x.answersTo [.getRoutingInfo] = true ∧ x.status = 200 ∨ x.asksFor [.notifyRoutingInfo] = true) ∧ (x.is .noScpDomain = true ∨ x.isNot .noScpDomain = true)
  demands x := scpDomains x ≠ [] ∧ ∀ m ∈ scpDomains x, m.isEmpty = x.is .noScpDomain
  respected := { sent := nrfReply .getRoutingInfo 200 "{\"scpDomainList\":{}}", told := [(.noScpDomain, true)] }
  broken := { sent := nrfReply .getRoutingInfo 200 "{\"scpDomainList\":{}}", told := [(.noScpDomain, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyMapMeansNoDomain.watch : Watch emptyMapMeansNoDomain where read := nrfMessages "routing information without domains"

/-! ## Discovery results -/

/-- The feature with this number is set in a text of hexadecimal digits, as 29.571 5.2.2 writes the features that are supported: the last digit has the features 1 to 4. -/
def hasFeature (features : String) (n : Nat) : Bool := match features.toList.reverse[(n - 1) / 4]? with | some c => (hexDigit c).any fun d => d.testBit ((n - 1) % 4) | none => false
example : hasFeature "200" 10 = true ∧ hasFeature "1FF" 10 = false ∧ hasFeature "8" 4 = true := by decide +kernel
/-- The consumer that asks for a discovery supports the feature Enh-NF-Discovery, the tenth of the service. -/
def wantsMap {a : String} (x : NrfSent a) : Bool := (x.asked "supported-features").any (hasFeature · 10)
/-- The NF instances in a discovery result, as an array or as a map. -/
def instancesFound (j : Json) : List Json := elementsAt j "nfInstances" ++ elementsAt j "completeNfInstances" ++ elementsAt j "nfInstanceList"
/-- The profiles in a discovery result. -/
def profilesFound (j : Json) : List Json := elementsAt j "nfInstances" ++ elementsAt j "completeNfInstances"

/-- A discovery result has the map of NF instances only if the request indicated the support of the feature Enh-NF-Discovery. -/
abbrev mapIsForThoseWhoSupportIt : Rule (NrfSent "map of instances") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wantsMap x = false
  demands x := x.json.has "nfInstanceList" = false
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"nfInstanceList\":{\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\":{}}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapIsForThoseWhoSupportIt.watch : Watch mapIsForThoseWhoSupportIt where read := nrfMessages "map of instances"

/-- To a consumer that supports Enh-NF-Discovery, the NRF may give a map of NF instances, beside the array of profiles or in its place. -/
abbrev mapMayBeGiven : Rule (NrfSent "map for a consumer that supports it") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wantsMap x = true
  demands x := x.json.has "nfInstanceList" = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"nfInstanceList\":{\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\":{}}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&supported-features=200")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&supported-features=200")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapMayBeGiven.watch : Watch mapMayBeGiven where read := nrfMessages "map for a consumer that supports it"

/-- When no NF instance that can be discovered satisfies the criteria, the array of the discovery result is empty, and no instance is in it elsewhere. -/
abbrev noMatchGivesAnEmptyArray : Rule (NrfSent "result without instances") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.is .nothingMatches = true
  demands x := instancesFound x.json = []
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.nothingMatches, true)] }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.nothingMatches, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMatchGivesAnEmptyArray.watch : Watch noMatchGivesAnEmptyArray where read := nrfMessages "result without instances"

/-- When no NF instance satisfies the criteria, the discovery result may have `noProfileMatchInfo`, with the reason. -/
abbrev reasonOfNoMatchMayBeGiven : Rule (NrfSent "reason of no match") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.is .nothingMatches = true
  demands x := x.json.has "noProfileMatchInfo" = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"noProfileMatchInfo\":{\"reason\":\"TARGET_NF_NOT_REGISTERED\"}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.nothingMatches, true)] }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.nothingMatches, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reasonOfNoMatchMayBeGiven.watch : Watch reasonOfNoMatchMayBeGiven where read := nrfMessages "reason of no match"

/-- A discovery result that has NF instances does not have `noProfileMatchInfo`. -/
abbrev reasonNeedsNoMatch : Rule (NrfSent "reason beside instances") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ instancesFound x.json ≠ []
  demands x := x.json.has "noProfileMatchInfo" = false
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"noProfileMatchInfo\":{\"reason\":\"TARGET_NF_NOT_REGISTERED\"}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reasonNeedsNoMatch.watch : Watch reasonNeedsNoMatch where read := nrfMessages "reason beside instances"

/-- Every NF instance in a discovery result has the status REGISTERED or CANARY_RELEASE: one that is suspended or undiscoverable is not found. -/
abbrev onlyDiscoverableInstancesAreGiven : Rule (NrfSent "status of the instances found") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ profilesFound x.json ≠ []
  demands x := ∀ p ∈ profilesFound x.json, textAt p "nfStatus" = some "REGISTERED" ∨ textAt p "nfStatus" = some "CANARY_RELEASE"
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"SUSPENDED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyDiscoverableInstancesAreGiven.watch : Watch onlyDiscoverableInstancesAreGiven where read := nrfMessages "status of the instances found"

/-- Each profile in a discovery result has the generic data that belong to every NF type: its instance, its type and its status. -/
abbrev profilesHaveGenericData : Rule (NrfSent "generic data of a profile") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ profilesFound x.json ≠ []
  demands x := ∀ p ∈ profilesFound x.json, hasBasics p = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesHaveGenericData.watch : Watch profilesHaveGenericData where read := nrfMessages "generic data of a profile"

/-- A profile in a discovery result may also have data that only its NF type has, such as `udrInfo` for a UDR. -/
abbrev typeSpecificDataMayBeGiven : Rule (NrfSent "data of one NF type") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.is .typeSpecificDataStored = true
  demands x := ∃ p ∈ profilesFound x.json, (textAt p "nfType").any (fun t => p.has (String.ofList (Http.lower t.toList) ++ "Info")) = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"udmInfo\":{\"groupId\":\"1\"}}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.typeSpecificDataStored, true)] }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.typeSpecificDataStored, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeSpecificDataMayBeGiven.watch : Watch typeSpecificDataMayBeGiven where read := nrfMessages "data of one NF type"

/-- The profiles in a discovery result have the `customInfo` and the vendor-specific attributes with which the instances registered. -/
abbrev customAttributesAreGiven : Rule (NrfSent "custom and vendor-specific attributes") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ profilesFound x.json ≠ [] ∧ x.known "custom or vendor-specific attribute stored" ≠ []
  demands x := ∀ n ∈ x.known "custom or vendor-specific attribute stored", n ∈ (profilesFound x.json).flatMap namesIn
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"customInfo\":{}}]}" (facts := [.known "custom or vendor-specific attribute stored" "customInfo"]) (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (facts := [.known "custom or vendor-specific attribute stored" "customInfo"]) (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def customAttributesAreGiven.watch : Watch customAttributesAreGiven where read := nrfMessages "custom and vendor-specific attributes"

/-- The attributes of an NF instance, of a service instance and of its endpoints that have IP addresses. -/
def addressAttributes : List String := ["ipv4Addresses", "ipv6Addresses", "ipv4Address", "ipv6Address", "ipv6Prefix"]

/-- A discovery result for a consumer or an NRF of another PLMN has no IP address of an NF instance or of a service instance. -/
abbrev addressesStayInTheNetwork : Rule (NrfSent "IP addresses for another PLMN") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.sent.sender.network ≠ "" ∧ (x.sent.next.any fun n => n.network != "" && n.network != x.sent.sender.network) = true
  demands x := ∀ p ∈ instancesFound x.json, ∀ n ∈ namesIn p, n ∉ addressAttributes
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"fqdn\":\"udm.example.org\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) (sender := homeNrf) (to := anNrf) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"ipv4Addresses\":[\"192.0.2.1\"]}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) (sender := homeNrf) (to := anNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesStayInTheNetwork.watch : Watch addressesStayInTheNetwork where read := nrfMessages "IP addresses for another PLMN"

/-- When the NRF ignored query parameters that it does not support, it may name them in the discovery result. -/
abbrev ignoredParametersMayBeTold : Rule (NrfSent "query parameters that were ignored") where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.known "ignored query parameter" ≠ []
  demands x := ∀ p ∈ x.known "ignored query parameter", p ∈ (elementsAt x.json "ignoredQueryParams").filterMap Json.string?
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"ignoredQueryParams\":[\"pru-tai\"]}" (facts := [.known "ignored query parameter" "pru-tai"]) (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (facts := [.known "ignored query parameter" "pru-tai"]) (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoredParametersMayBeTold.watch : Watch ignoredParametersMayBeTold where read := nrfMessages "query parameters that were ignored"

/-- An NRF that supports the indication of ignored query parameters gives it on to the consumer when it comes from the NRF of the other PLMN. -/
abbrev ignoredParametersArePassedOn : Rule (NrfSent "ignored parameters from another PLMN") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.is .ignoredIndicationSupported = true ∧ (x.relays.any fun t => t.response.any fun r => r.json.has "ignoredQueryParams") = true
  demands x := x.json.has "ignoredQueryParams" = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"ignoredQueryParams\":[\"pru-tai\"]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.ignoredIndicationSupported, true)], relays := some ⟨nrfRequest .discover, some (nrfResponse 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"ignoredQueryParams\":[\"pru-tai\"]}")⟩ }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")), told := [(.ignoredIndicationSupported, true)], relays := some ⟨nrfRequest .discover, some (nrfResponse 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"ignoredQueryParams\":[\"pru-tai\"]}")⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoredParametersArePassedOn.watch : Watch ignoredParametersArePassedOn where read := nrfMessages "ignored parameters from another PLMN"

/-- What the target domain can ask for in a discovery result, with the query parameter that offers it: selection there with delegated discovery, and without it. -/
def selectionWishes : List (String × String) := [("indComWithDelDiscReq", "ind-com-with-del-disc"), ("indComWoDelDiscReq", "ind-com-wo-del-disc")]
def wishes {a : String} (x : NrfSent a) : Bool := selectionWishes.any fun (w, _) => isTrue x.json w
/-- What the result says beside the wish: that it is for all NF types, or the SCP to which the requests go. -/
def additions (j : Json) : List String := (j.values "indComAddInfo").flatMap fun i => ["allNfTypesInd", "scpApiRoot"].filter i.has

/-- When the request offers the selection of the producer in the target domain and the NRF there prefers it, the discovery result may ask for it, in a way that was offered. -/
abbrev selectionHereMayBeAskedFor : Rule (NrfSent "selection in the target domain") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ x.is .selectionHerePreferred = true ∧ (selectionWishes.any fun (_, p) => x.asked p == ["true"]) = true
  demands x := wishes x = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")), told := [(.selectionHerePreferred, true)] }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")), told := [(.selectionHerePreferred, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionHereMayBeAskedFor.watch : Watch selectionHereMayBeAskedFor where read := nrfMessages "selection in the target domain"

/-- A discovery result asks for selection in the target domain, with or without delegated discovery, only if the request offered this very way. -/
abbrev onlyOfferedSelectionIsAskedFor : Rule (NrfSent "selection that was not offered") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wishes x = true
  demands x := ∀ w ∈ selectionWishes, isTrue x.json w.1 = true → x.asked w.2 = ["true"]
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-wo-del-disc=true")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyOfferedSelectionIsAskedFor.watch : Watch onlyOfferedSelectionIsAskedFor where read := nrfMessages "selection that was not offered"

/-- A discovery result that asks for delegated discovery in the target domain has no NF instances. One that asks for selection there without delegated discovery has them, unless none was found. -/
abbrev delegatedSelectionHasNoInstances : Rule (NrfSent "instances and delegated discovery") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wishes x = true ∧ x.is .nothingMatches = false
  demands x := if isTrue x.json "indComWithDelDiscReq" = true then instancesFound x.json = [] else instancesFound x.json ≠ []
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedSelectionHasNoInstances.watch : Watch delegatedSelectionHasNoInstances where read := nrfMessages "instances and delegated discovery"

/-- A discovery result that asks for selection in the target domain may say that this is for all NF types, and may give the apiRoot of an SCP there for the service requests: that of one SCP, or an authority behind which several stand. -/
abbrev selectionMayHaveMoreInformation : Rule (NrfSent "more on the selection in the target domain") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wishes x = true
  demands x := additions x.json ≠ []
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true,\"indComAddInfo\":{\"scpApiRoot\":\"https://scp.example.org\"}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[],\"indComWithDelDiscReq\":true}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF&ind-com-with-del-disc=true")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionMayHaveMoreInformation.watch : Watch selectionMayHaveMoreInformation where read := nrfMessages "more on the selection in the target domain"

/-- A discovery result that does not ask for selection in the target domain has neither the indication for all NF types nor the apiRoot of an SCP there. -/
abbrev moreInformationNeedsTheWish : Rule (NrfSent "more information without a wish") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.status = 200 ∧ wishes x = false
  demands x := additions x.json = []
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}]}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}],\"indComAddInfo\":{\"scpApiRoot\":\"https://scp.example.org\"}}" (request := nrfRequest .discover (query := some "target-nf-type=UDM&requester-nf-type=AMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moreInformationNeedsTheWish.watch : Watch moreInformationNeedsTheWish where read := nrfMessages "more information without a wish"

/-! ## Failures -/

/-- A reason for which operations fail, with the status codes that tell it, from `least` to `most`; `details`: the answer has ProblemDetails.
From: 29.510 5.2.2.2.2, 29.510 5.2.2.3.1B, 29.510 5.3.2.2.2 -/
structure NrfFailure where
  reason : NrfCondition
  ops : List NrfOp
  least : Nat
  most : Nat
  details : Bool

/-- The failures that have a status code, for each operation. -/
def nrfFailures : List NrfFailure := [
  ⟨.encodingError, [.putProfile, .putSharedData, .subscribe, .updateSubscription, .listInstances, .discover], 400, 400, true⟩,
  ⟨.unknownSharedDataIds, [.putProfile], 400, 400, true⟩,
  ⟨.identityMismatch, [.subscribe, .discover, .getToken], 400, 400, false⟩,
  ⟨.internalError, [.putProfile, .putSharedData, .subscribe, .updateSubscription, .listInstances, .retrieveProfile, .discover], 500, 500, true⟩,
  ⟨.resourceUnknown, [.updateProfile, .heartBeat, .deregister, .updateSharedData, .deregisterSharedData, .unsubscribe], 404, 404, true⟩,
  ⟨.callbackUnknown, [.notifyStatus], 404, 404, true⟩,
  ⟨.writeAccessRefused, [.putSharedData, .updateSharedData, .deregisterSharedData], 403, 403, true⟩,
  ⟨.accessRefused, [.listInstances, .retrieveProfile, .discover], 403, 403, false⟩,
  ⟨.entityTagOutdated, [.updateProfile, .updateSharedData], 412, 412, true⟩,
  ⟨.otherConflict, [.updateProfile, .updateSharedData], 409, 409, true⟩,
  ⟨.nextHopUnknown, [.discover, .getToken], 404, 404, false⟩,
  ⟨.requestFails, [.getToken], 400, 401, false⟩,
  ⟨.requestFails, [.bootstrap], 400, 400, false⟩,
  ⟨.requestFails, [.subscribe, .retrieveSharedData, .retrieveSharedDataList, .getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo, .unsubscribeRoutingInfo], 400, 599, false⟩,
  ⟨.requestFails, [.retrieveKey], 300, 599, false⟩]
/-- The failure of this answer, when its sender knows one reason of the table and no other. A token request without the information that the policy needs has its own answer, in `missingInformationMayBeRefused`. -/
def failureOf {a : String} (x : NrfSent a) : Option NrfFailure :=
  match (nrfFailures.map (·.reason)).eraseDups.filter x.is with
  | [c] => if x.is .informationMissing then none else nrfFailures.find? fun f => f.reason == c && x.answersTo f.ops
  | _ => none

/-- A failure is told with the status code of its reason (`nrfFailures`), and with ProblemDetails where the table says so. 400: errors in the JSON body or in the query, unknown identities of shared data at a registration, a consumer that does not match its certificate. 403: no write access to the shared data, or a consumer that may not have the list, the profile or the services. 404: the profile, the shared data or the subscription is not there; a notification URI that the consumer does not know; an intermediate NRF that finds no next one for a discovery or a token. 412: an outdated entity tag. 409: another conflict, without precondition. 500: internal errors. A failed token request is told with 400 or 401, a failed bootstrapping request with 400, the failure to create a subscription through another NRF and those of shared data retrieval and of routing information with any code 4xx or 5xx, that of a key with 3xx too. -/
abbrev failureHasItsStatus : Rule (NrfSent "status of a failure") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.4.2.3.1"⟩, ⟨"29.510", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := (failureOf x).isSome = true
  demands x := ∀ f ∈ failureOf x, f.least ≤ x.status ∧ x.status ≤ f.most ∧ (f.details = true → x.hasProblemDetails = true)
  respected := { sent := nrfReply .deregister 404 "{\"status\":404,\"detail\":\"not registered\"}", told := [(.resourceUnknown, true)] }
  broken := { sent := nrfReply .deregister 400 "{\"status\":400,\"detail\":\"not registered\"}", told := [(.resourceUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureHasItsStatus.watch : Watch failureHasItsStatus where read := nrfMessages "status of a failure"

/-- The cause that goes with a failure, for the reasons that have one. -/
def causeToTell {a : String} (x : NrfSent a) : Option String :=
  if x.answersTo [.subscribe, .discover] && x.is .identityMismatch then some "INVALID_CLIENT"
  else if x.answersTo [.putProfile] && x.is .unknownSharedDataIds then
    if x.is .sharedDataConfiguredLocally then some "SHARED_DATA_NOT_CONFIGURED" else if x.isNot .sharedDataConfiguredLocally then some "SHARED_DATA_ID_UNKNOWN" else none
  else none

/-- A refusal for one of these reasons names it in the attribute `cause`. INVALID_CLIENT: a subscription or a discovery request does not match the certificate of the consumer. For identities of shared data that are not known at a registration, SHARED_DATA_ID_UNKNOWN from an NRF where the shared data are not configured, and SHARED_DATA_NOT_CONFIGURED from one where operation and maintenance configures them. -/
abbrev causeNamesTheFailure : Rule (NrfSent "cause of a failure") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.isError = true ∧ (causeToTell x).isSome = true
  demands x := textAt x.json "cause" = causeToTell x
  respected := { sent := nrfReply .putProfile 400 "{\"cause\":\"SHARED_DATA_ID_UNKNOWN\"}", told := [(.unknownSharedDataIds, true), (.sharedDataConfiguredLocally, false)] }
  broken := { sent := nrfReply .putProfile 400 "{\"cause\":\"SHARED_DATA_NOT_CONFIGURED\"}", told := [(.unknownSharedDataIds, true), (.sharedDataConfiguredLocally, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeNamesTheFailure.watch : Watch causeNamesTheFailure where read := nrfMessages "cause of a failure"

/-- An NRF where the shared data are not configured gives, with the refusal of a registration for unknown shared data, the identities that it does not know. -/
abbrev unknownIdentitiesAreNamed : Rule (NrfSent "unknown shared data") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.putProfile] = true ∧ x.isError = true ∧ x.is .unknownSharedDataIds = true ∧ x.isNot .sharedDataConfiguredLocally = true ∧ x.known "unknown shared data ID" ≠ []
  demands x := ∀ i ∈ x.known "unknown shared data ID", i ∈ textsIn 32 x.json
  respected := { sent := nrfReply .putProfile 400 "{\"cause\":\"SHARED_DATA_ID_UNKNOWN\",\"sharedDataIds\":[\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"]}" (facts := [.known "unknown shared data ID" "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"]), told := [(.unknownSharedDataIds, true), (.sharedDataConfiguredLocally, false)] }
  broken := { sent := nrfReply .putProfile 400 "{\"cause\":\"SHARED_DATA_ID_UNKNOWN\"}" (facts := [.known "unknown shared data ID" "4ace9d34-2c69-4f99-92d5-a73a3fe8e23b"]), told := [(.unknownSharedDataIds, true), (.sharedDataConfiguredLocally, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownIdentitiesAreNamed.watch : Watch unknownIdentitiesAreNamed where read := nrfMessages "unknown shared data"

/-- The answer that tells the failure of the retrieval of shared data, of an operation on SCP domain routing information or of the request for a key may have ProblemDetails. -/
abbrev problemDetailsMayBeGiven : Rule (NrfSent "details of a failure") where
  sources := [⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.3"⟩, ⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "5.3.2.6"⟩, ⟨"29.510", "5.4.2.3.1"⟩]
  strength := .may
  actors := ["NRF", "NF service consumer", "SCP"]
  applies x := x.answersTo [.retrieveSharedData, .retrieveSharedDataList, .getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo, .unsubscribeRoutingInfo, .retrieveKey] = true ∧ x.isError = true
  demands x := x.hasProblemDetails = true
  respected := { sent := nrfReply .getRoutingInfo 503 "{\"status\":503,\"detail\":\"busy\"}" }
  broken := { sent := nrfReply .getRoutingInfo 503 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemDetailsMayBeGiven.watch : Watch problemDetailsMayBeGiven where read := nrfMessages "details of a failure"

/-- An NRF that knows that the NRF of the home PLMN requires a token may refuse, with 401, a subscription or a discovery request for this PLMN that has no access token. -/
abbrev homeTokenMayBeRequired : Rule (NrfSent "token for the NRF of another PLMN") where
  sources := [⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe, .discover] = true ∧ x.is .targetInOtherNetwork = true ∧ x.is .tokenRequiredByHome = true ∧ headerIn x.request.headers "authorization" = none
  demands x := x.status = 401
  respected := { sent := nrfReply .discover 401 "", told := [(.targetInOtherNetwork, true), (.tokenRequiredByHome, true)] }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":100,\"nfInstances\":[]}", told := [(.targetInOtherNetwork, true), (.tokenRequiredByHome, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeTokenMayBeRequired.watch : Watch homeTokenMayBeRequired where read := nrfMessages "token for the NRF of another PLMN"

/-! ## Redirections -/

/-- To send its client to another instance, an NRF answers with a code 3xx and a Location header with the URI of an endpoint of another NRF service instance; the consumer that is notified does so with the URI of another endpoint of a consumer. -/
abbrev redirectionNamesAnotherInstance : Rule (NrfSent "redirection") where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1A"⟩, ⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩, ⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.7.2"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩, ⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.5.2.2.1"⟩, ⟨"29.510", "6.1.3.2.3.1"⟩, ⟨"29.510", "6.1.3.2.3.2"⟩, ⟨"29.510", "6.1.3.3.3.1"⟩, ⟨"29.510", "6.1.3.3.3.2"⟩, ⟨"29.510", "6.1.3.3.3.3"⟩, ⟨"29.510", "6.1.3.3.3.4"⟩, ⟨"29.510", "6.1.3.4.3.1"⟩, ⟨"29.510", "6.1.3.5.3.1"⟩, ⟨"29.510", "6.1.3.5.3.2"⟩, ⟨"29.510", "6.1.3.6.3.1"⟩, ⟨"29.510", "6.1.3.6.3.2"⟩, ⟨"29.510", "6.1.3.6.3.3"⟩, ⟨"29.510", "6.1.3.6.3.4"⟩, ⟨"29.510", "6.1.5.2.2"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.4.3.2"⟩, ⟨"29.510", "6.4.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := x.isRequest = false ∧ x.op ≠ none ∧ x.opIn [.getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo, .unsubscribeRoutingInfo] = false ∧ (x.is .redirects = true ∨ 300 ≤ x.status ∧ x.status < 400)
  demands x := 300 ≤ x.status ∧ x.status < 400 ∧ (x.header "location").isSome = true ∧ ∀ l ∈ x.header "location", l ≠ "" ∧ (∀ u ∈ x.known "URI of the new target", l = u)
  respected := { sent := nrfReply .deregister 307 "" [("location", "https://nrf2.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64")], told := [(.redirects, true)] }
  broken := { sent := nrfReply .deregister 307, told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionNamesAnotherInstance.watch : Watch redirectionNamesAnotherInstance where read := nrfMessages "redirection"

/-! ## Tokens and keys -/

/-- The errors of a token request that the attribute `error` may name. -/
def tokenErrors : List String := ["invalid_request", "invalid_client", "invalid_grant", "unauthorized_client", "unsupported_grant_type", "invalid_scope"]

/-- The answer 400 or 401 of the NRF to a token request that failed has a JSON object that says what the error is, in its attribute `error`, one of `tokenErrors`; so has, as a JSON object, the answer 400 to a bootstrapping request. An SCP or a SEPP answers its own errors otherwise (`relaysGiveProblemDetailsForTheirErrors`). -/
abbrev failedRequestExplainsTheError : Rule (NrfSent "error of a token or bootstrapping request") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.5.2.2.1"⟩, ⟨"29.510", "6.3.4.2.2"⟩, ⟨"29.510", "6.3.5.2.5"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken, .bootstrap] = true ∧ (x.status = 400 ∨ x.status = 401) ∧ x.sent.sender.kind = .nf
  demands x := x.json.isObject = true ∧ (x.opIn [.getToken] = true → x.json.one "error" Json.isString = true ∧ ∀ e ∈ textAt x.json "error", e ∈ tokenErrors)
  respected := { sent := nrfReply .getToken 400 "{\"error\":\"invalid_scope\"}" }
  broken := { sent := nrfReply .getToken 400 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRequestExplainsTheError.watch : Watch failedRequestExplainsTheError where read := nrfMessages "error of a token or bootstrapping request"

/-- When the data of a token request do not match the certificate of the consumer, the attribute `error` of the refusal is "invalid_client". -/
abbrev mismatchIsAnInvalidClient : Rule (NrfSent "client that does not match its certificate") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.isError = true ∧ x.is .identityMismatch = true
  demands x := x.status = 400 ∧ textAt x.json "error" = some "invalid_client"
  respected := { sent := nrfReply .getToken 400 "{\"error\":\"invalid_client\"}", told := [(.identityMismatch, true)] }
  broken := { sent := nrfReply .getToken 400 "{\"error\":\"invalid_request\"}", told := [(.identityMismatch, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchIsAnInvalidClient.watch : Watch mismatchIsAnInvalidClient where read := nrfMessages "client that does not match its certificate"

/-- When the policy of the operator needs information that the token request does not have, the NRF may answer 403 with ProblemDetails that ask for it. -/
abbrev missingInformationMayBeRefused : Rule (NrfSent "information missing in a token request") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "6.3.5.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.is .informationMissing = true
  demands x := x.status = 403 ∧ x.hasProblemDetails = true
  respected := { sent := nrfReply .getToken 403 "{\"status\":403,\"detail\":\"requesterSnssaiList is missing\"}", told := [(.informationMissing, true)] }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}", told := [(.informationMissing, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingInformationMayBeRefused.watch : Watch missingInformationMayBeRefused where read := nrfMessages "information missing in a token request"

/-- The answer with a token says when it expires, unless the consumer learns this by other means. -/
abbrev tokenHasItsExpiration : Rule (NrfSent "expiration of a token") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "6.3.5.2.3"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.is .expiryKnownOtherwise = false
  demands x := x.json.one "expires_in" Json.isInteger = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiJpIiwic3ViIjoicyIsImF1ZCI6IlVETSIsInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjl9.c2ln\",\"token_type\":\"Bearer\",\"expires_in\":3600}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenHasItsExpiration.watch : Watch tokenHasItsExpiration where read := nrfMessages "expiration of a token"

/-- The scope that a token request asks for. -/
def scopeAsked {a : String} (x : NrfSent a) : Option String := ((formOf x.request.body).find? (·.1 == "scope")).map (·.2)

/-- When the services for which the token is given are not those that the request asked for, the answer names them. -/
abbrev otherScopeIsTold : Rule (NrfSent "scope of a token") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "6.3.5.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.known "scope granted" ≠ [] ∧ (scopeAsked x).all (fun s => !(x.known "scope granted").contains s) = true
  demands x := ∃ s ∈ x.known "scope granted", textAt x.json "scope" = some s
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiJpIiwic3ViIjoicyIsImF1ZCI6IlVETSIsInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjl9.c2ln\",\"token_type\":\"Bearer\",\"expires_in\":3600,\"scope\":\"nudm-sdm\"}" (facts := [.known "scope granted" "nudm-sdm"]) (request := nrfRequest .getToken "grant_type=client_credentials&scope=nudm-sdm%20nudm-uecm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}" (facts := [.known "scope granted" "nudm-sdm"]) (request := nrfRequest .getToken "grant_type=client_credentials&scope=nudm-sdm%20nudm-uecm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopeIsTold.watch : Watch otherScopeIsTold where read := nrfMessages "scope of a token"

/-- A row of a token, read as JSON. -/
def tokenRow (token : String) (i : Nat) : Json := (Json.read (unbase64 (((Http.pieces '.' token.toList [])[i]?).getD "").toList)).getD .null
/-- The token is a JSON Web Token in the compact form: a header that names its algorithm, the claims that every token has, and a signature or authentication code. -/
def isSignedToken (token : String) : Bool :=
  jwt.accepts token && (textAt (tokenRow token 0) "alg").any (· != "none") && ["iss", "sub", "aud", "scope", "exp"].all (tokenRow token 1).has

/-- An access token is a JSON Web Token: its claims are a JSON object, protected by JWS with a digital signature or an authentication code, and written in the compact serialization. -/
abbrev tokenIsASignedJwt : Rule (NrfSent "form of a token") where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "6.3.5.2.3"⟩, ⟨"29.510", "6.3.5.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.json.has "access_token" = true
  demands x := ∀ t ∈ textAt x.json "access_token", isSignedToken t = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiJpIiwic3ViIjoicyIsImF1ZCI6IlVETSIsInNjb3BlIjoibnVkbS1zZG0iLCJleHAiOjl9.c2ln\",\"token_type\":\"Bearer\",\"expires_in\":3600}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsASignedJwt.watch : Watch tokenIsASignedJwt where read := nrfMessages "form of a token"

end FiveG.Nrf
