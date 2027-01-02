import FiveG.Amf.AmbientTypes
import FiveG.Amf.ExposureTransport

/-! The operations of Namf_AIoT: what each is for, its method and its URI, its bodies and its success, its redirections and its failures (29.518 6.7.1 to 6.7.5, 6.7.7 and 6.7.10). The same demands stand for the five other services in the files whose names start with `Exposure`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Nrf (textAt afterSegment)

/-! ## Operations -/

/-- What a node wants, and the operation for it. -/
def aiotPurposes : List (String × String) := [("AIoT data have to go to the NG-RAN", deliveryOfAiot), ("AIoT data have to go to AIoT devices", deliveryOfAiot), ("AIoT data of the NG-RAN have to be told to the consumer", notificationOfAiot), ("AIoT data of AIoT devices have to be told to the consumer", notificationOfAiot)]
def aiotPurposesOf {a : String} (x : AmfSent a) : List (String × String) := aiotPurposes.filter fun (c, _) => x.is c

/-- A request of Namf_AIoT is for the operation that serves what the node wants (`aiotPurposes`): MessageDelivery to have AIoT data sent to the NG-RAN or to AIoT devices, and the AIoT Notification to tell the consumer the data that come from them. -/
abbrev aiotOperationsServeTheirPurpose : Rule (AmfSent "aiot operations serve their purpose") where
  sources := [⟨"29.518", "6.7.4.1"⟩, ⟨"29.518", "6.7.4.2.1"⟩, ⟨"29.518", "6.7.5.1"⟩, ⟨"29.518", "6.7.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.aiotOp.isSome && !(aiotPurposesOf x).isEmpty
  demands x := (aiotPurposesOf x).any fun (_, o) => x.ofAiot o
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery), told := [("AIoT data have to go to AIoT devices", true)] }
  broken := { sent := aiotAsk notificationOfAiot (inTwoParts aReport), told := [("AIoT data have to go to AIoT devices", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotOperationsServeTheirPurpose.watch : Watch aiotOperationsServeTheirPurpose where read := amfMessages "aiot operations serve their purpose"

/-- The URI that the consumer gave in the request for the delivery on which a notification rests. -/
def aiotNotificationUri {a : String} (x : AmfSent a) : Option String := x.follows.bind fun t => if aiotService.opOf t.request [] == some deliveryOfAiot then textAt (Nrf.rootJson t.request.headers t.request.body) "notifUri" else none
/-- The request has the method and the URI of this operation. -/
def fitsAiotOp {a : String} (x : AmfSent a) (o : String) : Bool := x.request.method == (aiotService.row o).method && if o == notificationOfAiot then (aiotNotificationUri x).all (goesToUri x) else aiotService.hasPath (aiotService.row o) x.request.path

/-- A MessageDelivery is a POST on the path `transfer` behind the name `namf-aiot` and the version of the API. An AIoT Notification is a POST on the URI that the consumer gave as `notifUri` in its request for the delivery. -/
abbrev aiotOperationsHaveTheirMethodAndUri : Rule (AmfSent "aiot operations have their method and uri") where
  sources := [⟨"29.518", "6.7.1"⟩, ⟨"29.518", "6.7.4.1"⟩, ⟨"29.518", "6.7.5.1"⟩, ⟨"29.518", "6.7.5.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩, ⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.intent.any fun o => aiotService.rows.any (·.op == o)
  demands x := x.intent.any (fitsAiotOp x)
  respected := { sent := aiotAsk notificationOfAiot (inTwoParts aReport), intent := some notificationOfAiot, follows := some aiotTurn }
  broken := { sent := { aiotAsk notificationOfAiot (inTwoParts aReport) with request := { (aiotAsk notificationOfAiot (inTwoParts aReport)).request with path := ["other"] } }, intent := some notificationOfAiot, follows := some aiotTurn }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotOperationsHaveTheirMethodAndUri.watch : Watch aiotOperationsHaveTheirMethodAndUri where read := amfMessages "aiot operations have their method and uri"

/-- The API of Namf_AIoT has no resource: a request to it is for its one custom operation, a POST on `transfer`. OPTIONS, which serves HTTP itself, is not judged. -/
abbrev aiotApiHasOnlyItsOperation : Rule (AmfSent "aiot api has only its operation") where
  sources := [⟨"29.518", "6.7.3.1"⟩, ⟨"29.518", "6.7.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && (afterSegment "namf-aiot" x.request.path).isSome && x.request.method != "OPTIONS"
  demands x := x.request.method == "POST" && (afterSegment "namf-aiot" x.request.path).any fun r => r.drop 1 == ["transfer"]
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := { aiotAsk deliveryOfAiot (inTwoParts aDelivery) with request := { (aiotAsk deliveryOfAiot (inTwoParts aDelivery)).request with method := "GET" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotApiHasOnlyItsOperation.watch : Watch aiotApiHasOnlyItsOperation where read := amfMessages "aiot api has only its operation"

/-- In the URI of a request to this API, the name `namf-aiot` is followed by the version `v1`. -/
abbrev aiotApiHasItsVersion : Rule (AmfSent "aiot api has its version") where
  sources := [⟨"29.518", "6.7.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && (afterSegment "namf-aiot" x.request.path).isSome
  demands x := (afterSegment "namf-aiot" x.request.path).any fun r => r.head? == some "v1"
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := { aiotAsk deliveryOfAiot (inTwoParts aDelivery) with request := { (aiotAsk deliveryOfAiot (inTwoParts aDelivery)).request with path := ["namf-aiot", "v2", "transfer"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotApiHasItsVersion.watch : Watch aiotApiHasItsVersion where read := amfMessages "aiot api has its version"

/-- What the AMF owes for the data of an AIoT message: to the NG-RAN node that the request names, and to the consumer that gave a URI for the notifications. -/
def aiotDataDuties : List CommonDuty := [
  ⟨"delivers the AIoT message to the NG-RAN node of ranNodeId", [["it accepted the request for the delivery"]]⟩,
  ⟨"reports the AIoT data to the consumer with an AIoT Notification", [["the consumer subscribed to AIoT Notifications", "AIoT data came from the NG-RAN"], ["the consumer subscribed to AIoT Notifications", "AIoT data came from an AIoT device"]]⟩]

/-- An AMF that accepted a request for a delivery brings its `aiotMessage` to the NG-RAN node that `ranNodeId` names. It reports the AIoT data of the NG-RAN or of a device with an AIoT Notification to the consumer that subscribed to them. -/
abbrev aiotDataGoWhereTheyAreWanted : Rule (AmfDeed "aiot data go where they are wanted") where
  sources := [⟨"29.518", "6.7.4.2.1"⟩, ⟨"29.518", "6.7.5.2.1"⟩, ⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue aiotDataDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "delivers the AIoT message to the NG-RAN node of ranNodeId", told := [("it accepted the request for the delivery", true)], done := true }
  broken := { nfType := "AMF", deed := "delivers the AIoT message to the NG-RAN node of ranNodeId", told := [("it accepted the request for the delivery", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotDataGoWhereTheyAreWanted.watch : Watch aiotDataGoWhereTheyAreWanted where read := amfDeeds "aiot data go where they are wanted"

/-- Where the data of an AIoT message have no place. -/
def aiotDataMisplaced : List CommonDuty := [⟨"delivers the AIoT message to another NG-RAN node than that of ranNodeId", [["it accepted the request for the delivery"]]⟩, ⟨"reports the AIoT data to the consumer with an AIoT Notification", [["the consumer did not subscribe to AIoT Notifications"]]⟩]

/-- The AMF does not bring the message to another NG-RAN node than the one of `ranNodeId`, and sends no AIoT Notification to a consumer that did not subscribe to them. -/
abbrev aiotDataGoNowhereElse : Rule (AmfDeed "aiot data go nowhere else") where
  sources := [⟨"29.518", "6.7.5.2.1"⟩, ⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue aiotDataMisplaced
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "reports the AIoT data to the consumer with an AIoT Notification", told := [("the consumer did not subscribe to AIoT Notifications", true)], done := false }
  broken := { nfType := "AMF", deed := "reports the AIoT data to the consumer with an AIoT Notification", told := [("the consumer did not subscribe to AIoT Notifications", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotDataGoNowhereElse.watch : Watch aiotDataGoNowhereElse where read := amfDeeds "aiot data go nowhere else"

/-! ## Bodies and success -/

/-- A MessageDelivery has one AiotMessageReq as its body, and an AIoT Notification one AiotInfoNotification: alone, or as the JSON part of a multipart message. -/
abbrev aiotRequestsHaveTheirBody : Rule (AmfSent "aiot requests have their body") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.aiotOp.isSome
  demands x := x.aiotOp.any fun o => (aiotService.formsOf o 0).any fun t => aiotBook.fitsIn 24 t x.json
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) }
  broken := { sent := aiotAsk deliveryOfAiot (inTwoParts aReport) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRequestsHaveTheirBody.watch : Watch aiotRequestsHaveTheirBody where read := amfMessages "aiot requests have their body"

/-- A delivery that the AMF received and processed, and a notification that the consumer received, are answered 204, without a body. -/
abbrev aiotSuccessIsAnEmptyAnswer : Rule (AmfSent "aiot success is an empty answer") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.repliesAiot && x.byNf && (x.succeeds || x.is "the request is fulfilled")
  demands x := x.status == 204 && x.sent.body.isEmpty
  respected := { sent := aiotAnswer deliveryOfAiot 204 }
  broken := { sent := aiotAnswer deliveryOfAiot 200 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotSuccessIsAnEmptyAnswer.watch : Watch aiotSuccessIsAnEmptyAnswer where read := amfMessages "aiot success is an empty answer"

/-! ## Redirections -/

/-- The request goes to the same target, by another SCP. -/
def throughAnotherScp : String := "the request is sent to the same target through a different SCP"
def aiotSentElsewhere {a : String} (x : AmfSent a) : Bool := x.repliesAiot && x.byNf && (x.status == 307 || x.status == 308)
/-- The Location header has another URI than the one of the request, and for a delivery the one of the same operation. -/
def aiotLeadsElsewhere {a : String} (x : AmfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && (x.ofAiot notificationOfAiot || aiotService.hasPath (aiotService.row deliveryOfAiot) u.path)

/-- A delivery or a notification may be answered with 307 or 308, which sends it to another instance of the AMF or of its service, or to one of the consumer. -/
abbrev aiotRequestsMayBeRedirected : Rule (AmfSent "aiot requests may be redirected") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩, ⟨"29.518", "6.7.10"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.repliesAiot && x.byNf && x.is anotherInstance
  demands x := x.status == 307 || x.status == 308
  respected := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]), told := [(anotherInstance, true)] }
  broken := { sent := aiotAnswer deliveryOfAiot 503, told := [(anotherInstance, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRequestsMayBeRedirected.watch : Watch aiotRequestsMayBeRedirected where read := amfMessages "aiot requests may be redirected"

/-- An answer 307 or 308 has a Location header with another URI: that of the same operation at another instance for a delivery, and an end point of another instance of the consumer for a notification. A redirection to the same target through a different SCP is left to 29.500. -/
abbrev aiotRedirectionGivesAnotherUri : Rule (AmfSent "aiot redirection gives another uri") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := aiotSentElsewhere x && !x.is throughAnotherScp
  demands x := aiotLeadsElsewhere x
  respected := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]) }
  broken := { sent := aiotAnswer deliveryOfAiot 307 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRedirectionGivesAnotherUri.watch : Watch aiotRedirectionGivesAnotherUri where read := amfMessages "aiot redirection gives another uri"

/-- When an answer 307 or 308 of this service sends the request to the same target through a different SCP, it is as 29.500 6.10.9.1 says. -/
abbrev aiotRedirectionByAnotherScpFollowsItsClause : Rule (AmfDeed "aiot redirection by another scp follows its clause") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.deed == "follows 29.500 6.10.9.1 for a redirection of Namf_AIoT" && x.holds [throughAnotherScp]
  demands x := x.done
  respected := { nfType := "AMF", deed := "follows 29.500 6.10.9.1 for a redirection of Namf_AIoT", told := [(throughAnotherScp, true)], done := true }
  broken := { nfType := "AMF", deed := "follows 29.500 6.10.9.1 for a redirection of Namf_AIoT", told := [(throughAnotherScp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRedirectionByAnotherScpFollowsItsClause.watch : Watch aiotRedirectionByAnotherScpFollowsItsClause where read := amfDeeds "aiot redirection by another scp follows its clause"

/-- An answer 307 or 308 may have the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev newAiotTargetMayBeNamed : Rule (AmfSent "new aiot target may be named") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := aiotSentElsewhere x
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) }
  broken := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAiotTargetMayBeNamed.watch : Watch newAiotTargetMayBeNamed where read := amfMessages "new aiot target may be named"

/-- This header gives the identity of the instance, of the AMF or of the consumer, or of the service instance, to which the request is sent. -/
abbrev newAiotTargetIsTrue : Rule (AmfSent "new aiot target is true") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩, ⟨"29.518", "6.7.10"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := aiotSentElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  broken := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a01")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAiotTargetIsTrue.watch : Watch newAiotTargetIsTrue where read := amfMessages "new aiot target is true"

/-- An AMF that sends a request of this service to a different AMF with 307 or 308 names this AMF in the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev otherAmfForAiotIsNamed : Rule (AmfSent "other amf for aiot is named") where
  sources := [⟨"29.518", "6.7.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := aiotSentElsewhere x && x.byAmf && x.is "the new target is a different AMF"
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := aiotAnswer deliveryOfAiot 308 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]), told := [("the new target is a different AMF", true)] }
  broken := { sent := aiotAnswer deliveryOfAiot 308 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]), told := [("the new target is a different AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAmfForAiotIsNamed.watch : Watch otherAmfForAiotIsNamed where read := amfMessages "other amf for aiot is named"

/-- An answer 307 or 308 may have a RedirectResponse as its body. It may come from an SCP. -/
abbrev aiotRedirectionMayHaveABody : Rule (AmfSent "aiot redirection may have a body") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer", "SCP"]
  applies x := x.repliesAiot && (x.status == 307 || x.status == 308) && (x.byNf || x.sent.sender.kind == .scp)
  demands x := !x.sent.body.isEmpty && fitsType "RedirectResponse" x.json
  respected := { sent := aiotAnswer deliveryOfAiot 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer"), ("content-type", "application/json")]) }
  broken := { sent := aiotAnswer deliveryOfAiot 307 (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotRedirectionMayHaveABody.watch : Watch aiotRedirectionMayHaveABody where read := amfMessages "aiot redirection may have a body"

/-- The body of an answer 307 or 308 of an NF, if there is one, is a RedirectResponse. -/
abbrev bodyOfAnAiotRedirectionHasItsType : Rule (AmfSent "body of an aiot redirection has its type") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := aiotSentElsewhere x && !x.sent.body.isEmpty
  demands x := fitsType "RedirectResponse" x.json
  respected := { sent := aiotAnswer deliveryOfAiot 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]) }
  broken := { sent := aiotAnswer deliveryOfAiot 307 "[]" (headers := [("location", "https://amf2.example.com/namf-aiot/v1/transfer")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfAnAiotRedirectionHasItsType.watch : Watch bodyOfAnAiotRedirectionHasItsType where read := amfMessages "body of an aiot redirection has its type"

/-- An SCP that chooses another AMF instance for a request of this service gives the identity of this instance in the header 3gpp-Sbi-Producer-Id, as 29.500 6.10.3.4 says. -/
abbrev scpNamesTheAmfForAiot : Rule (AmfDeed "scp names the amf for aiot") where
  sources := [⟨"29.518", "6.7.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "gives the identity of the AMF instance that it reselected for Namf_AIoT in 3gpp-Sbi-Producer-Id"
  demands x := x.done
  respected := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected for Namf_AIoT in 3gpp-Sbi-Producer-Id", done := true }
  broken := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected for Namf_AIoT in 3gpp-Sbi-Producer-Id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheAmfForAiot.watch : Watch scpNamesTheAmfForAiot where read := amfDeeds "scp names the amf for aiot"

/-! ## Failures -/

/-- No NG-RAN node is connected to the AMF under the identity of the request. -/
def ranNodeUnconnected : String := "there is no NG-RAN connection between the AMF and the NG-RAN node of ranNodeId"
/-- The codes that the tables list beside 204: those of a redirection for both operations, and 504 for the delivery. -/
def isListedForAiot {a : String} (x : AmfSent a) : Bool := x.status == 307 || x.status == 308 || (x.status == 504 && x.ofAiot deliveryOfAiot)

/-- An answer of this service that is no success has a status code of the table of its operation, 307, 308, or 504 for a delivery, or an error code that 29.500 makes mandatory for a POST. -/
abbrev aiotFailureHasAListedCode : Rule (AmfSent "aiot failure has a listed code") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.repliesAiot && x.byNf && 300 ≤ x.status
  demands x := isListedForAiot x || (400 ≤ x.status && supportOf x.status "POST" == some .mandatory)
  respected := { sent := aiotAnswer deliveryOfAiot 504 }
  broken := { sent := aiotAnswer deliveryOfAiot 409 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotFailureHasAListedCode.watch : Watch aiotFailureHasAListedCode where read := amfMessages "aiot failure has a listed code"

/-- The AMF and its consumers support, for the POST of both operations, the HTTP error codes that 29.500 makes mandatory for a POST. `about`: the code. -/
abbrev mandatoryAiotErrorCodesApply : Rule (AmfDeed "mandatory aiot error codes apply") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩, ⟨"29.518", "6.7.5.2.3"⟩, ⟨"29.518", "6.7.7.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports an error code for Namf_AIoT" && statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 "POST" == some .mandatory
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports an error code for Namf_AIoT", about := "404", done := true }
  broken := { nfType := "AMF", deed := "supports an error code for Namf_AIoT", about := "404", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryAiotErrorCodesApply.watch : Watch mandatoryAiotErrorCodesApply where read := amfDeeds "mandatory aiot error codes apply"

/-- They support the protocol and application errors of 29.500 table 5.2.7.2-1 whose status code is mandatory for a POST. `about`: the error. -/
abbrev commonAiotErrorsAreSupported : Rule (AmfDeed "common aiot errors are supported") where
  sources := [⟨"29.518", "6.7.7.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a common error for Namf_AIoT" && serverCauses.any fun r => r.cause == x.about && r.codes.any fun c => supportOf c "POST" == some .mandatory
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a common error for Namf_AIoT", about := "SYSTEM_FAILURE", done := true }
  broken := { nfType := "AMF", deed := "supports a common error for Namf_AIoT", about := "SYSTEM_FAILURE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonAiotErrorsAreSupported.watch : Watch commonAiotErrorsAreSupported where read := amfDeeds "common aiot errors are supported"

/-- A delivery for an NG-RAN node to which the AMF has no connection is answered 504, unless the AMF sends the request elsewhere. -/
abbrev missingRanConnectionHasItsCode : Rule (AmfSent "missing ran connection has its code") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.repliesAiot && x.ofAiot deliveryOfAiot && x.byAmf && x.is ranNodeUnconnected && !(x.status == 307 || x.status == 308)
  demands x := x.status == 504
  respected := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":\"TARGET_NF_NOT_REACHABLE\"}", told := [(ranNodeUnconnected, true)] }
  broken := { sent := aiotAnswer deliveryOfAiot 204, told := [(ranNodeUnconnected, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingRanConnectionHasItsCode.watch : Watch missingRanConnectionHasItsCode where read := amfMessages "missing ran connection has its code"

/-- The answer 504 to such a delivery has TARGET_NF_NOT_REACHABLE as its `cause`. -/
abbrev missingRanConnectionHasItsCause : Rule (AmfSent "missing ran connection has its cause") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.repliesAiot && x.ofAiot deliveryOfAiot && x.byAmf && x.is ranNodeUnconnected && x.status == 504
  demands x := textAt x.json "cause" == some "TARGET_NF_NOT_REACHABLE"
  respected := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":\"TARGET_NF_NOT_REACHABLE\"}", told := [(ranNodeUnconnected, true)] }
  broken := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":\"TIMED_OUT_REQUEST\"}", told := [(ranNodeUnconnected, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingRanConnectionHasItsCause.watch : Watch missingRanConnectionHasItsCause where read := amfMessages "missing ran connection has its cause"

/-- The body of an error answer of this service, if there is one, is a ProblemDetails. -/
abbrev aiotErrorsHaveTheirType : Rule (AmfSent "aiot errors have their type") where
  sources := [⟨"29.518", "6.7.2.2.2"⟩, ⟨"29.518", "6.7.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.repliesAiot && x.byNf && 400 ≤ x.status && !x.sent.body.isEmpty
  demands x := fitsType "ProblemDetails" x.json
  respected := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":\"TARGET_NF_NOT_REACHABLE\"}" }
  broken := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotErrorsHaveTheirType.watch : Watch aiotErrorsHaveTheirType where read := amfMessages "aiot errors have their type"

/-- The answer 504 to a delivery may have a ProblemDetails as its body. -/
abbrev aiotErrorMayHaveABody : Rule (AmfSent "aiot error may have a body") where
  sources := [⟨"29.518", "6.7.4.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.repliesAiot && x.ofAiot deliveryOfAiot && x.byAmf && x.status == 504
  demands x := !x.sent.body.isEmpty && fitsType "ProblemDetails" x.json
  respected := { sent := aiotAnswer deliveryOfAiot 504 "{\"cause\":\"TARGET_NF_NOT_REACHABLE\"}" }
  broken := { sent := aiotAnswer deliveryOfAiot 504 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotErrorMayHaveABody.watch : Watch aiotErrorMayHaveABody where read := amfMessages "aiot error may have a body"

end FiveG.Amf
