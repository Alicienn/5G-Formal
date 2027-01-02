import FiveG.Amf.ProceduresServices
import FiveG.Amf.ExposureServices

/-! The service of the AMF for the ambient Internet of Things, Namf_AIoT (29.518 6.7), as `FiveG/Amf/Node.lean` needs it: its data types, its two operations with their bodies, and the NGAP elements that its messages carry. The operations have the names of `ambientProcedures`, whose rules on 29.518 5.8 stand in `ProceduresMulticastAiot.lean`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (NrfTurn rootJson)
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook)

/-! ## Tables -/

/-- The consumer and the AMF have to agree on features for what follows. -/
def negotiationNeeded : String := "feature negotiation is required"

/-- A kind of AIoT message: its name in AiotMessageType, as the OpenAPI file spells it; whether the AIOTF or the NG-RAN is its source; what it is; its NGAP element with the clause of 38.413 and the NGAP message of this element; and the number of the NGAP procedure of this message.
From: 29.518 6.7.6.3.3, 29.518 6.7.6.5.2, 38.413 9.4.7 -/
structure AiotMessageKind where
  value : String
  fromAiotf : Bool
  says : String
  element : String
  clause : String
  message : String
  procedureCode : Nat
deriving DecidableEq
def aiotMessageKinds : List AiotMessageKind := [
  ⟨"INVENTORY_REQUEST", true, "the message asks for an inventory", "Inventory Request Transfer", "9.3.6.1", "INVENTORY REQUEST", 82⟩,
  ⟨"INVENTORY_REPONSE", false, "the message answers the request for an inventory", "Inventory Response Transfer", "9.3.6.2", "INVENTORY RESPONSE", 82⟩,
  ⟨"INVENTORY_FAILURE", false, "the message says that an inventory failed", "Inventory Failure Transfer", "9.3.6.3", "INVENTORY FAILURE", 82⟩,
  ⟨"INVENTORY_REPORT", false, "the message reports on an inventory", "Inventory Report Transfer", "9.3.6.4", "INVENTORY REPORT", 83⟩,
  ⟨"COMMAND_REQUEST", true, "the message asks for a command", "Command Request Transfer", "9.3.6.5", "COMMAND REQUEST", 84⟩,
  ⟨"COMMAND_RESPONSE", false, "the message answers the request for a command", "Command Response Transfer", "9.3.6.6", "COMMAND RESPONSE", 84⟩,
  ⟨"COMMAND_FAILURE", false, "the message says that a command failed", "Command Failure Transfer", "9.3.6.7", "COMMAND FAILURE", 84⟩,
  ⟨"AIOT_SESSION_RELEASE_COMMAND", true, "the message orders the release of a session", "AIOT Session Release Command Transfer", "9.3.6.8", "AIOT SESSION RELEASE COMMAND", 85⟩,
  ⟨"AIOT_SESSION_RELEASE_COMPLETE", false, "the message says that the release of a session is complete", "AIOT Session Release Complete Transfer", "9.3.6.9", "AIOT SESSION RELEASE COMPLETE", 85⟩,
  ⟨"AIOT_SESSION_RELEASE_REQUEST", false, "the message asks for the release of a session", "AIOT Session Release Request Transfer", "9.3.6.10", "AIOT SESSION RELEASE REQUEST", 86⟩]
def kindOfAiot (value : String) : Option AiotMessageKind := aiotMessageKinds.find? (·.value == value)

def aiotEnumerations : List CommonEnumeration := [⟨"AiotMessageType", "6.7.6.3.3", aiotMessageKinds.map fun k => (k.value, k.says)⟩]
def aiotObjects : List CommonType := [
  ⟨"AiotMessageReq", "6.7.6.2.2", [
    need "ranNodeId" (one "GlobalRanNodeId") "the NG-RAN node to which the AIoT message goes", need "aiotMessage" (one "AiotMessage") "the AIoT message for the NG-RAN node", need "aiotMessageType" (one "AiotMessageType") "the NGAP message type of the AIOTF",
    need "notifUri" (one "Uri") "where the notifications about it go", free "ranAiotDeviceNgapId" (one "Uinteger") "the RAN A-IoT Device NGAP ID", need "aiotfId" (one "NfInstanceId") "the identity of the AIOTF",
    need "correlationId" (one "Uint16") "the Correlation Identifier that the AIOTF generated",
    { cond "suppFeat" (one "SupportedFeatures") "the features of this service that the sender supports" [[negotiationNeeded]] with barred := [(negotiationNeeded, false)] }], []⟩,
  ⟨"AiotInfoNotification", "6.7.6.2.3", [need "aiotMessage" (one "AiotMessage") "the AIoT message that the NG-RAN sent", need "aiotMessageType" (one "AiotMessageType") "the NGAP message type of the AIoT message that the NG-RAN sent"], []⟩,
  ⟨"AiotMessage", "6.7.6.2.4", [need "ngapMessageType" (one "Uinteger") "the procedure code of the NGAP message", need "aiotNgapData" (one "RefToBinaryData") "the binary part with the N2 information"], []⟩]
def aiotBook : TypeBook := { enumerations := aiotEnumerations, objects := aiotObjects }
/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : aiotBook.mentioned.all (fun t => aiotBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : aiotBook.names.eraseDups.length = aiotBook.names.length := by decide +kernel

/-! ## The service -/

def deliveryOfAiot : String := "AIoT MessageDelivery"
def notificationOfAiot : String := "AIoT Notify"
/-- The service with its data types. A success has no body. -/
def aiotService : AmfService := { api := "namf-aiot", callbackApi := "Namf_AIoT", rows := ambientProcedures.rows, book := aiotBook, bodies := [⟨deliveryOfAiot, 0, [one "AiotMessageReq"], false⟩, ⟨notificationOfAiot, 0, [one "AiotInfoNotification"], false⟩] }
/-- The values of the types of the service in the messages that the nodes send. -/
def aiotValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInMessagesOf aiotService aspect es

namespace AmfSent
/-- The operation of Namf_AIoT for which the request is, or the request that is answered: what its client means, otherwise what the request itself shows. -/
def aiotOp {a : String} (x : AmfSent a) : Option String := match x.intent with
  | some o => if aiotService.rows.any (·.op == o) then some o else none
  | none => aiotService.opOf x.request x.sent.asked
def ofAiot {a : String} (x : AmfSent a) (op : String) : Bool := x.aiotOp == some op
/-- It asks for this operation. -/
def asksAiot {a : String} (x : AmfSent a) (op : String) : Bool := x.isRequest && x.ofAiot op
/-- It answers one of the two operations. -/
def repliesAiot {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.aiotOp.isSome
/-- The kind of AIoT message that the JSON value names. -/
def aiotKind {a : String} (x : AmfSent a) : Option AiotMessageKind := kindOfAiot (textIn x.json "aiotMessageType")
end AmfSent

/-! ## Examples -/

def anAiotf : SbiNode := { aConsumer with nfType := "AIOTF" }
def aNodeIdentity : String := "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}"
def anAiotMessage (code : Nat) : String := "{\"ngapMessageType\":" ++ toString code ++ ",\"aiotNgapData\":{\"contentId\":\"n2\"}}"
/-- The JSON value of a request for a delivery; `more`: further attributes, each with a comma before it. -/
def aDelivery (type : String := "INVENTORY_REQUEST") (code : Nat := 82) (more : String := "") : String :=
  "{\"ranNodeId\":" ++ aNodeIdentity ++ ",\"aiotMessage\":" ++ anAiotMessage code ++ ",\"aiotMessageType\":\"" ++ type ++ "\",\"notifUri\":\"https://smf1.example.com/notify/7\",\"aiotfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14a02\",\"correlationId\":7" ++ more ++ "}"
def aReport (type : String := "INVENTORY_REPORT") (code : Nat := 83) : String := "{\"aiotMessage\":" ++ anAiotMessage code ++ ",\"aiotMessageType\":\"" ++ type ++ "\"}"
/-- A multipart body with this JSON value and one binary part, whose headers are `binary`. -/
def inTwoParts (json : String) (binary : String := "Content-Type: application/vnd.3gpp.ngap\r\nContent-Id: n2") : String := "--b\r\nContent-Type: application/json\r\n\r\n" ++ json ++ "\r\n--b\r\n" ++ binary ++ "\r\n\r\n0\r\n--b--"
def asMultipart : List (String × String) := [("content-type", "multipart/related; boundary=b; type=\"application/json\"")]
def aiotAsk (op : String) (body : String) (headers : List (String × String) := asMultipart) (facts : List SbiFact := []) : SbiSent :=
  let y := aiotService.askFor op [] body headers facts
  if op == notificationOfAiot then { y with next := some anAiotf } else { y with sender := anAiotf }
def aiotAnswer (op : String) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) : SbiSent :=
  let y := aiotService.answerFor op [] status body headers facts ""
  if op == notificationOfAiot then { y with sender := anAiotf } else { y with next := some anAiotf }
/-- The exchange of a delivery, on which a notification rests. -/
def aiotTurn (json : String := aDelivery) : NrfTurn := ⟨(aiotAsk deliveryOfAiot (inTwoParts json)).request, some (amfResponse 204 "" [])⟩

/-- Each operation is read back from an example of its request. -/
example : ({ sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery) } : AmfSent "").ofAiot deliveryOfAiot = true := by decide +kernel
example : ({ sent := aiotAsk notificationOfAiot (inTwoParts aReport) } : AmfSent "").ofAiot notificationOfAiot = true := by decide +kernel
/-- The examples have the types of their tables. -/
example : aiotBook.fitsType "AiotMessageReq" (readJson aDelivery) && aiotBook.fitsType "AiotInfoNotification" (readJson aReport) = true := by decide +kernel

end FiveG.Amf
