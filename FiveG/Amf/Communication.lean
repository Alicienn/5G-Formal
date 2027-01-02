import FiveG.Amf.Node
import FiveG.Amf.Tables

/-! The communication service of the AMF, Namf_Communication, as `FiveG/Amf/Node.lean` needs it: its operations, with their methods and resources, the types of their bodies, and what a message says of the values in it (29.518 6.1.1, 6.1.3, 6.1.5). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (NrfTurn textAt)
open FiveG.CommonData
open FiveG.SmPolicy (gives)

/-- The operations of Namf_Communication as requests: on the context of a UE, on N1 and N2 messages of a UE and their subscriptions, on the status of the AMF, on N2 messages that belong to no UE, and the notifications.
From: 29.518 6.1.3.1, 29.518 6.1.5.1 -/
inductive CommOp where
  | createContext | releaseContext | assignEbi | transferContext | updateRegistration | relocateContext | cancelRelocation
  | transferMessage | subscribeMessages | unsubscribeMessages
  | subscribeStatus | replaceStatus | unsubscribeStatus
  | transferNonUe | subscribeNonUe | unsubscribeNonUe
  | notifyStatus | notifyNonUe | notifyN1 | notifyN2 | notifyFailure
deriving DecidableEq

/-- The operations with their names, their methods and the paths of their resources (Table 6.1.3.1-1), and the notifications with their names in the header 3gpp-Sbi-Callback. These are the names that 29.500 B lists or builds from the OpenAPI file, and the names of the operations. The notifications of N1 messages and of N2 information about a UE share one of them. -/
def commRows : List (CommOp × AmfRow) := [
  (.createContext, ⟨"CreateUEContext", "PUT", ["ue-contexts", "*"], [], ""⟩), (.releaseContext, ⟨"ReleaseUEContext", "POST", ["ue-contexts", "*", "release"], [], ""⟩), (.assignEbi, ⟨"EBIAssignment", "POST", ["ue-contexts", "*", "assign-ebi"], [], ""⟩),
  (.transferContext, ⟨"UEContextTransfer", "POST", ["ue-contexts", "*", "transfer"], [], ""⟩), (.updateRegistration, ⟨"RegistrationStatusUpdate", "POST", ["ue-contexts", "*", "transfer-update"], [], ""⟩),
  (.relocateContext, ⟨"RelocateUEContext", "POST", ["ue-contexts", "*", "relocate"], [], ""⟩), (.cancelRelocation, ⟨"CancelRelocateUEContext", "POST", ["ue-contexts", "*", "cancel-relocate"], [], ""⟩),
  (.transferMessage, ⟨"N1N2MessageTransfer", "POST", ["ue-contexts", "*", "n1-n2-messages"], [], ""⟩), (.subscribeMessages, ⟨"N1N2MessageSubscribe", "POST", ["ue-contexts", "*", "n1-n2-messages", "subscriptions"], [], ""⟩),
  (.unsubscribeMessages, ⟨"N1N2MessageUnSubscribe", "DELETE", ["ue-contexts", "*", "n1-n2-messages", "subscriptions", "*"], [], ""⟩),
  (.subscribeStatus, ⟨"AMFStatusChangeSubscribe", "POST", ["subscriptions"], [], ""⟩), (.replaceStatus, ⟨"AMFStatusChangeSubscribe, to change a subscription", "PUT", ["subscriptions", "*"], [], ""⟩),
  (.unsubscribeStatus, ⟨"AMFStatusChangeUnSubscribe", "DELETE", ["subscriptions", "*"], [], ""⟩),
  (.transferNonUe, ⟨"NonUeN2MessageTransfer", "POST", ["non-ue-n2-messages", "transfer"], [], ""⟩), (.subscribeNonUe, ⟨"NonUeN2InfoSubscribe", "POST", ["non-ue-n2-messages", "subscriptions"], [], ""⟩),
  (.unsubscribeNonUe, ⟨"NonUeN2InfoUnSubscribe", "DELETE", ["non-ue-n2-messages", "subscriptions", "*"], [], ""⟩),
  (.notifyStatus, ⟨"AMFStatusChangeNotify", "POST", [], ["AMFStatusChangeNotify"], ""⟩), (.notifyNonUe, ⟨"NonUeN2InfoNotify", "POST", [], ["onN2InfoNotify", "NonUeN2InfoNotify"], ""⟩),
  (.notifyN1, ⟨"N1MessageNotify", "POST", [], ["onN1N2MessageNotify", "N1MessageNotify"], "n1MessageContainer"⟩), (.notifyN2, ⟨"N2InfoNotify", "POST", [], ["onN1N2MessageNotify", "N2InfoNotify", "onN2MessageNotify"], "n2NotifySubscriptionId"⟩),
  (.notifyFailure, ⟨"N1N2TransferFailureNotification", "POST", [], ["onN1N2TransferFailure", "N1N2TransferFailureNotification"], ""⟩)]
namespace CommOp
def row (o : CommOp) : AmfRow := ((commRows.find? (·.1 == o)).map (·.2)).getD ⟨"", "", [], [], ""⟩
def name (o : CommOp) : String := o.row.op
def ofName (s : String) : Option CommOp := (commRows.find? (·.2.op == s)).map (·.1)
def all : List CommOp := commRows.map (·.1)
def isNotification (o : CommOp) : Bool := o.row.isNotification
end CommOp
example : CommOp.all.all (fun o => CommOp.ofName o.name == some o) = true := by decide +kernel

/-- The data types of the bodies, for each operation and for the status of the answer, 0 for the request. The data types of errors are those beside ProblemDetails. -/
def commBodies : List AmfBody := [
  (.createContext, 0, ["UeContextCreateData"]), (.createContext, 201, ["UeContextCreatedData"]), (.createContext, 403, ["UeContextCreateError", "ProblemDetails"]), (.releaseContext, 0, ["UEContextRelease"]),
  (.assignEbi, 0, ["AssignEbiData"]), (.assignEbi, 200, ["AssignedEbiData"]), (.assignEbi, 403, ["AssignEbiError", "ProblemDetails"]), (.assignEbi, 409, ["AssignEbiError"]),
  (.transferContext, 0, ["UeContextTransferReqData"]), (.transferContext, 200, ["UeContextTransferRspData"]), (.updateRegistration, 0, ["UeRegStatusUpdateReqData"]), (.updateRegistration, 200, ["UeRegStatusUpdateRspData"]),
  (.relocateContext, 0, ["UeContextRelocateData"]), (.relocateContext, 201, ["UeContextRelocatedData"]), (.cancelRelocation, 0, ["UeContextCancelRelocateData"]),
  (.transferMessage, 0, ["N1N2MessageTransferReqData"]), (.transferMessage, 200, ["N1N2MessageTransferRspData"]), (.transferMessage, 202, ["N1N2MessageTransferRspData"]), (.transferMessage, 409, ["N1N2MessageTransferError"]),
  (.transferMessage, 504, ["N1N2MessageTransferError", "ProblemDetails"]), (.subscribeMessages, 0, ["UeN1N2InfoSubscriptionCreateData"]), (.subscribeMessages, 201, ["UeN1N2InfoSubscriptionCreatedData"]),
  (.subscribeStatus, 0, ["SubscriptionData"]), (.subscribeStatus, 201, ["SubscriptionData"]), (.replaceStatus, 0, ["SubscriptionData"]), (.replaceStatus, 200, ["SubscriptionData"]),
  (.transferNonUe, 0, ["N2InformationTransferReqData"]), (.transferNonUe, 200, ["N2InformationTransferRspData"]), (.transferNonUe, 400, ["N2InformationTransferError", "ProblemDetails"]), (.transferNonUe, 403, ["N2InformationTransferError", "ProblemDetails"]),
  (.transferNonUe, 404, ["N2InformationTransferError"]), (.transferNonUe, 500, ["N2InformationTransferError", "ProblemDetails"]), (.transferNonUe, 503, ["N2InformationTransferError", "ProblemDetails"]),
  (.subscribeNonUe, 0, ["NonUeN2InfoSubscriptionCreateData"]), (.subscribeNonUe, 201, ["NonUeN2InfoSubscriptionCreatedData"]), (.notifyStatus, 0, ["AmfStatusChangeNotification"]), (.notifyNonUe, 0, ["N2InformationNotification"]),
  (.notifyN1, 0, ["N1MessageNotification"]), (.notifyN2, 0, ["N2InformationNotification"]), (.notifyN2, 200, ["N2InfoNotificationRspData"]), (.notifyFailure, 0, ["N1N2MsgTxfrFailureNotification"])].map
  fun ((o, s, l) : CommOp × Nat × List String) => ⟨o.name, s, l.map one, false⟩

/-! ## What a message says of the values in it -/

/-- The text at the end of this way through a JSON value, if there is one. -/
def textUnder (j : Json) : (way : List String) → Option String
  | [] => none
  | [a] => textAt j a
  | a :: r => (j.values a).head?.bind (textUnder · r)
/-- What a message tells of the values in it, besides what its sender says: the classes of the message that it transfers or that its request transferred, and what the request asked for. A circumstance that the message does not settle is not there. -/
def commPlaces (op : String) (status : Nat) (asked own : Json) : List (String × Bool) :=
  let n1 := textUnder own ["n1MessageContainer", "n1MessageClass"]; let n2 := textUnder own ["n2InfoContainer", "n2InformationClass"]
  match CommOp.ofName op, status with
  | some .transferNonUe, 0 => [("it stands in a request to transfer N2 information", true)]
  | some .transferNonUe, _ => ["NRPPa", "PWS", "TSS"].filterMap fun c => (textUnder asked ["n2Information", "n2InformationClass"]).map fun k => (askedClass c, k == c)
  | some .transferMessage, 0 => if n1.isNone && n2.isNone then [] else [(ofClassSm, n1 == some "SM" || n2 == some "SM"), (lppOrLcsMessage, n1 == some "LPP" || n1 == some "LCS"), (nrppaInformation, n2 == some "NRPPa")]
  | some .notifyN1, 0 => match n1 with | some c => [("the N1 message is of the class 5GMM", c == "5GMM"), ("the N1 message is of the class LPP or LCS", c == "LPP" || c == "LCS"), ("the N1 message is of the class LCS", c == "LCS"),
      ("the N1 message is of the class UPP-CM", c == "UPP-CM")] | none => []
  | some .assignEbi, 200 => [("the request asks to release EPS bearer identities", asked.has "releasedEbiList"), ("the request asks to update the priority of an EPS bearer identity", asked.has "modifiedEbiList")]
  | _, _ => []

def commService : AmfService := { api := "namf-comm", callbackApi := "Namf_Communication", rows := commRows.map (·.2), bodies := commBodies, book := commBook, places := commPlaces }
/-- The values of the types of this service in the messages. -/
def commValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInService commService aspect es

/-! ## Questions to a message of this service -/

namespace AmfSent
/-- The operation of the request, or of the request that is answered. -/
def op {a : String} (x : AmfSent a) : Option CommOp := (x.opFrom commService).bind CommOp.ofName
def opIn {a : String} (x : AmfSent a) (l : List CommOp) : Bool := x.op.any l.contains
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : AmfSent a) (l : List CommOp) : Bool := x.isRequest && x.opIn l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : AmfSent a) (l : List CommOp) : Bool := !x.isRequest && x.opIn l
/-- It is a successful answer to one of these operations. -/
def grants {a : String} (x : AmfSent a) (l : List CommOp) : Bool := x.answersTo l && x.succeeds
end AmfSent

/-! ## Examples -/

/-- The identities in the path of an example: the UE, and a subscription where there is one. -/
def CommOp.ids : CommOp → List String
  | .transferContext | .updateRegistration => ["5g-guti-12345010000a1b2c3d4"] | .replaceStatus | .unsubscribeStatus | .unsubscribeNonUe => ["s7"] | .unsubscribeMessages => ["imsi-123450000000001", "s7"] | _ => ["imsi-123450000000001"]
/-- The message that asks for this operation: of the consumer to the AMF, or of the AMF to the consumer for a notification. -/
def commAsk (o : CommOp) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (ids : List String := o.ids) : SbiSent := commService.askFor o.name ids body headers facts
/-- The message that answers the request for this operation. -/
def commAnswer (o : CommOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") : SbiSent := commService.answerFor o.name o.ids status body headers facts asked
/-- An exchange of this operation, on which another one rests. -/
def commTurn (o : CommOp) (body : String) (status : Nat) (answer : String) (headers : List (String × String) := []) : NrfTurn := ⟨(commAsk o body).request, some (amfResponse status answer headers)⟩

/-- Each operation is read back from an example of its request. -/
example : CommOp.all.all (fun o => ({ sent := commAsk o (if o == .notifyN1 then "{\"n1MessageContainer\":{}}" else if o == .notifyN2 then "{\"n2NotifySubscriptionId\":\"s7\"}" else "") } : AmfSent "").op == some o) = true := by decide +kernel

end FiveG.Amf
