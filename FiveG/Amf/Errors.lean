import FiveG.Amf.Communication
import FiveG.Sbi.Statuses

/-! How a request of the communication service of the AMF fails: the status codes of each operation, the application errors with their reasons, and the bodies of the errors (29.518 6.1.3, 6.1.5, 6.1.7). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## Status codes -/

/-- The codes beside those of success that the table of an operation lists. -/
def CommOp.otherCodes : CommOp → List Nat
  | .createContext | .relocateContext | .subscribeStatus | .replaceStatus | .subscribeNonUe | .notifyN1 => [307, 308, 403]
  | .releaseContext | .cancelRelocation | .transferContext | .updateRegistration => [307, 308, 403, 404] | .assignEbi => [307, 308, 403, 409]
  | .transferMessage => [307, 308, 403, 404, 409, 504] | .unsubscribeMessages | .unsubscribeStatus | .unsubscribeNonUe | .notifyStatus => [307, 308, 404]
  | .transferNonUe => [307, 308, 400, 403, 404, 500, 503] | .subscribeMessages | .notifyNonUe | .notifyN2 | .notifyFailure => [307, 308]

/-- An answer that is no success has a status code that the table of its operation lists (`otherCodes`), or an error code that 29.500 makes mandatory for the method. -/
abbrev commFailureHasAListedCode : Rule (AmfSent "comm failure has a listed code") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && 300 ≤ x.status
  demands x := x.op.any fun o => o.otherCodes.contains x.status || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory)
  respected := { sent := commAnswer .assignEbi 409 "{\"error\":{\"cause\":\"TEMPORARY_REJECT_REGISTRATION_ONGOING\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := commAnswer .releaseContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commFailureHasAListedCode.watch : Watch commFailureHasAListedCode where read := amfMessages "comm failure has a listed code"

/-- The AMF and its consumers support, for the methods of this service, the HTTP error codes that 29.500 makes mandatory for them, with a ProblemDetails object in the body. `about`: the code; `known`: the method. -/
abbrev mandatoryCommErrorCodesApply : Rule (AmfDeed "mandatory comm error codes apply") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && ["supports an error code", "sends problem details with an error code"].contains x.deed && (x.knows "method").any fun m => ["POST", "PUT", "DELETE"].contains m && statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 m == some .mandatory
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports an error code", about := "404", known := [("method", "PUT")], done := true }
  broken := { nfType := "AMF", deed := "sends problem details with an error code", about := "404", known := [("method", "DELETE")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryCommErrorCodesApply.watch : Watch mandatoryCommErrorCodesApply where read := amfDeeds "mandatory comm error codes apply"

/-! ## Application errors -/

/-- A reason for which a request is rejected, with the operations concerned, the status code, the application error, if there is one, and whether the text asks to give this error or only allows it.
From: 29.518 6.1.7.3
Differs: FiveG.SmPolicy.PolicyFailure, whose operations are those of the session policies and which has a feature -/
structure CommFailure where
  reason : String
  ops : List CommOp
  status : Nat
  cause : String
  causeDue : Bool := false
/-- The errors on the context of a UE. -/
def contextFailures : List CommFailure := [
  ⟨"the creation or the relocation of the UE context in the target AMF failed in a handover, and so does the handover", [.createContext, .relocateContext], 403, "HANDOVER_FAILURE", false⟩,
  ⟨"the SUPI or the PEI in the message is unknown", [.releaseContext, .cancelRelocation], 403, "SUPI_OR_PEI_UNKNOWN", false⟩, ⟨"the AMF has no such UE context to release", [.releaseContext, .cancelRelocation], 404, "CONTEXT_NOT_FOUND", false⟩,
  ⟨"the integrity check of the complete registration message failed at the source AMF", [.transferContext], 403, "INTEGRITY_CHECK_FAIL", true⟩, ⟨"the AMF does not have the UE context", [.transferContext, .updateRegistration], 404, "CONTEXT_NOT_FOUND", true⟩,
  ⟨"the AMF understands the request but cannot fulfil it", [.transferContext, .updateRegistration], 403, "", false⟩,
  ⟨"no EPS bearer identity can be assigned: the UE has the greatest number of them already", [.assignEbi], 403, "EBI_EXHAUSTED", true⟩, ⟨"no EPS bearer identity can be assigned: a local policy of the AMF rejects it", [.assignEbi], 403, "EBI_REJECTED_LOCAL_POLICY", true⟩,
  ⟨"no EPS bearer identity can be assigned: the serving PLMN has no interworking with EPS over N26", [.assignEbi], 403, "EBI_REJECTED_NO_N26", true⟩,
  ⟨"the AMF rejects the assignment because of a registration procedure that is going on", [.assignEbi], 409, "TEMPORARY_REJECT_REGISTRATION_ONGOING", true⟩, ⟨"the AMF rejects the assignment because of an N2 or Xn handover that is going on", [.assignEbi], 409, "TEMPORARY_REJECT_HANDOVER_ONGOING", true⟩]
/-- The errors on the N1 and N2 messages of a UE. -/
def messageFailures : List CommFailure := [
  ⟨"the UE is in a non-allowed area, and the request belongs to no regulatory prioritized service", [.transferMessage], 403, "UE_IN_NON_ALLOWED_AREA", false⟩, ⟨"the UE does not support LPP in N1 mode", [.transferMessage], 403, "UE_WITHOUT_N1_LPP_SUPPORT", false⟩,
  ⟨"the SM context has to be relocated to another SMF, as for the insertion, change or removal of an I-SMF or V-SMF", [.transferMessage], 403, "SM_CONTEXT_RELOCATION_REQUIRED", false⟩,
  ⟨"the request starts a positioning procedure towards a PRU, and the UE is no valid PRU", [.transferMessage], 403, "INVALID_PRU", false⟩,
  ⟨"the AMF finds that the request comes from the SMF with the old SM context, while another SMF has the active one for the same PDU session identity", [.transferMessage], 403, "INVALID_SM_CONTEXT", true⟩,
  ⟨"the UE of the request is not found", [.transferMessage], 404, "CONTEXT_NOT_FOUND", true⟩, ⟨"a paging with a higher or the same priority is going on", [.transferMessage], 409, "HIGHER_PRIORITY_REQUEST_ONGOING", true⟩,
  ⟨"the AMF rejects the transfer because of a registration procedure that is going on", [.transferMessage], 409, "TEMPORARY_REJECT_REGISTRATION_ONGOING", true⟩,
  ⟨"the AMF rejects the transfer because of an Xn or N2 handover, or one from 5GS to EPS, that is going on", [.transferMessage], 409, "TEMPORARY_REJECT_HANDOVER_ONGOING", true⟩,
  ⟨"the request has a PDU Session Resource Setup Request Transfer, and the AMF rejects it because of a service request that is going on for the same PDU session", [.transferMessage], 409, "TEMPORARY_REJECT_SR_ONGOING", true⟩,
  ⟨"the request modifies or releases N2 resources of a PDU session, and the UE is idle for its access network type", [.transferMessage], 409, "UE_IN_CM_IDLE_STATE", true⟩,
  ⟨"the RAT type is NB-IoT, and two PDU sessions of the UE have active user plane resources already", [.transferMessage], 409, "MAX_ACTIVE_SESSIONS_EXCEEDED", true⟩, ⟨"the paging restrictions of the UE do not let the request cause a paging", [.transferMessage], 409, "REJECTION_DUE_TO_PAGING_RESTRICTION", true⟩,
  ⟨"the request is to send a message of the class UPP-CM, and a UE that supports only one such connection has one with another LMF", [.transferMessage], 409, "MAX_LCS_UPP_CONN_REACHED", true⟩,
  ⟨"the UE is not reachable for paging", [.transferMessage], 504, "UE_NOT_REACHABLE", true⟩, ⟨"the UE does not respond to an earlier paging", [.transferMessage], 504, "UE_NOT_RESPONDING", true⟩]
/-- The errors on subscriptions, on N2 information of no UE and on notifications, and the one without a stated reason. -/
def otherFailures : List CommFailure := [
  ⟨"the request is rejected for a reason that is not specified", [.releaseContext, .cancelRelocation, .transferMessage, .subscribeStatus, .transferNonUe], 403, "UNSPECIFIED", false⟩, ⟨"the update of the subscription fails", [.replaceStatus], 403, "", false⟩,
  ⟨"the AMF does not find the context for the N2 information", [.transferNonUe], 404, "CONTEXT_NOT_FOUND", false⟩, ⟨"the AMF does not find the subscription", [.unsubscribeMessages, .unsubscribeStatus, .unsubscribeNonUe], 404, "SUBSCRIPTION_NOT_FOUND", true⟩,
  ⟨"the consumer is not authorized to subscribe to N2 information that belongs to no UE", [.subscribeNonUe], 403, "", false⟩, ⟨"the consumer does not find the context of the notification", [.notifyStatus], 404, "CONTEXT_NOT_FOUND", true⟩,
  ⟨"the consumer does not accept to process the N1 message", [.notifyN1], 403, "", false⟩]
def commFailures : List CommFailure := contextFailures ++ messageFailures ++ otherFailures
/-- The application error that an answer gives: in `cause`, or in `cause` of `error` for an error type of this service. -/
def commErrorGiven {a : String} (x : AmfSent a) : Option String := (if x.json.has "error" then (x.json.values "error").head? else some x.json).bind (textAt · "cause")
/-- The rows of the reasons that the answering node knows to hold, for its operation. -/
def commFailuresOf {a : String} (x : AmfSent a) : List CommFailure := commFailures.filter fun f => x.opIn f.ops && x.is f.reason
/-- It answers a request that is rejected for a reason of the tables, and does not send its client elsewhere. -/
def commFailsForAReason {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && !(commFailuresOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- A request that is rejected for a reason of the tables is answered with the status code of this reason (`commFailures`): 403, 404, 409 or 504; for several reasons, with the code of one of them. -/
abbrev commReasonHasItsCode : Rule (AmfSent "comm reason has its code") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩,
    ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commFailsForAReason x
  demands x := (commFailuresOf x).any fun f => f.status == x.status
  respected := { sent := commAnswer .unsubscribeStatus 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}", told := [("the AMF does not find the subscription", true)] }
  broken := { sent := commAnswer .unsubscribeStatus 400, told := [("the AMF does not find the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commReasonHasItsCode.watch : Watch commReasonHasItsCode where read := amfMessages "comm reason has its code"

/-- The answer has the application error of its reason where the text asks for it (`causeDue` in `commFailures`): for the assignment of EPS bearer identities; for a failed integrity check; when the context of the UE to transfer or to update, the UE of a message, the subscription to end or the context of a status notification is not found; for a transfer of messages that is rejected with 409 or 504; and for an SMF with an old SM context. -/
abbrev commCauseIsGiven : Rule (AmfSent "comm cause is given") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩,
    ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commFailsForAReason x && (commFailuresOf x).all (·.causeDue)
  demands x := (commFailuresOf x).any fun f => x.status == f.status && commErrorGiven x == some f.cause
  respected := { sent := commAnswer .assignEbi 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"}}" (headers := [("content-type", "application/json")]), told := [("no EPS bearer identity can be assigned: the UE has the greatest number of them already", true)] }
  broken := { sent := commAnswer .unsubscribeStatus 404, told := [("the AMF does not find the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commCauseIsGiven.watch : Watch commCauseIsGiven where read := amfMessages "comm cause is given"

/-- For the other reasons with an application error, the answer may give this error as its cause; it may leave it out. -/
abbrev commCauseMayBeGiven : Rule (AmfSent "comm cause may be given") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩,
    ⟨"29.518", "6.1.7.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := commFailsForAReason x && (commFailuresOf x).any fun f => !f.causeDue && f.cause != ""
  demands x := (commFailuresOf x).any fun f => !f.causeDue && x.status == f.status && commErrorGiven x == some f.cause
  respected := { sent := commAnswer .releaseContext 403 "{\"cause\":\"SUPI_OR_PEI_UNKNOWN\"}", told := [("the SUPI or the PEI in the message is unknown", true)] }
  broken := { sent := commAnswer .releaseContext 403, told := [("the SUPI or the PEI in the message is unknown", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commCauseMayBeGiven.watch : Watch commCauseMayBeGiven where read := amfMessages "comm cause may be given"

/-- The rows with this error for the operation of the answer. -/
def rowsOfError {a : String} (x : AmfSent a) : List CommFailure := commFailures.filter fun f => x.opIn f.ops && f.cause != "" && commErrorGiven x == some f.cause

/-- An application error of the table stands in an answer with its status code, and only when its reason holds (`commFailures`). -/
abbrev commErrorMeansWhatItSays : Rule (AmfSent "comm error means what it says") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩,
    ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && !(rowsOfError x).isEmpty
  demands x := (rowsOfError x).any fun f => x.status == f.status && !x.isNot f.reason
  respected := { sent := commAnswer .transferContext 403 "{\"cause\":\"INTEGRITY_CHECK_FAIL\"}" }
  broken := { sent := commAnswer .transferContext 403 "{\"cause\":\"INTEGRITY_CHECK_FAIL\"}", told := [("the integrity check of the complete registration message failed at the source AMF", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commErrorMeansWhatItSays.watch : Watch commErrorMeansWhatItSays where read := amfMessages "comm error means what it says"

/-- To a request for EPS bearer identities during an Xn or N2 handover, the AMF may answer 409 with TEMPORARY_REJECT_HANDOVER_ONGOING. -/
abbrev ongoingHandoverMayRejectTheAssignment : Rule (AmfSent "ongoing handover may reject the assignment") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.answersTo [.assignEbi] && x.byAmf && x.is "an Xn or N2 handover of the UE is going on"
  demands x := x.status == 409 && commErrorGiven x == some "TEMPORARY_REJECT_HANDOVER_ONGOING"
  respected := { sent := commAnswer .assignEbi 409 "{\"error\":{\"cause\":\"TEMPORARY_REJECT_HANDOVER_ONGOING\"}}" (headers := [("content-type", "application/json")]), told := [("an Xn or N2 handover of the UE is going on", true)] }
  broken := { sent := commAnswer .assignEbi 200 "{}", told := [("an Xn or N2 handover of the UE is going on", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ongoingHandoverMayRejectTheAssignment.watch : Watch ongoingHandoverMayRejectTheAssignment where read := amfMessages "ongoing handover may reject the assignment"

/-- To such a request during an Xn or N2 handover, the AMF may also assign the identities and answer 200. -/
abbrev assignmentMayGoOnDuringAHandover : Rule (AmfSent "assignment may go on during a handover") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.answersTo [.assignEbi] && x.byAmf && x.is "an Xn or N2 handover of the UE is going on"
  demands x := x.status == 200
  respected := { sent := commAnswer .assignEbi 200 "{}", told := [("an Xn or N2 handover of the UE is going on", true)] }
  broken := { sent := commAnswer .assignEbi 409 "{\"error\":{\"cause\":\"TEMPORARY_REJECT_HANDOVER_ONGOING\"}}" (headers := [("content-type", "application/json")]), told := [("an Xn or N2 handover of the UE is going on", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignmentMayGoOnDuringAHandover.watch : Watch assignmentMayGoOnDuringAHandover where read := amfMessages "assignment may go on during a handover"

/-- An answer may give a common application error of 29.500 table 5.2.7.2-1, with the status code that this table has for it. -/
abbrev commonErrorsMayBeUsedToo : Rule (AmfSent "common errors may be used too") where
  sources := [⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.7.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && x.is "a common application error fits the failure"
  demands x := serverCauses.any fun r => commErrorGiven x == some r.cause && r.codes.contains x.status
  respected := { sent := commAnswer .transferNonUe 503 "{\"error\":{\"cause\":\"NF_CONGESTION\"}}" (headers := [("content-type", "application/json")]), told := [("a common application error fits the failure", true)] }
  broken := { sent := commAnswer .transferNonUe 503 "{}", told := [("a common application error fits the failure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonErrorsMayBeUsedToo.watch : Watch commonErrorsMayBeUsedToo where read := amfMessages "common errors may be used too"

/-! ## Bodies of errors -/

/-- The error type of this service that an operation has beside ProblemDetails. -/
def ownErrorType : CommOp → Option String
  | .createContext => some "UeContextCreateError" | .assignEbi => some "AssignEbiError" | .transferMessage => some "N1N2MessageTransferError" | .transferNonUe => some "N2InformationTransferError" | _ => none
/-- The codes with which the text leaves ProblemDetails to an SCP, or to an SCP and a SEPP.
From: 29.518 6.1.3.2.3.1, 29.518 6.1.3.2.4.3.2, 29.518 6.1.3.5.3.1, 29.518 6.1.3.8.4.2.2 -/
def leftToProxies : List (CommOp × List Nat) := [(.createContext, [403]), (.assignEbi, [403]), (.transferMessage, [504]), (.transferNonUe, [400, 403, 500, 503])]
def isLeftToProxies {a : String} (x : AmfSent a) : Bool := leftToProxies.any fun (o, l) => x.opIn [o] && l.contains x.status

/-- With the codes of `leftToProxies`, the body of an error of the AMF is the error type of the operation, not a ProblemDetails object, which only an SCP or a SEPP returns for an error of its own: 403 to the creation of a context or to the assignment of EPS bearer identities, 504 to a transfer of messages, and 400, 403, 500 and 503 to a transfer of N2 information of no UE. -/
abbrev problemDetailsAreLeftToProxies : Rule (AmfSent "problem details are left to proxies") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !x.isRequest && x.byAmf && isLeftToProxies x && !x.sent.body.isEmpty
  demands x := (x.op.bind ownErrorType).any fun t => commBook.fitsType t x.json
  respected := { sent := commAnswer .assignEbi 403 "{\"error\":{\"cause\":\"EBI_EXHAUSTED\"},\"failureDetails\":{\"pduSessionId\":5,\"failedArpList\":[{\"priorityLevel\":5,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}]}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := commAnswer .assignEbi 403 "{\"cause\":\"EBI_EXHAUSTED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemDetailsAreLeftToProxies.watch : Watch problemDetailsAreLeftToProxies where read := amfMessages "problem details are left to proxies"

/-- In every other error answer of an NF, the body, if there is one, is a ProblemDetails object, or the error type that the service has for the operation: UeContextCreateError, AssignEbiError, N1N2MessageTransferError or N2InformationTransferError. A 409 to the assignment of EPS bearer identities or to a transfer of messages, and a 404 to a transfer of N2 information of no UE, have this error type when they give an error of the tables. -/
abbrev otherCommErrorsHaveTheirType : Rule (AmfSent "other comm errors have their type") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩, ⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.3.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩,
    ⟨"29.518", "6.1.3.3.3.1"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.8.4.2.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩,
    ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.3.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩, ⟨"29.518", "6.1.5.5.3.1"⟩, ⟨"29.518", "6.1.5.6.3.1"⟩, ⟨"29.518", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && 400 ≤ x.status && !isLeftToProxies x && !x.sent.body.isEmpty
  demands x := (x.op.bind ownErrorType).any (fun t => commBook.fitsType t x.json) || ((rowsOfError x).isEmpty || !(x.opIn [.assignEbi, .transferMessage] && x.status == 409 || x.opIn [.transferNonUe] && x.status == 404)) && commBook.fitsType "ProblemDetails" x.json
  respected := { sent := commAnswer .unsubscribeStatus 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  broken := { sent := commAnswer .transferMessage 409 "{\"cause\":\"UE_IN_CM_IDLE_STATE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCommErrorsHaveTheirType.watch : Watch otherCommErrorsHaveTheirType where read := amfMessages "other comm errors have their type"

/-- A consumer that does not accept to process the N1 message of a notification, and answers 403, gives the details in a ProblemDetails object. -/
abbrev refusalOfAnN1MessageHasDetails : Rule (AmfSent "refusal of an n1 message has details") where
  sources := [⟨"29.518", "6.1.5.4.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.answersTo [.notifyN1] && x.byNf && x.status == 403
  demands x := !x.sent.body.isEmpty && commBook.fitsType "ProblemDetails" x.json
  respected := { sent := commAnswer .notifyN1 403 "{\"detail\":\"no session\"}" (asked := "{\"n1MessageContainer\":{}}") }
  broken := { sent := commAnswer .notifyN1 403 (asked := "{\"n1MessageContainer\":{}}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalOfAnN1MessageHasDetails.watch : Watch refusalOfAnN1MessageHasDetails where read := amfMessages "refusal of an n1 message has details"

/-- The answer 403 of the AMF to a consumer that is not authorized to subscribe to N2 information of no UE has a ProblemDetails object. -/
abbrev unauthorizedSubscriptionHasDetails : Rule (AmfSent "unauthorized subscription has details") where
  sources := [⟨"29.518", "6.1.3.9.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.answersTo [.subscribeNonUe] && x.byAmf && x.status == 403 && x.is "the consumer is not authorized to subscribe to N2 information that belongs to no UE"
  demands x := !x.sent.body.isEmpty && commBook.fitsType "ProblemDetails" x.json
  respected := { sent := commAnswer .subscribeNonUe 403 "{\"title\":\"not authorized\"}", told := [("the consumer is not authorized to subscribe to N2 information that belongs to no UE", true)] }
  broken := { sent := commAnswer .subscribeNonUe 403, told := [("the consumer is not authorized to subscribe to N2 information that belongs to no UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSubscriptionHasDetails.watch : Watch unauthorizedSubscriptionHasDetails where read := amfMessages "unauthorized subscription has details"

end FiveG.Amf
