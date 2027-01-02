import FiveG.Smf.Service
import FiveG.Amf.Errors
import FiveG.Sbi.Statuses

/-! How a request of the PDU session service of the SMF fails: the status codes of each operation, the application errors with their reasons, the bodies of the errors, and where an error comes from (29.502 6.1.3, 6.1.5, 6.1.7). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Status codes -/

/-- An answer that is no success has a status code that the table of its operation lists (`errorBodies`, `redirectBodies`), or an error code that 29.500 makes mandatory for POST. -/
abbrev sessionFailureHasAListedCode : Rule (AmfSent "session failure has alisted code") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && 300 ≤ x.status
  demands x := (opIn x).any fun o => (bodyOf o x.status).isSome || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory)
  respected := { sent := sessionAnswer .updateVisited 409 "{\"error\":{\"cause\":\"UE_IN_CM_IDLE_STATE\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .releaseContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionFailureHasAListedCode.watch : Watch sessionFailureHasAListedCode where read := amfMessages "session failure has alisted code"

/-- The SMF and its consumers support, for the operations of this service, the HTTP error codes that 29.500 makes mandatory for POST, with a ProblemDetails object in the body where the table of the operation has no other type for the code. `about`: the code; `known`: the operation. -/
abbrev mandatorySessionErrorCodesApply : Rule (AmfDeed "mandatory session error codes apply") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && ["supports an error code", "sends problem details with an error code"].contains x.deed && ((x.knows "operation").any fun o => (SmfOp.ofName o).any fun o => statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 "POST" == some .mandatory && (bodyOf o r.1).isNone)
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports an error code", about := "411", known := [("operation", "Create")], done := true }
  broken := { nfType := "SMF", deed := "sends problem details with an error code", about := "411", known := [("operation", "Create")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatorySessionErrorCodesApply.watch : Watch mandatorySessionErrorCodesApply where read := amfDeeds "mandatory session error codes apply"

/-! ## Application errors -/

/-- A reason for which a request is rejected, with the operations whose tables list its application error, the status code, this error, and whether the table asks to give it or only allows it.
From: 29.502 6.1.3, 29.502 6.1.7.3
Differs: FiveG.Amf.CommFailure, whose operations are those of the communication service -/
structure SessionFailure where
  reason : String
  ops : List SmfOp
  status : Nat
  cause : String
  causeDue : Bool := true

/-- The refusals for lack of a subscription or of support. -/
def sessionSubscriptionFailures : List SessionFailure := [
  ⟨"the subscriber has no subscription for the slice", [.createContext, .createSession], 403, "SNSSAI_DENIED", true⟩,
  ⟨"the subscriber has no subscription for the DNN", [.createContext, .createSession], 403, "DNN_DENIED", true⟩,
  ⟨"the subscriber has no subscription for the type of PDU session", [.createContext, .createSession], 403, "PDUTYPE_DENIED", true⟩,
  ⟨"the subscriber has no subscription for the SSC mode", [.createContext, .createSession], 403, "SSC_DENIED", true⟩,
  ⟨"the subscriber lacks a subscription that the request needs, and no other application error names it", [.createContext, .updateContext, .createSession, .updateSession], 403, "SUBSCRIPTION_DENIED", true⟩,
  ⟨"the SMF does not support the DNN", [.createContext, .createSession], 403, "DNN_NOT_SUPPORTED", true⟩,
  ⟨"the SMF does not support the type of PDU session for the data network of the DNN", [.createContext, .createSession], 403, "PDUTYPE_NOT_SUPPORTED", true⟩,
  ⟨"the SMF does not support the SSC mode for the data network of the DNN", [.createContext, .createSession], 403, "SSC_NOT_SUPPORTED", true⟩,
  ⟨"the function asked for is not supported for a PDU session with an I-SMF or a V-SMF", [.createContext, .createSession], 403, "NOT_SUPPORTED_WITH_ISMF", true⟩,
  ⟨"the next NF, such as the H-SMF, the SMF, the old I-SMF or the old V-SMF, does not authorize the SMF to use its service", [.createContext], 403, "SERVICE_NOT_AUTHORIZED_BY_NEXT_HOP", true⟩,
  ⟨"the PCF reported that the UE exceeds its maximum bit rate for the slice", [.createContext, .createSession], 403, "EXCEEDED_UE_SLICE_DATA_RATE", true⟩,
  ⟨"the PCF reported that the maximum bit rate of the slice is exceeded", [.createContext, .createSession], 403, "EXCEEDED_SLICE_DATA_RATE", true⟩]

/-- The refusals for what is in the SM information, for the place and the state of the UE, and for mobility. -/
def sessionStateFailures : List SessionFailure := [
  ⟨"the N1 SM information of the request has an error that no other application error names, or operator determined barring rejects the PDU session", [.createContext, .updateContext, .createSession, .updateSession, .updateVisited], 403, "N1_SM_ERROR", true⟩,
  ⟨"the N2 SM information of the request has an error that no other application error names", [.createContext, .updateContext], 403, "N2_SM_ERROR", true⟩,
  ⟨"the V-SMF in a local breakout cannot process a part of the N1 SM information that needs home routed roaming", [.createContext], 403, "HOME_ROUTED_ROAMING_REQUIRED", true⟩,
  ⟨"the PDU session is for a local area data network, and the UE is outside of its service area", [.createContext, .updateContext], 403, "OUT_OF_LADN_SERVICE_AREA", true⟩,
  ⟨"the UE can be reached for regulatory prioritized services only, and the PDU session to activate is for no such service", [.updateContext], 403, "PRIORITIZED_SERVICES_ONLY", true⟩,
  ⟨"the SMF decided to change the anchor of the PDU session", [.updateContext, .updateSession], 403, "PDU_SESSION_ANCHOR_CHANGE", true⟩,
  ⟨"the target MME is not capable of supporting the PDU session", [.retrieveContext], 403, "TARGET_MME_CAPABILITY", true⟩,
  ⟨"the EPS bearer identity of the default bearer is among those that are not to be transferred to EPS", [.retrieveContext], 403, "DEFAULT_EBI_NOT_TRANSFERRED", true⟩,
  ⟨"the PDU session does not keep its continuity from EPS to 5GS", [.createContext, .createSession], 403, "NO_EPS_5GS_CONTINUITY", true⟩,
  ⟨"the UE reported in epsBearerCtxStatus that the default EPS bearer of the PDU session is inactive, in a mobility from EPS", [.createContext], 403, "DEFAULT_EPS_BEARER_INACTIVE", true⟩,
  ⟨"no EPS bearer context of the request has an F-TEID for the forwarding of downlink data", [.updateContext], 403, "NO_DATA_FORWARDING", true⟩,
  ⟨"user plane integrity protection is required, and a local policy of the SMF does not accept the integrity protected maximum data rate of the UE", [.createContext, .createSession, .updateSession], 403, "INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE", true⟩,
  ⟨"the NSACF returned an error for the slice, so that the PDU session cannot go from non-3GPP to 3GPP access", [.updateContext, .updateSession], 403, "S_NSSAI_UNAVAILABLE_DUE_TO_NSAC", true⟩]

/-- The refusals of a V-SMF or an I-SMF. -/
def visitedFailures : List SessionFailure := [
  ⟨"the UE cannot be paged for the time being", [.updateVisited], 403, "UNABLE_TO_PAGE_UE", true⟩,
  ⟨"the UE did not respond to what the network started, such as a paging", [.updateVisited], 403, "UE_NOT_RESPONDING", true⟩,
  ⟨"the UE rejects the request", [.updateVisited], 403, "REJECTED_BY_UE", true⟩,
  ⟨"the policy of the operator of the VPLMN rejects the request", [.updateVisited], 403, "REJECTED_DUE_VPLMN_POLICY", true⟩,
  ⟨"a mobility procedure is going on", [.updateVisited], 403, "HO_TAU_IN_PROGRESS", true⟩,
  ⟨"no EPS bearer identity can be assigned: the UE has the greatest number of them already", [.updateVisited], 403, "EBI_EXHAUSTED", true⟩,
  ⟨"no EPS bearer identity can be assigned: a local policy of the serving PLMN rejects it", [.updateVisited], 403, "EBI_REJECTED_LOCAL_POLICY", true⟩,
  ⟨"no EPS bearer identity can be assigned: the serving PLMN has no interworking with EPS over N26", [.updateVisited], 403, "EBI_REJECTED_NO_N26", true⟩,
  ⟨"a procedure for a session of higher priority is going on", [.updateVisited], 409, "HIGHER_PRIORITY_REQUEST_ONGOING", false⟩,
  ⟨"the PDU session is on non-3GPP access, where the UE is idle", [.updateVisited], 409, "UE_IN_CM_IDLE_STATE", false⟩]

/-- The failures of the SMF, of the network and of its peers. -/
def sessionNetworkFailures : List SessionFailure := [
  ⟨"no context of the SMF corresponds to the request", [.createContext, .updateContext, .createSession, .updateSession, .updateVisited], 404, "CONTEXT_NOT_FOUND", true⟩,
  ⟨"the resources for the slice do not suffice", [.createContext, .createSession], 500, "INSUFFICIENT_RESOURCES_SLICE", true⟩,
  ⟨"the resources for the slice and the DNN do not suffice", [.createContext, .createSession], 500, "INSUFFICIENT_RESOURCES_SLICE_DNN", true⟩,
  ⟨"the SMF controls an overload of the DNN, which lets no PDU session be established", [.createContext, .updateContext, .createSession, .updateSession], 503, "DNN_CONGESTION", true⟩,
  ⟨"the SMF controls an overload of the slice, which lets no PDU session be established or be handed over to the target access", [.createContext, .updateContext, .createSession, .updateSession], 503, "S_NSSAI_CONGESTION", true⟩,
  ⟨"a remote peer does not respond, or is known not to be reachable", [.createContext, .createSession, .updateVisited], 504, "PEER_NOT_RESPONDING", true⟩,
  ⟨"the network has a problem", [.createContext, .createSession, .updateVisited], 504, "NETWORK_FAILURE", true⟩,
  ⟨"the UPF does not respond", [.updateContext], 504, "UPF_NOT_RESPONDING", true⟩,
  ⟨"the UPF does not respond, and an SM context or a PDU session is to be read", [.retrieveContext, .retrieveSession], 504, "UPF_NOT_RESPONDING", false⟩,
  ⟨"the UE cannot be reached to deliver the data for it", [.transferMtData], 504, "UE_NOT_REACHABLE", false⟩]

/-- Two errors that the table of application errors has, and no table of an operation.
From: 29.502 6.1.7.3 -/
def unlistedFailures : List SessionFailure := [
  ⟨"the target access network allocates no resource for the PDU session, in the preparation of an N2 handover or of a handover from EPS", [], 403, "HANDOVER_RESOURCE_ALLOCATION_FAILURE", false⟩,
  ⟨"the request collides with an SM context or a PDU session that has a more recent origination timestamp", [], 403, "LATE_OVERLAPPING_REQUEST", false⟩]
def sessionFailures : List SessionFailure := sessionSubscriptionFailures ++ sessionStateFailures ++ visitedFailures ++ sessionNetworkFailures
/-- The application error that an answer gives: in `cause`, or in `cause` of `error` for an error type of this service. -/
def errorGiven {a : String} (x : AmfSent a) : Option String := FiveG.Amf.commErrorGiven x
/-- The rows of the reasons that the answering node knows to hold, for its operation. -/
def reasonsOf {a : String} (x : AmfSent a) : List SessionFailure := sessionFailures.filter fun f => isAbout x f.ops && x.is f.reason
/-- It rejects a request for a reason of the tables, and does not send its client elsewhere. -/
def failsForAReason {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && !(reasonsOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- A request that is rejected for a reason of the tables is answered with the status code and the application error of this reason, or of one of them when several hold (`sessionFailures`, the rows with `causeDue`). -/
abbrev sessionReasonHasItsCodeAndCause : Rule (AmfSent "session reason has its code and cause") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := failsForAReason x && (reasonsOf x).all (·.causeDue)
  demands x := (reasonsOf x).any fun f => f.status == x.status && errorGiven x == some f.cause
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_NOT_SUPPORTED\"}}" (headers := [("content-type", "application/json")]), told := [("the SMF does not support the DNN", true)] }
  broken := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]), told := [("the SMF does not support the DNN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReasonHasItsCodeAndCause.watch : Watch sessionReasonHasItsCodeAndCause where read := amfMessages "session reason has its code and cause"

/-- For a reason whose error the table only allows, the status code is the one of this reason: 504 when the UPF does not respond to the reading of an SM context or a PDU session or when the UE cannot be reached for its data, and 409 for the two conflicts at a V-SMF or an I-SMF. -/
abbrev someSessionReasonsHaveTheirCode : Rule (AmfSent "some session reasons have their code") where
  sources := [⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsForAReason x && (reasonsOf x).any (!·.causeDue)
  demands x := (reasonsOf x).any fun f => f.status == x.status
  respected := { sent := sessionAnswer .retrieveSession 504, told := [("the UPF does not respond, and an SM context or a PDU session is to be read", true)] }
  broken := { sent := sessionAnswer .retrieveSession 500, told := [("the UPF does not respond, and an SM context or a PDU session is to be read", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someSessionReasonsHaveTheirCode.watch : Watch someSessionReasonsHaveTheirCode where read := amfMessages "some session reasons have their code"

/-- For these reasons, the answer may give the application error of the table as its cause; it may leave it out. -/
abbrev someSessionReasonsMayHaveTheirCause : Rule (AmfSent "some session reasons may have their cause") where
  sources := [⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := failsForAReason x && (reasonsOf x).any (!·.causeDue)
  demands x := (reasonsOf x).any fun f => !f.causeDue && f.status == x.status && errorGiven x == some f.cause
  respected := { sent := sessionAnswer .retrieveSession 504 "{\"cause\":\"UPF_NOT_RESPONDING\"}", told := [("the UPF does not respond, and an SM context or a PDU session is to be read", true)] }
  broken := { sent := sessionAnswer .retrieveSession 504, told := [("the UPF does not respond, and an SM context or a PDU session is to be read", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someSessionReasonsMayHaveTheirCause.watch : Watch someSessionReasonsMayHaveTheirCause where read := amfMessages "some session reasons may have their cause"

/-- The rows with the application error of the answer, whatever the operation. -/
def rowsWithItsError {a : String} (x : AmfSent a) : List SessionFailure := (sessionFailures ++ unlistedFailures).filter fun f => errorGiven x == some f.cause

/-- An application error of the table stands in an answer with its status code, and only when its reason holds (`sessionFailures`, `unlistedFailures`). -/
abbrev sessionErrorMeansWhatItSays : Rule (AmfSent "session error means what it says") where
  sources := [⟨"29.502", "6.1.7.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && !(rowsWithItsError x).isEmpty
  demands x := (rowsWithItsError x).any fun f => x.status == f.status && !x.isNot f.reason
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]), told := [("the subscriber has no subscription for the DNN", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionErrorMeansWhatItSays.watch : Watch sessionErrorMeansWhatItSays where read := amfMessages "session error means what it says"

/-- The codes with which an operation has a type of its own for the error, and a cause from a list: the operation, the codes, and those of them with which the cause may also be a common error of 29.500 table 5.2.7.2-1.
From: 29.502 6.1.3 -/
def listedCauses : List (SmfOp × List Nat × List Nat) := [(.createContext, [400, 403, 404, 500, 502, 503, 504], [400, 500, 502, 503]), (.updateContext, [400, 403, 404, 500, 502, 503, 504], [400, 500, 502, 503]), (.retrieveContext, [403], []),
  (.createSession, [400, 403, 404, 500, 503, 504], [400, 500, 503]), (.updateSession, [400, 403, 404, 500, 503], [400, 500, 503]), (.updateVisited, [400, 403, 404, 500, 503, 504], [400, 500, 503])]
def causeIsListed {a : String} (x : AmfSent a) : Bool := listedCauses.any fun (o, l, _) => isAbout x [o] && l.contains x.status
/-- The cause is in the row of the table of its operation. PEER_NOT_RESPONDING passes for a 504 to the update of an SM context too: 6.1.7.1 asks for it there, although the table does not list it. -/
def causeIsInItsRow {a : String} (x : AmfSent a) : Bool := (sessionFailures.any fun f => isAbout x f.ops && f.status == x.status && errorGiven x == some f.cause) ||
  (isAbout x [.updateContext] && x.status == 504 && errorGiven x == some "PEER_NOT_RESPONDING") ||
  listedCauses.any fun (o, _, l) => isAbout x [o] && l.contains x.status && serverCauses.any fun r => errorGiven x == some r.cause && r.codes.contains x.status

/-- With the codes of `listedCauses`, an error of an SMF that has a body gives a cause, which is one of those that the table of the operation lists for the code: an application error of this service, or, with 400, 500, 502 and 503, one of 29.500 table 5.2.7.2-1. The two errors of `unlistedFailures`, which no table of an operation has, are left aside. -/
abbrev sessionCauseIsOneOfItsRow : Rule (AmfSent "session cause is one of its row") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !x.isRequest && isSentBy x "SMF" && causeIsListed x && !x.sent.body.isEmpty && !(unlistedFailures.any fun f => errorGiven x == some f.cause)
  demands x := causeIsInItsRow x
  respected := { sent := sessionAnswer .updateSession 503 "{\"error\":{\"cause\":\"DNN_CONGESTION\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCauseIsOneOfItsRow.watch : Watch sessionCauseIsOneOfItsRow where read := amfMessages "session cause is one of its row"

/-- An answer may give a common application error of 29.500 table 5.2.7.2-1, with the status code that this table has for it. Where the table of the operation lists the causes of a code without the common ones, this is left aside. -/
abbrev commonErrorsMayBeUsedHere : Rule (AmfSent "common errors may be used here") where
  sources := [⟨"29.502", "6.1.7.3"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.is "a common application error fits the failure" && !(listedCauses.any fun (o, l, m) => isAbout x [o] && l.contains x.status && !m.contains x.status)
  demands x := serverCauses.any fun r => errorGiven x == some r.cause && r.codes.contains x.status
  respected := { sent := sessionAnswer .createSession 503 "{\"error\":{\"cause\":\"NF_CONGESTION\"}}" (headers := [("content-type", "application/json")]), told := [("a common application error fits the failure", true)] }
  broken := { sent := sessionAnswer .createSession 503, told := [("a common application error fits the failure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonErrorsMayBeUsedHere.watch : Watch commonErrorsMayBeUsedHere where read := amfMessages "common errors may be used here"

/-- An AMF to which an SMF answers that its resources for the slice, or for the slice and the DNN, do not suffice should give this SMF instance a lower priority for a short time, when it selects an SMF for other PDU sessions to the same slice, DNN or both. -/
abbrev smfWithoutResourcesIsAvoided : Rule (AmfDeed "smf without resources is avoided") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "gives the SMF instance a lower priority for a short time when it selects an SMF for a new PDU session to the same slice or DNN" && x.holds ["the SMF answered with INSUFFICIENT_RESOURCES_SLICE or INSUFFICIENT_RESOURCES_SLICE_DNN"]
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the SMF instance a lower priority for a short time when it selects an SMF for a new PDU session to the same slice or DNN", told := [("the SMF answered with INSUFFICIENT_RESOURCES_SLICE or INSUFFICIENT_RESOURCES_SLICE_DNN", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the SMF instance a lower priority for a short time when it selects an SMF for a new PDU session to the same slice or DNN", told := [("the SMF answered with INSUFFICIENT_RESOURCES_SLICE or INSUFFICIENT_RESOURCES_SLICE_DNN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfWithoutResourcesIsAvoided.watch : Watch smfWithoutResourcesIsAvoided where read := amfDeeds "smf without resources is avoided"

/-- A consumer that receives INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE may use it for its key performance indicators. -/
abbrev rateRefusalMayCountInIndicators : Rule (AmfDeed "rate refusal may count in indicators") where
  sources := [⟨"29.502", "6.1.7.3"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "uses the error INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE to keep its key performance indicators"
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses the error INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE to keep its key performance indicators", done := true }
  broken := { nfType := "AMF", deed := "uses the error INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE to keep its key performance indicators", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateRefusalMayCountInIndicators.watch : Watch rateRefusalMayCountInIndicators where read := amfDeeds "rate refusal may count in indicators"

/-! ## Bodies of errors -/

/-- The error type of this service that an operation has beside Problem Details. -/
def SmfOp.errorType : SmfOp → Option String
  | .createContext => some "SmContextCreateError" | .updateContext => some "SmContextUpdateError" | .createSession => some "PduSessionCreateError" | .updateSession => some "HsmfUpdateError" | .updateVisited => some "VsmfUpdateError" | _ => none
/-- The codes with which an SMF answers with this type, and leaves Problem Details to a proxy. -/
def ownTypeCodes : List (SmfOp × List Nat) := [(.createContext, [400, 403, 404, 500, 503, 504]), (.updateContext, [400, 403, 404, 500, 503, 504]), (.createSession, [400, 403, 404, 500, 503, 504]), (.updateSession, [400, 403, 404, 500, 503]), (.updateVisited, [400, 403, 404, 500, 503, 504])]
def hasOwnType {a : String} (x : AmfSent a) : Bool := ownTypeCodes.any fun (o, l) => isAbout x [o] && l.contains x.status
/-- The codes with which an SMF may also answer with empty content, for an error outside of the logic of the service. -/
def emptyCodes : List (SmfOp × List Nat) := [(.createContext, [400, 403, 500, 503]), (.updateContext, [400, 403, 500, 503, 504]), (.createSession, [400, 403, 500, 503]), (.updateSession, [400, 403, 500, 503]), (.updateVisited, [400, 403, 500, 503])]
def mayBeEmpty {a : String} (x : AmfSent a) : Bool := emptyCodes.any fun (o, l) => isAbout x [o] && l.contains x.status
/-- A protocol error, with 400 and 403, or a general error of the server, that the logic of the service does not specify. -/
def outsideTheLogic : String := "the error is a protocol error or a general server error that the logic of the service does not specify"

/-- With the codes of `ownTypeCodes`, the body of an error of an SMF is the error type of the operation: SmContextCreateError, SmContextUpdateError, PduSessionCreateError, HsmfUpdateError or VsmfUpdateError. A ProblemDetails object with these codes comes only from an SCP or a SEPP, for an error of its own. -/
abbrev sessionErrorsOfAnSmfHaveTheirType : Rule (AmfSent "session errors of an smf have their type") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !x.isRequest && isSentBy x "SMF" && hasOwnType x && !x.sent.body.isEmpty
  demands x := ((opIn x).bind SmfOp.errorType).any (sessionBook.fitsType · x.json)
  respected := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createSession 403 "{\"cause\":\"DNN_DENIED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionErrorsOfAnSmfHaveTheirType.watch : Watch sessionErrorsOfAnSmfHaveTheirType where read := amfMessages "session errors of an smf have their type"

/-- With these codes, an SMF leaves out the body only with a code of `emptyCodes`, and only for a protocol error or a general server error that the logic of the service does not specify: never with 404, and never with 504 but for the update of an SM context. -/
abbrev sessionErrorWithoutContentIsOutsideTheLogic : Rule (AmfSent "session error without content is outside the logic") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !x.isRequest && isSentBy x "SMF" && hasOwnType x && x.sent.body.isEmpty
  demands x := mayBeEmpty x && !x.isNot outsideTheLogic
  respected := { sent := sessionAnswer .createSession 400, told := [(outsideTheLogic, true)] }
  broken := { sent := sessionAnswer .createSession 404, told := [(outsideTheLogic, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionErrorWithoutContentIsOutsideTheLogic.watch : Watch sessionErrorWithoutContentIsOutsideTheLogic where read := amfMessages "session error without content is outside the logic"

/-- For such an error, an SMF may answer with a code of `emptyCodes` and without a body. -/
abbrev sessionErrorsOutsideTheLogicMayBeEmpty : Rule (AmfSent "session errors outside the logic may be empty") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !x.isRequest && isSentBy x "SMF" && isAbout x (ownTypeCodes.map (·.1)) && x.is outsideTheLogic
  demands x := x.sent.body.isEmpty && mayBeEmpty x
  respected := { sent := sessionAnswer .createSession 400, told := [(outsideTheLogic, true)] }
  broken := { sent := sessionAnswer .createSession 400 "{\"error\":{\"cause\":\"INVALID_MSG_FORMAT\"}}" (headers := [("content-type", "application/json")]), told := [(outsideTheLogic, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionErrorsOutsideTheLogicMayBeEmpty.watch : Watch sessionErrorsOutsideTheLogicMayBeEmpty where read := amfMessages "session errors outside the logic may be empty"

/-- The operations between two SMFs, where a SEPP may answer too. -/
def betweenSmfs : List SmfOp := [.createSession, .updateSession, .updateVisited]
/-- The codes with which a proxy answers with Problem Details, or, with 502 to the AMF, with their extended form. -/
def proxyCodes : List (SmfOp × List Nat × String) := [(.createContext, [400, 403, 500, 503, 504], "ProblemDetails"), (.updateContext, [400, 403, 500, 503, 504], "ProblemDetails"), (.createSession, [400, 403, 500, 503, 504], "ProblemDetails"), (.updateSession, [400, 403, 500, 503], "ProblemDetails"),
  (.updateVisited, [400, 403, 500, 503, 504], "ProblemDetails"), (.createContext, [502], "ExtProblemDetails"), (.updateContext, [502], "ExtProblemDetails")]

/-- For an error of its own, an SCP may answer a request for one of these operations with a ProblemDetails object, or with an ExtProblemDetails object for a 502 to the AMF (`proxyCodes`); a SEPP may do so for the operations between two SMFs. -/
abbrev proxiesMaySendProblemDetails : Rule (AmfSent "proxies may send problem details") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩, ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩]
  strength := .may
  actors := ["SCP", "SEPP"]
  applies x := !x.isRequest && (x.sent.sender.kind == .scp || x.sent.sender.kind == .sepp && isAbout x betweenSmfs) && x.is "the error is one of the proxy itself" && proxyCodes.any (fun (o, l, _) => isAbout x [o] && l.contains x.status)
  demands x := !x.sent.body.isEmpty && proxyCodes.any fun (o, l, t) => isAbout x [o] && l.contains x.status && sessionBook.fitsType t x.json
  respected := { sent := { sessionAnswer .createSession 400 "{\"cause\":\"MSG_LOOP_DETECTED\"}" with sender := { kind := .scp, fqdn := "scp1.example.com" } }, told := [("the error is one of the proxy itself", true)] }
  broken := { sent := { sessionAnswer .createSession 400 with sender := { kind := .scp, fqdn := "scp1.example.com" } }, told := [("the error is one of the proxy itself", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxiesMaySendProblemDetails.watch : Watch proxiesMaySendProblemDetails where read := amfMessages "proxies may send problem details"

def amfTakesBadGateways : String := "the AMF supports N1N2BGER"
def smInfoToReturn : String := "there is N1 or N2 information to return to the AMF"

/-- An SMF answers 502 to the AMF with the error type of the operation, SmContextCreateError or SmContextUpdateError, only when the AMF supports N1N2BGER and there is N1 or N2 information to return. -/
abbrev badGatewayWithSmInformationNeedsTheFeature : Rule (AmfSent "bad gateway with sm information needs the feature") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.createContext, .updateContext] && isSentBy x "SMF" && x.status == 502 && (x.isNot amfTakesBadGateways || x.isNot smInfoToReturn)
  demands x := (!x.sent.body.isEmpty && ((opIn x).bind SmfOp.errorType).any (sessionBook.fitsType · x.json)) == false
  respected := { sent := sessionAnswer .updateContext 502 "{\"cause\":\"INBOUND_SERVER_ERROR\"}", told := [(amfTakesBadGateways, false)] }
  broken := { sent := sessionAnswer .updateContext 502 "{\"error\":{\"cause\":\"INBOUND_SERVER_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [(amfTakesBadGateways, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badGatewayWithSmInformationNeedsTheFeature.watch : Watch badGatewayWithSmInformationNeedsTheFeature where read := amfMessages "bad gateway with sm information needs the feature"

/-- To an AMF that does not support N1N2BGER, an SMF answers a 502 with an ExtProblemDetails object. -/
abbrev badGatewayWithoutTheFeatureHasProblemDetails : Rule (AmfSent "bad gateway without the feature has problem details") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.createContext, .updateContext] && isSentBy x "SMF" && x.status == 502 && x.isNot amfTakesBadGateways
  demands x := !x.sent.body.isEmpty && sessionBook.fitsType "ExtProblemDetails" x.json
  respected := { sent := sessionAnswer .updateContext 502 "{\"cause\":\"INBOUND_SERVER_ERROR\"}", told := [(amfTakesBadGateways, false)] }
  broken := { sent := sessionAnswer .updateContext 502, told := [(amfTakesBadGateways, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badGatewayWithoutTheFeatureHasProblemDetails.watch : Watch badGatewayWithoutTheFeatureHasProblemDetails where read := amfMessages "bad gateway without the feature has problem details"

/-- To an AMF that supports N1N2BGER, an SMF with N1 or N2 information to return may answer a 502 with SmContextCreateError or SmContextUpdateError. -/
abbrev badGatewayMayReturnSmInformation : Rule (AmfSent "bad gateway may return sm information") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := answersTo x [.createContext, .updateContext] && isSentBy x "SMF" && x.status == 502 && x.is amfTakesBadGateways && x.is smInfoToReturn
  demands x := !x.sent.body.isEmpty && ((opIn x).bind SmfOp.errorType).any (sessionBook.fitsType · x.json)
  respected := { sent := sessionAnswer .updateContext 502 "{\"error\":{\"cause\":\"INBOUND_SERVER_ERROR\"},\"n1SmMsg\":{\"contentId\":\"n1\"}}" (headers := [("content-type", "application/json")]), told := [(amfTakesBadGateways, true), (smInfoToReturn, true)] }
  broken := { sent := sessionAnswer .updateContext 502 "{\"cause\":\"INBOUND_SERVER_ERROR\"}", told := [(amfTakesBadGateways, true), (smInfoToReturn, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badGatewayMayReturnSmInformation.watch : Watch badGatewayMayReturnSmInformation where read := amfMessages "bad gateway may return sm information"

/-- The body with which an error has to come, where no error type of `ownTypeCodes` and no 502 is concerned: the types of its row, otherwise ProblemDetails. -/
def otherErrorTypes {a : String} (x : AmfSent a) : List String := ((opIn x).bind (bodyOf · x.status)).elim ["ProblemDetails"] (·.types)

/-- In every other error answer of an NF, the body, if there is one, has the type that the table of the operation gives for the code: ExtProblemDetails for 413, 415 and 429 to the creation or the update of an SM context and for the data that a UE sends, VsmfUpdateError for 409, ProblemDetails for the reading of an SM context or a PDU session; without a row, it is a ProblemDetails object. -/
abbrev otherSessionErrorsHaveTheirType : Rule (AmfSent "other session errors have their type") where
  sources := [⟨"29.502", "6.1.3.2.3.1"⟩, ⟨"29.502", "6.1.3.3.4.2.2"⟩, ⟨"29.502", "6.1.3.3.4.3.2"⟩, ⟨"29.502", "6.1.3.3.4.4.2"⟩, ⟨"29.502", "6.1.3.3.4.5.2"⟩, ⟨"29.502", "6.1.3.5.3.1"⟩,
    ⟨"29.502", "6.1.3.6.4.2.2"⟩, ⟨"29.502", "6.1.3.6.4.3.2"⟩, ⟨"29.502", "6.1.3.6.4.4.2"⟩, ⟨"29.502", "6.1.3.6.4.5.2"⟩, ⟨"29.502", "6.1.3.7.3.1"⟩, ⟨"29.502", "6.1.3.7.4.2.2"⟩,
    ⟨"29.502", "6.1.3.7.4.3.2"⟩, ⟨"29.502", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && 400 ≤ x.status && !hasOwnType x && !(x.status == 502 && isAbout x [.createContext, .updateContext]) && !isAbout x [.transferMtData] && !x.sent.body.isEmpty
  demands x := if x.status == 409 && isAbout x [.updateVisited] then sessionBook.fitsType "VsmfUpdateError" x.json else (otherErrorTypes x).any (sessionBook.fitsType · x.json)
  respected := { sent := sessionAnswer .updateVisited 409 "{\"error\":{\"cause\":\"UE_IN_CM_IDLE_STATE\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateVisited 409 "{\"cause\":\"UE_IN_CM_IDLE_STATE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSessionErrorsHaveTheirType.watch : Watch otherSessionErrorsHaveTheirType where read := amfMessages "other session errors have their type"

/-- A 403 to a request to fetch an SM context has a ProblemDetails object. -/
abbrev refusedFetchHasDetails : Rule (AmfSent "refused fetch has details") where
  sources := [⟨"29.502", "6.1.3.3.4.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.retrieveContext] && isSentBy x "SMF" && x.status == 403
  demands x := !x.sent.body.isEmpty && sessionBook.fitsType "ProblemDetails" x.json
  respected := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"TARGET_MME_CAPABILITY\"}" }
  broken := { sent := sessionAnswer .retrieveContext 403 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedFetchHasDetails.watch : Watch refusedFetchHasDetails where read := amfMessages "refused fetch has details"

/-- A 504 to data for the UE has a TransferMtDataError object; another error has a ProblemDetails object, if it has a body. -/
abbrev undeliveredDataHaveTheirError : Rule (AmfSent "undelivered data have their error") where
  sources := [⟨"29.502", "6.1.3.7.4.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.transferMtData] && isSentBy x "SMF" && 400 ≤ x.status && (x.status == 504 || !x.sent.body.isEmpty)
  demands x := !x.sent.body.isEmpty && sessionBook.fitsType (if x.status == 504 then "TransferMtDataError" else "ProblemDetails") x.json
  respected := { sent := sessionAnswer .transferMtData 504 "{\"cause\":\"UE_NOT_REACHABLE\",\"maxWaitingTime\":60}" }
  broken := { sent := sessionAnswer .transferMtData 504 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def undeliveredDataHaveTheirError.watch : Watch undeliveredDataHaveTheirError where read := amfMessages "undelivered data have their error"

/-- A 504 to data for the UE has the estimated maximum waiting time, when it is available. -/
abbrev undeliveredDataTellTheWait : Rule (AmfSent "undelivered data tell the wait") where
  sources := [⟨"29.502", "6.1.3.7.4.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x [.transferMtData] && isSentBy x "SMF" && x.status == 504 && x.is "the SMF has an estimate of the longest time to wait for the UE"
  demands x := x.json.has "maxWaitingTime"
  respected := { sent := sessionAnswer .transferMtData 504 "{\"cause\":\"UE_NOT_REACHABLE\",\"maxWaitingTime\":60}", told := [("the SMF has an estimate of the longest time to wait for the UE", true)] }
  broken := { sent := sessionAnswer .transferMtData 504 "{\"cause\":\"UE_NOT_REACHABLE\"}", told := [("the SMF has an estimate of the longest time to wait for the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def undeliveredDataTellTheWait.watch : Watch undeliveredDataTellTheWait where read := amfMessages "undelivered data tell the wait"

/-! ## Where an error comes from -/

/-- What `remoteError` says in the Problem Details of an answer, alone or within an error type. -/
def remoteErrorIn {a : String} (x : AmfSent a) : Option String := (if x.json.has "error" then (x.json.values "error").head? else some x.json).bind fun j => if j.has "remoteError" then some (textIn j "remoteError") else none
def errorOfTheAnchor : String := "the H-SMF or the SMF behind it originated the error"
def errorOfItsOwn : String := "the V-SMF or the I-SMF originated the error"
def peerUnreachable : String := "the H-SMF or the SMF, or the AMF, cannot be reached, even at other addresses"

/-- A V-SMF or an I-SMF that returns to the AMF an error of the H-SMF or the SMF sets `remoteError` to true in the Problem Details. -/
abbrev errorFromTheAnchorIsToldAsRemote : Rule (AmfSent "error from the anchor is told as remote") where
  sources := [⟨"29.502", "6.1.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x onContexts && isSentBy x "SMF" && 400 ≤ x.status && x.is errorOfTheAnchor
  demands x := remoteErrorIn x == some "true"
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\",\"remoteError\":true}}" (headers := [("content-type", "application/json")]), told := [(errorOfTheAnchor, true)] }
  broken := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]), told := [(errorOfTheAnchor, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorFromTheAnchorIsToldAsRemote.watch : Watch errorFromTheAnchorIsToldAsRemote where read := amfMessages "error from the anchor is told as remote"

/-- A V-SMF or an I-SMF that originates an error to the AMF may set `remoteError` to false in the Problem Details. -/
abbrev errorOfAVisitedSmfMayBeToldAsLocal : Rule (AmfSent "error of avisited smf may be told as local") where
  sources := [⟨"29.502", "6.1.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := answersTo x onContexts && isSentBy x "SMF" && 400 ≤ x.status && x.is errorOfItsOwn
  demands x := remoteErrorIn x == some "false"
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"N2_SM_ERROR\",\"remoteError\":false}}" (headers := [("content-type", "application/json")]), told := [(errorOfItsOwn, true)] }
  broken := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"N2_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [(errorOfItsOwn, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorOfAVisitedSmfMayBeToldAsLocal.watch : Watch errorOfAVisitedSmfMayBeToldAsLocal where read := amfMessages "error of avisited smf may be told as local"

/-- A V-SMF or an I-SMF that has to reject a request of the AMF because the H-SMF or the SMF cannot be reached, or one of the H-SMF or the SMF because the AMF cannot be reached, even at other addresses, answers 504 with the cause PEER_NOT_RESPONDING and `remoteError` false. -/
abbrev unreachablePeerIsTold : Rule (AmfSent "unreachable peer is told") where
  sources := [⟨"29.502", "6.1.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := answersTo x (onContexts ++ onVisited) && isSentBy x "SMF" && 400 ≤ x.status && x.is peerUnreachable
  demands x := x.status == 504 && errorGiven x == some "PEER_NOT_RESPONDING" && remoteErrorIn x == some "false"
  respected := { sent := sessionAnswer .createContext 504 "{\"error\":{\"cause\":\"PEER_NOT_RESPONDING\",\"remoteError\":false}}" (headers := [("content-type", "application/json")]), told := [(peerUnreachable, true)] }
  broken := { sent := sessionAnswer .createContext 504 "{\"error\":{\"cause\":\"PEER_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]), told := [(peerUnreachable, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unreachablePeerIsTold.watch : Watch unreachablePeerIsTold where read := amfMessages "unreachable peer is told"

end FiveG.Smf
