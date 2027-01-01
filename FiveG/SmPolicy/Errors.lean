import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.Sbi.Statuses

/-! The application errors of the session policy control service, of the PCF and of the SMF, with what each side does after one (29.512 5.7). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-- A reason for which a request is rejected, with the operations concerned, the status code, the application error, whether the text asks to give this error or only allows it, and the feature that it needs, if any.
From: 29.512 5.7.3 -/
structure PolicyFailure where
  reason : String
  ops : List PolicyOp
  status : Nat
  cause : String
  causeDue : Bool := false
  feature : String := ""
/-- The errors of the PCF. -/
def pcfFailures : List PolicyFailure := [
  ⟨"the PCF does not know the user", [.create], 400, "USER_UNKNOWN", false, ""⟩,
  ⟨"the information about the session or the subscriber that the PCF needs is incomplete, wrong or not available", [.create, .update], 400, "ERROR_INITIAL_PARAMETERS", false, ""⟩,
  ⟨"the information given for a trigger does not fit what was given before for the session", [.update], 400, "ERROR_TRIGGER_EVENT", false, ""⟩,
  ⟨"another transaction is under way for the policy association, and the request cannot be handled", [.update], 400, "PENDING_TRANSACTION", true, "PendingTransaction"⟩,
  ⟨"the identity of a device behind the UE is not available to the PCF", [.update], 403, "N3G_DEV_ID_UNAVAILABLE", false, ""⟩,
  ⟨"the PCF does not accept one of the traffic mapping filters", [.update], 403, "ERROR_TRAFFIC_MAPPING_INFO_REJECTED", false, ""⟩,
  ⟨"the network is already allocating resources with packet filters that cover those of the request of the UE", [.update], 403, "ERROR_CONFLICTING_REQUEST", false, ""⟩,
  ⟨"the request collides with a policy association that has a more recent origination timestamp", [.create], 403, "LATE_OVERLAPPING_REQUEST", false, ""⟩,
  ⟨"the policies of the operator or the local configuration do not allow the request", [.create, .update], 403, "POLICY_CONTEXT_DENIED", false, ""⟩,
  ⟨"the validation condition of the background data transfer policy is not met", [.create], 403, "VALIDATION_CONDITION_NOT_MET", false, ""⟩,
  ⟨"the background data transfer policy is not valid", [.create], 403, "INVALID_BDT_POLICY", false, ""⟩,
  ⟨"the data rate of the UE in the slice would be exceeded", [.create, .update], 403, "EXCEEDED_UE_SLICE_DATA_RATE", false, ""⟩, ⟨"the data rate of the slice would be exceeded", [.create, .update], 403, "EXCEEDED_SLICE_DATA_RATE", false, ""⟩,
  ⟨"the data rate of the group would be exceeded", [.create, .update], 403, "EXCEEDED_GROUP_DATA_RATE", false, ""⟩,
  ⟨"the PCF has no policy association for the request", [.read, .update, .delete], 404, "POLICY_ASSOCIATION_NOT_FOUND", false, ""⟩]
/-- The errors of the SMF, as the server of the notifications. -/
def smfFailures : List PolicyFailure := [
  ⟨"no PCC rule of the request can be installed or activated, and a new attempt would fail too", [.notifyUpdate], 400, "PCC_RULE_EVENT", false, ""⟩,
  ⟨"no PCC rule of the request can be enforced or modified now, in a procedure of the network", [.notifyUpdate], 400, "PCC_QOS_FLOW_EVENT", false, ""⟩,
  ⟨"the UE is suspended, and the SMF cannot enforce the policies", [.notifyUpdate], 400, "UE_STATUS_SUSPEND", false, "PolicyUpdateWhenUESuspends"⟩,
  ⟨"no PCC or session rule of the request can be installed or activated, and a new attempt would fail too", [.notifyUpdate], 400, "RULE_PERMANENT_ERROR", false, "SessionRuleErrorHandling"⟩,
  ⟨"no PCC or session rule of the request can be enforced or modified now, in a procedure of the network", [.notifyUpdate], 400, "RULE_TEMPORARY_ERROR", false, "SessionRuleErrorHandling"⟩,
  ⟨"another transaction is under way for the policy association, and the request cannot be handled", [.notifyUpdate], 400, "PENDING_TRANSACTION", true, "PendingTransaction"⟩,
  ⟨"the SMF cannot enforce the rules because the access network gateway failed", [.notifyUpdate], 400, "AN_GW_FAILED", true, "SGWRest"⟩,
  ⟨"the request has only policy decisions or condition data, and none of them can be stored", [.notifyUpdate], 400, "POL_DEC_ERROR", true, "Ext2PolicyDecisionErrorHandling"⟩,
  ⟨"the SMF has no policy context for the request", [.notifyUpdate, .notifyTermination], 404, "POLICY_CONTEXT_NOT_FOUND", false, ""⟩]
def policyFailures : List PolicyFailure := pcfFailures ++ smfFailures
/-- The application error that an answer gives: in `cause`, or for the ErrorReport of an SMF in `cause` of its `error`. -/
def errorGiven {a : String} (x : PolicySent a) : Option String := (if x.opIn [.notifyUpdate] && x.json.has "error" then (x.json.values "error").head? else some x.json).bind (textAt · "cause")
/-- The rows of the reasons that the answering node knows to hold, for its operation and with the feature that they need. -/
def failuresOf {a : String} (x : PolicySent a) : List PolicyFailure := policyFailures.filter fun f => x.opIn f.ops && x.is f.reason && (f.feature == "" || x.is (feature f.feature))
/-- It answers a request that is rejected for a reason of the tables, and does not send its client elsewhere. -/
def failsForAReason {a : String} (x : PolicySent a) : Bool := !x.isRequest && x.byNf && !(failuresOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- A request that is rejected for a reason of the tables of application errors is answered with the status code of the reason (`policyFailures`); for several reasons, with the code of one of them. The PCF, 400: the user is unknown; information that it needs is missing or wrong; the information for a trigger does not fit; another transaction is under way, with the feature PendingTransaction. 403: the identity of a device is not available; a traffic mapping filter is not accepted; the network is already allocating for the same packet filters; a more recent association exists; the operator does not allow it; the policy for background data transfer is not valid or its condition is not met; a data rate of the UE in the slice, of the slice or of the group would be exceeded. 404: there is no such policy association. The SMF: 404 when it has no policy context, and 400 for every other reason. -/
abbrev policyReasonHasItsCode : Rule (PolicySent "policy reason has its code") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.7.3"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := failsForAReason x
  demands x := (failuresOf x).any fun f => f.status == x.status
  respected := { sent := policyAnswer .delete 404, told := [("the PCF has no policy association for the request", true)] }
  broken := { sent := policyAnswer .update 400, told := [("the PCF has no policy association for the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyReasonHasItsCode.watch : Watch policyReasonHasItsCode where read := policyMessages "policy reason has its code"

/-- Three application errors have to be given when their reason holds and their feature is in use: PENDING_TRANSACTION, by the PCF or the SMF, for a request that comes during another transaction on the same policy association and cannot be handled as 29.513 9.2 says (PendingTransaction); AN_GW_FAILED, by the SMF, when the rules cannot be enforced because the access network gateway failed (SGWRest); POL_DEC_ERROR, by the SMF, when the PCF sent only policy decisions or condition data and none can be stored (Ext2PolicyDecisionErrorHandling). -/
abbrev policyCauseIsGiven : Rule (PolicySent "policy cause is given") where
  sources := [⟨"29.512", "5.7.3"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := failsForAReason x && (failuresOf x).all (·.causeDue)
  demands x := (failuresOf x).any fun f => x.status == f.status && errorGiven x == some f.cause
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"AN_GW_FAILED\"}}", told := [("the SMF cannot enforce the rules because the access network gateway failed", true), (feature "SGWRest", true)] }
  broken := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"PCC_RULE_EVENT\"}}", told := [("the SMF cannot enforce the rules because the access network gateway failed", true), (feature "SGWRest", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyCauseIsGiven.watch : Watch policyCauseIsGiven where read := policyMessages "policy cause is given"

/-- For the other reasons of the tables, the answer may have a ProblemDetails with the application error of the reason as `cause`; it may leave the cause out, unless a clause on the operation asks for it. -/
abbrev policyCauseMayBeGiven : Rule (PolicySent "policy cause may be given") where
  sources := [⟨"29.512", "5.7.3"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := failsForAReason x && (failuresOf x).any fun f => !f.causeDue && f.status == x.status
  demands x := (failuresOf x).any fun f => !f.causeDue && f.status == x.status && errorGiven x == some f.cause
  respected := { sent := policyAnswer .update 404 "{\"cause\":\"POLICY_ASSOCIATION_NOT_FOUND\"}", told := [("the PCF has no policy association for the request", true)] }
  broken := { sent := policyAnswer .update 404, told := [("the PCF has no policy association for the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyCauseMayBeGiven.watch : Watch policyCauseMayBeGiven where read := policyMessages "policy cause may be given"

/-- The rows of the application error that an answer gives, from the table of its side: that of the PCF for its own resources, that of the SMF for the notifications. -/
def rowsOfError {a : String} (x : PolicySent a) : List PolicyFailure := (if x.opIn [.notifyUpdate, .notifyTermination] then smfFailures else pcfFailures).filter fun f => errorGiven x == some f.cause

/-- An answer with an application error of the tables has the status code of this error, and gives it for an operation that the table names, only when its reason holds, and only with the feature that it needs: UE_STATUS_SUSPEND with PolicyUpdateWhenUESuspends; RULE_PERMANENT_ERROR and RULE_TEMPORARY_ERROR with SessionRuleErrorHandling; PENDING_TRANSACTION with PendingTransaction; AN_GW_FAILED with SGWRest; POL_DEC_ERROR with Ext2PolicyDecisionErrorHandling. -/
abbrev policyErrorMeansWhatItSays : Rule (PolicySent "policy error means what it says") where
  sources := [⟨"29.512", "5.7.3"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && 400 ≤ x.status && !(rowsOfError x).isEmpty
  demands x := (rowsOfError x).any fun f => x.opIn f.ops && x.status == f.status && !x.isNot f.reason && (f.feature == "" || !x.isNot (feature f.feature))
  respected := { sent := policyAnswer .create 403 "{\"cause\":\"INVALID_BDT_POLICY\"}", told := [("the background data transfer policy is not valid", true)] }
  broken := { sent := policyAnswer .create 400 "{\"cause\":\"INVALID_BDT_POLICY\"}", told := [("the background data transfer policy is not valid", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyErrorMeansWhatItSays.watch : Watch policyErrorMeansWhatItSays where read := policyMessages "policy error means what it says"

/-- The application errors that the SMF turns into a 5GSM cause. -/
def errorsFor5gsm : List String := ["USER_UNKNOWN", "ERROR_INITIAL_PARAMETERS", "ERROR_TRIGGER_EVENT", "ERROR_TRAFFIC_MAPPING_INFO_REJECTED", "ERROR_CONFLICTING_REQUEST", "POLICY_CONTEXT_DENIED", "VALIDATION_CONDITION_NOT_MET"]

/-- When the SMF turns one of these application errors of the PCF into a value of 5GSM (`errorsFor5gsm`), it uses the mapping of 29.524 5.2.2.2. `about`: the error. -/
abbrev policyErrorsBecome5gsmCauses : Rule (PolicyDeed "policy errors become 5 gsm causes") where
  sources := [⟨"29.512", "5.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "uses the mapping of 29.524 5.2.2.2 for the 5GSM cause" && errorsFor5gsm.contains x.about
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the mapping of 29.524 5.2.2.2 for the 5GSM cause", about := "USER_UNKNOWN", done := true }
  broken := { nfType := "SMF", deed := "uses the mapping of 29.524 5.2.2.2 for the 5GSM cause", about := "POLICY_CONTEXT_DENIED", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyErrorsBecome5gsmCauses.watch : Watch policyErrorsBecome5gsmCauses where read := policyDeeds "policy errors become 5 gsm causes"

/-- When the PCF answers with ERROR_CONFLICTING_REQUEST, the SMF rejects the attempt of the UE to request resources. -/
abbrev conflictingUeRequestIsRejected : Rule (PolicyDeed "conflicting ue request is rejected") where
  sources := [⟨"29.512", "5.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "rejects the request of the UE for resources" && x.holds ["the PCF answered with ERROR_CONFLICTING_REQUEST"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the request of the UE for resources", told := [("the PCF answered with ERROR_CONFLICTING_REQUEST", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the request of the UE for resources", told := [("the PCF answered with ERROR_CONFLICTING_REQUEST", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conflictingUeRequestIsRejected.watch : Watch conflictingUeRequestIsRejected where read := policyDeeds "conflicting ue request is rejected"

/-- After PCC_RULE_EVENT or RULE_PERMANENT_ERROR, as an application error or as the `failureCause` of a partial success, the PCF does not try the same request again. `about`: the error. -/
abbrev permanentFailureIsNotTriedAgain : Rule (PolicyDeed "permanent failure is not tried again") where
  sources := [⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.7.3"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "tries the refused request again" && ["PCC_RULE_EVENT", "RULE_PERMANENT_ERROR"].contains x.about
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "tries the refused request again", about := "PCC_RULE_EVENT", done := false }
  broken := { nfType := "PCF", deed := "tries the refused request again", about := "RULE_PERMANENT_ERROR", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def permanentFailureIsNotTriedAgain.watch : Watch permanentFailureIsNotTriedAgain where read := policyDeeds "permanent failure is not tried again"

/-- After PCC_QOS_FLOW_EVENT or RULE_TEMPORARY_ERROR, which say that the request cannot be satisfied now but perhaps later, the PCF may try the request again. `about`: the error. -/
abbrev temporaryFailureMayBeTriedAgain : Rule (PolicyDeed "temporary failure may be tried again") where
  sources := [⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.7.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "tries the refused request again" && ["PCC_QOS_FLOW_EVENT", "RULE_TEMPORARY_ERROR"].contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "tries the refused request again", about := "PCC_QOS_FLOW_EVENT", done := true }
  broken := { nfType := "PCF", deed := "tries the refused request again", about := "RULE_TEMPORARY_ERROR", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporaryFailureMayBeTriedAgain.watch : Watch temporaryFailureMayBeTriedAgain where read := policyDeeds "temporary failure may be tried again"

end FiveG.SmPolicy
