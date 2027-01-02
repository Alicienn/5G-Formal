import FiveG.SmPolicy.Procedures

/-! How the PCF updates the policies of a session or asks for its end, and what the SMF answers: success, collision with another procedure, rules, policy decisions and condition data that fail (29.512 4.2.3.1 to 4.2.3.3, 4.2.3.16, 4.2.3.20, 4.2.3.26). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## What the PCF notifies -/

/-- The procedures of Npcf_SMPolicyControl_UpdateNotify. -/
def notificationProcedures : List String := [
  "update of the policies of a session by the PCF", "end of a policy association asked for by the PCF", "provisioning of PCC rules", "provisioning of policy control request triggers",
  "provisioning of a revalidation time", "authorized session AMBR", "authorized default QoS", "PCC rules for application detection and control", "3GPP PS Data Off", "IMS emergency sessions",
  "request of access network information", "usage monitoring control", "request for the result of the removal of a PCC rule", "request of the access network charging identifier",
  "confirmation that resources were allocated", "IMS restoration", "enhanced P-CSCF restoration", "ATSSS", "AF sessions with required QoS", "forwarding of management information of the TSC
  user plane node and its ports", "TSCAI input information and QoS for TSC", "QoS monitoring control", "errors of policy decisions and condition data", "data rate control of a slice",
  "reports of presence in areas", "reports of errors of PCC rules", "reports of errors of session rules", "data rate control of a group", "offloading policy for a VPLMN", "local offloading
  policy", "usage control of a slice", "changes of devices behind the UE", "health of the network functions of the core"]

/-- The PCF and the SMF use the operation UpdateNotify for each of its procedures (`notificationProcedures`), as far as they support the features that the procedure needs. `about`: the procedure. -/
abbrev notificationServesItsProcedures : Rule (PolicyDeed "notification serves its procedures") where
  sources := [⟨"29.512", "4.2.3.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports the procedure with Npcf_SMPolicyControl_UpdateNotify" && notificationProcedures.contains x.about && x.holds ["it supports the features that the procedure needs"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the procedure with Npcf_SMPolicyControl_UpdateNotify", about := "health of the network functions of the core", told := [("it supports the features that the procedure needs", true)], done := true }
  broken := { nfType := "PCF", deed := "supports the procedure with Npcf_SMPolicyControl_UpdateNotify", about := "update of the policies of a session by the PCF", told := [("it supports the features that the procedure needs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationServesItsProcedures.watch : Watch notificationServesItsProcedures where read := policyDeeds "notification serves its procedures"

/-- What the PCF may do, and when. -/
def pcfMayUpdateWithoutARequestTable : List CommonDuty := [
  ⟨"provisions policies for an Individual SM Policy without a request of the SMF", [[]]⟩]
/-- The PCF may update the policies of a session without a request of the SMF, for a reason of its own or after what it learned elsewhere, such as from an AF or a CHF. (`pcfMayUpdateWithoutARequestTable`) -/
abbrev pcfMayUpdateWithoutARequest : Rule (PolicyDeed "pcf may update without a request") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayUpdateWithoutARequestTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions policies for an Individual SM Policy without a request of the SMF", done := true }
  broken := { nfType := "PCF", deed := "provisions policies for an Individual SM Policy without a request of the SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayUpdateWithoutARequest.watch : Watch pcfMayUpdateWithoutARequest where read := policyDeeds "pcf may update without a request"

/-- The `resourceUri` of the notification is the URI that the PCF gave to the policy, when it is known. -/
def namesItsPolicy {a : String} (x : PolicySent a) : Bool := (textAt x.json "resourceUri").any fun u => ((x.follows.bind (·.response)).bind fun r => headerIn r.headers "location").all (· == u)

/-- To update the policies, the PCF sends a POST to `/update` behind the `notificationUri` of the SMF. The body is a SmPolicyNotification, with the updated policies in `smPolicyDecision` and the URI of the policy in `resourceUri`. -/
abbrev updateIsNotifiedToTheSmf : Rule (PolicySent "update is notified to the smf") where
  sources := [⟨"29.512", "4.2.3.1"⟩, ⟨"29.512", "4.2.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isRequest && x.byNf && x.intent == some .notifyUpdate
  demands x := fitsPolicyOp x .notifyUpdate && hasItsBody x && x.json.has "smPolicyDecision" && namesItsPolicy x
  respected := { sent := policyAsk .notifyUpdate "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"smPolicyDecision\":{}}", intent := some .notifyUpdate, follows := some (policyCreation "{\"notificationUri\":\"https://smf1.example.com/notify/7\"}") }
  broken := { sent := policyAsk .notifyUpdate "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p8\",\"smPolicyDecision\":{}}", intent := some .notifyUpdate, follows := some (policyCreation "{\"notificationUri\":\"https://smf1.example.com/notify/7\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsNotifiedToTheSmf.watch : Watch updateIsNotifiedToTheSmf where read := policyMessages "update is notified to the smf"

/-- What the PCF may do, and when. -/
def pcfMayAskForTheEndTable : List CommonDuty := [
  ⟨"asks the SMF to terminate the PDU session and to delete its Individual SM Policy", [["a trigger inside the PCF calls for it"], ["a trigger from the UDR calls for it"], ["a POST from the SMF gives a reason for it"]]⟩]
/-- The PCF may ask to end the PDU session and delete its policy: because of a trigger of its own or from the UDR, or when a POST of the SMF gives it a reason, such as a used up quota. (`pcfMayAskForTheEndTable`) -/
abbrev pcfMayAskForTheEnd : Rule (PolicyDeed "pcf may ask for the end") where
  sources := [⟨"29.512", "4.2.3.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayAskForTheEndTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks the SMF to terminate the PDU session and to delete its Individual SM Policy", told := [("a trigger inside the PCF calls for it", true)], done := true }
  broken := { nfType := "PCF", deed := "asks the SMF to terminate the PDU session and to delete its Individual SM Policy", told := [("a POST from the SMF gives a reason for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayAskForTheEnd.watch : Watch pcfMayAskForTheEnd where read := policyDeeds "pcf may ask for the end"

/-- To ask for the end of the policy association, the PCF sends a POST to `/terminate` behind the `notificationUri` of the SMF. The body is a TerminationNotification, with the URI of the policy in `resourceUri` and the reason in `cause`. -/
abbrev endIsAskedForAtTheSmf : Rule (PolicySent "end is asked for at the smf") where
  sources := [⟨"29.512", "4.2.3.1"⟩, ⟨"29.512", "4.2.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isRequest && x.byNf && x.intent == some .notifyTermination
  demands x := fitsPolicyOp x .notifyTermination && hasItsBody x && x.json.has "cause" && namesItsPolicy x
  respected := { sent := policyAsk .notifyTermination "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"cause\":\"UNSPECIFIED\"}", intent := some .notifyTermination, follows := some (policyCreation "{\"notificationUri\":\"https://smf1.example.com/notify/7\"}") }
  broken := { sent := policyAsk .notifyTermination "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\"}", intent := some .notifyTermination, follows := some (policyCreation "{\"notificationUri\":\"https://smf1.example.com/notify/7\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endIsAskedForAtTheSmf.watch : Watch endIsAskedForAtTheSmf where read := policyMessages "end is asked for at the smf"

/-- What the PCF does, and when. -/
def temporalInvalidityIsEvaluatedTable : List CommonDuty := [
  ⟨"evaluates the temporal invalidity conditions of the request of the AF", [["the PCF received temporal invalidity conditions as part of the QoS that an AF requested"]]⟩]
/-- When an AF asks for a QoS and says at which times this does not apply, the PCF evaluates these conditions. (`temporalInvalidityIsEvaluatedTable`) -/
abbrev temporalInvalidityIsEvaluated : Rule (PolicyDeed "temporal invalidity is evaluated") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled temporalInvalidityIsEvaluatedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "evaluates the temporal invalidity conditions of the request of the AF", told := [("the PCF received temporal invalidity conditions as part of the QoS that an AF requested", true)], done := true }
  broken := { nfType := "PCF", deed := "evaluates the temporal invalidity conditions of the request of the AF", told := [("the PCF received temporal invalidity conditions as part of the QoS that an AF requested", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporalInvalidityIsEvaluated.watch : Watch temporalInvalidityIsEvaluated where read := policyDeeds "temporal invalidity is evaluated"

/-- What the PCF may do, and when. -/
def temporalInvalidityMayChangePoliciesTable : List CommonDuty := [
  ⟨"informs the SMF to install the policy decisions concerned", [["the PCF evaluated the temporal invalidity conditions of the request of the AF", "the result of the evaluation calls for it"]]⟩,
  ⟨"informs the SMF to modify the policy decisions concerned", [["the PCF evaluated the temporal invalidity conditions of the request of the AF", "the result of the evaluation calls for it"]]⟩,
  ⟨"informs the SMF to remove the policy decisions concerned", [["the PCF evaluated the temporal invalidity conditions of the request of the AF", "the result of the evaluation calls for it"]]⟩]
/-- After the evaluation, the PCF may have the SMF install, modify or remove the policy decisions concerned. (`temporalInvalidityMayChangePoliciesTable`) -/
abbrev temporalInvalidityMayChangePolicies : Rule (PolicyDeed "temporal invalidity may change policies") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled temporalInvalidityMayChangePoliciesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "informs the SMF to install the policy decisions concerned", told := [("the PCF evaluated the temporal invalidity conditions of the request of the AF", true), ("the result of the evaluation calls for it", true)], done := true }
  broken := { nfType := "PCF", deed := "informs the SMF to remove the policy decisions concerned", told := [("the PCF evaluated the temporal invalidity conditions of the request of the AF", true), ("the result of the evaluation calls for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporalInvalidityMayChangePolicies.watch : Watch temporalInvalidityMayChangePolicies where read := policyDeeds "temporal invalidity may change policies"

/-! ## Answers of the SMF -/

/-- After a successful update of the policies, the SMF answers 200 with a UeCampingRep if the PCF provisioned policy control request triggers for which it has values to give, and otherwise 204 without a body. The table of triggers that the clause names is that of UeCampingRep. -/
abbrev successfulUpdateIsAnswered : Rule (PolicySent "successful update is answered") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is "the policies were updated successfully" && (x.is "the PCF provisioned a trigger for which the SMF has a value that applies now" || x.isNot "the PCF provisioned a trigger for which the SMF has a value that applies now")
  demands x := if x.is "the PCF provisioned a trigger for which the SMF has a value that applies now" then x.status == 200 && (Json.read x.sent.body).any (policyBook.fitsType "UeCampingRep") else x.status == 204 && x.sent.body.isEmpty
  respected := { sent := policyAnswer .notifyUpdate 200 "{\"accessType\":\"3GPP_ACCESS\"}", told := [("the policies were updated successfully", true), ("the PCF provisioned a trigger for which the SMF has a value that applies now", true)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [("the policies were updated successfully", true), ("the PCF provisioned a trigger for which the SMF has a value that applies now", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successfulUpdateIsAnswered.watch : Watch successfulUpdateIsAnswered where read := policyMessages "successful update is answered"

/-- When the SMF accepts the request to end the policy association, it answers 204. -/
abbrev acceptedEndIsAnswered : Rule (PolicySent "accepted end is answered") where
  sources := [⟨"29.512", "4.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyTermination] && x.byNf && x.is "the SMF accepts the request"
  demands x := x.status == 204
  respected := { sent := policyAnswer .notifyTermination 204, told := [("the SMF accepts the request", true)] }
  broken := { sent := policyAnswer .notifyTermination 200 "{}", told := [("the SMF accepts the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedEndIsAnswered.watch : Watch acceptedEndIsAnswered where read := policyMessages "accepted end is answered"

/-- What the SMF does, and when. -/
def acceptedEndIsCarriedOutTable : List CommonDuty := [
  ⟨"invokes Npcf_SMPolicyControl_Delete as 29.512 4.2.5 says", [["the SMF processed the request to terminate the policy association successfully"]]⟩,
  ⟨"initiates the termination of the PDU session as 29.502 says", [["the SMF processed the request to terminate the policy association successfully"]]⟩]
/-- After it processed the request to end the policy association, the SMF invokes the operation Delete of 4.2.5, and starts to end the PDU session as 29.502 says. (`acceptedEndIsCarriedOutTable`) -/
abbrev acceptedEndIsCarriedOut : Rule (PolicyDeed "accepted end is carried out") where
  sources := [⟨"29.512", "4.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled acceptedEndIsCarriedOutTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes Npcf_SMPolicyControl_Delete as 29.512 4.2.5 says", told := [("the SMF processed the request to terminate the policy association successfully", true)], done := true }
  broken := { nfType := "SMF", deed := "initiates the termination of the PDU session as 29.502 says", told := [("the SMF processed the request to terminate the policy association successfully", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedEndIsCarriedOut.watch : Watch acceptedEndIsCarriedOut where read := policyDeeds "accepted end is carried out"

/-- What the SMF does, and when. -/
def errorsOfNotificationsAreAnsweredTable : List CommonDuty := [
  ⟨"sends an HTTP error response as 29.512 5.7 says", [["an error occurs while the SMF processes the update of the policies"], ["an error occurs while the SMF processes the request to terminate the policy association"]]⟩]
/-- When an error occurs while the SMF processes a notification of the PCF, it sends an error answer as 5.7 says. (`errorsOfNotificationsAreAnsweredTable`) -/
abbrev errorsOfNotificationsAreAnswered : Rule (PolicyDeed "errors of notifications are answered") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled errorsOfNotificationsAreAnsweredTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends an HTTP error response as 29.512 5.7 says", told := [("an error occurs while the SMF processes the update of the policies", true)], done := true }
  broken := { nfType := "SMF", deed := "sends an HTTP error response as 29.512 5.7 says", told := [("an error occurs while the SMF processes the request to terminate the policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorsOfNotificationsAreAnswered.watch : Watch errorsOfNotificationsAreAnswered where read := policyDeeds "errors of notifications are answered"

/-- With ES3XX, when the SMF finds that a notification has to go elsewhere, it answers with a redirection, 307 or 308 with a Location header, as 29.500 6.10.9 says. -/
abbrev notificationsAreRedirected : Rule (PolicySent "notifications are redirected") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate, .notifyTermination] && x.byNf && x.is (feature "ES3XX") && x.is "the SMF determined that the request has to be redirected"
  demands x := (x.status == 307 || x.status == 308) && (x.header "location").isSome
  respected := { sent := policyAnswer .notifyUpdate 307 "" [("location", "https://smf2.example.com/notify/7/update")], told := [(feature "ES3XX", true), ("the SMF determined that the request has to be redirected", true)] }
  broken := { sent := policyAnswer .notifyTermination 204, told := [(feature "ES3XX", true), ("the SMF determined that the request has to be redirected", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsAreRedirected.watch : Watch notificationsAreRedirected where read := policyMessages "notifications are redirected"

/-- The application error in `cause` of the `error` of an ErrorReport. -/
def errorCause {a : String} (x : PolicySent a) : Option String := ((x.json.values "error").head?).bind (textAt · "cause")

/-- When another procedure collides with the update of the policies, such as a handover to EPS, and the SMF cannot tell that the request is handled safely, it answers 400 with PENDING_TRANSACTION as the `cause` in `error`. -/
abbrev collidingUpdateIsRefused : Rule (PolicySent "colliding update is refused") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is "an ongoing procedure collides with the update of the policies" && x.isNot "the SMF can determine that the request is handled safely"
  demands x := x.status == 400 && errorCause x == some "PENDING_TRANSACTION"
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"PENDING_TRANSACTION\"}}", told := [("an ongoing procedure collides with the update of the policies", true), ("the SMF can determine that the request is handled safely", false)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [("an ongoing procedure collides with the update of the policies", true), ("the SMF can determine that the request is handled safely", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidingUpdateIsRefused.watch : Watch collidingUpdateIsRefused where read := policyMessages "colliding update is refused"

/-! ## Rules that fail -/

/-- The application errors for rules that fail: two for PCC rules alone; two for PCC rules and session rules with the feature SessionRuleErrorHandling. None when it is not known whether the feature is in use. -/
def ruleErrors {a : String} (x : PolicySent a) : List String := if x.is (feature "SessionRuleErrorHandling") then ["RULE_PERMANENT_ERROR", "RULE_TEMPORARY_ERROR"] else
  if x.isNot (feature "SessionRuleErrorHandling") then ["PCC_RULE_EVENT", "PCC_QOS_FLOW_EVENT"] else []
/-- PCC rules failed, or with the feature session rules did. -/
def rulesFailed {a : String} (x : PolicySent a) : Bool := !(ruleErrors x).isEmpty && (x.is "PCC rules of the request failed the validation" || x.is (feature "SessionRuleErrorHandling") && x.is "session rules of the request failed the validation")
/-- The reports of the rules that failed are there, for PCC rules and for session rules, in one of these objects. -/
def reportsTheRules {a : String} (x : PolicySent a) (l : List Json) : Bool := (!x.is "PCC rules of the request failed the validation" || l.any (standsAt · (["ruleReports"], ""))) &&
  (!(x.is (feature "SessionRuleErrorHandling") && x.is "session rules of the request failed the validation") || l.any (standsAt · (["sessRuleReports"], "")))
/-- The objects of a body that is an array. -/
def objectsOf (j : Json) : List Json := match j with | .array l => l | _ => []

/-- When no rule that the PCF sent passes the validation, the SMF refuses the request with 400 and an ErrorReport. Its `error` has the `cause` PCC_RULE_EVENT or PCC_QOS_FLOW_EVENT, or with SessionRuleErrorHandling RULE_PERMANENT_ERROR or RULE_TEMPORARY_ERROR. The PCC rules that failed are in `ruleReports`; with this feature, the session rules are in `sessRuleReports`. -/
abbrev updateIsRefusedWhenEveryRuleFails : Rule (PolicySent "update is refused when every rule fails") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is "no rule of the request passed the validation" && rulesFailed x
  demands x := x.status == 400 && (errorCause x).any (ruleErrors x).contains && reportsTheRules x [x.json]
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"PCC_RULE_EVENT\"},\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}]}", told := [("no rule of the request passed the validation", true), ("PCC rules of the request failed the validation", true), (feature "SessionRuleErrorHandling", false)] }
  broken := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"RULE_PERMANENT_ERROR\"},\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}]}", told := [("no rule of the request passed the validation", true), ("PCC rules of the request failed the validation", true), ("session rules of the request failed the validation", true), (feature "SessionRuleErrorHandling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsRefusedWhenEveryRuleFails.watch : Watch updateIsRefusedWhenEveryRuleFails where read := policyMessages "update is refused when every rule fails"

/-- When some of the rules that the PCF sent pass the validation and others do not, the SMF answers 200 with PartialSuccessReports. One has as `failureCause` PCC_RULE_EVENT or PCC_QOS_FLOW_EVENT, or with SessionRuleErrorHandling RULE_PERMANENT_ERROR or RULE_TEMPORARY_ERROR; the PCC rules that failed are in `ruleReports` and, with this feature, the session rules in `sessRuleReports` of such a report. -/
abbrev partialSuccessIsReported : Rule (PolicySent "partial success is reported") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.isNot "no rule of the request passed the validation" && rulesFailed x
  demands x := x.status == 200 && let l := (objectsOf x.json).filter fun j => (textAt j "failureCause").any (ruleErrors x).contains; !l.isEmpty && reportsTheRules x l
  respected := { sent := policyAnswer .notifyUpdate 200 "[{\"failureCause\":\"RULE_TEMPORARY_ERROR\",\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}]}]", told := [("no rule of the request passed the validation", false), ("PCC rules of the request failed the validation", true), (feature "SessionRuleErrorHandling", true)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [("no rule of the request passed the validation", false), ("PCC rules of the request failed the validation", true), (feature "SessionRuleErrorHandling", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialSuccessIsReported.watch : Watch partialSuccessIsReported where read := policyMessages "partial success is reported"

/-- What a value may have, and when. -/
def campingReportMayComeWithAPartialSuccessTable : List PolicyContent := [
  ⟨"PartialSuccessReport", ["the PCF provisioned a trigger for which the SMF has a value that applies now"], [(["ueCampingRep"], "")]⟩]
example : contentsExist campingReportMayComeWithAPartialSuccessTable = true := by decide +kernel

/-- When the PCF provisioned policy control request triggers and the SMF reports a partial success, the PartialSuccessReport may have the values that apply now in `ueCampingRep`. (`campingReportMayComeWithAPartialSuccessTable`) -/
abbrev campingReportMayComeWithAPartialSuccess : Rule (CommonValue "camping report may come with a partial success") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn campingReportMayComeWithAPartialSuccessTable x).isEmpty
  demands x := hasContents campingReportMayComeWithAPartialSuccessTable x
  respected := { type := "PartialSuccessReport", value := readJson "{\"failureCause\":\"PCC_RULE_EVENT\",\"ueCampingRep\":{\"accessType\":\"3GPP_ACCESS\"}}", told := [("the PCF provisioned a trigger for which the SMF has a value that applies now", true)] }
  broken := { type := "PartialSuccessReport", value := readJson "{\"failureCause\":\"PCC_RULE_EVENT\"}", told := [("the PCF provisioned a trigger for which the SMF has a value that applies now", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def campingReportMayComeWithAPartialSuccess.watch : Watch campingReportMayComeWithAPartialSuccess where read := valuesInMessages policyBook "camping report may come with a partial success"

/-- Of several PartialSuccessReports with different values of `failureCause`, only one has `ueCampingRep`. -/
abbrev oneReportHasTheCampingReport : Rule (PolicySent "one report has the camping report") where
  sources := [⟨"29.512", "4.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && 1 < (objectsOf x.json).length && (objectsOf x.json).any (·.has "ueCampingRep")
  demands x := ((objectsOf x.json).filter (·.has "ueCampingRep")).length == 1
  respected := { sent := policyAnswer .notifyUpdate 200 "[{\"failureCause\":\"RULE_PERMANENT_ERROR\",\"ueCampingRep\":{\"accessType\":\"3GPP_ACCESS\"}},{\"failureCause\":\"RULE_TEMPORARY_ERROR\"}]" }
  broken := { sent := policyAnswer .notifyUpdate 200 "[{\"failureCause\":\"RULE_PERMANENT_ERROR\",\"ueCampingRep\":{\"accessType\":\"3GPP_ACCESS\"}},{\"failureCause\":\"RULE_TEMPORARY_ERROR\",\"ueCampingRep\":{\"accessType\":\"3GPP_ACCESS\"}}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneReportHasTheCampingReport.watch : Watch oneReportHasTheCampingReport where read := policyMessages "one report has the camping report"

/-- What a value has, and when. -/
def failedRuleContents : List PolicyContent := [
  ⟨"RuleReport", ["it reports rules that could not be installed, activated or modified"], [(["pccRuleIds"], "")]⟩,
  ⟨"RuleReport", ["it reports rules that could not be installed, activated or modified"], [(["failureCode"], "")]⟩,
  ⟨"RuleReport", ["it reports rules that could not be installed, activated or modified"], [(["ruleStatus"], "")]⟩,
  ⟨"SessionRuleReport", ["it reports rules that could not be installed, activated or modified"], [(["ruleIds"], "")]⟩,
  ⟨"SessionRuleReport", ["it reports rules that could not be installed, activated or modified"], [(["sessRuleFailureCode"], "")]⟩,
  ⟨"SessionRuleReport", ["it reports rules that could not be installed, activated or modified"], [(["ruleStatus"], "")]⟩,
  ⟨"RuleReport", ["it reports rules that could not be installed, activated or modified", "the rules were not installed successfully before"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"SessionRuleReport", ["it reports rules that could not be installed, activated or modified", "the rules were not installed successfully before"], [(["ruleStatus"], "INACTIVE")]⟩]
example : contentsExist failedRuleContents = true := by decide +kernel

/-- A report of rules that the SMF could not install, activate or modify names the rules, says why in a failure code, and gives their status, INACTIVE for new rules: for PCC rules `pccRuleIds`, `failureCode` and `ruleStatus` of a RuleReport; for session rules `ruleIds`, `sessRuleFailureCode` and `ruleStatus` of a SessionRuleReport. (`failedRuleContents`) -/
abbrev reportNamesTheFailedRules : Rule (CommonValue "report names the failed rules") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩, ⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn failedRuleContents x).isEmpty
  demands x := hasContents failedRuleContents x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("it reports rules that could not be installed, activated or modified", true), ("the rules were not installed successfully before", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"ACTIVE\",\"sessRuleFailureCode\":\"NF_MAL\"}", told := [("it reports rules that could not be installed, activated or modified", true), ("the rules were not installed successfully before", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportNamesTheFailedRules.watch : Watch reportNamesTheFailedRules where read := valuesInMessages policyBook "report names the failed rules"

/-- What the SMF does, and when. -/
def existingRuleSurvivesAFailedChangeTable : List CommonDuty := [
  ⟨"keeps the PCC rule active without any modification", [["the modification of an active PCC rule failed", (notSo "the reason for the failure affects the existing rule too")]]⟩,
  ⟨"keeps the session rule provisioned without any modification", [["the modification of a provisioned session rule failed", (notSo "the reason for the failure affects the existing rule too")]]⟩,
  ⟨"reports the failure of the modification of the PCC rule to the PCF", [["the modification of an active PCC rule failed"]]⟩,
  ⟨"reports the failure of the modification of the session rule to the PCF", [["the modification of a provisioned session rule failed"]]⟩]
/-- When the SMF cannot modify a rule that is in force, it keeps the rule as it was, unless the reason for the failure also affects the existing rule. It reports the failure to the PCF; for a PCC rule, this is said in 4.2.4.15. (`existingRuleSurvivesAFailedChangeTable`) -/
abbrev existingRuleSurvivesAFailedChange : Rule (PolicyDeed "existing rule survives a failed change") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩, ⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled existingRuleSurvivesAFailedChangeTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the PCC rule active without any modification", told := [("the modification of an active PCC rule failed", true), ("the reason for the failure affects the existing rule too", false)], done := true }
  broken := { nfType := "SMF", deed := "reports the failure of the modification of the session rule to the PCF", told := [("the modification of a provisioned session rule failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingRuleSurvivesAFailedChange.watch : Watch existingRuleSurvivesAFailedChange where read := policyDeeds "existing rule survives a failed change"

/-- What the SMF does not do, and when. -/
def removalNeverFailsTable : List CommonDuty := [
  ⟨"lets the removal fail", [["a PCC rule is removed"], ["a session rule is removed"], ["a policy decision is removed"], ["condition data are removed"]]⟩]
/-- The removal of a PCC rule, of a session rule, of a policy decision or of condition data does not fail, even when the procedures with the UE do. (`removalNeverFailsTable`) -/
abbrev removalNeverFails : Rule (PolicyDeed "removal never fails") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩, ⟨"29.512", "4.2.3.26.1"⟩, ⟨"29.512", "4.2.3.26.2"⟩, ⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩, ⟨"29.512", "4.2.4.26.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled removalNeverFailsTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "lets the removal fail", told := [("a PCC rule is removed", true)], done := false }
  broken := { nfType := "SMF", deed := "lets the removal fail", told := [("condition data are removed", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalNeverFails.watch : Watch removalNeverFails where read := policyDeeds "removal never fails"

/-- What the SMF does, and when. -/
def removalIsMadeUpForLaterTable : List CommonDuty := [
  ⟨"keeps the information on the removal", [["a PCC rule is removed", "the procedures of the PDU session with the UE failed"], ["a session rule is removed", "the procedures of the PDU session with the UE failed"]]⟩,
  ⟨"carries out the procedures of the PDU session with the UE", [["a PCC rule is removed", "the procedures of the PDU session with the UE failed before", "the procedures are possible now"], ["a session rule is removed", "the procedures of the PDU session with the UE failed before", "the procedures are possible now"]]⟩]
/-- When the procedures of the PDU session with the UE fail after the removal of a rule, the SMF keeps the information on the removal and carries out these procedures when it can. (`removalIsMadeUpForLaterTable`) -/
abbrev removalIsMadeUpForLater : Rule (PolicyDeed "removal is made up for later") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩, ⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled removalIsMadeUpForLaterTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the information on the removal", told := [("a PCC rule is removed", true), ("the procedures of the PDU session with the UE failed", true)], done := true }
  broken := { nfType := "SMF", deed := "carries out the procedures of the PDU session with the UE", told := [("a session rule is removed", true), ("the procedures of the PDU session with the UE failed before", true), ("the procedures are possible now", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalIsMadeUpForLater.watch : Watch removalIsMadeUpForLater where read := policyDeeds "removal is made up for later"

/-- What the PCF may do, and when. -/
def pcfMayReactToAFailureTable : List CommonDuty := [
  ⟨"retains the old rule", [["the failureCode of a RuleReport calls for it"], ["the failureCode and the contVer of a RuleReport call for it"], ["the sessRuleFailureCode of a SessionRuleReport calls for it"]]⟩,
  ⟨"installs again the old rule", [["the failureCode of a RuleReport calls for it"], ["the failureCode and the contVer of a RuleReport call for it"], ["the sessRuleFailureCode of a SessionRuleReport calls for it"]]⟩,
  ⟨"modifies the old rule", [["the failureCode of a RuleReport calls for it"], ["the failureCode and the contVer of a RuleReport call for it"], ["the sessRuleFailureCode of a SessionRuleReport calls for it"]]⟩,
  ⟨"removes the old rule", [["the failureCode of a RuleReport calls for it"], ["the failureCode and the contVer of a RuleReport call for it"], ["the sessRuleFailureCode of a SessionRuleReport calls for it"]]⟩,
  ⟨"takes another action for the old rule", [["the failureCode of a RuleReport calls for it"], ["the failureCode and the contVer of a RuleReport call for it"], ["the sessRuleFailureCode of a SessionRuleReport calls for it"]]⟩]
/-- From the failure code of a rule, and for a PCC rule also from the versions of its content where there are any, the PCF may decide what to do with the old rule: keep it, install it again, modify it, remove it, or something else. (`pcfMayReactToAFailureTable`) -/
abbrev pcfMayReactToAFailure : Rule (PolicyDeed "pcf may react to a failure") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.3.20"⟩, ⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayReactToAFailureTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "retains the old rule", told := [("the failureCode of a RuleReport calls for it", true)], done := true }
  broken := { nfType := "PCF", deed := "takes another action for the old rule", told := [("the sessRuleFailureCode of a SessionRuleReport calls for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayReactToAFailure.watch : Watch pcfMayReactToAFailure where read := policyDeeds "pcf may react to a failure"

/-- What a value has, and when. -/
def failedVersionsAreReportedTable : List PolicyContent := [
  ⟨"RuleReport", [(feature "RuleVersioning"), "the PCF gave contVer for the PCC rule", "the resource allocation for the PCC rule failed"], [(["contVers"], "")]⟩]
example : contentsExist failedVersionsAreReportedTable = true := by decide +kernel

/-- With RuleVersioning, when the PCF gave the PCC rule a `contVer` and its resources could not be allocated, the RuleReport has `contVers`. (`failedVersionsAreReportedTable`) -/
abbrev failedVersionsAreReported : Rule (CommonValue "failed versions are reported") where
  sources := [⟨"29.512", "4.2.3.16"⟩, ⟨"29.512", "4.2.4.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn failedVersionsAreReportedTable x).isEmpty
  demands x := hasContents failedVersionsAreReportedTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\",\"contVers\":[1]}", told := [(feature "RuleVersioning", true), ("the PCF gave contVer for the PCC rule", true), ("the resource allocation for the PCC rule failed", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [(feature "RuleVersioning", true), ("the PCF gave contVer for the PCC rule", true), ("the resource allocation for the PCC rule failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedVersionsAreReported.watch : Watch failedVersionsAreReported where read := valuesInMessages policyBook "failed versions are reported"

/-! ## Policy decisions and condition data that fail -/

/-- Policy decisions or condition data to which no rule refers failed, with the feature for it; or, with ExtPolicyDecisionErrorHandling, other policy decisions did. -/
def decisionsFailed {a : String} (x : PolicySent a) : Bool := x.is "policy decisions or condition data to which no rule refers failed" && (x.is (feature "PolicyDecisionErrorHandling") || x.is (feature "ExtPolicyDecisionErrorHandling")) ||
  x.is "other policy decisions failed" && x.is (feature "ExtPolicyDecisionErrorHandling")
/-- One of the reports of a partial success tells of decisions that failed: POL_DEC_ERROR as `failureCause` with `policyDecFailureReports`. -/
def reportsDecisions (j : Json) : Bool := (objectsOf j).any fun r => textAt r "failureCause" == some "POL_DEC_ERROR" && standsAt r (["policyDecFailureReports"], "")

/-- When policy decisions or condition data to which no rule refers failed, with PolicyDecisionErrorHandling, or other policy decisions did, with ExtPolicyDecisionErrorHandling, and the SMF has to refuse the request, it answers 400 with an ErrorReport that has the kinds of what failed in `polDecFailureReports`. -/
abbrev failedDecisionsRefuseTheRequest : Rule (PolicySent "failed decisions refuse the request") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.26.1"⟩, ⟨"29.512", "4.2.3.26.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && decisionsFailed x && x.is "the SMF has to reject the request"
  demands x := x.status == 400 && standsAt x.json (["polDecFailureReports"], "")
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"RULE_PERMANENT_ERROR\"},\"polDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "PolicyDecisionErrorHandling", true), ("policy decisions or condition data to which no rule refers failed", true), ("the SMF has to reject the request", true)] }
  broken := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"RULE_PERMANENT_ERROR\"}}", told := [(feature "ExtPolicyDecisionErrorHandling", true), ("other policy decisions failed", true), ("the SMF has to reject the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsRefuseTheRequest.watch : Watch failedDecisionsRefuseTheRequest where read := policyMessages "failed decisions refuse the request"

/-- With PolicyDecisionErrorHandling and without ExtPolicyDecisionErrorHandling, when policy decisions or condition data to which no rule refers failed, and the SMF neither has to refuse the request nor has anything else to report, it answers 200 with an array of PolicyDecisionFailureCode. -/
abbrev failedDecisionsAreReportedAlone : Rule (PolicySent "failed decisions are reported alone") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.26.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is "policy decisions or condition data to which no rule refers failed" && x.is (feature "PolicyDecisionErrorHandling") && x.isNot (feature "ExtPolicyDecisionErrorHandling") && x.isNot "the SMF has to reject the request" && x.isNot "the SMF has other failures of a partial success to report"
  demands x := x.status == 200 && !(objectsOf x.json).isEmpty && (objectsOf x.json).all (policyBook.fitsType "PolicyDecisionFailureCode")
  respected := { sent := policyAnswer .notifyUpdate 200 "[\"QOS_DECS_ERR\"]", told := [(feature "PolicyDecisionErrorHandling", true), (feature "ExtPolicyDecisionErrorHandling", false), ("policy decisions or condition data to which no rule refers failed", true), ("the SMF has to reject the request", false), ("the SMF has other failures of a partial success to report", false)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [(feature "PolicyDecisionErrorHandling", true), (feature "ExtPolicyDecisionErrorHandling", false), ("policy decisions or condition data to which no rule refers failed", true), ("the SMF has to reject the request", false), ("the SMF has other failures of a partial success to report", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsAreReportedAlone.watch : Watch failedDecisionsAreReportedAlone where read := policyMessages "failed decisions are reported alone"

/-- When policy decisions or condition data to which no rule refers failed, or with ExtPolicyDecisionErrorHandling other policy decisions, and the SMF does not have to refuse the request, it answers 200 with PartialSuccessReports; one has POL_DEC_ERROR as `failureCause` and the kinds of what failed in `policyDecFailureReports`. Without ExtPolicyDecisionErrorHandling, this is so when there are also other failures to report. -/
abbrev failedDecisionsComeWithAPartialSuccess : Rule (PolicySent "failed decisions come with a partial success") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.26.1"⟩, ⟨"29.512", "4.2.3.26.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && decisionsFailed x && x.isNot "the SMF has to reject the request" && (x.is (feature "ExtPolicyDecisionErrorHandling") || x.is "the SMF has other failures of a partial success to report")
  demands x := x.status == 200 && reportsDecisions x.json
  respected := { sent := policyAnswer .notifyUpdate 200 "[{\"failureCause\":\"POL_DEC_ERROR\",\"policyDecFailureReports\":[\"QOS_DECS_ERR\"]}]", told := [(feature "ExtPolicyDecisionErrorHandling", true), ("other policy decisions failed", true), ("the SMF has to reject the request", false)] }
  broken := { sent := policyAnswer .notifyUpdate 200 "[\"QOS_DECS_ERR\"]", told := [(feature "PolicyDecisionErrorHandling", true), ("policy decisions or condition data to which no rule refers failed", true), ("the SMF has to reject the request", false), ("the SMF has other failures of a partial success to report", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsComeWithAPartialSuccess.watch : Watch failedDecisionsComeWithAPartialSuccess where read := policyMessages "failed decisions come with a partial success"

/-- With Ext2PolicyDecisionErrorHandling, when the PCF sent neither PCC rules nor session rules, and all the policy decisions and condition data that it sent failed, the SMF answers 400 with an ErrorReport that has POL_DEC_ERROR as `cause` in `error`. -/
abbrev failedDecisionsAloneHaveTheirError : Rule (PolicySent "failed decisions alone have their error") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.26.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is (feature "Ext2PolicyDecisionErrorHandling") && x.is "the PCF sent neither PCC rules nor session rules" && x.is "all the policy decisions and condition data of the request failed"
  demands x := x.status == 400 && errorCause x == some "POL_DEC_ERROR"
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"POL_DEC_ERROR\"},\"polDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "Ext2PolicyDecisionErrorHandling", true), ("the PCF sent neither PCC rules nor session rules", true), ("all the policy decisions and condition data of the request failed", true)] }
  broken := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"PCC_RULE_EVENT\"},\"polDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "Ext2PolicyDecisionErrorHandling", true), ("the PCF sent neither PCC rules nor session rules", true), ("all the policy decisions and condition data of the request failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsAloneHaveTheirError.watch : Watch failedDecisionsAloneHaveTheirError where read := policyMessages "failed decisions alone have their error"

/-- What a value may have, and when. -/
def invalidParametersMayBeDetailedTable : List PolicyContent := [
  ⟨"PartialSuccessReport", [(feature "ExtPolicyDecisionErrorHandling"), (has "policyDecFailureReports")], [(["invalidPolicyDecs"], "")]⟩,
  ⟨"ErrorReport", [(feature "ExtPolicyDecisionErrorHandling"), (has "polDecFailureReports")], [(["invalidPolicyDecs"], "")]⟩]
example : contentsExist invalidParametersMayBeDetailedTable = true := by decide +kernel

/-- With ExtPolicyDecisionErrorHandling, the report of policy decisions or condition data that failed may give details in `invalidPolicyDecs`. (`invalidParametersMayBeDetailedTable`) -/
abbrev invalidParametersMayBeDetailed : Rule (CommonValue "invalid parameters may be detailed") where
  sources := [⟨"29.512", "4.2.3.2"⟩, ⟨"29.512", "4.2.3.26.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn invalidParametersMayBeDetailedTable x).isEmpty
  demands x := hasContents invalidParametersMayBeDetailedTable x
  respected := { type := "PartialSuccessReport", value := readJson "{\"failureCause\":\"POL_DEC_ERROR\",\"policyDecFailureReports\":[\"QOS_DECS_ERR\"],\"invalidPolicyDecs\":[{\"param\":\"/qosDecs/q1\"}]}", told := [(feature "ExtPolicyDecisionErrorHandling", true)] }
  broken := { type := "ErrorReport", value := readJson "{\"error\":{\"cause\":\"POL_DEC_ERROR\"},\"polDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "ExtPolicyDecisionErrorHandling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidParametersMayBeDetailed.watch : Watch invalidParametersMayBeDetailed where read := valuesInMessages policyBook "invalid parameters may be detailed"

/-- What the PCF does, and when. -/
def pcfDrawsTheConsequencesTable : List CommonDuty := [
  ⟨"considers the policy decision or the condition data as removed from the SMF", [[(feature "PolicyDecisionErrorHandling"), "a policy decision or condition data of the request is of a kind that the report names"], [(feature "ExtPolicyDecisionErrorHandling"), "a policy decision or condition data of the request is of a kind that the report names"], [(feature "PolicyDecisionErrorHandling"), "the PCF sent policy decisions or condition data in the request", "the answer is 400 and its ErrorReport has no polDecFailureReports"], [(feature "ExtPolicyDecisionErrorHandling"), "the PCF sent policy decisions or condition data in the request", "the answer is 400 and its ErrorReport has no polDecFailureReports"]]⟩,
  ⟨"considers the other policy decision as not installed in the SMF", [[(feature "ExtPolicyDecisionErrorHandling"), "a new other policy decision of the request is of a kind that the report names"]]⟩,
  ⟨"considers the other policy decision as unmodified in the SMF", [[(feature "ExtPolicyDecisionErrorHandling"), "a modified other policy decision of the request is of a kind that the report names"]]⟩,
  ⟨"considers the other policy decision as deleted in the SMF", [[(feature "ExtPolicyDecisionErrorHandling"), "the request removed an other policy decision"]]⟩]
/-- What the PCF takes from the report of failures. Policy decisions and condition data of the request whose kind is reported are removed from the SMF; after an answer 400 without `polDecFailureReports`, all those of the request are. Of the other policy decisions, with ExtPolicyDecisionErrorHandling, the new ones whose kind is reported are not installed, the modified ones are as they were before, and the removed ones are deleted. (`pcfDrawsTheConsequencesTable`) -/
abbrev pcfDrawsTheConsequences : Rule (PolicyDeed "pcf draws the consequences") where
  sources := [⟨"29.512", "4.2.3.26.1"⟩, ⟨"29.512", "4.2.3.26.2"⟩, ⟨"29.512", "4.2.4.26.1"⟩, ⟨"29.512", "4.2.4.26.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfDrawsTheConsequencesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "considers the policy decision or the condition data as removed from the SMF", told := [(feature "PolicyDecisionErrorHandling", true), ("a policy decision or condition data of the request is of a kind that the report names", true)], done := true }
  broken := { nfType := "PCF", deed := "considers the other policy decision as deleted in the SMF", told := [(feature "ExtPolicyDecisionErrorHandling", true), ("the request removed an other policy decision", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfDrawsTheConsequences.watch : Watch pcfDrawsTheConsequences where read := policyDeeds "pcf draws the consequences"

end FiveG.SmPolicy
