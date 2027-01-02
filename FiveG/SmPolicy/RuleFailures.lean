import FiveG.SmPolicy.EnforcementWords
import FiveG.SmPolicy.Notification

/-! Why the SMF reports an error of a rule and with which code, and what holds while a UE is suspended or an S-GW has failed (29.512 4.2.6, B.3.3.1, B.3.3.3, B.3.4). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Errors of rules and their codes -/

/-- What the SMF does, and when. -/
def ruleErrorsAreReportedTable : List CommonDuty := [
  ⟨"reports the error of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", [["the dynamic PCC rule redirects without redirectServerAddress, and no redirect address is configured for it"], ["the traffic steering policies of the PCC rule are invalid or unknown"], ["the enforcement of the traffic steering of the PCC rule failed"], ["routeToLocs of the PCC rule is invalid, unknown or not applicable"], ["the steering of the traffic to the DNAI failed"], ["appId of the PCC rule is invalid, unknown or not applicable"], ["the update changes the mute indication of a provisioned PCC rule"], ["activationTime and deactivationTime of the PCC rule are the same"], ["the PCC rule with an activation or deactivation time is not bound to a QoS flow of a default QoS rule"]]⟩]

/-- The SMF reports the error of a PCC rule as 4.2.3.16 and 4.2.4.15 say, when: a redirection has no address, neither in the rule nor configured; its steering policies, its routes to a DNAI or its application identifier are not valid, not known or, for the last two, not applicable; the steering failed; the update changes the mute indication; the activation and the deactivation have the same time; or a PCC rule with a deferred time is not bound to a flow of a default QoS rule. (`ruleErrorsAreReportedTable`) -/
abbrev ruleErrorsAreReported : Rule (PolicyDeed "rule errors are reported") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩, ⟨"29.512", "4.2.6.2.6.1"⟩, ⟨"29.512", "4.2.6.2.6.2"⟩, ⟨"29.512", "4.2.6.2.7"⟩, ⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled ruleErrorsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the error of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", told := [("the dynamic PCC rule redirects without redirectServerAddress, and no redirect address is configured for it", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the error of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", told := [("the PCC rule with an activation or deactivation time is not bound to a QoS flow of a default QoS rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleErrorsAreReported.watch : Watch ruleErrorsAreReported where read := policyDeeds "rule errors are reported"

/-- What a value has, and when. -/
def ruleErrorsHaveTheirCodeTable : List PolicyContent := [
  ⟨"RuleReport", ["it reports this error: the dynamic PCC rule redirects without redirectServerAddress, and no redirect address is configured for it"], [(["failureCode"], "MISS_REDI_SER_ADDR")]⟩,
  ⟨"RuleReport", ["it reports this error: the traffic steering policies of the PCC rule are invalid or unknown"], [(["failureCode"], "TRAFFIC_STEERING_ERROR")]⟩,
  ⟨"RuleReport", ["it reports this error: the enforcement of the traffic steering of the PCC rule failed"], [(["failureCode"], "TRAFFIC_STEERING_ERROR")]⟩,
  ⟨"RuleReport", ["it reports this error: routeToLocs of the PCC rule is invalid, unknown or not applicable"], [(["failureCode"], "DNAI_STEERING_ERROR")]⟩,
  ⟨"RuleReport", ["it reports this error: the steering of the traffic to the DNAI failed"], [(["failureCode"], "DNAI_STEERING_ERROR")]⟩,
  ⟨"RuleReport", ["it reports this error: appId of the PCC rule is invalid, unknown or not applicable"], [(["failureCode"], "APP_ID_ERR")]⟩,
  ⟨"RuleReport", ["it reports this error: the update changes the mute indication of a provisioned PCC rule"], [(["failureCode"], "MUTE_CHG_NOT_ALLOWED")]⟩,
  ⟨"RuleReport", ["it reports this error: activationTime and deactivationTime of the PCC rule are the same"], [(["failureCode"], "INCORRECT_COND_DATA")]⟩,
  ⟨"RuleReport", ["it reports this error: the PCC rule with an activation or deactivation time is not bound to a QoS flow of a default QoS rule"], [(["failureCode"], "NO_QOS_FLOW_BOUND")]⟩,
  ⟨"SessionRuleReport", ["it reports this error: the usage monitoring data of the session rule is not that of the enforced session rule"], [(["sessRuleFailureCode"], "INCORRECT_UM")]⟩]
example : contentsExist ruleErrorsHaveTheirCodeTable = true := by decide +kernel

/-- The report of such a PCC rule has the `failureCode` for this error. A session rule whose usage monitoring data differs from that of the enforced one is reported with `sessRuleFailureCode` INCORRECT_UM. (`ruleErrorsHaveTheirCodeTable`) -/
abbrev ruleErrorsHaveTheirCode : Rule (CommonValue "rule errors have their code") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩, ⟨"29.512", "4.2.6.2.6.1"⟩, ⟨"29.512", "4.2.6.2.6.2"⟩, ⟨"29.512", "4.2.6.2.7"⟩, ⟨"29.512", "4.2.6.2.11"⟩, ⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn ruleErrorsHaveTheirCodeTable x).isEmpty
  demands x := hasContents ruleErrorsHaveTheirCodeTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"MISS_REDI_SER_ADDR\"}", told := [("it reports this error: the dynamic PCC rule redirects without redirectServerAddress, and no redirect address is configured for it", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"INACTIVE\"}", told := [("it reports this error: the usage monitoring data of the session rule is not that of the enforced session rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleErrorsHaveTheirCode.watch : Watch ruleErrorsHaveTheirCode where read := valuesInMessages policyBook "rule errors have their code"

/-! ## A suspended UE -/

/-- What a value has, and when. -/
def restorationTriggersAreProvisionedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "PolicyUpdateWhenUESuspends"), (notSo (provisioned "UE_STATUS_RESUME"))], [(["policyCtrlReqTriggers"], "UE_STATUS_RESUME")]⟩,
  ⟨"SmPolicyDecision", [(feature "SGWRest"), (notSo (provisioned "SCNN_CH"))], [(["policyCtrlReqTriggers"], "SCNN_CH")]⟩]
example : contentsExist restorationTriggersAreProvisionedTable = true := by decide +kernel

/-- With the feature PolicyUpdateWhenUESuspends, the PCF provisions the trigger UE_STATUS_RESUME, and with SGWRest the trigger SCNN_CH, at the establishment or a modification of the session, if it did not do so before. (`restorationTriggersAreProvisionedTable`) -/
abbrev restorationTriggersAreProvisioned : Rule (CommonValue "restoration triggers are provisioned") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.4.2.1"⟩, ⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn restorationTriggersAreProvisionedTable x).isEmpty
  demands x := hasContents restorationTriggersAreProvisionedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"UE_STATUS_RESUME\"]}", told := [(feature "PolicyUpdateWhenUESuspends", true), (provisioned "UE_STATUS_RESUME", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "SGWRest", true), (provisioned "SCNN_CH", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationTriggersAreProvisioned.watch : Watch restorationTriggersAreProvisioned where read := valuesInMessages policyBook "restoration triggers are provisioned"

/-- When a policy decision comes in a notification for a PDN connection kept while the UE is suspended, with PolicyUpdateWhenUESuspends, or kept during a failure of the S-GW whose restoration the MME or the S4-SGSN triggers, with SGWRest, the SMF rejects it with 400 and an ErrorReport whose `error` has the `cause` UE_STATUS_SUSPEND or AN_GW_FAILED. A decision that only removes PCC rules or session rules is excepted. -/
abbrev decisionsAreRejectedDuringAnOutage : Rule (PolicySent "decisions are rejected during an outage") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.isNot "the policy decision only removes PCC rules or session rules" && ((x.is (feature "PolicyUpdateWhenUESuspends") && x.is "the UE is suspended") || (x.is (feature "SGWRest") && x.is "the PDN connection is maintained during a failure of the S-GW" && x.is "the MME or the S4-SGSN triggers the S-GW restoration"))
  demands x := x.status == 400 && (errorCause x).any fun c => (c == "UE_STATUS_SUSPEND" && x.is (feature "PolicyUpdateWhenUESuspends") && x.is "the UE is suspended") || (c == "AN_GW_FAILED" && x.is (feature "SGWRest") && x.is "the PDN connection is maintained during a failure of the S-GW" && x.is "the MME or the S4-SGSN triggers the S-GW restoration")
  respected := { sent := policyAnswer .notifyUpdate 400 "{\"error\":{\"cause\":\"UE_STATUS_SUSPEND\"}}", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the UE is suspended", true), ("the policy decision only removes PCC rules or session rules", false)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the MME or the S4-SGSN triggers the S-GW restoration", true), ("the policy decision only removes PCC rules or session rules", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsAreRejectedDuringAnOutage.watch : Watch decisionsAreRejectedDuringAnOutage where read := policyMessages "decisions are rejected during an outage"

/-- What a value has, and when. -/
def outageReportsNameTheRulesTable : List PolicyContent := [
  ⟨"ErrorReport", [(feature "PolicyUpdateWhenUESuspends"), "the UE is suspended", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision installs or modifies PCC rules"], [(["ruleReports"], "")]⟩,
  ⟨"ErrorReport", [(feature "PolicyUpdateWhenUESuspends"), "the UE is suspended", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision modifies session rules"], [(["sessRuleReports"], "")]⟩,
  ⟨"ErrorReport", [(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision is related to PCC rules"], [(["ruleReports"], "")]⟩,
  ⟨"ErrorReport", [(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision is related to session rules"], [(["sessRuleReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "PolicyUpdateWhenUESuspends"), "the UE is suspended", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision installs or modifies PCC rules", "it reports on a policy decision of the answer to an update"], [(["ruleReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "PolicyUpdateWhenUESuspends"), "the UE is suspended", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision modifies session rules", "it reports on a policy decision of the answer to an update"], [(["sessRuleReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision is related to PCC rules", "it reports on a policy decision of the answer to an update"], [(["ruleReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration", (notSo "the policy decision only removes PCC rules or session rules"), "the policy decision is related to session rules", "it reports on a policy decision of the answer to an update"], [(["sessRuleReports"], "")]⟩]
example : contentsExist outageReportsNameTheRulesTable = true := by decide +kernel

/-- The rejection, and for a decision in the answer to an update the next update, have the PCC rules that could not be enforced in `ruleReports` and the session rules in `sessRuleReports`, except for a decision that only removes rules. (`outageReportsNameTheRulesTable`) -/
abbrev outageReportsNameTheRules : Rule (CommonValue "outage reports name the rules") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.4.2.1"⟩, ⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn outageReportsNameTheRulesTable x).isEmpty
  demands x := hasContents outageReportsNameTheRulesTable x
  respected := { type := "ErrorReport", value := readJson "{\"error\":{\"cause\":\"UE_STATUS_SUSPEND\"},\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"UE_STA_SUSP\"}]}", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the UE is suspended", true), ("the policy decision only removes PCC rules or session rules", false), ("the policy decision installs or modifies PCC rules", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the MME or the S4-SGSN triggers the S-GW restoration", true), ("the policy decision only removes PCC rules or session rules", false), ("the policy decision is related to session rules", true), ("it reports on a policy decision of the answer to an update", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outageReportsNameTheRules.watch : Watch outageReportsNameTheRules where read := valuesInMessages policyBook "outage reports name the rules"

/-- What a value has, and when. -/
def outageReportsHaveTheirCodeTable : List PolicyContent := [
  ⟨"RuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision installs them"], [(["failureCode"], "UE_STA_SUSP")]⟩,
  ⟨"RuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision installs them"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"RuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision modifies them"], [(["failureCode"], "UE_STA_SUSP")]⟩,
  ⟨"RuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision modifies them"], [(["ruleStatus"], "ACTIVE")]⟩,
  ⟨"SessionRuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision modifies them"], [(["sessRuleFailureCode"], "UE_STA_SUSP")]⟩,
  ⟨"SessionRuleReport", [(feature "PolicyUpdateWhenUESuspends"), "it reports rules that failed because the UE is suspended", "the policy decision modifies them"], [(["ruleStatus"], "ACTIVE")]⟩,
  ⟨"RuleReport", [(feature "SGWRest"), "it reports rules that failed because of the failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration"], [(["failureCode"], "AN_GW_FAILE")]⟩,
  ⟨"SessionRuleReport", [(feature "SGWRest"), "it reports rules that failed because of the failure of the S-GW", "the MME or the S4-SGSN triggers the S-GW restoration"], [(["sessRuleFailureCode"], "AN_GW_FAILED")]⟩]
example : contentsExist outageReportsHaveTheirCodeTable = true := by decide +kernel

/-- Each of these reports has the code of the outage: UE_STA_SUSP while the UE is suspended, for PCC rules with the status INACTIVE after an installation and ACTIVE after a modification, and for session rules with the status ACTIVE after a modification; AN_GW_FAILE for PCC rules and AN_GW_FAILED for session rules after a failure of the S-GW whose restoration the MME or the S4-SGSN triggers. (`outageReportsHaveTheirCodeTable`) -/
abbrev outageReportsHaveTheirCode : Rule (CommonValue "outage reports have their code") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.4.2.1"⟩, ⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn outageReportsHaveTheirCodeTable x).isEmpty
  demands x := hasContents outageReportsHaveTheirCodeTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"UE_STA_SUSP\"}", told := [(feature "PolicyUpdateWhenUESuspends", true), ("it reports rules that failed because the UE is suspended", true), ("the policy decision installs them", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"INACTIVE\"}", told := [(feature "SGWRest", true), ("it reports rules that failed because of the failure of the S-GW", true), ("the MME or the S4-SGSN triggers the S-GW restoration", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outageReportsHaveTheirCode.watch : Watch outageReportsHaveTheirCode where read := valuesInMessages policyBook "outage reports have their code"

/-- What the PCF does not do, and when. -/
def nothingIsModifiedDuringAnOutageTable : List CommonDuty := [
  ⟨"starts a modification of the policies of the PDU session", [[(feature "PolicyUpdateWhenUESuspends"), "the SMF reported UE_STA_SUSP or UE_STATUS_SUSPEND", (notSo "the UE resumed from suspension"), (notSo "the modification only removes PCC rules or session rules")], [(feature "SGWRest"), "the SMF reported AN_GW_FAILE or AN_GW_FAILED, or anGwStatus true", (notSo "the S-GW has recovered"), (notSo "the modification only removes PCC rules")]]⟩]

/-- After UE_STA_SUSP or UE_STATUS_SUSPEND, the PCF starts no modification of the session until the UE is not suspended any more, except one that only removes PCC rules or session rules. After AN_GW_FAILE, AN_GW_FAILED or `anGwStatus` true, it starts none until the S-GW has recovered, except one that only removes PCC rules. (`nothingIsModifiedDuringAnOutageTable`) -/
abbrev nothingIsModifiedDuringAnOutage : Rule (PolicyDeed "nothing is modified during an outage") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.4.2.1"⟩, ⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled nothingIsModifiedDuringAnOutageTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "starts a modification of the policies of the PDU session", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the SMF reported UE_STA_SUSP or UE_STATUS_SUSPEND", true), ("the UE resumed from suspension", false), ("the modification only removes PCC rules or session rules", false)], done := false }
  broken := { nfType := "PCF", deed := "starts a modification of the policies of the PDU session", told := [(feature "SGWRest", true), ("the SMF reported AN_GW_FAILE or AN_GW_FAILED, or anGwStatus true", true), ("the S-GW has recovered", false), ("the modification only removes PCC rules", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingIsModifiedDuringAnOutage.watch : Watch nothingIsModifiedDuringAnOutage where read := policyDeeds "nothing is modified during an outage"

/-- What the SMF does, and when. -/
def outageEndIsReportedTable : List CommonDuty := [
  ⟨"informs the PCF with a request to update the policy association", [[(feature "PolicyUpdateWhenUESuspends"), "the UE resumed from suspension"], [(feature "SGWRest"), "the SMF reported AN_GW_FAILE or AN_GW_FAILED", "the S-GW has recovered"]]⟩]

/-- When the UE is not suspended any more, the SMF informs the PCF. When the S-GW has recovered and the SMF indicated its failure before, it informs the PCF too. (`outageEndIsReportedTable`) -/
abbrev outageEndIsReported : Rule (PolicyDeed "outage end is reported") where
  sources := [⟨"29.512", "B.3.3.1"⟩, ⟨"29.512", "B.3.4.2.2"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled outageEndIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "informs the PCF with a request to update the policy association", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the UE resumed from suspension", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF with a request to update the policy association", told := [(feature "SGWRest", true), ("the SMF reported AN_GW_FAILE or AN_GW_FAILED", true), ("the S-GW has recovered", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outageEndIsReported.watch : Watch outageEndIsReported where read := policyDeeds "outage end is reported"

/-- What a value has, and when. -/
def outageEndHasItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports that the UE resumed from suspension"], [(["repPolicyCtrlReqTriggers"], "UE_STATUS_RESUME")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "SGWRest"), "it reports that the S-GW has recovered"], [(["repPolicyCtrlReqTriggers"], "SCNN_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "SGWRest"), "it reports that the S-GW has recovered"], [(["servNfId", "anGwAddr"], "")]⟩]
example : contentsExist outageEndHasItsTriggerTable = true := by decide +kernel

/-- This update has in `repPolicyCtrlReqTriggers` UE_STATUS_RESUME for the UE, and SCNN_CH for the S-GW, with the address of the restored or new S-GW in `anGwAddr` of `servNfId`. (`outageEndHasItsTriggerTable`) -/
abbrev outageEndHasItsTrigger : Rule (CommonValue "outage end has its trigger") where
  sources := [⟨"29.512", "B.3.4.2.2"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn outageEndHasItsTriggerTable x).isEmpty
  demands x := hasContents outageEndHasItsTriggerTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_STATUS_RESUME\"]}", told := [("it reports that the UE resumed from suspension", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "SGWRest", true), ("it reports that the S-GW has recovered", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outageEndHasItsTrigger.watch : Watch outageEndHasItsTrigger where read := valuesInMessages policyBook "outage end has its trigger"

/-- What the PCF does, and when. -/
def rulesFollowTheResumptionTable : List CommonDuty := [
  ⟨"updates the SMF with PCC rules or session rules", [["the SMF reported UE_STATUS_RESUME", "the PCC rules or session rules have to change"]]⟩]

/-- After the report that the UE resumed, the PCF updates the PCC rules or session rules of the SMF when this is necessary. (`rulesFollowTheResumptionTable`) -/
abbrev rulesFollowTheResumption : Rule (PolicyDeed "rules follow the resumption") where
  sources := [⟨"29.512", "B.3.4.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled rulesFollowTheResumptionTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [("the SMF reported UE_STATUS_RESUME", true), ("the PCC rules or session rules have to change", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [("the SMF reported UE_STATUS_RESUME", true), ("the PCC rules or session rules have to change", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesFollowTheResumption.watch : Watch rulesFollowTheResumption where read := policyDeeds "rules follow the resumption"

/-- What the PCF may do, and when. -/
def recoveredGatewayMayGetRulesTable : List CommonDuty := [
  ⟨"updates the SMF with PCC rules or session rules", [[(feature "SGWRest"), "the SMF reported that the S-GW has recovered"]]⟩]

/-- After the report that the S-GW recovered, the PCF may update the SMF if necessary. (`recoveredGatewayMayGetRulesTable`) -/
abbrev recoveredGatewayMayGetRules : Rule (PolicyDeed "recovered gateway may get rules") where
  sources := [⟨"29.512", "B.3.4.9"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled recoveredGatewayMayGetRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [(feature "SGWRest", true), ("the SMF reported that the S-GW has recovered", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [(feature "SGWRest", true), ("the SMF reported that the S-GW has recovered", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveredGatewayMayGetRules.watch : Watch recoveredGatewayMayGetRules where read := policyDeeds "recovered gateway may get rules"

/-! ## A failure of the S-GW -/

/-- What the SMF does, and when. -/
def restorationByTheSmfIsUsualTable : List CommonDuty := [
  ⟨"accepts the policy decision as usual", [[(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the SMF triggers the S-GW restoration"]]⟩,
  ⟨"reports the error of the PCC rules as 29.512 4.2.4.15 says", [[(feature "SGWRest"), "the SMF triggers the S-GW restoration", "the SMF accepted the policy decision", "the policy decision is related to PCC rules", "the time that the operator configured for the PDN connection expired without its restoration"]]⟩,
  ⟨"reports the error of the session rules as 29.512 4.2.4.21 says", [[(feature "SGWRest"), "the SMF triggers the S-GW restoration", "the SMF accepted the policy decision", "the policy decision is related to session rules", "the time that the operator configured for the PDN connection expired without its restoration"]]⟩]

/-- When the SMF triggers the restoration, it accepts the policy decision as usual. If the PDN connection is not restored in the time that the operator configured, it reports the errors of the PCC rules and of the session rules, as 4.2.4.15 and 4.2.4.21 say. (`restorationByTheSmfIsUsualTable`) -/
abbrev restorationByTheSmfIsUsual : Rule (PolicyDeed "restoration by the smf is usual") where
  sources := [⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled restorationByTheSmfIsUsualTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts the policy decision as usual", told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the SMF triggers the S-GW restoration", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the error of the session rules as 29.512 4.2.4.21 says", told := [(feature "SGWRest", true), ("the SMF triggers the S-GW restoration", true), ("the SMF accepted the policy decision", true), ("the policy decision is related to session rules", true), ("the time that the operator configured for the PDN connection expired without its restoration", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationByTheSmfIsUsual.watch : Watch restorationByTheSmfIsUsual where read := policyDeeds "restoration by the smf is usual"

/-- What a value has, and when. -/
def lateFailuresHaveTheirCodeTable : List PolicyContent := [
  ⟨"RuleReport", [(feature "SGWRest"), "the SMF triggers the S-GW restoration", "it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired"], [(["failureCode"], "RES_ALLO_FAIL")]⟩,
  ⟨"SessionRuleReport", [(feature "SGWRest"), "the SMF triggers the S-GW restoration", "it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired", (notSo (feature "SessQoSModEnforcementFailure"))], [(["sessRuleFailureCode"], "SESSION_RESOURCE_ALLOCATION_FAILURE")]⟩,
  ⟨"SessionRuleReport", [(feature "SGWRest"), "the SMF triggers the S-GW restoration", "it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired", (feature "SessQoSModEnforcementFailure"), "the default QoS could not be modified"], [(["sessRuleFailureCode"], "DEFAULT_QOS_MODIFICATION_FAILURE")]⟩,
  ⟨"SessionRuleReport", [(feature "SGWRest"), "the SMF triggers the S-GW restoration", "it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired", (feature "SessQoSModEnforcementFailure"), "the session AMBR could not be modified"], [(["sessRuleFailureCode"], "SESSION_AMBR_MODIFICATION_FAILURE")]⟩]
example : contentsExist lateFailuresHaveTheirCodeTable = true := by decide +kernel

/-- These reports have `failureCode` RES_ALLO_FAIL for PCC rules, and for session rules `sessRuleFailureCode` SESSION_RESOURCE_ALLOCATION_FAILURE. With the feature SessQoSModEnforcementFailure, it is DEFAULT_QOS_MODIFICATION_FAILURE or SESSION_AMBR_MODIFICATION_FAILURE, by what could not be enforced. The clause writes the first code RESOURCE_ALLOCATION_FAILURE, a value that the data type does not have. (`lateFailuresHaveTheirCodeTable`) -/
abbrev lateFailuresHaveTheirCode : Rule (CommonValue "late failures have their code") where
  sources := [⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn lateFailuresHaveTheirCodeTable x).isEmpty
  demands x := hasContents lateFailuresHaveTheirCodeTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [(feature "SGWRest", true), ("the SMF triggers the S-GW restoration", true), ("it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"INACTIVE\"}", told := [(feature "SGWRest", true), ("the SMF triggers the S-GW restoration", true), ("it reports rules of an accepted policy decision after the time for the restoration of the PDN connection expired", true), (feature "SessQoSModEnforcementFailure", true), ("the session AMBR could not be modified", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateFailuresHaveTheirCode.watch : Watch lateFailuresHaveTheirCode where read := valuesInMessages policyBook "late failures have their code"

/-- What a value has, and when. -/
def otherRequestsTellTheFailureTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "SGWRest"), "the MME or the S4-SGSN triggers the S-GW restoration", "the restoration of the S-GW is in progress", "another event triggers the request"], [(["anGwStatus"], "true")]⟩]
example : contentsExist otherRequestsTellTheFailureTable = true := by decide +kernel

/-- While the MME or the S4-SGSN restores the S-GW, a request of the SMF to the PCF for another event has `anGwStatus` true. (`otherRequestsTellTheFailureTable`) -/
abbrev otherRequestsTellTheFailure : Rule (CommonValue "other requests tell the failure") where
  sources := [⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn otherRequestsTellTheFailureTable x).isEmpty
  demands x := hasContents otherRequestsTellTheFailureTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"anGwStatus\":true}", told := [(feature "SGWRest", true), ("the MME or the S4-SGSN triggers the S-GW restoration", true), ("the restoration of the S-GW is in progress", true), ("another event triggers the request", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "SGWRest", true), ("the MME or the S4-SGSN triggers the S-GW restoration", true), ("the restoration of the S-GW is in progress", true), ("another event triggers the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRequestsTellTheFailure.watch : Watch otherRequestsTellTheFailure where read := valuesInMessages policyBook "other requests tell the failure"

/-- What the SMF does, and when. -/
def connectionsWaitForTheirGatewayTable : List CommonDuty := [
  ⟨"maintains the PDN connection", [[(feature "SGWRest"), "the failure of the S-GW affects the PDN connection", "the PDN connection is eligible for restoration", (notSo "the time that the operator configured for the PDN connection expired without its restoration"), (notSo "the PCF terminated the policy association")]]⟩,
  ⟨"releases the PDN connection", [[(feature "SGWRest"), "the time that the operator configured for the PDN connection expired without its restoration"]]⟩,
  ⟨"informs the PCF of the termination of the policy association as 29.512 4.2.5.2 says", [[(feature "SGWRest"), "the time that the operator configured for the PDN connection expired without its restoration"]]⟩,
  ⟨"releases the GBR bearers that are not restored", [[(feature "SGWRest"), "the time that the operator configured for the GBR bearers expired without their restoration"]]⟩,
  ⟨"informs the PCF of the removal of the PCC rules as 29.512 4.2.4.7 says", [[(feature "SGWRest"), "the time that the operator configured for the GBR bearers expired without their restoration"]]⟩,
  ⟨"discards the downlink packets of the PDN connection", [[(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", (notSo "the PDN connection is restored")]]⟩,
  ⟨"deletes the PDN connection locally", [[(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the PCF terminated the policy association"]]⟩]

/-- With SGWRest, the SMF keeps the PDN connections that the failure of the S-GW affects and that can be restored, for a time that the operator can configure. When this time is over, it releases the PDN connection and informs the PCF of the end of the policy association as 4.2.5.2 says; it also releases the bearers with a guaranteed bit rate that are not restored in their own time, and reports the removal of their PCC rules as 4.2.4.7 says. It discards downlink packets for a PDN connection that is not restored yet, and deletes this PDN connection locally when the PCF ends the policy association. (`connectionsWaitForTheirGatewayTable`) -/
abbrev connectionsWaitForTheirGateway : Rule (PolicyDeed "connections wait for their gateway") where
  sources := [⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled connectionsWaitForTheirGatewayTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "maintains the PDN connection", told := [(feature "SGWRest", true), ("the failure of the S-GW affects the PDN connection", true), ("the PDN connection is eligible for restoration", true), ("the time that the operator configured for the PDN connection expired without its restoration", false), ("the PCF terminated the policy association", false)], done := true }
  broken := { nfType := "SMF", deed := "deletes the PDN connection locally", told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the PCF terminated the policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionsWaitForTheirGateway.watch : Watch connectionsWaitForTheirGateway where read := policyDeeds "connections wait for their gateway"

/-- What the SMF should do, and when. -/
def guaranteedBearersWaitTooTable : List CommonDuty := [
  ⟨"maintains the GBR bearers of the PDN connection", [[(feature "SGWRest"), "the failure of the S-GW affects the PDN connection", "the PDN connection is eligible for restoration", (notSo "the time that the operator configured for the GBR bearers expired without their restoration")]]⟩]

/-- The SMF should keep the bearers with a guaranteed bit rate of the PDN connections that can be restored for a time that the operator can configure. (`guaranteedBearersWaitTooTable`) -/
abbrev guaranteedBearersWaitToo : Rule (PolicyDeed "guaranteed bearers wait too") where
  sources := [⟨"29.512", "B.3.3.3"⟩, ⟨"29.512", "B.3.4.9"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled guaranteedBearersWaitTooTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "maintains the GBR bearers of the PDN connection", told := [(feature "SGWRest", true), ("the failure of the S-GW affects the PDN connection", true), ("the PDN connection is eligible for restoration", true), ("the time that the operator configured for the GBR bearers expired without their restoration", false)], done := true }
  broken := { nfType := "SMF", deed := "maintains the GBR bearers of the PDN connection", told := [(feature "SGWRest", true), ("the failure of the S-GW affects the PDN connection", true), ("the PDN connection is eligible for restoration", true), ("the time that the operator configured for the GBR bearers expired without their restoration", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedBearersWaitToo.watch : Watch guaranteedBearersWaitToo where read := policyDeeds "guaranteed bearers wait too"

/-! ## Packet filters and flows lost on the way to EPS -/

/-- What the SMF does, and when. -/
def rulesWithoutFiltersAreDeletedTable : List CommonDuty := [
  ⟨"deletes the PCC rule", [[(feature "PackFiltAllocPrecedence"), "the PDU session moves from 5GS to EPS", "the QoS flow of the PCC rule has no EPS bearer identity"], [(feature "PackFiltAllocPrecedence"), "the PDU session moves from 5GS to EPS", "the PCC rule has no allocated TFT packet filters"]]⟩,
  ⟨"informs the PCF of the deleted PCC rule", [[(feature "PackFiltAllocPrecedence"), "the PDU session moves from 5GS to EPS", "the QoS flow of the PCC rule has no EPS bearer identity"], [(feature "PackFiltAllocPrecedence"), "the PDU session moves from 5GS to EPS", "the PCC rule has no allocated TFT packet filters"]]⟩,
  ⟨"informs the PCF of the removal of the PCC rules as 29.512 4.2.4.12 says", [["the UE moved from 5GC to GERAN or UTRAN in EPC", "the SMF removed the PCC rules of the dedicated QoS flows that it released"]]⟩]

/-- When a session moves from 5GS to EPS and the feature PackFiltAllocPrecedence is supported, the SMF deletes the PCC rules of the QoS flows without an assigned EPS bearer, and those whose packet filters have no place in a TFT, and informs the PCF. When it removed the PCC rules of dedicated QoS flows that it released because the UE moved to GERAN or UTRAN, it informs the PCF as 4.2.4.12 says. (`rulesWithoutFiltersAreDeletedTable`) -/
abbrev rulesWithoutFiltersAreDeleted : Rule (PolicyDeed "rules without filters are deleted") where
  sources := [⟨"29.512", "B.3.4.0"⟩, ⟨"29.512", "B.3.4.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled rulesWithoutFiltersAreDeletedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "deletes the PCC rule", told := [(feature "PackFiltAllocPrecedence", true), ("the PDU session moves from 5GS to EPS", true), ("the QoS flow of the PCC rule has no EPS bearer identity", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF of the removal of the PCC rules as 29.512 4.2.4.12 says", told := [("the UE moved from 5GC to GERAN or UTRAN in EPC", true), ("the SMF removed the PCC rules of the dedicated QoS flows that it released", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesWithoutFiltersAreDeleted.watch : Watch rulesWithoutFiltersAreDeleted where read := policyDeeds "rules without filters are deleted"

/-- What a value has, and when. -/
def deletedRulesAreReportedTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "PackFiltAllocPrecedence"), "it reports PCC rules deleted for lack of an EPS bearer or of TFT packet filters"], [(["ruleReports", "pccRuleIds"], "")]⟩,
  ⟨"RuleReport", [(feature "PackFiltAllocPrecedence"), "it reports PCC rules deleted for lack of an EPS bearer or of TFT packet filters"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"RuleReport", [(feature "PackFiltAllocPrecedence"), "it reports PCC rules deleted for lack of an EPS bearer or of TFT packet filters"], [(["failureCode"], "PACKET_FILTER_TFT_ALLOCATION_EXCEEDED")]⟩]
example : contentsExist deletedRulesAreReportedTable = true := by decide +kernel

/-- The update on these deleted PCC rules has them in `ruleReports`, with the status INACTIVE and the `failureCode` PACKET_FILTER_TFT_ALLOCATION_EXCEEDED. (`deletedRulesAreReportedTable`) -/
abbrev deletedRulesAreReported : Rule (CommonValue "deleted rules are reported") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn deletedRulesAreReportedTable x).isEmpty
  demands x := hasContents deletedRulesAreReportedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"]}]}", told := [(feature "PackFiltAllocPrecedence", true), ("it reports PCC rules deleted for lack of an EPS bearer or of TFT packet filters", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}", told := [(feature "PackFiltAllocPrecedence", true), ("it reports PCC rules deleted for lack of an EPS bearer or of TFT packet filters", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletedRulesAreReported.watch : Watch deletedRulesAreReported where read := valuesInMessages policyBook "deleted rules are reported"

/-- What a value may have, and when. -/
def releasedFlowsMayHaveACodeTable : List PolicyContent := [
  ⟨"RuleReport", ["it reports PCC rules removed because the UE moved from 5GC to GERAN or UTRAN in EPC"], [(["failureCode"], "RES_ALLO_FAIL")]⟩]
example : contentsExist releasedFlowsMayHaveACodeTable = true := by decide +kernel

/-- The report on PCC rules removed because the UE moved to GERAN or UTRAN may have the `failureCode` RES_ALLO_FAIL. (`releasedFlowsMayHaveACodeTable`) -/
abbrev releasedFlowsMayHaveACode : Rule (CommonValue "released flows may have acode") where
  sources := [⟨"29.512", "B.3.4.13"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn releasedFlowsMayHaveACodeTable x).isEmpty
  demands x := hasContents releasedFlowsMayHaveACodeTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("it reports PCC rules removed because the UE moved from 5GC to GERAN or UTRAN in EPC", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}", told := [("it reports PCC rules removed because the UE moved from 5GC to GERAN or UTRAN in EPC", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedFlowsMayHaveACode.watch : Watch releasedFlowsMayHaveACode where read := valuesInMessages policyBook "released flows may have acode"

end FiveG.SmPolicy
