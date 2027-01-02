import FiveG.SmPolicy.Conditions

/-! The structured data types of the session policy control service: the reports of the SMF on rules, usage, applications and QoS (29.512 5.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. Where the annex with the OpenAPI file lets a value be null, the form is `orNull`. The circumstances are written with the words of `FiveG/SmPolicy/Conditions.lean`. -/
namespace FiveG.SmPolicy
open FiveG.CommonData

def reportTypes : List CommonType := [
  ⟨"AccuUsageReport", "5.6.2.18", [
    need "refUmIds" words "the usage monitoring instance of the report", free "volUsage" (one "Volume") "the total volume used", free "volUsageUplink" (one "Volume") "the uplink volume used",
    free "volUsageDownlink" (one "Volume") "the downlink volume used", free "timeUsage" (one "DurationSec") "the time used", free "nextVolUsage" (one "Volume") "the total volume used after the monitoring time",
    free "nextVolUsageUplink" (one "Volume") "the uplink volume used after the monitoring time", free "nextVolUsageDownlink" (one "Volume") "the downlink volume used after the monitoring time",
    free "nextTimeUsage" (one "DurationSec") "the time used after the monitoring time"], []⟩,
  ⟨"AppDetectionInfo", "5.6.2.22", [
    need "appId" words "the identity of the application detection filter of the UPF", free "instanceId" words "the identity that ties the start and the stop of the application to its flows",
    free "sdfDescriptions" (many "FlowInformation") "the service data flows that were detected"], []⟩,
  ⟨"RuleReport", "5.6.2.27", [
    need "pccRuleIds" (.listFrom 1 none words) "the PCC rules concerned", need "ruleStatus" (one "RuleStatus") "the status of the PCC rules",
    cond "contVers" (many "ContentVersion") "the versions of the content of the PCC rules" [[feature "RuleVersioning", "the PCC rule had a content version when it was installed or modified"]],
    cond "failureCode" (one "FailureCode") "why the PCC rules are reported" [["it reports that a rule could not be enforced"]],
    offer "retryAfter" (one "Uinteger") "in how many seconds the UE is expected to be reachable" [[gives "UE_TEMPORARILY_UNAVAILABLE" "failureCode"]],
    free "finUnitAct" (one "FinalUnitAction") "what is done when the account does not cover the cost", free "ranNasRelCauses" (many "RanNasRelCause") "the release causes of the RAN and the NAS",
    { name := "altQosParamId", form := words, says := "the alternative set of QoS parameters that the NG-RAN can guarantee", optional := true, barred := [("it reports resources that were allocated with an alternative QoS profile", false)] }], []⟩,
  ⟨"RanNasRelCause", "5.6.2.28", [
    free "ngApCause" (one "NgApCause") "the cause of NGAP", free "5gMmCause" (one "5GMmCause") "the cause of 5GMM", free "5gSmCause" (one "5GSmCause") "the cause of 5GSM",
    { name := "epsCause", form := one "EpsRanNasRelCause", says := "the cause of the RAN or the NAS in EPS", optional := true, barred := [(withEpc, false)] }], []⟩,
  ⟨"QosNotificationControlInfo", "5.6.2.32", [
    need "refPccRuleIds" (.listFrom 1 none words) "the PCC rules concerned", need "notifType" (one "QosNotifType") "whether the QoS targets are guaranteed",
    { name := "contVer", form := one "ContentVersion", says := "the version of the content of the PCC rules", needed := [[feature "RuleVersioning", notSo (feature "RuleVersioning_Ext"), "the PCC rule had a content version when it was installed or modified"]], barred := [(feature "RuleVersioning_Ext", true)] },
    cond "extContVers" (.mapFrom words (many "ContentVersion")) "the versions of the content of each PCC rule" [[feature "RuleVersioning_Ext", "the PCC rule had a content version when it was installed or modified"]],
    free "altQosParamId" words "the alternative set of QoS parameters that the NG-RAN can guarantee", free "altQosNotSuppInd" .flagValue "whether the NG-RAN does not support alternative QoS profiles"], []⟩,
  ⟨"PartialSuccessReport", "5.6.2.33", [
    need "failureCause" (one "FailureCause") "why something failed",
    cond "ruleReports" (many "RuleReport") "the PCC rules that could not be installed or activated" [[notSo (feature "SessionRuleErrorHandling")], [notSo (feature "PolicyDecisionErrorHandling")]],
    free "sessRuleReports" (many "SessionRuleReport") "the session rules that could not be installed", free "ueCampingRep" (one "UeCampingRep") "the values that now apply for the triggers provisioned",
    free "policyDecFailureReports" (many "PolicyDecisionFailureCode") "the kinds of policy decisions and condition data that failed", free "invalidPolicyDecs" (many "InvalidParam") "the invalid parameters of the decisions that failed"], []⟩,
  ⟨"ErrorReport", "5.6.2.36", [
    need "error" (one "ProblemDetails") "what went wrong", free "ruleReports" (many "RuleReport") "the PCC rules that failed", free "sessRuleReports" (many "SessionRuleReport") "the session rules that failed",
    free "polDecFailureReports" (many "PolicyDecisionFailureCode") "the kinds of policy decisions and condition data that failed", free "invalidPolicyDecs" (many "InvalidParam") "the invalid parameters of the decisions that failed"], []⟩,
  ⟨"SessionRuleReport", "5.6.2.37", [
    need "ruleIds" (.listFrom 1 none words) "the session rules concerned", need "ruleStatus" (one "RuleStatus") "the status of the session rules",
    cond "sessRuleFailureCode" (one "SessionRuleFailureCode") "why the session rules are reported" [["it reports that a rule could not be enforced"]]], []⟩,
  ⟨"QosMonitoringReport", "5.6.2.42", [
    need "refPccRuleIds" (.listFrom 1 none words) "the PCC rules concerned", free "ulDelays" (.listFrom 1 none (.whole none none)) "the uplink packet delay in milliseconds",
    free "dlDelays" (.listFrom 1 none (.whole none none)) "the downlink packet delay in milliseconds", free "rtDelays" (.listFrom 1 none (.whole none none)) "the round trip delay in milliseconds",
    free "ulCongInfo" (one "Uinteger") "the percentage of uplink congestion", free "dlCongInfo" (one "Uinteger") "the percentage of downlink congestion", free "pdmf" .flagValue "whether the packet delay could not be measured",
    free "ulDataRate" (one "BitRate") "the average uplink data rate", free "dlDataRate" (one "BitRate") "the average downlink data rate"], []⟩,
  ⟨"L4sSupportInfo", "5.6.2.57", [
    need "refPccRuleIds" (.listFrom 1 none words) "the PCC rules concerned", need "notifType" (one "L4sNotifType") "whether ECN marking for L4S is available"], []⟩,
  ⟨"BatOffsetInfoPcc", "5.6.2.60", [
    need "ranBatOffsetNotif" (.whole none none) "the offset of the burst arrival time in milliseconds", free "adjPeriod" (one "Uinteger") "the adjusted time between two bursts in milliseconds",
    need "refPccRuleIds" (.listFrom 1 none words) "the PCC rules concerned"], []⟩]

end FiveG.SmPolicy
