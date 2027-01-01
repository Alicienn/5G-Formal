import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.CommonData.Readings
import FiveG.SmPolicy.Shared

/-! What the SMF reports on rules, applications and QoS, beyond the tables of the attributes (29.512 5.6.2.22, 5.6.2.32, 5.6.2.36, 5.6.2.42, 5.6.3.7, 5.6.3.9, 5.6.3.17). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- Each element of `sdfDescriptions` has no other attribute than `flowDescription` and `flowDirection`. -/
abbrev detectedFlowsHaveTheirDescription : Rule (CommonValue "detected flows have their description") where
  sources := [⟨"29.512", "5.6.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "AppDetectionInfo" && x.value.has "sdfDescriptions"
  demands x := (valuesAlong ["sdfDescriptions"] x.value).all fun v => (membersOf v).all ["flowDescription", "flowDirection"].contains
  respected := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\",\"instanceId\":\"i1\",\"sdfDescriptions\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"flowDirection\":\"DOWNLINK\"}]}" }
  broken := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\",\"instanceId\":\"i1\",\"sdfDescriptions\":[{\"packFiltId\":\"p1\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectedFlowsHaveTheirDescription.watch : Watch detectedFlowsHaveTheirDescription where read := valuesInMessages policyBook "detected flows have their description"

/-- The keys of `extContVers` are PCC rules that `refPccRuleIds` has too. -/
abbrev versionsAreOfTheRulesReported : Rule (CommonValue "versions are of the rules reported") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosNotificationControlInfo" && x.value.has "extContVers"
  demands x := ((x.value.values "extContVers").flatMap membersOf).all ((valuesAlong ["refPccRuleIds"] x.value).map plainText).contains
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"GUARANTEED\",\"extContVers\":{\"r1\":[2]}}" }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"GUARANTEED\",\"extContVers\":{\"r2\":[2]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionsAreOfTheRulesReported.watch : Watch versionsAreOfTheRulesReported where read := valuesInMessages policyBook "versions are of the rules reported"

/-- The values of `notifType` that say that a target is not met: for both directions, or for one. -/
def notGuaranteed : List String := ["NOT_GUARANTEED", "NOT_GUARANTEED_DL", "NOT_GUARANTEED_UL"]

/-- When the QoS targets are not guaranteed and `altQosParamId` is absent, the PCF takes it that not even the alternative QoS profile of the lowest priority could be fulfilled. -/
abbrev missingAlternativeIsUnderstood : Rule (CommonConclusion "missing alternative is understood") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosNotificationControlInfo" && x.field == "altQosParamId" && !x.value.has "altQosParamId" && textIn x.value "notifType" == "NOT_GUARANTEED"
  demands x := x.result == "not even the alternative profile of the lowest priority could be fulfilled"
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", field := "altQosParamId", result := "not even the alternative profile of the lowest priority could be fulfilled" }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", field := "altQosParamId", result := "nothing is known of the alternative profiles" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingAlternativeIsUnderstood.watch : Watch missingAlternativeIsUnderstood where read := commonConclusions "missing alternative is understood"

/-- When the QoS targets are not guaranteed, the SMF may set `altQosNotSuppInd` to true to say that the NG-RAN does not support alternative QoS profiles. -/
abbrev missingSupportMayBeReported : Rule (CommonValue "missing support may be reported") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "QosNotificationControlInfo" && x.text "notifType" == "NOT_GUARANTEED" && x.holds ["the NG-RAN does not support alternative QoS profiles"]
  demands x := x.text "altQosNotSuppInd" == "true"
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\",\"altQosNotSuppInd\":true}", told := [("the NG-RAN does not support alternative QoS profiles", true)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [("the NG-RAN does not support alternative QoS profiles", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingSupportMayBeReported.watch : Watch missingSupportMayBeReported where read := valuesInMessages policyBook "missing support may be reported"

/-- `altQosNotSuppInd` is not true when the QoS targets are guaranteed again. -/
abbrev missingSupportIsForMissedTargets : Rule (CommonValue "missing support is for missed targets") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosNotificationControlInfo" && x.text "notifType" == "GUARANTEED"
  demands x := x.text "altQosNotSuppInd" != "true"
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"GUARANTEED\"}" }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"GUARANTEED\",\"altQosNotSuppInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingSupportIsForMissedTargets.watch : Watch missingSupportIsForMissedTargets where read := valuesInMessages policyBook "missing support is for missed targets"

/-- With ExtQoSR19, when QoS targets are not guaranteed in one direction, the SMF may give this direction in `notifType`, with NOT_GUARANTEED_DL or NOT_GUARANTEED_UL. -/
abbrev directionOfMissedTargetsMayBeGiven : Rule (CommonValue "direction of missed targets may be given") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "QosNotificationControlInfo" && x.holds ["the QoS targets are missed in one direction only", feature "ExtQoSR19"]
  demands x := ["NOT_GUARANTEED_DL", "NOT_GUARANTEED_UL"].contains (x.text "notifType")
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED_UL\"}", told := [("the QoS targets are missed in one direction only", true), (feature "ExtQoSR19", true)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [("the QoS targets are missed in one direction only", true), (feature "ExtQoSR19", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directionOfMissedTargetsMayBeGiven.watch : Watch directionOfMissedTargetsMayBeGiven where read := valuesInMessages policyBook "direction of missed targets may be given"

/-- In this release, an array of measured packet delays (`ulDelays`, `dlDelays`, `rtDelays`) has one element. -/
abbrev delayReportsHaveOneElement : Rule (CommonValue "delay reports have one element") where
  sources := [⟨"29.512", "5.6.2.42"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosMonitoringReport" && hasOneOf x.value ["ulDelays", "dlDelays", "rtDelays"]
  demands x := ["ulDelays", "dlDelays", "rtDelays"].all fun n => !x.value.has n || (valuesAlong [n] x.value).length == 1
  respected := { type := "QosMonitoringReport", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"ulDelays\":[12]}" }
  broken := { type := "QosMonitoringReport", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"ulDelays\":[12,14]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayReportsHaveOneElement.watch : Watch delayReportsHaveOneElement where read := valuesInMessages policyBook "delay reports have one element"

/-- The `error` of an ErrorReport says more on the error in its `cause`. -/
abbrev errorReportsGiveTheirCause : Rule (CommonValue "error reports give their cause") where
  sources := [⟨"29.512", "5.6.2.36"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "ErrorReport" && x.value.has "error"
  demands x := hasAlong ["error", "cause"] x.value
  respected := { type := "ErrorReport", value := readJson "{\"error\":{\"cause\":\"PCC_RULE_EVENT\"}}" }
  broken := { type := "ErrorReport", value := readJson "{\"error\":{\"status\":400}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorReportsGiveTheirCause.watch : Watch errorReportsGiveTheirCause where read := valuesInMessages policyBook "error reports give their cause"

/-- When the SMF reports the data that the PCF asked for with `lastReqRuleData`, such as the time zone, the location or the satellite of the UE, beside the occasions of the other clauses. -/
def requestedDataDuties : List CommonDuty := [
  ⟨"reports the time zone of the UE that the PCF asked for", [["the QoS flow ends"], ["the PDU session ends"]]⟩,
  ⟨"reports the location of the UE that the PCF asked for", [["the QoS flow ends"], ["the PDU session ends"]]⟩,
  ⟨"reports the satellite identity of the UE that the PCF asked for", [["the QoS flow ends"], ["the PDU session ends"]]⟩]

/-- The SMF also reports the time zone, the location and the satellite identity of the UE that the PCF asked for when the QoS flow ends and when the PDU session ends (`requestedDataDuties`). -/
abbrev requestedDataAreReportedAtTheEnd : Rule (PolicyDeed "requested data are reported at the end") where
  sources := [⟨"29.512", "5.6.3.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue requestedDataDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the time zone of the UE that the PCF asked for", told := [("the QoS flow ends", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the satellite identity of the UE that the PCF asked for", told := [("the QoS flow ends", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDataAreReportedAtTheEnd.watch : Watch requestedDataAreReportedAtTheEnd where read := policyDeeds "requested data are reported at the end"

/-- The failure codes AN_GW_FAILE of a PCC rule and AN_GW_FAILED of a session rule are not used when the modification of the policy association only removes session rules. -/
abbrev gatewayFailureIsNotForRemovals : Rule (CommonValue "gateway failure is not for removals") where
  sources := [⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["FailureCode", "SessionRuleFailureCode"].contains x.type && x.holds ["the modification only removes session rules"]
  demands x := ["AN_GW_FAILE", "AN_GW_FAILED"].contains (x.text) == false
  respected := { type := "SessionRuleFailureCode", value := readJson "\"NF_MAL\"", told := [("the modification only removes session rules", true)] }
  broken := { type := "SessionRuleFailureCode", value := readJson "\"AN_GW_FAILED\"", told := [("the modification only removes session rules", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayFailureIsNotForRemovals.watch : Watch gatewayFailureIsNotForRemovals where read := valuesInMessages policyBook "gateway failure is not for removals"

/-- What failed in a modification of the session, with the code for it in the error report of 29.512 4.2.4.21: the change of the default QoS of 4.2.3.6 and 4.2.4.5, and that of the session AMBR of 4.2.3.5 and 4.2.4.4. -/
def sessionFailures : List (String × String) := [("the change of the default QoS failed", "DEFAULT_QOS_MODIFICATION_FAILURE"), ("the change of the session AMBR failed", "SESSION_AMBR_MODIFICATION_FAILURE")]

/-- With SessQoSModEnforcementFailure, the report of session rule errors of 4.2.4.21 says with DEFAULT_QOS_MODIFICATION_FAILURE that the PDU session was not modified because the change of the default QoS failed, and with SESSION_AMBR_MODIFICATION_FAILURE that it was not because the change of the session AMBR failed (`sessionFailures`). -/
abbrev failedSessionChangesHaveTheirCode : Rule (CommonValue "failed session changes have their code") where
  sources := [⟨"29.512", "5.6.3.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SessionRuleFailureCode" && x.holds [feature "SessQoSModEnforcementFailure"] && sessionFailures.any fun (c, _) => x.holds [c]
  demands x := sessionFailures.any fun (c, v) => x.holds [c] && x.text == v
  respected := { type := "SessionRuleFailureCode", value := readJson "\"DEFAULT_QOS_MODIFICATION_FAILURE\"", told := [("the change of the default QoS failed", true), (feature "SessQoSModEnforcementFailure", true)] }
  broken := { type := "SessionRuleFailureCode", value := readJson "\"RES_LIM\"", told := [("the change of the session AMBR failed", true), (feature "SessQoSModEnforcementFailure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedSessionChangesHaveTheirCode.watch : Watch failedSessionChangesHaveTheirCode where read := valuesInMessages policyBook "failed session changes have their code"

end FiveG.SmPolicy
