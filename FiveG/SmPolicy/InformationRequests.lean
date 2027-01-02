import FiveG.SmPolicy.EnforcementWords

/-! How the PCF asks the SMF for information, the monitoring of usage, presence reporting areas and reflective QoS (29.512 4.2.6.5). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Requests on PCC rules -/

/-- What a value has, and when. -/
def ruleDataRequestsHaveTheirPartsTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF asks for the access network charging identifier of dynamic PCC rules"], [(["lastReqRuleData", "reqData"], "CH_ID")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the access network charging identifier of dynamic PCC rules"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the result of the removal of PCC rules"], [(["lastReqRuleData", "reqData"], "RES_RELEASE")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the result of the removal of PCC rules"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the confirmation that the resources of a PCC rule are allocated"], [(["lastReqRuleData", "reqData"], "SUCC_RES_ALLO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the confirmation that the resources of a PCC rule are allocated"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the time zone of the UE"], [(["lastReqRuleData", "reqData"], "MS_TIME_ZONE")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the time zone of the UE"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the location of the UE"], [(["lastReqRuleData", "reqData"], "USER_LOC_INFO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the location of the UE"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the satellite identity of the UE"], [(["lastReqRuleData", "reqData"], "UE_SAT_INFO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the satellite identity of the UE"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the access network charging identifier of dynamic PCC rules", (notSo (provisioned "AN_CH_COR"))], [(["policyCtrlReqTriggers"], "AN_CH_COR")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the result of the removal of PCC rules", (notSo (provisioned "RES_RELEASE"))], [(["policyCtrlReqTriggers"], "RES_RELEASE")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the confirmation that the resources of a PCC rule are allocated", (notSo (provisioned "SUCC_RES_ALLO"))], [(["policyCtrlReqTriggers"], "SUCC_RES_ALLO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the time zone of the UE", (notSo (provisioned "AN_INFO"))], [(["policyCtrlReqTriggers"], "AN_INFO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the location of the UE", (notSo (provisioned "AN_INFO"))], [(["policyCtrlReqTriggers"], "AN_INFO")]⟩,
  ⟨"SmPolicyDecision", ["the PCF asks for the satellite identity of the UE", (notSo (provisioned "AN_INFO"))], [(["policyCtrlReqTriggers"], "AN_INFO")]⟩]
example : contentsExist ruleDataRequestsHaveTheirPartsTable = true := by decide +kernel

/-- To ask the SMF for data on PCC rules, the PCF gives `lastReqRuleData` in the decision, with the kind of data in `reqData` and the PCC rules in `refPccRuleIds`, and the trigger in `policyCtrlReqTriggers` if it was not set before: CH_ID with AN_CH_COR for the access network charging identifier, RES_RELEASE with the trigger of this name for the result of a removal, SUCC_RES_ALLO with its trigger for the success of the allocation, and MS_TIME_ZONE, USER_LOC_INFO or UE_SAT_INFO with AN_INFO for the time zone, the location or the satellite of the UE. (`ruleDataRequestsHaveTheirPartsTable`) -/
abbrev ruleDataRequestsHaveTheirParts : Rule (CommonValue "rule data requests have their parts") where
  sources := [⟨"29.512", "4.2.6.5.1"⟩, ⟨"29.512", "4.2.6.5.2"⟩, ⟨"29.512", "4.2.6.5.4"⟩, ⟨"29.512", "4.2.6.5.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ruleDataRequestsHaveTheirPartsTable x).isEmpty
  demands x := hasContents ruleDataRequestsHaveTheirPartsTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"reqData\":[\"CH_ID\"],\"refPccRuleIds\":[\"r1\"]}}", told := [("the PCF asks for the access network charging identifier of dynamic PCC rules", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF asks for the satellite identity of the UE", true), (provisioned "AN_INFO", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleDataRequestsHaveTheirParts.watch : Watch ruleDataRequestsHaveTheirParts where read := valuesInMessages policyBook "rule data requests have their parts"

/-- What a value passes on of what its sender knows, and when. -/
def requestsNameTheirPccRulesTable : List PolicyGift := [
  ⟨"SmPolicyDecision", [(has "lastReqRuleData")], "PCC rule for which the PCF asks for data", [["lastReqRuleData", "refPccRuleIds"]]⟩]
example : giftsExist requestsNameTheirPccRulesTable = true := by decide +kernel

/-- `refPccRuleIds` of the request has the PCC rules concerned: those whose charging identifier, allocation or access network information is asked for, be they installed, modified or removed, and for RES_RELEASE the removed ones. (`requestsNameTheirPccRulesTable`) -/
abbrev requestsNameTheirPccRules : Rule (CommonValue "requests name their pcc rules") where
  sources := [⟨"29.512", "4.2.6.5.1"⟩, ⟨"29.512", "4.2.6.5.2"⟩, ⟨"29.512", "4.2.6.5.4"⟩, ⟨"29.512", "4.2.6.5.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn requestsNameTheirPccRulesTable x).isEmpty
  demands x := passesOn requestsNameTheirPccRulesTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r1\"],\"reqData\":[\"CH_ID\"]}}", told := [], known := [("PCC rule for which the PCF asks for data", "\"r1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r9\"],\"reqData\":[\"CH_ID\"]}}", told := [], known := [("PCC rule for which the PCF asks for data", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsNameTheirPccRules.watch : Watch requestsNameTheirPccRules where read := valuesInMessages policyBook "requests name their pcc rules"

/-- What the PCF may do, and when. -/
def ruleDataMayBeAskedForTable : List CommonDuty := [
  ⟨"asks for the access network charging identifier of dynamic PCC rules", [["the access network charging identifier is unknown for an AF session"]]⟩,
  ⟨"asks for the result of the removal of PCC rules", [[(feature "RAN-NAS-Cause"), "the PCF removes PCC rules"]]⟩,
  ⟨"asks for the confirmation that the resources of a PCC rule are allocated", [[]]⟩]

/-- The PCF may ask for the access network charging identifier when it does not know it for an AF session; with the feature RAN-NAS-Cause, for the result of the removal of PCC rules; and for the confirmation that the resources of a PCC rule are allocated. (`ruleDataMayBeAskedForTable`) -/
abbrev ruleDataMayBeAskedFor : Rule (PolicyDeed "rule data may be asked for") where
  sources := [⟨"29.512", "4.2.6.5.1"⟩, ⟨"29.512", "4.2.6.5.2"⟩, ⟨"29.512", "4.2.6.5.5"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ruleDataMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for the access network charging identifier of dynamic PCC rules", told := [("the access network charging identifier is unknown for an AF session", true)], done := true }
  broken := { nfType := "PCF", deed := "asks for the confirmation that the resources of a PCC rule are allocated", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleDataMayBeAskedFor.watch : Watch ruleDataMayBeAskedFor where read := policyDeeds "rule data may be asked for"

/-- What the PCF does not do, and when. -/
def removalResultsNeedTheirFeatureTable : List CommonDuty := [
  ⟨"asks for the result of the removal of PCC rules", [[(notSo (feature "RAN-NAS-Cause"))]]⟩,
  ⟨"asks for access network information", [[(notSo (feature "NetLoc"))]]⟩,
  ⟨"asks for the satellite identity of the UE", [[(notSo (feature "UeSatUeComm"))]]⟩]

/-- The PCF asks for the result of the removal of PCC rules only with the feature RAN-NAS-Cause, for access network information only with NetLoc, and for the satellite identity of the UE only with UeSatUeComm. (`removalResultsNeedTheirFeatureTable`) -/
abbrev removalResultsNeedTheirFeature : Rule (PolicyDeed "removal results need their feature") where
  sources := [⟨"29.512", "4.2.6.5.2"⟩, ⟨"29.512", "4.2.6.5.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled removalResultsNeedTheirFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "asks for the result of the removal of PCC rules", told := [(feature "RAN-NAS-Cause", false)], done := false }
  broken := { nfType := "PCF", deed := "asks for the satellite identity of the UE", told := [(feature "UeSatUeComm", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalResultsNeedTheirFeature.watch : Watch removalResultsNeedTheirFeature where read := policyDeeds "removal results need their feature"

/-- What the PCF does, and when. -/
def wholeSessionIdentifierIsEnoughTable : List CommonDuty := [
  ⟨"takes the access network charging identifier as known", [["the PCF received accNetChId with sessionChScope true"]]⟩]

/-- The PCF takes the access network charging identifier as known when it receives `accNetChId` with `sessionChScope` true. (`wholeSessionIdentifierIsEnoughTable`) -/
abbrev wholeSessionIdentifierIsEnough : Rule (PolicyDeed "whole session identifier is enough") where
  sources := [⟨"29.512", "4.2.6.5.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled wholeSessionIdentifierIsEnoughTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the access network charging identifier as known", told := [("the PCF received accNetChId with sessionChScope true", true)], done := true }
  broken := { nfType := "PCF", deed := "takes the access network charging identifier as known", told := [("the PCF received accNetChId with sessionChScope true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeSessionIdentifierIsEnough.watch : Watch wholeSessionIdentifierIsEnough where read := policyDeeds "whole session identifier is enough"

/-- What the PCF does, and when. -/
def accessInformationIsAskedForTheAfTable : List CommonDuty := [
  ⟨"provisions the PCC rules as 29.512 4.2.6.2.1 says", [[(feature "NetLoc"), "the AF asks for access network information"]]⟩,
  ⟨"asks for access network information", [[(feature "NetLoc"), "the AF asks for access network information"]]⟩]

/-- With the feature NetLoc, when an AF asks for access network information, the PCF provisions the PCC rules as 4.2.6.2.1 says and asks the SMF for this information with them. (`accessInformationIsAskedForTheAfTable`) -/
abbrev accessInformationIsAskedForTheAf : Rule (PolicyDeed "access information is asked for the af") where
  sources := [⟨"29.512", "4.2.6.5.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled accessInformationIsAskedForTheAfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the PCC rules as 29.512 4.2.6.2.1 says", told := [(feature "NetLoc", true), ("the AF asks for access network information", true)], done := true }
  broken := { nfType := "PCF", deed := "asks for access network information", told := [(feature "NetLoc", true), ("the AF asks for access network information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessInformationIsAskedForTheAf.watch : Watch accessInformationIsAskedForTheAf where read := policyDeeds "access information is asked for the af"

/-- What the PCF may do, and when. -/
def quietRulesMayUseKnownQosTable : List CommonDuty := [
  ⟨"assigns the 5QI and the ARP of the default QoS flow to the PCC rule", [["the PCC rule is based on preliminary service information"]]⟩,
  ⟨"uses the 5QI and the ARP for AF signalling in the PCC rule", [["the PCC rule is based on AF signalling"]]⟩]

/-- To avoid signalling to the UE, the PCF may give PCC rules on preliminary service information the 5QI and the ARP of the default QoS flow, and PCC rules on AF signalling those for AF signalling. (`quietRulesMayUseKnownQosTable`) -/
abbrev quietRulesMayUseKnownQos : Rule (PolicyDeed "quiet rules may use known qos") where
  sources := [⟨"29.512", "4.2.6.5.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled quietRulesMayUseKnownQosTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "assigns the 5QI and the ARP of the default QoS flow to the PCC rule", told := [("the PCC rule is based on preliminary service information", true)], done := true }
  broken := { nfType := "PCF", deed := "uses the 5QI and the ARP for AF signalling in the PCC rule", told := [("the PCC rule is based on AF signalling", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quietRulesMayUseKnownQos.watch : Watch quietRulesMayUseKnownQos where read := policyDeeds "quiet rules may use known qos"

/-- What is not in a value, and when. -/
def quietRulesSignalNoFilterTable : List PolicyContent := [
  ⟨"PccRule", ["the PCC rule is based on preliminary service information"], [(["flowInfos", "packetFilterUsage"], "true")]⟩,
  ⟨"PccRule", ["the PCC rule is based on AF signalling"], [(["flowInfos", "packetFilterUsage"], "true")]⟩]
example : contentsExist quietRulesSignalNoFilterTable = true := by decide +kernel

/-- PCC rules on preliminary service information or on AF signalling have no `packetFilterUsage` true in their flow information. (`quietRulesSignalNoFilterTable`) -/
abbrev quietRulesSignalNoFilter : Rule (CommonValue "quiet rules signal no filter") where
  sources := [⟨"29.512", "4.2.6.5.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn quietRulesSignalNoFilterTable x).isEmpty
  demands x := lacksContents quietRulesSignalNoFilterTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the PCC rule is based on preliminary service information", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"packetFilterUsage\":true}]}", told := [("the PCC rule is based on AF signalling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quietRulesSignalNoFilter.watch : Watch quietRulesSignalNoFilter where read := valuesInMessages policyBook "quiet rules signal no filter"

/-! ## What is monitored -/

/-- What the PCF may do, and when. -/
def usageMayBeMonitoredTable : List CommonDuty := [
  ⟨"asks for the monitoring of volume", [[(feature "UMC")]]⟩,
  ⟨"asks for the monitoring of time", [[(feature "UMC")]]⟩,
  ⟨"asks for the monitoring of volume and time in parallel", [[(feature "UMC")]]⟩,
  ⟨"provides the thresholds of a usage monitoring instance", [[(feature "UMC")]]⟩,
  ⟨"provides new thresholds of a usage monitoring instance", [[(feature "UMC"), "usage monitoring is active in the SMF"]]⟩,
  ⟨"provides a monitoring time, with thresholds for the usage after it or without", [[(feature "UMC")]]⟩,
  ⟨"provides a monitoring time again in the response", [[(feature "UMC"), "the SMF reported usage before the monitoring time was reached"]]⟩,
  ⟨"provides one instance for the PDU session and instances for PCC rules", [[(feature "UMC")]]⟩,
  ⟨"excludes service data flows from the usage monitoring of the PDU session", [[(feature "UMC"), "usage monitoring of the PDU session is enabled"]]⟩,
  ⟨"disables the exclusion of service data flows from the usage monitoring of the PDU session", [[(feature "UMC"), "service data flows are excluded from the usage monitoring of the PDU session"]]⟩]

/-- With the feature UMC, the PCF may ask for the monitoring of the accumulated usage of a PDU session, by volume, by time or by both at once. It may give the thresholds of each instance at the establishment or a modification of the session, and new ones later; a monitoring time with the thresholds for the usage after it, and this again after a report that came before this time; one instance for the session and one or more for PCC rules. It may leave service data flows out of the monitoring of the session, and take them in again. (`usageMayBeMonitoredTable`) -/
abbrev usageMayBeMonitored : Rule (PolicyDeed "usage may be monitored") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled usageMayBeMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for the monitoring of volume", told := [(feature "UMC", true)], done := true }
  broken := { nfType := "PCF", deed := "disables the exclusion of service data flows from the usage monitoring of the PDU session", told := [(feature "UMC", true), ("service data flows are excluded from the usage monitoring of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeMonitored.watch : Watch usageMayBeMonitored where read := policyDeeds "usage may be monitored"

/-- What the PCF does not do, and when. -/
def usageNeedsItsFeatureTable : List CommonDuty := [
  ⟨"asks for the monitoring of volume", [[(notSo (feature "UMC"))]]⟩,
  ⟨"asks for the monitoring of time", [[(notSo (feature "UMC"))]]⟩,
  ⟨"asks for the monitoring of volume and time in parallel", [[(notSo (feature "UMC"))]]⟩]

/-- The PCF asks for usage monitoring only with the feature UMC. (`usageNeedsItsFeatureTable`) -/
abbrev usageNeedsItsFeature : Rule (PolicyDeed "usage needs its feature") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled usageNeedsItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "asks for the monitoring of volume", told := [(feature "UMC", false)], done := false }
  broken := { nfType := "PCF", deed := "asks for the monitoring of volume and time in parallel", told := [(feature "UMC", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageNeedsItsFeature.watch : Watch usageNeedsItsFeature where read := policyDeeds "usage needs its feature"

/-- What a value has, and when. -/
def usageMonitoringHasItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "UMC"), "the PCF asks for usage monitoring", (notSo (provisioned "US_RE"))], [(["policyCtrlReqTriggers"], "US_RE")]⟩]
example : contentsExist usageMonitoringHasItsTriggerTable = true := by decide +kernel

/-- When the PCF asks for usage monitoring and has not provided the trigger US_RE yet, the decision has this trigger. (`usageMonitoringHasItsTriggerTable`) -/
abbrev usageMonitoringHasItsTrigger : Rule (CommonValue "usage monitoring has its trigger") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn usageMonitoringHasItsTriggerTable x).isEmpty
  demands x := hasContents usageMonitoringHasItsTriggerTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"US_RE\"]}", told := [(feature "UMC", true), ("the PCF asks for usage monitoring", true), (provisioned "US_RE", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "UMC", true), ("the PCF asks for usage monitoring", true), (provisioned "US_RE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMonitoringHasItsTrigger.watch : Watch usageMonitoringHasItsTrigger where read := valuesInMessages policyBook "usage monitoring has its trigger"

/-- What the PCF does not do, and when. -/
def usageTriggerStaysTable : List CommonDuty := [
  ⟨"removes the trigger US_RE", [["usage monitoring is active in the SMF"]]⟩]

/-- The PCF does not take the trigger US_RE away while usage monitoring is active in the SMF. (`usageTriggerStaysTable`) -/
abbrev usageTriggerStays : Rule (PolicyDeed "usage trigger stays") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled usageTriggerStaysTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "removes the trigger US_RE", told := [("usage monitoring is active in the SMF", true)], done := false }
  broken := { nfType := "PCF", deed := "removes the trigger US_RE", told := [("usage monitoring is active in the SMF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageTriggerStays.watch : Watch usageTriggerStays where read := policyDeeds "usage trigger stays"

/-- What a value may have, and when. -/
def thresholdsHaveTheirPlaceTable : List PolicyContent := [
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the total volume"], [(["volumeThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the uplink volume"], [(["volumeThresholdUplink"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the downlink volume"], [(["volumeThresholdDownlink"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the time"], [(["timeThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the total volume after the monitoring time"], [(["nextVolThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the uplink volume after the monitoring time"], [(["nextVolThresholdUplink"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the downlink volume after the monitoring time"], [(["nextVolThresholdDownlink"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a threshold for the time after the monitoring time"], [(["nextTimeThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a monitoring time"], [(["monitoringTime"], "")]⟩,
  ⟨"UsageMonitoringData", ["the PCF sets a time of inactivity"], [(["inactivityTime"], "")]⟩]
example : contentsExist thresholdsHaveTheirPlaceTable = true := by decide +kernel

/-- An instance of usage monitoring has what applies to it in these attributes: the thresholds of the total, uplink and downlink volume and of the time; those for the usage after the monitoring time; the monitoring time in `monitoringTime`; the time of inactivity in `inactivityTime`. (`thresholdsHaveTheirPlaceTable`) -/
abbrev thresholdsHaveTheirPlace : Rule (CommonValue "thresholds have their place") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn thresholdsHaveTheirPlaceTable x).isEmpty
  demands x := hasContents thresholdsHaveTheirPlaceTable x
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"volumeThreshold\":1000000}", told := [("the PCF sets a threshold for the total volume", true)] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\"}", told := [("the PCF sets a time of inactivity", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsHaveTheirPlace.watch : Watch thresholdsHaveTheirPlace where read := valuesInMessages policyBook "thresholds have their place"

/-- The volume thresholds of an instance are for the total volume only, for the uplink only, for the downlink only, or for the uplink and the downlink: one for the total does not come together with one for a direction. The same holds for the thresholds after the monitoring time. -/
abbrev volumeIsLimitedInOneWay : Rule (CommonValue "volume is limited in one way") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "UsageMonitoringData" && [("volumeThreshold", ["volumeThresholdUplink", "volumeThresholdDownlink"]), ("nextVolThreshold", ["nextVolThresholdUplink", "nextVolThresholdDownlink"])].any fun (a, l) => standsAt x.value ([a], "") || l.any fun n => standsAt x.value ([n], "")
  demands x := [("volumeThreshold", ["volumeThresholdUplink", "volumeThresholdDownlink"]), ("nextVolThreshold", ["nextVolThresholdUplink", "nextVolThresholdDownlink"])].all fun (a, l) => !standsAt x.value ([a], "") || l.all fun n => !standsAt x.value ([n], "")
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"volumeThresholdUplink\":1000,\"volumeThresholdDownlink\":2000}", told := [] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"volumeThreshold\":1000,\"volumeThresholdDownlink\":2000}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeIsLimitedInOneWay.watch : Watch volumeIsLimitedInOneWay where read := valuesInMessages policyBook "volume is limited in one way"

/-- What a value has, and when. -/
def firstThresholdsAreInTheDecisionTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "UMC"), "the PCF provides the initial thresholds of a usage monitoring instance"], [(["umDecs", "*", "volumeThreshold"], ""), (["umDecs", "*", "volumeThresholdUplink"], ""), (["umDecs", "*", "volumeThresholdDownlink"], ""), (["umDecs", "*", "timeThreshold"], "")]⟩]
example : contentsExist firstThresholdsAreInTheDecisionTable = true := by decide +kernel

/-- The initial thresholds of an instance of usage monitoring are in its entry of `umDecs`. (`firstThresholdsAreInTheDecisionTable`) -/
abbrev firstThresholdsAreInTheDecision : Rule (CommonValue "first thresholds are in the decision") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn firstThresholdsAreInTheDecisionTable x).isEmpty
  demands x := hasContents firstThresholdsAreInTheDecisionTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"umDecs\":{\"u1\":{\"umId\":\"u1\",\"volumeThreshold\":1000000}}}", told := [(feature "UMC", true), ("the PCF provides the initial thresholds of a usage monitoring instance", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "UMC", true), ("the PCF provides the initial thresholds of a usage monitoring instance", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstThresholdsAreInTheDecision.watch : Watch firstThresholdsAreInTheDecision where read := valuesInMessages policyBook "first thresholds are in the decision"

/-- What a value has, and when. -/
def instancesAreReferredToTable : List PolicyContent := [
  ⟨"SessionRule", ["a usage monitoring instance for the PDU session applies", (notSo "the reference was supplied before")], [(["refUmData"], "")]⟩,
  ⟨"PccRule", ["a usage monitoring instance for the service data flow applies", (notSo "the reference was supplied before")], [(["refUmData"], "")]⟩,
  ⟨"UsageMonitoringData", ["it is for the PDU session and service data flows are to be excluded", (notSo "the attributes were supplied before")], [(["exUsagePccRuleIds"], "")]⟩]
example : contentsExist instancesAreReferredToTable = true := by decide +kernel

/-- An instance of usage monitoring for the whole session is referred to in `refUmData` of the session rule; one for a service data flow or a group of them, in `refUmData` of their PCC rules. PCC rules left out of the monitoring of the session are in `exUsagePccRuleIds` of the instance for the session. (`instancesAreReferredToTable`) -/
abbrev instancesAreReferredTo : Rule (CommonValue "instances are referred to") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn instancesAreReferredToTable x).isEmpty
  demands x := hasContents instancesAreReferredToTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refUmData\":[\"u1\"]}", told := [("a usage monitoring instance for the PDU session applies", true), ("the reference was supplied before", false)] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\"}", told := [("it is for the PDU session and service data flows are to be excluded", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instancesAreReferredTo.watch : Watch instancesAreReferredTo where read := valuesInMessages policyBook "instances are referred to"

/-- What a value passes on of what its sender knows, and when. -/
def excludedRulesAreListedTable : List PolicyGift := [
  ⟨"UsageMonitoringData", [(has "exUsagePccRuleIds")], "PCC rule excluded from the usage monitoring of the session", [["exUsagePccRuleIds"]]⟩]
example : giftsExist excludedRulesAreListedTable = true := by decide +kernel

/-- `exUsagePccRuleIds` has the PCC rules of all the service data flows that are to be left out of the usage monitoring of the session. (`excludedRulesAreListedTable`) -/
abbrev excludedRulesAreListed : Rule (CommonValue "excluded rules are listed") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn excludedRulesAreListedTable x).isEmpty
  demands x := passesOn excludedRulesAreListedTable x
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"exUsagePccRuleIds\":[\"r1\"]}", told := [], known := [("PCC rule excluded from the usage monitoring of the session", "\"r1\"")] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"exUsagePccRuleIds\":[\"r9\"]}", told := [], known := [("PCC rule excluded from the usage monitoring of the session", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedRulesAreListed.watch : Watch excludedRulesAreListed where read := valuesInMessages policyBook "excluded rules are listed"

/-! ## How usage is measured -/

/-- What the SMF does, and when. -/
def usageIsMeasuredTable : List CommonDuty := [
  ⟨"collects the usage for each monitoring key", [["usage monitoring is active in the SMF"]]⟩,
  ⟨"asks the UPF for the usage monitoring with the PFCP session establishment or modification of 29.244 7.5.2 and 7.5.4", [["the PCF asked for usage monitoring"]]⟩,
  ⟨"replaces its thresholds by the new ones", [["the PCF provided new thresholds of a usage monitoring instance"]]⟩,
  ⟨"stops the time measurement of the monitoring key", [["an inactivity time above zero is set", "no packet of the monitoring key was received for the inactivity time"], ["usage monitoring by time is disabled"]]⟩,
  ⟨"resumes the time measurement of the monitoring key", [["the time measurement stopped for inactivity", "a packet of the monitoring key is received", (notSo "usage monitoring by time is disabled")]]⟩,
  ⟨"measures the time continuously from the first packet of the monitoring key", [["no inactivity time is set, or it is zero", (notSo "usage monitoring by time is disabled")]]⟩]

/-- The SMF collects the usage for each monitoring key, and asks the UPF for the monitoring with the establishment or the modification of the PFCP session of 29.244. New thresholds take the place of those that it has. The time for a key stops after the time of inactivity without packets, runs again with the next packet, and stops when the monitoring by time is disabled. Without a time of inactivity, or with zero, it runs from the first packet until the monitoring by time is disabled. (`usageIsMeasuredTable`) -/
abbrev usageIsMeasured : Rule (PolicyDeed "usage is measured") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled usageIsMeasuredTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "collects the usage for each monitoring key", told := [("usage monitoring is active in the SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "measures the time continuously from the first packet of the monitoring key", told := [("no inactivity time is set, or it is zero", true), ("usage monitoring by time is disabled", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsMeasured.watch : Watch usageIsMeasured where read := policyDeeds "usage is measured"

/-- What the SMF does not do, and when. -/
def earlyReportsForgetTheMonitoringTimeTable : List CommonDuty := [
  ⟨"retains the monitoring time", [["the SMF reported usage before the monitoring time was reached", (notSo "the PCF provided the monitoring time again")]]⟩,
  ⟨"stops the time measurement of the monitoring key", [["no inactivity time is set, or it is zero", (notSo "usage monitoring by time is disabled")]]⟩]

/-- When the SMF reports usage before the monitoring time, it does not keep this time. Without a time of inactivity, or with zero, it does not stop the time of a key before the monitoring by time is disabled. (`earlyReportsForgetTheMonitoringTimeTable`) -/
abbrev earlyReportsForgetTheMonitoringTime : Rule (PolicyDeed "early reports forget the monitoring time") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled earlyReportsForgetTheMonitoringTimeTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "retains the monitoring time", told := [("the SMF reported usage before the monitoring time was reached", true), ("the PCF provided the monitoring time again", false)], done := false }
  broken := { nfType := "SMF", deed := "stops the time measurement of the monitoring key", told := [("no inactivity time is set, or it is zero", true), ("usage monitoring by time is disabled", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyReportsForgetTheMonitoringTime.watch : Watch earlyReportsForgetTheMonitoringTime where read := policyDeeds "early reports forget the monitoring time"

/-- What the PCF does, and when. -/
def allowedUsageIsResetTable : List CommonDuty := [
  ⟨"resets the remaining allowed usage to the values of the usage monitoring information", [["the reset time of the usage monitoring information is reached"]]⟩,
  ⟨"has the SMF undo the policy decisions made for a remaining allowed usage of zero or less", [["the reset time of the usage monitoring information is reached", "policy decisions were made for a remaining allowed usage of zero or less"]]⟩]

/-- When the reset time of the usage monitoring information of the UDR is reached, the PCF sets the remaining allowed usage to the values of this information, and has the SMF undo what it decided because no allowed usage was left. (`allowedUsageIsResetTable`) -/
abbrev allowedUsageIsReset : Rule (PolicyDeed "allowed usage is reset") where
  sources := [⟨"29.512", "4.2.6.5.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled allowedUsageIsResetTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "resets the remaining allowed usage to the values of the usage monitoring information", told := [("the reset time of the usage monitoring information is reached", true)], done := true }
  broken := { nfType := "PCF", deed := "has the SMF undo the policy decisions made for a remaining allowed usage of zero or less", told := [("the reset time of the usage monitoring information is reached", true), ("policy decisions were made for a remaining allowed usage of zero or less", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedUsageIsReset.watch : Watch allowedUsageIsReset where read := policyDeeds "allowed usage is reset"

/-! ## The end of monitoring and reports on request -/

/-- What the PCF may do, and when. -/
def monitoringMayBeDisabledTable : List CommonDuty := [
  ⟨"disables usage monitoring for the monitoring key", [[(feature "UMC"), "usage monitoring is active in the SMF"]]⟩]

/-- Once usage monitoring is enabled, the PCF may disable it because of an update of the SMF that does not report usage, or of a trigger of its own. (`monitoringMayBeDisabledTable`) -/
abbrev monitoringMayBeDisabled : Rule (PolicyDeed "monitoring may be disabled") where
  sources := [⟨"29.512", "4.2.6.5.3.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled monitoringMayBeDisabledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "disables usage monitoring for the monitoring key", told := [(feature "UMC", true), ("usage monitoring is active in the SMF", true)], done := true }
  broken := { nfType := "PCF", deed := "disables usage monitoring for the monitoring key", told := [(feature "UMC", true), ("usage monitoring is active in the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringMayBeDisabled.watch : Watch monitoringMayBeDisabled where read := policyDeeds "monitoring may be disabled"

/-- What the PCF does not do, and when. -/
def monitoringEndsInAKnownWayTable : List CommonDuty := [
  ⟨"disables usage monitoring for the monitoring key", [[(notSo "it sets the applicable attributes of the usage monitoring instance to null"), (notSo "it removes the reference to the instance from all the dynamic PCC rules and session rules that have it"), (notSo "it removes the usage monitoring data to which the active predefined PCC rules refer")]]⟩]

/-- To disable usage monitoring for a key, the PCF sets the attributes of the instance that apply to null, or takes the reference to the instance out of all the dynamic PCC rules or session rules that have it, or, for predefined PCC rules, removes the usage monitoring data to which the active ones refer. It uses no other way. (`monitoringEndsInAKnownWayTable`) -/
abbrev monitoringEndsInAKnownWay : Rule (PolicyDeed "monitoring ends in aknown way") where
  sources := [⟨"29.512", "4.2.6.5.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled monitoringEndsInAKnownWayTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "disables usage monitoring for the monitoring key", told := [("it sets the applicable attributes of the usage monitoring instance to null", false), ("it removes the reference to the instance from all the dynamic PCC rules and session rules that have it", false), ("it removes the usage monitoring data to which the active predefined PCC rules refer", false)], done := false }
  broken := { nfType := "PCF", deed := "disables usage monitoring for the monitoring key", told := [("it sets the applicable attributes of the usage monitoring instance to null", false), ("it removes the reference to the instance from all the dynamic PCC rules and session rules that have it", false), ("it removes the usage monitoring data to which the active predefined PCC rules refer", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringEndsInAKnownWay.watch : Watch monitoringEndsInAKnownWay where read := policyDeeds "monitoring ends in aknown way"

/-- What the SMF does, and when. -/
def disabledUsageIsReportedLastTable : List CommonDuty := [
  ⟨"starts a new update of the policy association as 29.512 4.2.4.10 says", [["the PCF disables usage monitoring for the monitoring key"]]⟩,
  ⟨"reports the usage accumulated since the last report for the disabled monitoring key", [["the PCF disables usage monitoring for the monitoring key"]]⟩]

/-- When the PCF disables usage monitoring, by the notification or in the answer to an update, the SMF starts a new update of the policy association, as 4.2.4.10 says, and reports the usage that accumulated since its last report. (`disabledUsageIsReportedLastTable`) -/
abbrev disabledUsageIsReportedLast : Rule (PolicyDeed "disabled usage is reported last") where
  sources := [⟨"29.512", "4.2.6.5.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled disabledUsageIsReportedLastTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "starts a new update of the policy association as 29.512 4.2.4.10 says", told := [("the PCF disables usage monitoring for the monitoring key", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the usage accumulated since the last report for the disabled monitoring key", told := [("the PCF disables usage monitoring for the monitoring key", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disabledUsageIsReportedLast.watch : Watch disabledUsageIsReportedLast where read := policyDeeds "disabled usage is reported last"

/-- What the PCF may do, and when. -/
def usageMayBeAskedForAtOnceTable : List CommonDuty := [
  ⟨"asks for the accumulated usage of usage monitoring instances", [["usage monitoring is active in the SMF"]]⟩]

/-- While usage monitoring is enabled, the PCF may ask for the accumulated usage of one or more instances, whether a threshold was reached or not. (`usageMayBeAskedForAtOnceTable`) -/
abbrev usageMayBeAskedForAtOnce : Rule (PolicyDeed "usage may be asked for at once") where
  sources := [⟨"29.512", "4.2.6.5.3.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled usageMayBeAskedForAtOnceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for the accumulated usage of usage monitoring instances", told := [("usage monitoring is active in the SMF", true)], done := true }
  broken := { nfType := "PCF", deed := "asks for the accumulated usage of usage monitoring instances", told := [("usage monitoring is active in the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeAskedForAtOnce.watch : Watch usageMayBeAskedForAtOnce where read := policyDeeds "usage may be asked for at once"

/-- What a value has, and when. -/
def usageRequestsHaveTheirInstancesTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF asks for the accumulated usage of usage monitoring instances"], [(["lastReqUsageData", "refUmIds"], ""), (["lastReqUsageData", "allUmIds"], "true")]⟩]
example : contentsExist usageRequestsHaveTheirInstancesTable = true := by decide +kernel

/-- To ask for accumulated usage, the PCF gives `lastReqUsageData` in the decision, in the notification of an update or in its answer to the SMF, with the instances in `refUmIds` or with `allUmIds` true. (`usageRequestsHaveTheirInstancesTable`) -/
abbrev usageRequestsHaveTheirInstances : Rule (CommonValue "usage requests have their instances") where
  sources := [⟨"29.512", "4.2.6.5.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn usageRequestsHaveTheirInstancesTable x).isEmpty
  demands x := hasContents usageRequestsHaveTheirInstancesTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqUsageData\":{\"refUmIds\":[\"u1\"]}}", told := [("the PCF asks for the accumulated usage of usage monitoring instances", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF asks for the accumulated usage of usage monitoring instances", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageRequestsHaveTheirInstances.watch : Watch usageRequestsHaveTheirInstances where read := valuesInMessages policyBook "usage requests have their instances"

/-- In its answer to a request of the SMF, the PCF does not ask for the accumulated usage of an instance for which this request already gave it. `usage monitoring instance with usage in the request`: its identity. -/
abbrev usageInHandIsNotAskedFor : Rule (CommonValue "usage in hand is not asked for") where
  sources := [⟨"29.512", "4.2.6.5.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inCreationAnswer]) && x.value.has "lastReqUsageData" && !(x.knows "usage monitoring instance with usage in the request").isEmpty
  demands x := (x.value.values "lastReqUsageData").all fun r => textIn r "allUmIds" != "true" && (valuesThrough ["refUmIds"] r).all fun u => !(x.knows "usage monitoring instance with usage in the request").any fun k => plainText (readJson k) == plainText u
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqUsageData\":{\"refUmIds\":[\"u2\"]}}", told := [(inUpdateAnswer, true)], known := [("usage monitoring instance with usage in the request", "\"u1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"lastReqUsageData\":{\"refUmIds\":[\"u1\"]}}", told := [(inUpdateAnswer, true)], known := [("usage monitoring instance with usage in the request", "\"u1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageInHandIsNotAskedFor.watch : Watch usageInHandIsNotAskedFor where read := valuesInMessages policyBook "usage in hand is not asked for"

/-- What the PCF does, and when. -/
def replacedSlicesAreMonitoredTable : List CommonDuty := [
  ⟨"decides by operator policies whether usage is monitored by the initial or the alternative S-NSSAI", [[(feature "NetSliceRepl"), "the creation of the policy association came with the alternative S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI"]]⟩,
  ⟨"continues the usage monitoring of the initial S-NSSAI and DNN", [[(feature "NetSliceRepl"), "the creation of the policy association came with the alternative S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI", "usage monitoring of the initial S-NSSAI and DNN is under way"], [(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI", "usage monitoring of the initial S-NSSAI and DNN is under way"], [(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI", "usage monitoring of the initial S-NSSAI and DNN is under way"]]⟩,
  ⟨"disables the usage monitoring for the initial S-NSSAI and DNN as 29.512 4.2.6.5.3.2 says", [[(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI", "usage monitoring for the initial S-NSSAI and DNN is enabled"]]⟩,
  ⟨"updates the usage monitoring information of the initial S-NSSAI in the UDR as 29.519 says", [[(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"]]⟩,
  ⟨"disables the usage monitoring for the alternative S-NSSAI and DNN as 29.512 4.2.6.5.3.2 says", [[(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI", "usage monitoring for the alternative S-NSSAI and DNN is enabled"]]⟩,
  ⟨"updates the usage monitoring information of the alternative S-NSSAI in the UDR as 29.519 says", [[(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"]]⟩]

/-- With the feature NetSliceRepl, when the alternative S-NSSAI comes with the creation, or the SMF reports a change to it or back from it, the PCF decides by the policies of the operator whether to monitor usage by the initial or by the alternative S-NSSAI. By the initial one, it goes on with the monitoring under way. By the alternative one, at a change to it, it disables the monitoring for the initial S-NSSAI with the DNN, if there is some, and updates the usage of this S-NSSAI in the UDR; at a change back, it does the same for the alternative one. (`replacedSlicesAreMonitoredTable`) -/
abbrev replacedSlicesAreMonitored : Rule (PolicyDeed "replaced slices are monitored") where
  sources := [⟨"29.512", "4.2.6.5.3.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled replacedSlicesAreMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "decides by operator policies whether usage is monitored by the initial or the alternative S-NSSAI", told := [(feature "NetSliceRepl", true), ("the creation of the policy association came with the alternative S-NSSAI", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the usage monitoring information of the alternative S-NSSAI in the UDR as 29.519 says", told := [(feature "NetSliceRepl", true), ("the SMF reported the change from the alternative back to the initial S-NSSAI", true), ("the PCF decides to monitor usage by the alternative S-NSSAI", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacedSlicesAreMonitored.watch : Watch replacedSlicesAreMonitored where read := policyDeeds "replaced slices are monitored"

/-- What the PCF may do, and when. -/
def replacedSlicesMayBeMonitoredTable : List CommonDuty := [
  ⟨"takes the total allowed usage of the initial S-NSSAI and DNN from the UDR", [[(feature "NetSliceRepl"), "the creation of the policy association came with the alternative S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the initial S-NSSAI"]]⟩,
  ⟨"takes the total allowed usage of the alternative S-NSSAI and DNN from the UDR", [[(feature "NetSliceRepl"), "the creation of the policy association came with the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"]]⟩,
  ⟨"enables the usage monitoring for the alternative S-NSSAI and DNN", [[(feature "NetSliceRepl"), "the creation of the policy association came with the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"], [(feature "NetSliceRepl"), "the SMF reported the change from the initial to the alternative S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"]]⟩,
  ⟨"enables the usage monitoring for the initial S-NSSAI and DNN", [[(feature "NetSliceRepl"), "the SMF reported the change from the alternative back to the initial S-NSSAI", "the PCF decides to monitor usage by the alternative S-NSSAI"]]⟩]

/-- The PCF may take the total allowed usage of the chosen S-NSSAI with the DNN from the UDR. When it monitors by the alternative S-NSSAI, it may enable the usage monitoring for the session rules and the PCC rules of the alternative S-NSSAI when this one is given or reported, and of the initial one after the change back. (`replacedSlicesMayBeMonitoredTable`) -/
abbrev replacedSlicesMayBeMonitored : Rule (PolicyDeed "replaced slices may be monitored") where
  sources := [⟨"29.512", "4.2.6.5.3.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled replacedSlicesMayBeMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the total allowed usage of the initial S-NSSAI and DNN from the UDR", told := [(feature "NetSliceRepl", true), ("the creation of the policy association came with the alternative S-NSSAI", true), ("the PCF decides to monitor usage by the initial S-NSSAI", true)], done := true }
  broken := { nfType := "PCF", deed := "enables the usage monitoring for the initial S-NSSAI and DNN", told := [(feature "NetSliceRepl", true), ("the SMF reported the change from the alternative back to the initial S-NSSAI", true), ("the PCF decides to monitor usage by the alternative S-NSSAI", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacedSlicesMayBeMonitored.watch : Watch replacedSlicesMayBeMonitored where read := policyDeeds "replaced slices may be monitored"

/-! ## Presence reporting areas -/

/-- What the PCF may do, and when. -/
def presenceMayBeFollowedTable : List CommonDuty := [
  ⟨"determines whether reports on the presence in presence reporting areas are desired", [[(feature "PRA")], [(feature "ePRA")]]⟩,
  ⟨"provides new presence reporting areas or removes existing ones", [[(feature "PRA")], [(feature "ePRA")]]⟩,
  ⟨"modifies the elements of a presence reporting area", [[(feature "PRA")], [(feature "ePRA")]]⟩,
  ⟨"removes the trigger PRA_CH", [[(feature "PRA"), "the trigger PRA_CH is set"], [(feature "ePRA"), "the trigger PRA_CH is set"]]⟩,
  ⟨"is configured with a maximum number of presence reporting areas", [[(feature "PRA")], [(feature "ePRA")]]⟩]

/-- With the feature PRA or ePRA, the PCF may determine by the profile of the subscriber whether it wants reports on the presence of the UE in areas. It may add, remove or change these areas, take the trigger PRA_CH away, and do so too when it learns that the access network of the UE does not support such reports. It may be configured with a greatest number of areas, apart for those of the core network and those for one UE. (`presenceMayBeFollowedTable`) -/
abbrev presenceMayBeFollowed : Rule (PolicyDeed "presence may be followed") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled presenceMayBeFollowedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether reports on the presence in presence reporting areas are desired", told := [(feature "PRA", true)], done := true }
  broken := { nfType := "PCF", deed := "is configured with a maximum number of presence reporting areas", told := [(feature "ePRA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceMayBeFollowed.watch : Watch presenceMayBeFollowed where read := policyDeeds "presence may be followed"

/-- What a value has, and when. -/
def presenceRequestsHaveTheirAreasTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "PRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", (notSo "the attributes were supplied before")], [(["praInfos", "*", "praId"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "PRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", (notSo "the attributes were supplied before")], [(["policyCtrlReqTriggers"], "PRA_CH")]⟩,
  ⟨"SmPolicyDecision", [(feature "ePRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", (notSo "the attributes were supplied before")], [(["praInfos", "*", "praId"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "ePRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", (notSo "the attributes were supplied before")], [(["policyCtrlReqTriggers"], "PRA_CH")]⟩]
example : contentsExist presenceRequestsHaveTheirAreasTable = true := by decide +kernel

/-- When the PCF wants reports on presence, the decision has the areas in `praInfos`, each with its identity in `praId`, and the trigger PRA_CH. (`presenceRequestsHaveTheirAreasTable`) -/
abbrev presenceRequestsHaveTheirAreas : Rule (CommonValue "presence requests have their areas") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn presenceRequestsHaveTheirAreasTable x).isEmpty
  demands x := hasContents presenceRequestsHaveTheirAreasTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"a1\":{\"praId\":\"a1\"}},\"policyCtrlReqTriggers\":[\"PRA_CH\"]}", told := [(feature "PRA", true), ("the PCF desires reports on the presence of the UE in presence reporting areas", true), ("the attributes were supplied before", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "ePRA", true), ("the PCF desires reports on the presence of the UE in presence reporting areas", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceRequestsHaveTheirAreas.watch : Watch presenceRequestsHaveTheirAreas where read := valuesInMessages policyBook "presence requests have their areas"

/-- What a value has, and when. -/
def areasForOneUeHaveTheirElementsTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "PRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", "the presence reporting area is dedicated to the UE", (notSo "the attributes were supplied before")], [(["praInfos", "*", "trackingAreaList"], ""), (["praInfos", "*", "ecgiList"], ""), (["praInfos", "*", "ncgiList"], ""), (["praInfos", "*", "globaleNbIdList"], ""), (["praInfos", "*", "globalRanNodeIdList"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "ePRA"), "the PCF desires reports on the presence of the UE in presence reporting areas", "the presence reporting area is dedicated to the UE", (notSo "the attributes were supplied before")], [(["praInfos", "*", "trackingAreaList"], ""), (["praInfos", "*", "ecgiList"], ""), (["praInfos", "*", "ncgiList"], ""), (["praInfos", "*", "globaleNbIdList"], ""), (["praInfos", "*", "globalRanNodeIdList"], "")]⟩]
example : contentsExist areasForOneUeHaveTheirElementsTable = true := by decide +kernel

/-- A presence reporting area for one UE has the list of its elements: tracking areas, E-UTRA or NR cells, global eNB identities, global RAN node identities, or several of these. (`areasForOneUeHaveTheirElementsTable`) -/
abbrev areasForOneUeHaveTheirElements : Rule (CommonValue "areas for one ue have their elements") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn areasForOneUeHaveTheirElementsTable x).isEmpty
  demands x := hasContents areasForOneUeHaveTheirElementsTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PRA_CH\"],\"praInfos\":{\"a1\":{\"praId\":\"a1\",\"trackingAreaList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}]}}}", told := [(feature "PRA", true), ("the PCF desires reports on the presence of the UE in presence reporting areas", true), ("the presence reporting area is dedicated to the UE", true), ("the attributes were supplied before", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "ePRA", true), ("the PCF desires reports on the presence of the UE in presence reporting areas", true), ("the presence reporting area is dedicated to the UE", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasForOneUeHaveTheirElements.watch : Watch areasForOneUeHaveTheirElements where read := valuesInMessages policyBook "areas for one ue have their elements"

/-- For a set of presence reporting areas that the core network has beforehand, the PCF gives the identity of the set alone in `praId`. `identity of a set of presence reporting areas`; `member of this set`: the identity of an area in it. -/
abbrev areaSetsAreOnlyNamed : Rule (CommonValue "area sets are only named") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "identity of a set of presence reporting areas").isEmpty
  demands x := (x.knows "identity of a set of presence reporting areas").all (fun s => (entryOf x.value "praInfos" (plainText (readJson s))).any fun e => (entriesOf e).all fun (n, v) => n == "praId" && plainText v == plainText (readJson s)) && (x.knows "member of this set").all fun k => (entryOf x.value "praInfos" (plainText (readJson k))).isNone
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"set1\":{\"praId\":\"set1\"}}}", told := [], known := [("identity of a set of presence reporting areas", "\"set1\""), ("member of this set", "\"a1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"set1\":{\"praId\":\"set1\"},\"a1\":{\"praId\":\"a1\"}}}", told := [], known := [("identity of a set of presence reporting areas", "\"set1\""), ("member of this set", "\"a1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaSetsAreOnlyNamed.watch : Watch areaSetsAreOnlyNamed where read := valuesInMessages policyBook "area sets are only named"

/-- The PCF adds, changes and removes areas as 4.2.6.1 says for a map, with the identities of the areas as the keys of `praInfos`: null removes an area. With the feature ePRA, also when PRA is in use too, a change of the elements of an area gives the complete new list, which takes the place of the former area. `new presence reporting area`, `area with its new complete content`: the key and the value; `presence reporting area to remove`: the key. -/
abbrev areasAreChangedByTheirIdentity : Rule (CommonValue "areas are changed by their identity") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [feature "PRA"] || holdsIn x [feature "ePRA"]) && !(x.knows "new presence reporting area" ++ x.knows "area with its new complete content" ++ x.knows "presence reporting area to remove").isEmpty
  demands x := (x.knows "new presence reporting area").all (addsEntry x.value) && (x.knows "presence reporting area to remove").all (deletesEntry x.value) && (!holdsIn x [feature "ePRA"] || (x.knows "area with its new complete content").all (addsEntry x.value))
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"a1\":{\"praId\":\"a1\",\"trackingAreaList\":[{\"tac\":\"4305\"}]},\"a2\":null}}", told := [(feature "ePRA", true), (inNotice, true)], known := [("area with its new complete content", "{\"map\":\"praInfos\",\"key\":\"a1\",\"value\":{\"trackingAreaList\":[{\"tac\":\"4305\"}]}}"), ("presence reporting area to remove", "{\"map\":\"praInfos\",\"key\":\"a2\"}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"a1\":{\"praId\":\"a1\"}}}", told := [(feature "PRA", true), (inNotice, true)], known := [("presence reporting area to remove", "{\"map\":\"praInfos\",\"key\":\"a1\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasAreChangedByTheirIdentity.watch : Watch areasAreChangedByTheirIdentity where read := valuesInMessages policyBook "areas are changed by their identity"

/-- When PRA_CH is provisioned, the presence reporting areas of the session are not more than the greatest number. `maximum number of presence reporting areas`; `other provisioned presence reporting area`: one that the SMF has already and the decision does not name. -/
abbrev areasAreNotTooMany : Rule (CommonValue "areas are not too many") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.value.has "praInfos" && !(x.knows "maximum number of presence reporting areas").isEmpty
  demands x := (x.knows "maximum number of presence reporting areas").all fun n => (numberOf n).all fun most => (((x.value.values "praInfos").flatMap entriesOf).filter (·.2.isObject)).length + (x.knows "other provisioned presence reporting area").length ≤ most
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"a1\":{\"praId\":\"a1\"}}}", told := [], known := [("maximum number of presence reporting areas", "2"), ("other provisioned presence reporting area", "\"a2\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"a1\":{\"praId\":\"a1\"},\"a3\":{\"praId\":\"a3\"}}}", told := [], known := [("maximum number of presence reporting areas", "2"), ("other provisioned presence reporting area", "\"a2\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasAreNotTooMany.watch : Watch areasAreNotTooMany where read := valuesInMessages policyBook "areas are not too many"

/-- What a value has, and when. -/
def unsupportedAreasAreRemovedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "PRA"), "the PCF removes PRA_CH because the access network does not support reports on presence"], [(["praInfos"], "null")]⟩,
  ⟨"SmPolicyDecision", [(feature "ePRA"), "the PCF removes PRA_CH because the access network does not support reports on presence"], [(["praInfos"], "null")]⟩]
example : contentsExist unsupportedAreasAreRemovedTable = true := by decide +kernel

/-- When the PCF takes the trigger PRA_CH away because the access network of the UE does not support these reports, it also removes the areas, by null in `praInfos`. (`unsupportedAreasAreRemovedTable`) -/
abbrev unsupportedAreasAreRemoved : Rule (CommonValue "unsupported areas are removed") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn unsupportedAreasAreRemovedTable x).isEmpty
  demands x := hasContents unsupportedAreasAreRemovedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":null}", told := [(feature "PRA", true), ("the PCF removes PRA_CH because the access network does not support reports on presence", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "ePRA", true), ("the PCF removes PRA_CH because the access network does not support reports on presence", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedAreasAreRemoved.watch : Watch unsupportedAreasAreRemoved where read := valuesInMessages policyBook "unsupported areas are removed"

/-- What the SMF or the PCF does, and when. -/
def presenceIsFollowedInTheAmfTable : List CommonDuty := [
  ⟨"subscribes to the presence of the UE in an area with the event exposure service of the AMF as 29.518 says", [[(provisioned "PRA_CH")]]⟩,
  ⟨"ends its subscription at the AMF for the presence in presence reporting areas", [["the PCF and the CHF removed the triggers for presence reporting areas"]]⟩,
  ⟨"behaves as the feature ePRA defines", [[(feature "PRA"), (feature "ePRA")]]⟩]

/-- The SMF uses the event exposure service of the AMF, as 29.518 says, to subscribe to the presence of the UE in an area, and ends this subscription when the PCF and the CHF have removed their triggers. With both features PRA and ePRA, each side behaves as ePRA says. (`presenceIsFollowedInTheAmfTable`) -/
abbrev presenceIsFollowedInTheAmf : Rule (PolicyDeed "presence is followed in the amf") where
  sources := [⟨"29.512", "4.2.6.5.6"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled presenceIsFollowedInTheAmfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "subscribes to the presence of the UE in an area with the event exposure service of the AMF as 29.518 says", told := [(provisioned "PRA_CH", true)], done := true }
  broken := { nfType := "SMF", deed := "behaves as the feature ePRA defines", told := [(feature "PRA", true), (feature "ePRA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsFollowedInTheAmf.watch : Watch presenceIsFollowedInTheAmf where read := policyDeeds "presence is followed in the amf"

/-! ## Reflective QoS -/

/-- What the PCF may do, and when. -/
def reflectiveQosMayBeEnabledTable : List CommonDuty := [
  ⟨"gives reflectiveQoSTimer in the answer", [["the PCF received refQosIndication true", "the PCF determines that reflective QoS control is enabled for the PDU session"]]⟩,
  ⟨"enables reflective QoS control for a downlink service data flow without guaranteed bit rate", [["the PCF received refQosIndication true", "the PCF determines that reflective QoS control is enabled for the PDU session"]]⟩]

/-- When the UE supports reflective QoS and the PCF determines by its policy and the subscription that it is enabled for the session, the PCF may give its timer in the answer, and may enable it for downlink flows without guaranteed bit rate of one or more PCC rules. (`reflectiveQosMayBeEnabledTable`) -/
abbrev reflectiveQosMayBeEnabled : Rule (PolicyDeed "reflective qos may be enabled") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled reflectiveQosMayBeEnabledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "gives reflectiveQoSTimer in the answer", told := [("the PCF received refQosIndication true", true), ("the PCF determines that reflective QoS control is enabled for the PDU session", true)], done := true }
  broken := { nfType := "PCF", deed := "enables reflective QoS control for a downlink service data flow without guaranteed bit rate", told := [("the PCF received refQosIndication true", true), ("the PCF determines that reflective QoS control is enabled for the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosMayBeEnabled.watch : Watch reflectiveQosMayBeEnabled where read := policyDeeds "reflective qos may be enabled"

/-- What the PCF does not do, and when. -/
def reflectiveQosHasItsConditionsTable : List CommonDuty := [
  ⟨"gives reflectiveQoSTimer in the answer", [[(notSo "the PCF received refQosIndication true")], [(notSo "the PCF determines that reflective QoS control is enabled for the PDU session")]]⟩,
  ⟨"enables reflective QoS control for a service data flow with a guaranteed bit rate", [[]]⟩]

/-- The PCF gives no timer of reflective QoS unless the UE supports reflective QoS and the PCF determined that it is enabled for the session. It enables it for no flow with a guaranteed bit rate. (`reflectiveQosHasItsConditionsTable`) -/
abbrev reflectiveQosHasItsConditions : Rule (PolicyDeed "reflective qos has its conditions") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled reflectiveQosHasItsConditionsTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives reflectiveQoSTimer in the answer", told := [("the PCF received refQosIndication true", false)], done := false }
  broken := { nfType := "PCF", deed := "enables reflective QoS control for a service data flow with a guaranteed bit rate", told := [], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosHasItsConditions.watch : Watch reflectiveQosHasItsConditions where read := policyDeeds "reflective qos has its conditions"

/-- What a value has, and when. -/
def reflectiveQosIsInTheQosDataTable : List PolicyContent := [
  ⟨"QosData", ["the PCF enables reflective QoS for the service data flow"], [(["reflectiveQos"], "true")]⟩]
example : contentsExist reflectiveQosIsInTheQosDataTable = true := by decide +kernel

/-- Reflective QoS is provisioned with the PCC rules: `reflectiveQos` is true in the QoS data of a flow for which the PCF enables it. (`reflectiveQosIsInTheQosDataTable`) -/
abbrev reflectiveQosIsInTheQosData : Rule (CommonValue "reflective qos is in the qos data") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn reflectiveQosIsInTheQosDataTable x).isEmpty
  demands x := hasContents reflectiveQosIsInTheQosDataTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"reflectiveQos\":true}", told := [("the PCF enables reflective QoS for the service data flow", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("the PCF enables reflective QoS for the service data flow", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosIsInTheQosData.watch : Watch reflectiveQosIsInTheQosData where read := valuesInMessages policyBook "reflective qos is in the qos data"

/-- What the PCF does, and when. -/
def reflectiveFlowsGoBothWaysTable : List CommonDuty := [
  ⟨"makes sure that uplink and downlink traffic of the service data flow are allowed", [["reflective QoS control is enabled for the service data flow"]]⟩,
  ⟨"provisions the trigger REF_QOS_IND_CH", [["the PCF determines that reflective QoS control is enabled for the PDU session"]]⟩]

/-- For a flow with reflective QoS, the PCF makes sure that uplink and downlink traffic are both allowed, and it provisions the trigger REF_QOS_IND_CH to learn of changes of the indication of the UE. (`reflectiveFlowsGoBothWaysTable`) -/
abbrev reflectiveFlowsGoBothWays : Rule (PolicyDeed "reflective flows go both ways") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled reflectiveFlowsGoBothWaysTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes sure that uplink and downlink traffic of the service data flow are allowed", told := [("reflective QoS control is enabled for the service data flow", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the trigger REF_QOS_IND_CH", told := [("the PCF determines that reflective QoS control is enabled for the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveFlowsGoBothWays.watch : Watch reflectiveFlowsGoBothWays where read := policyDeeds "reflective flows go both ways"

/-- What the SMF does, and when. -/
def reflectiveQosIsAppliedTable : List CommonDuty := [
  ⟨"applies reflective QoS control to the downlink traffic of the PCC rule", [["reflectiveQos is true in the QoS data of the PCC rule"]]⟩]

/-- The SMF applies reflective QoS control to the downlink traffic of the flows of the PCC rules whose QoS data has `reflectiveQos` true. (`reflectiveQosIsAppliedTable`) -/
abbrev reflectiveQosIsApplied : Rule (PolicyDeed "reflective qos is applied") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled reflectiveQosIsAppliedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies reflective QoS control to the downlink traffic of the PCC rule", told := [("reflectiveQos is true in the QoS data of the PCC rule", true)], done := true }
  broken := { nfType := "SMF", deed := "applies reflective QoS control to the downlink traffic of the PCC rule", told := [("reflectiveQos is true in the QoS data of the PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosIsApplied.watch : Watch reflectiveQosIsApplied where read := policyDeeds "reflective qos is applied"

/-- What is not in a value, and when. -/
def matchAllRulesAreNotReflectiveTable : List PolicyContent := [
  ⟨"QosData", ["a PCC rule whose template matches all traffic refers to it"], [(["reflectiveQos"], "true")]⟩,
  ⟨"QosData", ["a PCC rule whose template matches all traffic is provisioned", (has "defQosFlowIndication")], [(["reflectiveQos"], "")]⟩]
example : contentsExist matchAllRulesAreNotReflectiveTable = true := by decide +kernel

/-- The QoS data of a PCC rule whose template matches all traffic has no `reflectiveQos` true. When such a rule has been provisioned, QoS data with `defQosFlowIndication` has no `reflectiveQos` at all. (`matchAllRulesAreNotReflectiveTable`) -/
abbrev matchAllRulesAreNotReflective : Rule (CommonValue "match all rules are not reflective") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn matchAllRulesAreNotReflectiveTable x).isEmpty
  demands x := lacksContents matchAllRulesAreNotReflectiveTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("a PCC rule whose template matches all traffic refers to it", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"defQosFlowIndication\":true,\"reflectiveQos\":\"x\"}", told := [("a PCC rule whose template matches all traffic is provisioned", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchAllRulesAreNotReflective.watch : Watch matchAllRulesAreNotReflective where read := valuesInMessages policyBook "match all rules are not reflective"

/-- What the PCF does, and when. -/
def reflectiveQosIsDisabledTable : List CommonDuty := [
  ⟨"disables reflective QoS control for the PDU session", [["the PCF received refQosIndication false"]]⟩]

/-- When the PCF receives `refQosIndication` false, it disables reflective QoS control for the session. (`reflectiveQosIsDisabledTable`) -/
abbrev reflectiveQosIsDisabled : Rule (PolicyDeed "reflective qos is disabled") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled reflectiveQosIsDisabledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "disables reflective QoS control for the PDU session", told := [("the PCF received refQosIndication false", true)], done := true }
  broken := { nfType := "PCF", deed := "disables reflective QoS control for the PDU session", told := [("the PCF received refQosIndication false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosIsDisabled.watch : Watch reflectiveQosIsDisabled where read := policyDeeds "reflective qos is disabled"

/-- What a value has, and when. -/
def disabledReflectiveQosIsFalseTable : List PolicyContent := [
  ⟨"QosData", ["the PCF disables reflective QoS for the PCC rule because refQosIndication is false"], [(["reflectiveQos"], "false")]⟩]
example : contentsExist disabledReflectiveQosIsFalseTable = true := by decide +kernel

/-- To disable reflective QoS, the PCF sets `reflectiveQos` to false in the QoS data of the PCC rules concerned. (`disabledReflectiveQosIsFalseTable`) -/
abbrev disabledReflectiveQosIsFalse : Rule (CommonValue "disabled reflective qos is false") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn disabledReflectiveQosIsFalseTable x).isEmpty
  demands x := hasContents disabledReflectiveQosIsFalseTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"reflectiveQos\":false}", told := [("the PCF disables reflective QoS for the PCC rule because refQosIndication is false", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("the PCF disables reflective QoS for the PCC rule because refQosIndication is false", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disabledReflectiveQosIsFalse.watch : Watch disabledReflectiveQosIsFalse where read := valuesInMessages policyBook "disabled reflective qos is false"

/-- What the PCF may do, and when. -/
def disabledReflectiveQosMayChangeMoreTable : List CommonDuty := [
  ⟨"updates other QoS parameters in the QoS data", [["the PCF received refQosIndication false"]]⟩,
  ⟨"sets packetFilterUsage to true in the flow information of the PCC rule", [["the PCF received refQosIndication false"]]⟩]

/-- With this the PCF may change other QoS parameters of this data, and set `packetFilterUsage` to true in the flow information of the PCC rule. (`disabledReflectiveQosMayChangeMoreTable`) -/
abbrev disabledReflectiveQosMayChangeMore : Rule (PolicyDeed "disabled reflective qos may change more") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled disabledReflectiveQosMayChangeMoreTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates other QoS parameters in the QoS data", told := [("the PCF received refQosIndication false", true)], done := true }
  broken := { nfType := "PCF", deed := "sets packetFilterUsage to true in the flow information of the PCC rule", told := [("the PCF received refQosIndication false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disabledReflectiveQosMayChangeMore.watch : Watch disabledReflectiveQosMayChangeMore where read := policyDeeds "disabled reflective qos may change more"

end FiveG.SmPolicy
