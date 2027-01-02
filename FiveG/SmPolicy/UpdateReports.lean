import FiveG.SmPolicy.Procedures

/-! What the SMF reports in an update of the policies: access network information, accumulated usage, addresses, the result of the removal and of the allocation of PCC rules, errors of rules and decisions, presence, and QoS targets and monitoring (29.512 4.2.4.9 to 4.2.4.16, 4.2.4.20, 4.2.4.21, 4.2.4.24, 4.2.4.26). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## Access network information -/

/-- What the SMF does, and when. -/
def accessInformationIsSoughtTable : List CommonDuty := [
  ⟨"checks whether the access network information is available", [[(provisioned "AN_INFO"), "the PCF asked for access network information with lastReqRuleData"]]⟩,
  ⟨"applies Namf_EventExposure of 29.518 for a single report of the time zone or the location", [[(provisioned "AN_INFO"), "the PCF asked for access network information with lastReqRuleData", (notSo "the access network information asked for is available"), (notSo "the PDU session is home routed"), "the SMF controls the service area where the UE is"]]⟩,
  ⟨"applies Nsmf_PDUSession of 29.502 so that the other SMF asks the AMF for a single report", [[(provisioned "AN_INFO"), "the PCF asked for access network information with lastReqRuleData", (notSo "the access network information asked for is available"), "the PDU session is home routed"], [(provisioned "AN_INFO"), "the PCF asked for access network information with lastReqRuleData", (notSo "the access network information asked for is available"), (notSo "the SMF controls the service area where the UE is")]]⟩,
  ⟨"gives the access network information to the PCF as 29.512 4.2.4.2 says", [[(provisioned "AN_INFO"), "the PCF asked for access network information with lastReqRuleData", "the SMF received the access network information from the AMF"]]⟩]
/-- When AN_INFO is provisioned and the PCF asks for the time zone, the location or, with UeSatUeComm, the serving satellite for PCC rules, the SMF checks whether the information is available. If not, it asks the AMF with Namf_EventExposure for a single report, as 29.518 says; for a home routed session, or a UE outside its service area, it has the other SMF do so with Nsmf_PDUSession, as 29.502 says. (`accessInformationIsSoughtTable`) -/
abbrev accessInformationIsSought : Rule (PolicyDeed "access information is sought") where
  sources := [⟨"29.512", "4.2.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled accessInformationIsSoughtTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "checks whether the access network information is available", told := [(provisioned "AN_INFO", true), ("the PCF asked for access network information with lastReqRuleData", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the access network information to the PCF as 29.512 4.2.4.2 says", told := [(provisioned "AN_INFO", true), ("the PCF asked for access network information with lastReqRuleData", true), ("the SMF received the access network information from the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessInformationIsSought.watch : Watch accessInformationIsSought where read := policyDeeds "access information is sought"

/-- What a value has, and when. -/
def requestedAccessInformation : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports access network information that the PCF asked for"], [(["repPolicyCtrlReqTriggers"], "AN_INFO")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports access network information that the PCF asked for", "the PCF asked for the location of the UE with the PCC rule", "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports access network information that the PCF asked for", "the PCF asked for the location of the UE with the PCC rule", "the SMF has the location of the UE", "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports access network information that the PCF asked for", "the PCF asked for the location of the UE with the PCC rule", (notSo "the SMF has the location of the UE")], [(["servingNetwork"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports access network information that the PCF asked for", "the PCF asked for the time zone of the UE with the PCC rule", "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports access network information that the PCF asked for", (feature "UeSatUeComm"), "the PCF asked for the serving satellite with the PCC rule", "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the PCF asked for the location of the UE with the PCC rule", "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the PCF asked for the location of the UE with the PCC rule", "the SMF has the location of the UE", "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the PCF asked for the location of the UE with the PCC rule", (notSo "the SMF has the location of the UE")], [(["servingNetwork"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the PCF asked for the time zone of the UE with the PCC rule", "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "NetLoc"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", (feature "UeSatUeComm"), "the PCF asked for the serving satellite with the PCC rule", "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩]
example : contentsExist requestedAccessInformation = true := by decide +kernel

/-- With NetLoc, what the SMF gives of the access network information that the PCF asked for with a PCC rule, in a report of its own with AN_INFO or with the end of the QoS flow: the location and its time; when it has no location, the serving network; the time zone; with UeSatUeComm, the serving satellite. (`requestedAccessInformation`) -/
abbrev requestedAccessInformationIsGiven : Rule (CommonValue "requested access information is given") where
  sources := [⟨"29.512", "4.2.4.7"⟩, ⟨"29.512", "4.2.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn requestedAccessInformation x).isEmpty
  demands x := hasContents requestedAccessInformation x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AN_INFO\"],\"ueTimeZone\":\"+01:00\"}", told := [(feature "NetLoc", true), ("it reports access network information that the PCF asked for", true), ("the PCF asked for the time zone of the UE with the PCC rule", true), ("the SMF has the time zone of the UE", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AN_INFO\"]}", told := [(feature "NetLoc", true), ("it reports access network information that the PCF asked for", true), ("the PCF asked for the location of the UE with the PCC rule", true), ("the SMF has the location of the UE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedAccessInformationIsGiven.watch : Watch requestedAccessInformationIsGiven where read := valuesInMessages policyBook "requested access information is given"

/-- What the SMF does not do, and when. -/
def accessInformationIsReportedOnceTable : List CommonDuty := [
  ⟨"reports an update of the access network information that came from the RAN", [["the SMF reported the access network information already", (notSo "PCC rules that ask for the access network information were provisioned or removed since"), (notSo "the QoS flow or the PDU session was released")]]⟩]
/-- The SMF does not report later updates of the access network information from the RAN, unless PCC rules that ask for it are provisioned or removed again, or the QoS flow or the PDU session was released. (`accessInformationIsReportedOnceTable`) -/
abbrev accessInformationIsReportedOnce : Rule (PolicyDeed "access information is reported once") where
  sources := [⟨"29.512", "4.2.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled accessInformationIsReportedOnceTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports an update of the access network information that came from the RAN", told := [("the SMF reported the access network information already", true), ("PCC rules that ask for the access network information were provisioned or removed since", false), ("the QoS flow or the PDU session was released", false)], done := false }
  broken := { nfType := "SMF", deed := "reports an update of the access network information that came from the RAN", told := [("the SMF reported the access network information already", true), ("PCC rules that ask for the access network information were provisioned or removed since", false), ("the QoS flow or the PDU session was released", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessInformationIsReportedOnce.watch : Watch accessInformationIsReportedOnce where read := policyDeeds "access information is reported once"

/-! ## Accumulated usage -/

/-- What the SMF does, and when. -/
def usageIsReportedToThePcfTable : List CommonDuty := [
  ⟨"reports the accumulated usage to the PCF", [[(feature "UMC"), "a usage threshold is reached"], [(feature "UMC"), "all the PCC rules with usage monitoring for a monitoring key are removed or deactivated"], [(feature "UMC"), "the PCF disabled the usage monitoring"], [(feature "UMC"), "the PDU session is terminated"], [(feature "UMC"), "the PCF asked for the report of the accumulated usage"]]⟩,
  ⟨"sends the PCF an update with the accumulated usage", [[(feature "UMC"), "the UPF reported the accumulated usage during the PDU session"]]⟩]
/-- With UMC, the SMF reports the accumulated usage when a threshold is reached, when the last PCC rules of a monitoring key are removed or deactivated, when the PCF disables the monitoring or asks for the report, and when the PDU session ends. During the session, when the UPF reports the usage as 29.244 says, it sends an update to the PCF. (`usageIsReportedToThePcfTable`) -/
abbrev usageIsReportedToThePcf : Rule (PolicyDeed "usage is reported to the pcf") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled usageIsReportedToThePcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the accumulated usage to the PCF", told := [(feature "UMC", true), ("a usage threshold is reached", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF an update with the accumulated usage", told := [(feature "UMC", true), ("the UPF reported the accumulated usage during the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsReportedToThePcf.watch : Watch usageIsReportedToThePcf where read := policyDeeds "usage is reported to the pcf"

/-- What a value has, and when. -/
def usageContents : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports the accumulated usage"], [(["accuUsageReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the accumulated usage"], [(["repPolicyCtrlReqTriggers"], "US_RE")]⟩, ⟨"AccuUsageReport", [], [(["refUmIds"], "")]⟩,
  ⟨"AccuUsageReport", [], [(["timeUsage"], ""), (["volUsage"], ""), (["volUsageUplink"], ""), (["volUsageDownlink"], "")]⟩,
  ⟨"AccuUsageReport", ["the PCF gave a monitoring time for the usage monitoring", "the UPF gave usage reports for before and after the monitoring time"], [(["nextTimeUsage"], ""), (["nextVolUsage"], ""), (["nextVolUsageUplink"], ""), (["nextVolUsageDownlink"], "")]⟩,
  ⟨"AccuUsageReport", ["the PCF gave thresholds of volume and of time, and one of them was reached"], [(["timeUsage"], "")]⟩,
  ⟨"AccuUsageReport", ["the PCF gave thresholds of volume and of time, and one of them was reached"], [(["volUsage"], ""), (["volUsageUplink"], ""), (["volUsageDownlink"], "")]⟩]
example : contentsExist usageContents = true := by decide +kernel

/-- The update on accumulated usage has `accuUsageReports` with US_RE. An AccuUsageReport is for one monitoring control in `refUmIds` and has its usage by time, volume or volume of a direction. With a monitoring time, this is the usage before it; when the UPF gave two reports, the usage after it is there too, in the attributes that begin with next. When there are thresholds of volume and of time and one is reached, the usage of both is given. (`usageContents`) -/
abbrev usageReportHasItsContent : Rule (CommonValue "usage report has its content") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn usageContents x).isEmpty
  demands x := hasContents usageContents x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"US_RE\"],\"accuUsageReports\":[{\"refUmIds\":\"u1\",\"volUsage\":1000}]}", told := [("the update reports the accumulated usage", true)] }
  broken := { type := "AccuUsageReport", value := readJson "{\"refUmIds\":\"u1\",\"volUsage\":1000}", told := [("the PCF gave a monitoring time for the usage monitoring", true), ("the UPF gave usage reports for before and after the monitoring time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageReportHasItsContent.watch : Watch usageReportHasItsContent where read := valuesInMessages policyBook "usage report has its content"

/-- What a value has, and when. -/
def thresholdsThatGoOn : List PolicyContent := [
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the monitoring goes on for the total volume"], [(["volumeThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the monitoring goes on for the uplink volume"], [(["volumeThresholdUplink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the monitoring goes on for the downlink volume"], [(["volumeThresholdDownlink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the monitoring goes on for the time"], [(["timeThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", (has "monitoringTime"), "the monitoring goes on after the monitoring time for the total volume"], [(["nextVolThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", (has "monitoringTime"), "the monitoring goes on after the monitoring time for the uplink volume"], [(["nextVolThresholdUplink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", (has "monitoringTime"), "the monitoring goes on after the monitoring time for the downlink volume"], [(["nextVolThresholdDownlink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", (has "monitoringTime"), "the monitoring goes on after the monitoring time for the time"], [(["nextTimeThreshold"], "")]⟩]
example : contentsExist thresholdsThatGoOn = true := by decide +kernel

/-- In its answer to a report of usage, the PCF gives a new threshold for each level for which the monitoring goes on, in the same attribute as before; when `monitoringTime` is given, also the one for after this time. (`thresholdsThatGoOn`) -/
abbrev goingOnMonitoringHasNewThresholds : Rule (CommonValue "going on monitoring has new thresholds") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn thresholdsThatGoOn x).isEmpty
  demands x := hasContents thresholdsThatGoOn x
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"volumeThreshold\":2000}", told := [("it answers a report of the accumulated usage", true), ("the monitoring goes on for the total volume", true)] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"monitoringTime\":\"2024-01-01T00:00:00Z\",\"timeThreshold\":60}", told := [("it answers a report of the accumulated usage", true), ("the monitoring goes on after the monitoring time for the time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def goingOnMonitoringHasNewThresholds.watch : Watch goingOnMonitoringHasNewThresholds where read := valuesInMessages policyBook "going on monitoring has new thresholds"

/-- What is not in a value, and when. -/
def thresholdsThatStop : List PolicyContent := [
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the PCF wants to stop the monitoring for the total volume"], [(["volumeThreshold"], ""), (["nextVolThreshold"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the PCF wants to stop the monitoring for the uplink volume"], [(["volumeThresholdUplink"], ""), (["nextVolThresholdUplink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the PCF wants to stop the monitoring for the downlink volume"], [(["volumeThresholdDownlink"], ""), (["nextVolThresholdDownlink"], "")]⟩,
  ⟨"UsageMonitoringData", ["it answers a report of the accumulated usage", "the PCF wants to stop the monitoring for the time"], [(["timeThreshold"], ""), (["nextTimeThreshold"], "")]⟩]
example : contentsExist thresholdsThatStop = true := by decide +kernel

/-- In its answer to a report of usage, the PCF gives no threshold for a level for which the monitoring stops, neither the present one nor the one for after the monitoring time. (`thresholdsThatStop`) -/
abbrev stoppedLevelHasNoThreshold : Rule (CommonValue "stopped level has no threshold") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn thresholdsThatStop x).isEmpty
  demands x := lacksContents thresholdsThatStop x
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"timeThreshold\":60}", told := [("it answers a report of the accumulated usage", true), ("the PCF wants to stop the monitoring for the total volume", true)] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"timeThreshold\":60}", told := [("it answers a report of the accumulated usage", true), ("the PCF wants to stop the monitoring for the time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stoppedLevelHasNoThreshold.watch : Watch stoppedLevelHasNoThreshold where read := valuesInMessages policyBook "stopped level has no threshold"

/-- What the PCF does, and when. -/
def pcfAnswersTheUsageTable : List CommonDuty := [
  ⟨"indicates to the SMF whether the usage monitoring goes on", [["the PCF received a report of the accumulated usage"]]⟩,
  ⟨"gives no thresholds of the monitoring control in the answer or removes the reference to it from the rule", [["the PCF received a report of the accumulated usage", "the PCF wants to stop the monitoring control"]]⟩,
  ⟨"deducts the reported usage from the total allowed usage", [["the PCF received a report of the accumulated usage"]]⟩]
/-- After a report of usage, the PCF tells the SMF whether the monitoring goes on. To stop a monitoring control as a whole, it gives no threshold for it in the answer, or removes the reference to it from the dynamic PCC rule or session rule. It deducts the usage from what is allowed for the PDU session, the monitoring key or both. (`pcfAnswersTheUsageTable`) -/
abbrev pcfAnswersTheUsage : Rule (PolicyDeed "pcf answers the usage") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfAnswersTheUsageTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "indicates to the SMF whether the usage monitoring goes on", told := [("the PCF received a report of the accumulated usage", true)], done := true }
  broken := { nfType := "PCF", deed := "deducts the reported usage from the total allowed usage", told := [("the PCF received a report of the accumulated usage", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfAnswersTheUsage.watch : Watch pcfAnswersTheUsage where read := policyDeeds "pcf answers the usage"

/-- What the PCF may do, and when. -/
def pcfMayDecideOnTheUsageTable : List CommonDuty := [
  ⟨"updates PCC rules based on the usage and provisions them to the SMF", [["the PCF received a report of the accumulated usage"]]⟩,
  ⟨"applies other policy decisions and interacts with the SMF", [["the remaining allowed usage is zero or less"]]⟩]
/-- After a report of usage, the PCF may derive and update PCC rules from the usage that remains or was reported, and give them to the SMF. When nothing remains, it may make other policy decisions. (`pcfMayDecideOnTheUsageTable`) -/
abbrev pcfMayDecideOnTheUsage : Rule (PolicyDeed "pcf may decide on the usage") where
  sources := [⟨"29.512", "4.2.4.10.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayDecideOnTheUsageTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates PCC rules based on the usage and provisions them to the SMF", told := [("the PCF received a report of the accumulated usage", true)], done := true }
  broken := { nfType := "PCF", deed := "applies other policy decisions and interacts with the SMF", told := [("the remaining allowed usage is zero or less", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayDecideOnTheUsage.watch : Watch pcfMayDecideOnTheUsage where read := policyDeeds "pcf may decide on the usage"

/-- What the SMF does, and when. -/
def lastRuleOfAKeyEndsInAReportTable : List CommonDuty := [
  ⟨"sends the PCF a new update with the accumulated usage", [["the PCF removed or deactivated the last PCC rule of a monitoring key in a notification"], ["the PCF removed or deactivated the last PCC rule of a monitoring key in the answer to an update", (notSo "this update reported the usage of the monitoring key")], ["the answer of the SMF to a notification reported in ruleReports that the last PCC rule of a monitoring key is inactive"]]⟩]
/-- When the PCF removes or deactivates the last PCC rule of a monitoring key, in a notification, or in the answer to an update that did not report the usage of this key, the SMF sends a new update with the accumulated usage. So it does when its answer to a notification had `ruleReports` for the last PCC rule of a monitoring key as inactive. (`lastRuleOfAKeyEndsInAReportTable`) -/
abbrev lastRuleOfAKeyEndsInAReport : Rule (PolicyDeed "last rule of a key ends in a report") where
  sources := [⟨"29.512", "4.2.4.10.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled lastRuleOfAKeyEndsInAReportTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF a new update with the accumulated usage", told := [("the PCF removed or deactivated the last PCC rule of a monitoring key in a notification", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF a new update with the accumulated usage", told := [("the answer of the SMF to a notification reported in ruleReports that the last PCC rule of a monitoring key is inactive", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastRuleOfAKeyEndsInAReport.watch : Watch lastRuleOfAKeyEndsInAReport where read := policyDeeds "last rule of a key ends in a report"

/-- What a value has, and when. -/
def inactiveLastRuleComesWithTheUsageTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(has "ruleReports"), "it reports that the last PCC rule of a monitoring key is inactive"], [(["accuUsageReports"], "")]⟩]
example : contentsExist inactiveLastRuleComesWithTheUsageTable = true := by decide +kernel

/-- When the update reports in `ruleReports` that the last PCC rule of a monitoring key is inactive, it also has the accumulated usage for this key in `accuUsageReports`. (`inactiveLastRuleComesWithTheUsageTable`) -/
abbrev inactiveLastRuleComesWithTheUsage : Rule (CommonValue "inactive last rule comes with the usage") where
  sources := [⟨"29.512", "4.2.4.10.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn inactiveLastRuleComesWithTheUsageTable x).isEmpty
  demands x := hasContents inactiveLastRuleComesWithTheUsageTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"US_RE\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}],\"accuUsageReports\":[{\"refUmIds\":\"u1\",\"volUsage\":1000}]}", told := [("it reports that the last PCC rule of a monitoring key is inactive", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}]}", told := [("it reports that the last PCC rule of a monitoring key is inactive", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveLastRuleComesWithTheUsage.watch : Watch inactiveLastRuleComesWithTheUsage where read := valuesInMessages policyBook "inactive last rule comes with the usage"

/-! ## Prefixes of a multi-homing session -/

/-- What the SMF does, and when. -/
def prefixesOfAnchorsAreReportedTable : List CommonDuty := [
  ⟨"informs the PCF of the new IPv6 prefix", [["the SMF allocated an IPv6 prefix to a new PDU session anchor"]]⟩,
  ⟨"informs the PCF of the released IPv6 prefix", [["the SMF removed a PDU session anchor with its IPv6 prefix"]]⟩]
/-- The SMF tells the PCF which IPv6 prefixes are allocated to a new PDU session anchor of a multi-homing session, and which are released with an anchor that it removes. (`prefixesOfAnchorsAreReportedTable`) -/
abbrev prefixesOfAnchorsAreReported : Rule (PolicyDeed "prefixes of anchors are reported") where
  sources := [⟨"29.512", "4.2.4.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled prefixesOfAnchorsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "informs the PCF of the new IPv6 prefix", told := [("the SMF allocated an IPv6 prefix to a new PDU session anchor", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF of the released IPv6 prefix", told := [("the SMF removed a PDU session anchor with its IPv6 prefix", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixesOfAnchorsAreReported.watch : Watch prefixesOfAnchorsAreReported where read := policyDeeds "prefixes of anchors are reported"

/-- What the SMF may do, and when. -/
def anchorsMayBeAddedTable : List CommonDuty := [
  ⟨"inserts an additional PDU session anchor by IPv6 multi-homing", [[]]⟩]
/-- The SMF may add a PDU session anchor to an existing PDU session by IPv6 multi-homing. (`anchorsMayBeAddedTable`) -/
abbrev anchorsMayBeAdded : Rule (PolicyDeed "anchors may be added") where
  sources := [⟨"29.512", "4.2.4.11"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled anchorsMayBeAddedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "inserts an additional PDU session anchor by IPv6 multi-homing", done := true }
  broken := { nfType := "SMF", deed := "inserts an additional PDU session anchor by IPv6 multi-homing", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorsMayBeAdded.watch : Watch anchorsMayBeAdded where read := policyDeeds "anchors may be added"

/-- What a value has, and when. -/
def prefixReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports the IPv6 prefix of a new PDU session anchor"], [(["repPolicyCtrlReqTriggers"], "UE_IP_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the IPv6 prefix of a new PDU session anchor"], [(["ipv6AddressPrefix"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the released IPv6 prefix of a PDU session anchor"], [(["repPolicyCtrlReqTriggers"], "UE_IP_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the released IPv6 prefix of a PDU session anchor"], [(["relIpv6AddressPrefix"], "")]⟩]
example : contentsExist prefixReportHasItsContentTable = true := by decide +kernel

/-- The update on the prefixes of anchors has the trigger UE_IP_CH, with the new prefix in `ipv6AddressPrefix` or the released one in `relIpv6AddressPrefix`. (`prefixReportHasItsContentTable`) -/
abbrev prefixReportHasItsContent : Rule (CommonValue "prefix report has its content") where
  sources := [⟨"29.512", "4.2.4.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn prefixReportHasItsContentTable x).isEmpty
  demands x := hasContents prefixReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_IP_CH\"],\"ipv6AddressPrefix\":\"2001:db8:1::/64\"}", told := [("it reports the IPv6 prefix of a new PDU session anchor", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_IP_CH\"]}", told := [("it reports the released IPv6 prefix of a PDU session anchor", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixReportHasItsContent.watch : Watch prefixReportHasItsContent where read := valuesInMessages policyBook "prefix report has its content"

/-- What a value may have, and when. -/
def morePrefixesMayBeReportedTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports the IPv6 prefix of a new PDU session anchor", (feature "MultiIpv6AddrPrefix")], [(["addIpv6AddrPrefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the released IPv6 prefix of a PDU session anchor", (feature "MultiIpv6AddrPrefix")], [(["addRelIpv6AddrPrefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the IPv6 prefix of a new PDU session anchor", (feature "UnlimitedMultiIpv6Prefix")], [(["multiIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports the released IPv6 prefix of a PDU session anchor", (feature "UnlimitedMultiIpv6Prefix")], [(["multiRelIpv6Prefixes"], "")]⟩]
example : contentsExist morePrefixesMayBeReportedTable = true := by decide +kernel

/-- The update may have more prefixes: with MultiIpv6AddrPrefix an additional new one in `addIpv6AddrPrefixes` and an additional released one in `addRelIpv6AddrPrefixes`; with UnlimitedMultiIpv6Prefix several new ones in `multiIpv6Prefixes` and several released ones in `multiRelIpv6Prefixes`. (`morePrefixesMayBeReportedTable`) -/
abbrev morePrefixesMayBeReported : Rule (CommonValue "more prefixes may be reported") where
  sources := [⟨"29.512", "4.2.4.11"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn morePrefixesMayBeReportedTable x).isEmpty
  demands x := hasContents morePrefixesMayBeReportedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_IP_CH\"],\"ipv6AddressPrefix\":\"2001:db8:1::/64\",\"addIpv6AddrPrefixes\":\"2001:db8:2::/64\"}", told := [("it reports the IPv6 prefix of a new PDU session anchor", true), (feature "MultiIpv6AddrPrefix", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_IP_CH\"],\"ipv6AddressPrefix\":\"2001:db8:1::/64\"}", told := [("it reports the IPv6 prefix of a new PDU session anchor", true), (feature "UnlimitedMultiIpv6Prefix", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def morePrefixesMayBeReported.watch : Watch morePrefixesMayBeReported where read := valuesInMessages policyBook "more prefixes may be reported"

/-- What the PCF does, and when. -/
def pcfFollowsThePrefixesTable : List CommonDuty := [
  ⟨"determines the rules associated with the IPv6 prefixes", [["the SMF reported new IPv6 prefixes of a multi-homing session"], ["the SMF reported released IPv6 prefixes of a multi-homing session"]]⟩,
  ⟨"provisions the rules of the new prefixes to the SMF as 29.512 5.6.2.6 and 5.6.2.7 say", [["the SMF reported new IPv6 prefixes of a multi-homing session"]]⟩,
  ⟨"considers the new prefixes in later updates of the rules", [["the SMF reported new IPv6 prefixes of a multi-homing session"]]⟩,
  ⟨"removes or updates at the SMF the rules associated with the released prefixes", [["the SMF reported released IPv6 prefixes of a multi-homing session"]]⟩,
  ⟨"removes the released prefixes", [["the SMF reported released IPv6 prefixes of a multi-homing session"]]⟩]
/-- For new prefixes, the PCF determines the PCC rules and session rules concerned and provisions them to the SMF as 5.6.2.6 and 5.6.2.7 say, and takes the prefixes into account when it updates rules later. For released prefixes, it determines the rules associated with them, removes or updates these at the SMF, and removes the prefixes. (`pcfFollowsThePrefixesTable`) -/
abbrev pcfFollowsThePrefixes : Rule (PolicyDeed "pcf follows the prefixes") where
  sources := [⟨"29.512", "4.2.4.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfFollowsThePrefixesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines the rules associated with the IPv6 prefixes", told := [("the SMF reported new IPv6 prefixes of a multi-homing session", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the released prefixes", told := [("the SMF reported released IPv6 prefixes of a multi-homing session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfFollowsThePrefixes.watch : Watch pcfFollowsThePrefixes where read := policyDeeds "pcf follows the prefixes"

/-! ## Results for PCC rules -/

/-- What the SMF does, and when. -/
def releaseIsReportedTable : List CommonDuty := [
  ⟨"reports the completion of the QoS flow procedure with a RequestedRuleData for RES_RELEASE", [[(feature "RAN-NAS-Cause"), "the PCF asked for the result of the removal of PCC rules", "the QoS flow ended because of the removal of PCC rules"]]⟩]
/-- When the PCF asked for it, the SMF reports that the resources of removed PCC rules were released: it tells of the end of the QoS flow procedure, with a RequestedRuleData that has RES_RELEASE in `reqData` and refers to the PCC rule. (`releaseIsReportedTable`) -/
abbrev releaseIsReported : Rule (PolicyDeed "release is reported") where
  sources := [⟨"29.512", "4.2.4.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled releaseIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the completion of the QoS flow procedure with a RequestedRuleData for RES_RELEASE", told := [(feature "RAN-NAS-Cause", true), ("the PCF asked for the result of the removal of PCC rules", true), ("the QoS flow ended because of the removal of PCC rules", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the completion of the QoS flow procedure with a RequestedRuleData for RES_RELEASE", told := [(feature "RAN-NAS-Cause", true), ("the PCF asked for the result of the removal of PCC rules", true), ("the QoS flow ended because of the removal of PCC rules", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsReported.watch : Watch releaseIsReported where read := policyDeeds "release is reported"

/-- What a value has, and when. -/
def releaseReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports PCC rules that were removed on request of the PCF with a notification of the release of resources"], [(["repPolicyCtrlReqTriggers"], "RES_RELEASE")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports PCC rules that were removed on request of the PCF with a notification of the release of resources"], [(["ruleReports"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules that were removed on request of the PCF with a notification of the release of resources"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"RuleReport", ["it reports PCC rules that were removed on request of the PCF with a notification of the release of resources"], [(["pccRuleIds"], "")]⟩]
example : contentsExist releaseReportHasItsContentTable = true := by decide +kernel

/-- The update on the release of resources has the trigger RES_RELEASE and `ruleReports`, where the rules concerned are in one RuleReport with INACTIVE as `ruleStatus`. (`releaseReportHasItsContentTable`) -/
abbrev releaseReportHasItsContent : Rule (CommonValue "release report has its content") where
  sources := [⟨"29.512", "4.2.4.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn releaseReportHasItsContentTable x).isEmpty
  demands x := hasContents releaseReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_RELEASE\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}]}", told := [("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\"}", told := [("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseReportHasItsContent.watch : Watch releaseReportHasItsContent where read := valuesInMessages policyBook "release report has its content"

/-- The update on the release of resources has one element in `ruleReports` for the rules concerned. -/
abbrev releasedRulesAreInOneReport : Rule (CommonValue "released rules are in one report") where
  sources := [⟨"29.512", "4.2.4.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && holdsIn x ["it reports PCC rules that were removed on request of the PCF with a notification of the release of resources"]
  demands x := (valuesThrough ["ruleReports"] x.value).length == 1
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_RELEASE\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\",\"r2\"],\"ruleStatus\":\"INACTIVE\"}]}", told := [("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_RELEASE\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"},{\"pccRuleIds\":[\"r2\"],\"ruleStatus\":\"INACTIVE\"}]}", told := [("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedRulesAreInOneReport.watch : Watch releasedRulesAreInOneReport where read := valuesInMessages policyBook "released rules are in one report"

/-- What the SMF does, and when. -/
def chargingIdentifierIsReportedTable : List CommonDuty := [
  ⟨"reports the access network charging identifier to the PCF", [[(provisioned "AN_CH_COR"), "the PCF asked with CH_ID for the access network charging identifier of dynamic PCC rules"]]⟩]
/-- When AN_CH_COR is provisioned and the PCF asked with CH_ID for the access network charging identifier of dynamic PCC rules, the SMF reports the one that it assigned to the PDU session. (`chargingIdentifierIsReportedTable`) -/
abbrev chargingIdentifierIsReported : Rule (PolicyDeed "charging identifier is reported") where
  sources := [⟨"29.512", "4.2.4.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled chargingIdentifierIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the access network charging identifier to the PCF", told := [(provisioned "AN_CH_COR", true), ("the PCF asked with CH_ID for the access network charging identifier of dynamic PCC rules", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the access network charging identifier to the PCF", told := [(provisioned "AN_CH_COR", true), ("the PCF asked with CH_ID for the access network charging identifier of dynamic PCC rules", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierIsReported.watch : Watch chargingIdentifierIsReported where read := policyDeeds "charging identifier is reported"

/-- What a value has, and when. -/
def chargingIdentifierHasItsPlaceTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports the access network charging identifier that the PCF asked for with CH_ID"], [(["accNetChIds"], "")]⟩,
  ⟨"AccNetChId", ["the identifier is one that the SMF assigned to the whole PDU session", "the charging identifier is in the range of Uint32"], [(["accNetChaIdValue"], "")]⟩,
  ⟨"AccNetChId", ["the identifier is one that the SMF assigned to the whole PDU session", "the charging identifier is in the range of Uint32"], [(["sessionChScope"], "true")]⟩,
  ⟨"AccNetChId", [(feature "AccNetChargId_String"), "the identifier is one that the SMF assigned to the whole PDU session", (notSo "the charging identifier is in the range of Uint32")], [(["accNetChargId"], "")]⟩,
  ⟨"AccNetChId", [(feature "AccNetChargId_String"), "the identifier is one that the SMF assigned to the whole PDU session", (notSo "the charging identifier is in the range of Uint32")], [(["sessionChScope"], "true")]⟩]
example : contentsExist chargingIdentifierHasItsPlaceTable = true := by decide +kernel

/-- The access network charging identifier of the PDU session is in `accNetChIds`: in `accNetChaIdValue` when it is in the range of Uint32; otherwise, with AccNetChargId_String, in `accNetChargId`. `sessionChScope` is true. (`chargingIdentifierHasItsPlaceTable`) -/
abbrev chargingIdentifierHasItsPlace : Rule (CommonValue "charging identifier has its place") where
  sources := [⟨"29.512", "4.2.4.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn chargingIdentifierHasItsPlaceTable x).isEmpty
  demands x := hasContents chargingIdentifierHasItsPlaceTable x
  respected := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7,\"sessionChScope\":true}", told := [("the identifier is one that the SMF assigned to the whole PDU session", true), ("the charging identifier is in the range of Uint32", true)] }
  broken := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7,\"sessionChScope\":true}", told := [(feature "AccNetChargId_String", true), ("the identifier is one that the SMF assigned to the whole PDU session", true), ("the charging identifier is in the range of Uint32", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierHasItsPlace.watch : Watch chargingIdentifierHasItsPlace where read := valuesInMessages policyBook "charging identifier has its place"

/-- Outside the interworking with EPS, the update has one element in `accNetChIds`. -/
abbrev oneChargingIdentifierIsGiven : Rule (CommonValue "one charging identifier is given") where
  sources := [⟨"29.512", "4.2.4.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && holdsIn x ["it reports the access network charging identifier that the PCF asked for with CH_ID", notSo withEpc]
  demands x := (valuesThrough ["accNetChIds"] x.value).length == 1
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"accNetChIds\":[{\"accNetChaIdValue\":7,\"sessionChScope\":true}]}", told := [("it reports the access network charging identifier that the PCF asked for with CH_ID", true), (withEpc, false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"accNetChIds\":[{\"accNetChaIdValue\":7,\"sessionChScope\":true},{\"accNetChaIdValue\":8,\"sessionChScope\":true}]}", told := [("it reports the access network charging identifier that the PCF asked for with CH_ID", true), (withEpc, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneChargingIdentifierIsGiven.watch : Watch oneChargingIdentifierIsGiven where read := valuesInMessages policyBook "one charging identifier is given"

/-- What the PCF may do, and when. -/
def chargingIdentifierMayBeAskedForTable : List CommonDuty := [
  ⟨"asks in the answer for the access network charging identifier as 29.512 4.2.6.5.1 says", [[(notSo "the PCF has the access network charging identifier of the PDU session")]]⟩]
/-- When the PCF does not have the access network charging identifier of the PDU session, it may ask for that of new dynamic PCC rules in its answer, as 4.2.6.5.1 says. (`chargingIdentifierMayBeAskedForTable`) -/
abbrev chargingIdentifierMayBeAskedFor : Rule (PolicyDeed "charging identifier may be asked for") where
  sources := [⟨"29.512", "4.2.4.13"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chargingIdentifierMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks in the answer for the access network charging identifier as 29.512 4.2.6.5.1 says", told := [("the PCF has the access network charging identifier of the PDU session", false)], done := true }
  broken := { nfType := "PCF", deed := "asks in the answer for the access network charging identifier as 29.512 4.2.6.5.1 says", told := [("the PCF has the access network charging identifier of the PDU session", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierMayBeAskedFor.watch : Watch chargingIdentifierMayBeAskedFor where read := policyDeeds "charging identifier may be asked for"

/-- What the SMF does, and when. -/
def allocationIsReportedTable : List CommonDuty := [
  ⟨"reports that the resources of the PCC rules were allocated", [[(provisioned "SUCC_RES_ALLO"), "the PCF asked with SUCC_RES_ALLO for the confirmation for the PCC rules", "the access network answered that the resources were allocated"]]⟩]
/-- When SUCC_RES_ALLO is provisioned and the PCF asked with it for PCC rules in `lastReqRuleData`, the SMF tells the PCF that the resources of these rules were allocated. (`allocationIsReportedTable`) -/
abbrev allocationIsReported : Rule (PolicyDeed "allocation is reported") where
  sources := [⟨"29.512", "4.2.4.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled allocationIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports that the resources of the PCC rules were allocated", told := [(provisioned "SUCC_RES_ALLO", true), ("the PCF asked with SUCC_RES_ALLO for the confirmation for the PCC rules", true), ("the access network answered that the resources were allocated", true)], done := true }
  broken := { nfType := "SMF", deed := "reports that the resources of the PCC rules were allocated", told := [(provisioned "SUCC_RES_ALLO", true), ("the PCF asked with SUCC_RES_ALLO for the confirmation for the PCC rules", true), ("the access network answered that the resources were allocated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationIsReported.watch : Watch allocationIsReported where read := policyDeeds "allocation is reported"

/-- What a value has, and when. -/
def allocationReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports PCC rules whose resources were allocated"], [(["repPolicyCtrlReqTriggers"], "SUCC_RES_ALLO")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports PCC rules whose resources were allocated"], [(["ruleReports"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose resources were allocated"], [(["pccRuleIds"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose resources were allocated"], [(["ruleStatus"], "ACTIVE")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose resources were allocated", (feature "AuthorizationWithRequiredQoS"), "the NG-RAN named the alternative QoS profile that it can guarantee"], [(["altQosParamId"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose resources were allocated", (feature "RuleVersioning"), "the PCF gave contVer for the PCC rule"], [(["contVers"], "")]⟩]
example : contentsExist allocationReportHasItsContentTable = true := by decide +kernel

/-- The update on allocated resources has the trigger SUCC_RES_ALLO and `ruleReports`. The RuleReport has the rules in `pccRuleIds` and ACTIVE as `ruleStatus`; with AuthorizationWithRequiredQoS, the alternative QoS parameter set that the NG-RAN can guarantee, when it named one, in `altQosParamId`; with RuleVersioning, the versions of the rules in `contVers` when the PCF gave `contVer`. (`allocationReportHasItsContentTable`) -/
abbrev allocationReportHasItsContent : Rule (CommonValue "allocation report has its content") where
  sources := [⟨"29.512", "4.2.4.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn allocationReportHasItsContentTable x).isEmpty
  demands x := hasContents allocationReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SUCC_RES_ALLO\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\"}]}", told := [("it reports PCC rules whose resources were allocated", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\"}", told := [("it reports PCC rules whose resources were allocated", true), (feature "RuleVersioning", true), ("the PCF gave contVer for the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationReportHasItsContent.watch : Watch allocationReportHasItsContent where read := valuesInMessages policyBook "allocation report has its content"

/-! ## Errors of rules and decisions -/

/-- What a value has, and when. -/
def failedRulesAreInTheUpdateTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports PCC rules that failed or whose resources could not be allocated"], [(["ruleReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "SessionRuleErrorHandling"), "the update reports session rules that could not be installed or enforced", "the SMF determined that the PDU session is kept"], [(["sessRuleReports"], "")]⟩]
example : contentsExist failedRulesAreInTheUpdateTable = true := by decide +kernel

/-- PCC rules that could not be installed or activated, or whose resources could not be allocated, or for which the UE is not available for now, are reported in `ruleReports` of the update. With SessionRuleErrorHandling, session rules that could not be installed or enforced are in `sessRuleReports` when the SMF keeps the PDU session. (`failedRulesAreInTheUpdateTable`) -/
abbrev failedRulesAreInTheUpdate : Rule (CommonValue "failed rules are in the update") where
  sources := [⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn failedRulesAreInTheUpdateTable x).isEmpty
  demands x := hasContents failedRulesAreInTheUpdateTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}]}", told := [("the update reports PCC rules that failed or whose resources could not be allocated", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "SessionRuleErrorHandling", true), ("the update reports session rules that could not be installed or enforced", true), ("the SMF determined that the PDU session is kept", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRulesAreInTheUpdate.watch : Watch failedRulesAreInTheUpdate where read := valuesInMessages policyBook "failed rules are in the update"

/-- What a value has, and when. -/
def lostRulesAreInactiveTable : List PolicyContent := [
  ⟨"RuleReport", ["the SMF can no longer enforce the rules"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"SessionRuleReport", ["the SMF can no longer enforce the rules", (notSo (feature "ImmediateTermination"))], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"SessionRuleReport", ["the SMF can no longer enforce the rules", (feature "ImmediateTermination"), (notSo "the SMF determined to terminate the PDU session immediately")], [(["ruleStatus"], "INACTIVE")]⟩]
example : contentsExist lostRulesAreInactiveTable = true := by decide +kernel

/-- Rules that were installed or activated but can no longer be enforced are reported with INACTIVE as `ruleStatus`; for session rules with ImmediateTermination, when the SMF does not end the PDU session at once. (`lostRulesAreInactiveTable`) -/
abbrev lostRulesAreInactive : Rule (CommonValue "lost rules are inactive") where
  sources := [⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn lostRulesAreInactiveTable x).isEmpty
  demands x := hasContents lostRulesAreInactiveTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}", told := [("the SMF can no longer enforce the rules", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"ACTIVE\"}", told := [("the SMF can no longer enforce the rules", true), (feature "ImmediateTermination", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostRulesAreInactive.watch : Watch lostRulesAreInactive where read := valuesInMessages policyBook "lost rules are inactive"

/-- What the SMF does, and when. -/
def lostSessionRuleMayEndTheSessionTable : List CommonDuty := [
  ⟨"evaluates whether the PDU session can be kept", [[(feature "ImmediateTermination"), "a session rule that was installed can no longer be enforced"]]⟩,
  ⟨"triggers the deletion of the policy association as 29.512 4.2.5 says", [[(feature "ImmediateTermination"), "a session rule that was installed can no longer be enforced", "the SMF determined to terminate the PDU session immediately"]]⟩]
/-- With ImmediateTermination, when a session rule can no longer be enforced, the SMF evaluates from the policy of the operator whether the PDU session can be kept. When it decides to end it at once, it has the policy association deleted as 4.2.5 says. (`lostSessionRuleMayEndTheSessionTable`) -/
abbrev lostSessionRuleMayEndTheSession : Rule (PolicyDeed "lost session rule may end the session") where
  sources := [⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled lostSessionRuleMayEndTheSessionTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "evaluates whether the PDU session can be kept", told := [(feature "ImmediateTermination", true), ("a session rule that was installed can no longer be enforced", true)], done := true }
  broken := { nfType := "SMF", deed := "triggers the deletion of the policy association as 29.512 4.2.5 says", told := [(feature "ImmediateTermination", true), ("a session rule that was installed can no longer be enforced", true), ("the SMF determined to terminate the PDU session immediately", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostSessionRuleMayEndTheSession.watch : Watch lostSessionRuleMayEndTheSession where read := policyDeeds "lost session rule may end the session"

/-- What the PCF does not do, and when. -/
def pcfWaitsForAnUnreachableUeTable : List CommonDuty := [
  ⟨"tries again to install PCC rules", [[(feature "UEUnreachable"), "the SMF reported UE_TEMPORARILY_UNAVAILABLE as failureCode with retryAfter", (notSo "the time in retryAfter expired"), (notSo "the SMF reported with UE_REACH_STATUS_CH that the UE is REACHABLE")]]⟩,
  ⟨"tries again to install again PCC rules", [[(feature "UEUnreachable"), "the SMF reported UE_TEMPORARILY_UNAVAILABLE as failureCode with retryAfter", (notSo "the time in retryAfter expired"), (notSo "the SMF reported with UE_REACH_STATUS_CH that the UE is REACHABLE")]]⟩,
  ⟨"tries again to modify PCC rules", [[(feature "UEUnreachable"), "the SMF reported UE_TEMPORARILY_UNAVAILABLE as failureCode with retryAfter", (notSo "the time in retryAfter expired"), (notSo "the SMF reported with UE_REACH_STATUS_CH that the UE is REACHABLE")]]⟩]
/-- With UEUnreachable, after UE_TEMPORARILY_UNAVAILABLE as `failureCode` with `retryAfter`, the PCF should not try to install, install again or modify PCC rules until this time expired or the SMF reported REACHABLE with UE_REACH_STATUS_CH. (`pcfWaitsForAnUnreachableUeTable`) -/
abbrev pcfWaitsForAnUnreachableUe : Rule (PolicyDeed "pcf waits for an unreachable ue") where
  sources := [⟨"29.512", "4.2.4.15"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfWaitsForAnUnreachableUeTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "tries again to install PCC rules", told := [(feature "UEUnreachable", true), ("the SMF reported UE_TEMPORARILY_UNAVAILABLE as failureCode with retryAfter", true), ("the time in retryAfter expired", false), ("the SMF reported with UE_REACH_STATUS_CH that the UE is REACHABLE", false)], done := false }
  broken := { nfType := "PCF", deed := "tries again to modify PCC rules", told := [(feature "UEUnreachable", true), ("the SMF reported UE_TEMPORARILY_UNAVAILABLE as failureCode with retryAfter", true), ("the time in retryAfter expired", false), ("the SMF reported with UE_REACH_STATUS_CH that the UE is REACHABLE", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfWaitsForAnUnreachableUe.watch : Watch pcfWaitsForAnUnreachableUe where read := policyDeeds "pcf waits for an unreachable ue"

/-- What a value has, and when. -/
def failedDecisionsAreInTheUpdateTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "PolicyDecisionErrorHandling"), (notSo (feature "ExtPolicyDecisionErrorHandling")), "the storage of policy decisions or condition data to which no rule refers failed"], [(["policyDecFailureReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ExtPolicyDecisionErrorHandling"), "the storage of policy decisions or condition data to which no rule refers failed", "the SMF determined that the PDU session is kept"], [(["policyDecFailureReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ExtPolicyDecisionErrorHandling"), "other policy decisions cannot be enforced", "the SMF determined that the PDU session is kept"], [(["policyDecFailureReports"], "")]⟩]
example : contentsExist failedDecisionsAreInTheUpdateTable = true := by decide +kernel

/-- Policy decisions or condition data to which no rule refers, and which the SMF could not store, or which contradict themselves, are reported in `policyDecFailureReports` of the update: with PolicyDecisionErrorHandling, and with ExtPolicyDecisionErrorHandling when the SMF keeps the PDU session; then other policy decisions that cannot be enforced are, too. (`failedDecisionsAreInTheUpdateTable`) -/
abbrev failedDecisionsAreInTheUpdate : Rule (CommonValue "failed decisions are in the update") where
  sources := [⟨"29.512", "4.2.4.26.1"⟩, ⟨"29.512", "4.2.4.26.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn failedDecisionsAreInTheUpdateTable x).isEmpty
  demands x := hasContents failedDecisionsAreInTheUpdateTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"policyDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "PolicyDecisionErrorHandling", true), (feature "ExtPolicyDecisionErrorHandling", false), ("the storage of policy decisions or condition data to which no rule refers failed", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "ExtPolicyDecisionErrorHandling", true), ("other policy decisions cannot be enforced", true), ("the SMF determined that the PDU session is kept", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsAreInTheUpdate.watch : Watch failedDecisionsAreInTheUpdate where read := valuesInMessages policyBook "failed decisions are in the update"

/-- What a value may have, and when. -/
def failedDecisionsMayBeDetailedTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "ExtPolicyDecisionErrorHandling"), (has "policyDecFailureReports")], [(["invalidPolicyDecs"], "")]⟩]
example : contentsExist failedDecisionsMayBeDetailedTable = true := by decide +kernel

/-- With ExtPolicyDecisionErrorHandling, the update may give details of the decisions and condition data that failed in `invalidPolicyDecs`. (`failedDecisionsMayBeDetailedTable`) -/
abbrev failedDecisionsMayBeDetailed : Rule (CommonValue "failed decisions may be detailed") where
  sources := [⟨"29.512", "4.2.4.26.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn failedDecisionsMayBeDetailedTable x).isEmpty
  demands x := hasContents failedDecisionsMayBeDetailedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"policyDecFailureReports\":[\"QOS_DECS_ERR\"],\"invalidPolicyDecs\":[{\"param\":\"/qosDecs/q1\"}]}", told := [(feature "ExtPolicyDecisionErrorHandling", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"policyDecFailureReports\":[\"QOS_DECS_ERR\"]}", told := [(feature "ExtPolicyDecisionErrorHandling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDecisionsMayBeDetailed.watch : Watch failedDecisionsMayBeDetailed where read := valuesInMessages policyBook "failed decisions may be detailed"

/-! ## Presence in areas -/

/-- What the SMF does, and when. -/
def presenceIsCheckedForThePcfTable : List CommonDuty := [
  ⟨"checks whether the presence reporting area is relevant for the PCF", [[(feature "PRA"), "the SMF received presence information from the serving node"], [(feature "ePRA"), "the SMF received presence information from the serving node"]]⟩,
  ⟨"reports the presence information to the PCF", [[(feature "PRA"), "the SMF received presence information from the serving node", "the presence reporting area is relevant for the PCF"], [(feature "ePRA"), "the SMF received presence information from the serving node", "the presence reporting area is relevant for the PCF"]]⟩]
/-- With PRA or ePRA, when the serving node says that the UE is inside or outside of areas, or that an area is inactive, the SMF checks whether the area is one that the PCF follows, and then reports it. (`presenceIsCheckedForThePcfTable`) -/
abbrev presenceIsCheckedForThePcf : Rule (PolicyDeed "presence is checked for the pcf") where
  sources := [⟨"29.512", "4.2.4.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled presenceIsCheckedForThePcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "checks whether the presence reporting area is relevant for the PCF", told := [(feature "PRA", true), ("the SMF received presence information from the serving node", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the presence information to the PCF", told := [(feature "ePRA", true), ("the SMF received presence information from the serving node", true), ("the presence reporting area is relevant for the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsCheckedForThePcf.watch : Watch presenceIsCheckedForThePcf where read := policyDeeds "presence is checked for the pcf"

/-- What a value has, and when. -/
def presenceReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports presence in areas"], [(["repPolicyCtrlReqTriggers"], "PRA_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports presence in areas"], [(["repPraInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports presence in areas"], [(["repPraInfos", "*", "praId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports presence in areas"], [(["repPraInfos", "*", "presenceState"], "")]⟩]
example : contentsExist presenceReportHasItsContentTable = true := by decide +kernel

/-- The update on presence has the trigger PRA_CH and `repPraInfos`, where each area has its identity in `praId` and the state in `presenceState`. (`presenceReportHasItsContentTable`) -/
abbrev presenceReportHasItsContent : Rule (CommonValue "presence report has its content") where
  sources := [⟨"29.512", "4.2.4.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn presenceReportHasItsContentTable x).isEmpty
  demands x := hasContents presenceReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"1\":{\"praId\":\"1\",\"presenceState\":\"IN_AREA\"}}}", told := [("the update reports presence in areas", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"1\":{\"praId\":\"1\"}}}", told := [("the update reports presence in areas", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceReportHasItsContent.watch : Watch presenceReportHasItsContent where read := valuesInMessages policyBook "presence report has its content"

/-- What the sender passes on when it knows it, and where. -/
def individualAreaIsReportedTable : List PolicyGift := [
  ⟨"SmPolicyUpdateContextData", ["the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId"], "the individual presence reporting area that the serving node named", [["repPraInfos", "*", "praId"]]⟩]
example : giftsExist individualAreaIsReportedTable = true := by decide +kernel

/-- When the serving node names a set of predefined areas in `praId` and the individual area in `additionalPraId`, the SMF gives the PCF the individual area, in `praId`. (`individualAreaIsReportedTable`) -/
abbrev individualAreaIsReported : Rule (CommonValue "individual area is reported") where
  sources := [⟨"29.512", "4.2.4.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn individualAreaIsReportedTable x).isEmpty
  demands x := passesOn individualAreaIsReportedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"7\":{\"praId\":\"7\",\"presenceState\":\"IN_AREA\"}}}", told := [("the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId", true)], known := [("the individual presence reporting area that the serving node named", "\"7\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"1\":{\"praId\":\"1\",\"presenceState\":\"IN_AREA\"}}}", told := [("the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId", true)], known := [("the individual presence reporting area that the serving node named", "\"7\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def individualAreaIsReported.watch : Watch individualAreaIsReported where read := valuesInMessages policyBook "individual area is reported"

/-- In this case, the SMF gives no information for the set of areas. -/
abbrev setOfAreasIsNotReported : Rule (CommonValue "set of areas is not reported") where
  sources := [⟨"29.512", "4.2.4.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && holdsIn x ["the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId"] && !(x.knows "the set of presence reporting areas that the serving node named").isEmpty
  demands x := (x.knows "the set of presence reporting areas that the serving node named").all fun s => !standsAt x.value (["repPraInfos", "*", "praId"], s)
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"7\":{\"praId\":\"7\",\"presenceState\":\"IN_AREA\"}}}", told := [("the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId", true)], known := [("the set of presence reporting areas that the serving node named", "1")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PRA_CH\"],\"repPraInfos\":{\"1\":{\"praId\":\"1\",\"presenceState\":\"IN_AREA\"}}}", told := [("the serving node gave the identity of a set of areas in praId and that of the individual area in additionalPraId", true)], known := [("the set of presence reporting areas that the serving node named", "1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setOfAreasIsNotReported.watch : Watch setOfAreasIsNotReported where read := valuesInMessages policyBook "set of areas is not reported"

/-! ## QoS targets -/

/-- What the SMF does, and when. -/
def missedTargetsAreReportedTable : List CommonDuty := [
  ⟨"informs the PCF whether the GBR QoS targets of the PCC rules are guaranteed", [["the SMF learned that the GBR QoS targets of a QoS flow cannot be guaranteed"], ["the SMF learned that the GBR QoS targets of a QoS flow can be guaranteed again"]]⟩]
/-- When the SMF learns that the GBR QoS targets of QoS flows cannot be guaranteed, or can be again, it tells the PCF for the PCC rules bound to them. (`missedTargetsAreReportedTable`) -/
abbrev missedTargetsAreReported : Rule (PolicyDeed "missed targets are reported") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled missedTargetsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "informs the PCF whether the GBR QoS targets of the PCC rules are guaranteed", told := [("the SMF learned that the GBR QoS targets of a QoS flow cannot be guaranteed", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF whether the GBR QoS targets of the PCC rules are guaranteed", told := [("the SMF learned that the GBR QoS targets of a QoS flow can be guaranteed again", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missedTargetsAreReported.watch : Watch missedTargetsAreReported where read := policyDeeds "missed targets are reported"

/-- What the SMF may do, and when. -/
def handoverMayRestoreTheTargetsTable : List CommonDuty := [
  ⟨"interprets the transfer as a notification that the GFBR can be guaranteed again", [["during a handover, the QoS flow is in the list of transferred QoS flows", "the source NG-RAN had notified that the GFBR cannot be guaranteed", (notSo "the target NG-RAN notified within the configured time that the GFBR cannot be guaranteed")]]⟩]
/-- After a handover, the SMF may take a QoS flow in the list of transferred flows as one whose GFBR can be guaranteed again, when the source NG-RAN had said that it cannot, and the target does not say so within a configured time. (`handoverMayRestoreTheTargetsTable`) -/
abbrev handoverMayRestoreTheTargets : Rule (PolicyDeed "handover may restore the targets") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled handoverMayRestoreTheTargetsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "interprets the transfer as a notification that the GFBR can be guaranteed again", told := [("during a handover, the QoS flow is in the list of transferred QoS flows", true), ("the source NG-RAN had notified that the GFBR cannot be guaranteed", true), ("the target NG-RAN notified within the configured time that the GFBR cannot be guaranteed", false)], done := true }
  broken := { nfType := "SMF", deed := "interprets the transfer as a notification that the GFBR can be guaranteed again", told := [("during a handover, the QoS flow is in the list of transferred QoS flows", true), ("the source NG-RAN had notified that the GFBR cannot be guaranteed", true), ("the target NG-RAN notified within the configured time that the GFBR cannot be guaranteed", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverMayRestoreTheTargets.watch : Watch handoverMayRestoreTheTargets where read := policyDeeds "handover may restore the targets"

/-- What a value has, and when. -/
def targetContents : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports on GBR QoS targets"], [(["repPolicyCtrlReqTriggers"], "QOS_NOTIF")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports on GBR QoS targets"], [(["qncReports"], "")]⟩, ⟨"QosNotificationControlInfo", [], [(["notifType"], "")]⟩,
  ⟨"QosNotificationControlInfo", [], [(["refPccRuleIds"], "")]⟩,
  ⟨"QosNotificationControlInfo", [(feature "AuthorizationWithRequiredQoS"), "the NG-RAN indicated that the targets cannot be guaranteed and named an alternative QoS profile that it can guarantee"], [(["altQosParamId"], "")]⟩,
  ⟨"QosNotificationControlInfo", [(notSo (feature "RuleVersioning_Ext")), "the PCF gave contVer for the PCC rule"], [(["contVer"], "")]⟩,
  ⟨"QosNotificationControlInfo", [(feature "RuleVersioning_Ext"), "the PCF gave contVer for the PCC rule"], [(["extContVers"], "")]⟩]
example : contentsExist targetContents = true := by decide +kernel

/-- The update on QoS targets has the trigger QOS_NOTIF and `qncReports`. Each QosNotificationControlInfo says in `notifType` whether the targets are guaranteed, and has the PCC rules in `refPccRuleIds`. With AuthorizationWithRequiredQoS, `altQosParamId` names the alternative QoS parameter set for the profile that the NG-RAN can guarantee, when it named one. The versions of PCC rules that have one are in `contVer` without RuleVersioning_Ext, and with it in `extContVers`. (`targetContents`) -/
abbrev targetReportHasItsContent : Rule (CommonValue "target report has its content") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn targetContents x).isEmpty
  demands x := hasContents targetContents x
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}" }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [(feature "RuleVersioning_Ext", false), ("the PCF gave contVer for the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetReportHasItsContent.watch : Watch targetReportHasItsContent where read := valuesInMessages policyBook "target report has its content"

/-- What is not in a value, and when. -/
def lowestProfileLeavesNoSetTable : List PolicyContent := [
  ⟨"QosNotificationControlInfo", [(feature "AuthorizationWithRequiredQoS"), "the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled"], [(["altQosParamId"], "")]⟩]
example : contentsExist lowestProfileLeavesNoSetTable = true := by decide +kernel

/-- When the NG-RAN says that even the alternative QoS profile of the lowest priority cannot be fulfilled, the report has no `altQosParamId`. (`lowestProfileLeavesNoSetTable`) -/
abbrev lowestProfileLeavesNoSet : Rule (CommonValue "lowest profile leaves no set") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn lowestProfileLeavesNoSetTable x).isEmpty
  demands x := lacksContents lowestProfileLeavesNoSetTable x
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled", true)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\",\"altQosParamId\":\"q2\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowestProfileLeavesNoSet.watch : Watch lowestProfileLeavesNoSet where read := valuesInMessages policyBook "lowest profile leaves no set"

/-- What a value may have, and when. -/
def unsupportedProfilesMayBeReportedTable : List PolicyContent := [
  ⟨"QosNotificationControlInfo", [(feature "AuthorizationWithRequiredQoS"), (feature "AltQoSProfilesSupportReport"), "the PCF gave refAltQosParams for the PCC rule", "the NG-RAN indicated that the targets cannot be guaranteed", (notSo "the NG-RAN named an alternative QoS profile that it can guarantee"), (notSo "the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled")], [(["altQosNotSuppInd"], "true")]⟩]
example : contentsExist unsupportedProfilesMayBeReportedTable = true := by decide +kernel

/-- With AuthorizationWithRequiredQoS and AltQoSProfilesSupportReport, for PCC rules with `refAltQosParams`, when the NG-RAN says that the targets cannot be guaranteed and says nothing about alternative QoS profiles, the SMF may take them as not supported, and say so by `altQosNotSuppInd` with true. (`unsupportedProfilesMayBeReportedTable`) -/
abbrev unsupportedProfilesMayBeReported : Rule (CommonValue "unsupported profiles may be reported") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn unsupportedProfilesMayBeReportedTable x).isEmpty
  demands x := hasContents unsupportedProfilesMayBeReportedTable x
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\",\"altQosNotSuppInd\":true}", told := [(feature "AuthorizationWithRequiredQoS", true), (feature "AltQoSProfilesSupportReport", true), ("the PCF gave refAltQosParams for the PCC rule", true), ("the NG-RAN indicated that the targets cannot be guaranteed", true), ("the NG-RAN named an alternative QoS profile that it can guarantee", false), ("the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled", false)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [(feature "AuthorizationWithRequiredQoS", true), (feature "AltQoSProfilesSupportReport", true), ("the PCF gave refAltQosParams for the PCC rule", true), ("the NG-RAN indicated that the targets cannot be guaranteed", true), ("the NG-RAN named an alternative QoS profile that it can guarantee", false), ("the NG-RAN indicated that even the alternative QoS profile of the lowest priority cannot be fulfilled", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedProfilesMayBeReported.watch : Watch unsupportedProfilesMayBeReported where read := valuesInMessages policyBook "unsupported profiles may be reported"

/-- What is not in a value, and when. -/
def supportedProfilesAreNotDeniedTable : List PolicyContent := [
  ⟨"QosNotificationControlInfo", [(feature "AuthorizationWithRequiredQoS"), (feature "AltQoSProfilesSupportReport"), "the NG-RAN where the UE is supports alternative QoS profiles"], [(["altQosNotSuppInd"], "true")]⟩]
example : contentsExist supportedProfilesAreNotDeniedTable = true := by decide +kernel

/-- When the NG-RAN where the UE is supports alternative QoS profiles, the report does not have `altQosNotSuppInd` with true: the attribute is absent or false. (`supportedProfilesAreNotDeniedTable`) -/
abbrev supportedProfilesAreNotDenied : Rule (CommonValue "supported profiles are not denied") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn supportedProfilesAreNotDeniedTable x).isEmpty
  demands x := lacksContents supportedProfilesAreNotDeniedTable x
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [(feature "AuthorizationWithRequiredQoS", true), (feature "AltQoSProfilesSupportReport", true), ("the NG-RAN where the UE is supports alternative QoS profiles", true)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\",\"altQosNotSuppInd\":true}", told := [(feature "AuthorizationWithRequiredQoS", true), (feature "AltQoSProfilesSupportReport", true), ("the NG-RAN where the UE is supports alternative QoS profiles", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedProfilesAreNotDenied.watch : Watch supportedProfilesAreNotDenied where read := valuesInMessages policyBook "supported profiles are not denied"

/-- What the SMF does, and when. -/
def ueHearsOfTheProfileTable : List CommonDuty := [
  ⟨"sends the fulfilled QoS profile or alternative QoS profile to the UE", [[(feature "DisableUENotification"), (notSo "the PCC rule has disUeNotif with the value true"), "the notification of the profile to the UE applies"]]⟩]
/-- With DisableUENotification, when the PCC rule does not have `disUeNotif` with true, the SMF also tells the UE which QoS profile or alternative QoS profile is fulfilled, where this applies. (`ueHearsOfTheProfileTable`) -/
abbrev ueHearsOfTheProfile : Rule (PolicyDeed "ue hears of the profile") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled ueHearsOfTheProfileTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the fulfilled QoS profile or alternative QoS profile to the UE", told := [(feature "DisableUENotification", true), ("the PCC rule has disUeNotif with the value true", false), ("the notification of the profile to the UE applies", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the fulfilled QoS profile or alternative QoS profile to the UE", told := [(feature "DisableUENotification", true), ("the PCC rule has disUeNotif with the value true", false), ("the notification of the profile to the UE applies", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueHearsOfTheProfile.watch : Watch ueHearsOfTheProfile where read := policyDeeds "ue hears of the profile"

/-- What the PCF does, and when. -/
def pcfPassesTheTargetsOnTable : List CommonDuty := [
  ⟨"acknowledges the update with 200", [["the PCF received an update on GBR QoS targets"]]⟩, ⟨"notifies the AF as 29.514 4.2.5.4 says", [["the PCF received an update on GBR QoS targets"]]⟩]
/-- The PCF acknowledges the update on QoS targets with 200, and then notifies the AF as 29.514 4.2.5.4 says. (`pcfPassesTheTargetsOnTable`) -/
abbrev pcfPassesTheTargetsOn : Rule (PolicyDeed "pcf passes the targets on") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfPassesTheTargetsOnTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "acknowledges the update with 200", told := [("the PCF received an update on GBR QoS targets", true)], done := true }
  broken := { nfType := "PCF", deed := "notifies the AF as 29.514 4.2.5.4 says", told := [("the PCF received an update on GBR QoS targets", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfPassesTheTargetsOn.watch : Watch pcfPassesTheTargetsOn where read := policyDeeds "pcf passes the targets on"

/-! ## Reports of QoS monitoring -/

/-- What the SMF does, and when. -/
def measurementsAreReportedTable : List CommonDuty := [
  ⟨"informs the PCF of the measurement for the PCC rules concerned", [[(provisioned "QOS_MONITORING"), "the UPF gave the uplink packet delay"], [(provisioned "QOS_MONITORING"), "the UPF gave the downlink packet delay"], [(provisioned "QOS_MONITORING"), "the UPF gave the round trip packet delay"], [(provisioned "QOS_MONITORING"), (feature "PacketDelayFailureReport"), "the UPF gave the failure of the measurement of the packet delay"], [(provisioned "QOS_MONITORING"), (feature "EnQoSMon"), "the UPF gave the uplink congestion information"], [(provisioned "QOS_MONITORING"), (feature "EnQoSMon"), "the UPF gave the downlink congestion information"], [(provisioned "QOS_MONITORING"), (feature "EnQoSMon"), "the UPF gave the uplink data rate"], [(provisioned "QOS_MONITORING"), (feature "EnQoSMon"), "the UPF gave the downlink data rate"]]⟩]
/-- When QOS_MONITORING is provisioned, the SMF tells the PCF for the PCC rules concerned what the UPF measured: the packet delay in uplink, in downlink or of the round trip and, with PacketDelayFailureReport, that the measurement failed; with EnQoSMon, the congestion and the data rate of uplink and downlink. (`measurementsAreReportedTable`) -/
abbrev measurementsAreReported : Rule (PolicyDeed "measurements are reported") where
  sources := [⟨"29.512", "4.2.4.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled measurementsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "informs the PCF of the measurement for the PCC rules concerned", told := [(provisioned "QOS_MONITORING", true), ("the UPF gave the uplink packet delay", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF of the measurement for the PCC rules concerned", told := [(provisioned "QOS_MONITORING", true), (feature "EnQoSMon", true), ("the UPF gave the downlink data rate", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsAreReported.watch : Watch measurementsAreReported where read := policyDeeds "measurements are reported"

/-- What a value has, and when. -/
def measurementContents : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports on QoS monitoring"], [(["repPolicyCtrlReqTriggers"], "QOS_MONITORING")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports on QoS monitoring", "the measurement is of the packet delay"], [(["qosMonReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports on QoS monitoring", (feature "EnQoSMon"), "the measurement is of the congestion"], [(["qosMonCongReps"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports on QoS monitoring", (feature "EnQoSMon"), "the measurement is of the data rate"], [(["qosMonDatRateReps"], "")]⟩,
  ⟨"QosMonitoringReport", [], [(["refPccRuleIds"], "")]⟩, ⟨"QosMonitoringReport", ["it has the uplink packet delay"], [(["ulDelays"], "")]⟩,
  ⟨"QosMonitoringReport", ["it has the downlink packet delay"], [(["dlDelays"], "")]⟩, ⟨"QosMonitoringReport", ["it has the round trip packet delay"], [(["rtDelays"], "")]⟩,
  ⟨"QosMonitoringReport", [(feature "PacketDelayFailureReport"), "it has the failure of the measurement of the packet delay"], [(["pdmf"], "true")]⟩,
  ⟨"QosMonitoringReport", [(feature "EnQoSMon"), "it has the uplink congestion information"], [(["ulCongInfo"], "")]⟩,
  ⟨"QosMonitoringReport", [(feature "EnQoSMon"), "it has the downlink congestion information"], [(["dlCongInfo"], "")]⟩,
  ⟨"QosMonitoringReport", [(feature "EnQoSMon"), "it has the uplink data rate"], [(["ulDataRate"], "")]⟩,
  ⟨"QosMonitoringReport", [(feature "EnQoSMon"), "it has the downlink data rate"], [(["dlDataRate"], "")]⟩]
example : contentsExist measurementContents = true := by decide +kernel

/-- The update on QoS monitoring has the trigger QOS_MONITORING and, for the packet delay, `qosMonReports`; with EnQoSMon, `qosMonCongReps` for the congestion and `qosMonDatRateReps` for the data rate. Each QosMonitoringReport has the PCC rules in `refPccRuleIds`, and each measurement in the attribute for it; `pdmf` is for the failure of the measurement. (`measurementContents`) -/
abbrev measurementsHaveTheirPlace : Rule (CommonValue "measurements have their place") where
  sources := [⟨"29.512", "4.2.4.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn measurementContents x).isEmpty
  demands x := hasContents measurementContents x
  respected := { type := "QosMonitoringReport", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"ulDelays\":[20]}" }
  broken := { type := "QosMonitoringReport", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"dlDelays\":[20]}", told := [("it has the uplink packet delay", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsHaveTheirPlace.watch : Watch measurementsHaveTheirPlace where read := valuesInMessages policyBook "measurements have their place"

/-- What the SMF does, and when. -/
def monitoringCapabilityIsReportedTable : List CommonDuty := [
  ⟨"reports the QoS monitoring capability with an update", [[(feature "QoSMonCapRepo"), (provisioned "QOS_MON_CAP_REPO"), "the SMF determined that QoS monitoring is no longer possible"], [(feature "QoSMonCapRepo"), (provisioned "QOS_MON_CAP_REPO"), "the SMF determined that QoS monitoring is possible again"]]⟩]
/-- With QoSMonCapRepo and QOS_MON_CAP_REPO provisioned, when the SMF finds that QoS can no longer be monitored, or can be again, it sends an update. (`monitoringCapabilityIsReportedTable`) -/
abbrev monitoringCapabilityIsReported : Rule (PolicyDeed "monitoring capability is reported") where
  sources := [⟨"29.512", "4.2.4.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled monitoringCapabilityIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the QoS monitoring capability with an update", told := [(feature "QoSMonCapRepo", true), (provisioned "QOS_MON_CAP_REPO", true), ("the SMF determined that QoS monitoring is no longer possible", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the QoS monitoring capability with an update", told := [(feature "QoSMonCapRepo", true), (provisioned "QOS_MON_CAP_REPO", true), ("the SMF determined that QoS monitoring is possible again", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringCapabilityIsReported.watch : Watch monitoringCapabilityIsReported where read := policyDeeds "monitoring capability is reported"

/-- What a value has, and when. -/
def monitoringCapabilityHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "QoSMonCapRepo"), "the update reports whether QoS can be monitored"], [(["repPolicyCtrlReqTriggers"], "QOS_MON_CAP_REPO")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "QoSMonCapRepo"), "the update reports whether QoS can be monitored"], [(["qosMonCapRepos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "QoSMonCapRepo"), "the update reports whether QoS can be monitored"], [(["qosMonCapRepos", "*", "capReport"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "QoSMonCapRepo"), "the update reports whether QoS can be monitored"], [(["qosMonCapRepos", "*", "capType"], "")]⟩]
/-- This update has the trigger QOS_MON_CAP_REPO and `qosMonCapRepos`, where each CapabilityReport says in `capReport` whether the monitoring is supported and in `capType` which kind it is. (`monitoringCapabilityHasItsContentTable`) -/
abbrev monitoringCapabilityHasItsContent : Rule (CommonValue "monitoring capability has its content") where
  sources := [⟨"29.512", "4.2.4.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn monitoringCapabilityHasItsContentTable x).isEmpty
  demands x := hasContents monitoringCapabilityHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"QOS_MON_CAP_REPO\"],\"qosMonCapRepos\":{\"1\":{\"capReport\":\"NOT_SUPPORTED\",\"capType\":\"PACKET_DELAY\"}}}", told := [(feature "QoSMonCapRepo", true), ("the update reports whether QoS can be monitored", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"QOS_MON_CAP_REPO\"],\"qosMonCapRepos\":{\"1\":{\"capReport\":\"NOT_SUPPORTED\"}}}", told := [(feature "QoSMonCapRepo", true), ("the update reports whether QoS can be monitored", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringCapabilityHasItsContent.watch : Watch monitoringCapabilityHasItsContent where read := valuesInMessages policyBook "monitoring capability has its content"

/-- What the PCF may do, and when. -/
def capabilityMayReachTheAfTable : List CommonDuty := [
  ⟨"notifies the AF of the QoS monitoring capability as 29.514 says", [["the SMF reported the QoS monitoring capability"]]⟩]
/-- The PCF may notify the AF of the QoS monitoring capability, as 29.514 says. (`capabilityMayReachTheAfTable`) -/
abbrev capabilityMayReachTheAf : Rule (PolicyDeed "capability may reach the af") where
  sources := [⟨"29.512", "4.2.4.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled capabilityMayReachTheAfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "notifies the AF of the QoS monitoring capability as 29.514 says", told := [("the SMF reported the QoS monitoring capability", true)], done := true }
  broken := { nfType := "PCF", deed := "notifies the AF of the QoS monitoring capability as 29.514 says", told := [("the SMF reported the QoS monitoring capability", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityMayReachTheAf.watch : Watch capabilityMayReachTheAf where read := policyDeeds "capability may reach the af"

end FiveG.SmPolicy
