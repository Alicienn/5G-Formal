import FiveG.SmPolicy.Procedures
import FiveG.SmPolicy.Triggers

/-! What the readings of 29.512 of 1 and 2 January 2027 found missing, with the words of `Procedures.lean`: one rule for each demand, for its clause alone. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-! ## Service operations -/

/-- What is done, or rather is not, and when. -/
def ruleIdentityIsNotUsedTwiceTable : List CommonDuty := [
  ⟨"gives a PCC rule this identifier", [["another PCC rule of the PDU session has the identifier"]]⟩]
/-- Within a PDU session, one identifier names one PCC rule: the PCF does not give it to a second one. (`ruleIdentityIsNotUsedTwiceTable`) -/
abbrev ruleIdentityIsNotUsedTwice : Rule (PolicyDeed "rule identity is not used twice") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ruleIdentityIsNotUsedTwiceTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives a PCC rule this identifier", told := [("another PCC rule of the PDU session has the identifier", true)], done := false }
  broken := { nfType := "PCF", deed := "gives a PCC rule this identifier", told := [("another PCC rule of the PDU session has the identifier", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleIdentityIsNotUsedTwice.watch : Watch ruleIdentityIsNotUsedTwice where read := policyDeeds "rule identity is not used twice"

/-- What is done, or rather is not, and when. -/
def boundRuleStaysOnTheDefaultFlowTable : List CommonDuty := [
  ⟨"binds the PCC rule to another QoS flow than the default one", [["the PCC rule is dynamic", "the PCC rule is marked as bound to the default QoS flow"]]⟩]
/-- A dynamic PCC rule with the mark for the default QoS flow stays on this flow, at every change: the SMF binds it to no other. (`boundRuleStaysOnTheDefaultFlowTable`) -/
abbrev boundRuleStaysOnTheDefaultFlow : Rule (PolicyDeed "bound rule stays on the default flow") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled boundRuleStaysOnTheDefaultFlowTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "binds the PCC rule to another QoS flow than the default one", told := [("the PCC rule is dynamic", true), ("the PCC rule is marked as bound to the default QoS flow", true)], done := false }
  broken := { nfType := "SMF", deed := "binds the PCC rule to another QoS flow than the default one", told := [("the PCC rule is dynamic", true), ("the PCC rule is marked as bound to the default QoS flow", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def boundRuleStaysOnTheDefaultFlow.watch : Watch boundRuleStaysOnTheDefaultFlow where read := policyDeeds "bound rule stays on the default flow"

/-- What is done and when. -/
def servicesAreReportedApartTable : List CommonDuty := [
  ⟨"makes usage reports of their own for the service identifier of the PCC rule", [["the PCC rule mandates the reporting by service identifier"]]⟩]
/-- When a PCC rule mandates the reporting for its service identifier, the usage of this service is in reports of its own, not mixed with that of others under the same charging key. (`servicesAreReportedApartTable`) -/
abbrev servicesAreReportedApart : Rule (PolicyDeed "services are reported apart") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled servicesAreReportedApartTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "makes usage reports of their own for the service identifier of the PCC rule", told := [("the PCC rule mandates the reporting by service identifier", true)], done := true }
  broken := { nfType := "SMF", deed := "makes usage reports of their own for the service identifier of the PCC rule", told := [("the PCC rule mandates the reporting by service identifier", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesAreReportedApart.watch : Watch servicesAreReportedApart where read := policyDeeds "services are reported apart"

/-- What is done and when. -/
def upfReportsMonitoringDirectlyTable : List CommonDuty := [
  ⟨"reports the QoS monitoring event itself to the AF or the local NEF that is the target of reporting", [["the PCC rule asks for the direct notification of the QoS monitoring event"]]⟩]
/-- Direct notification means that the UPF sends the event itself to the target, an AF or a local NEF, and that the report makes no way round by the SMF and the PCF. (`upfReportsMonitoringDirectlyTable`) -/
abbrev upfReportsMonitoringDirectly : Rule (PolicyDeed "upf reports monitoring directly") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.isNf ["UPF"] && x.isCalled upfReportsMonitoringDirectlyTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "reports the QoS monitoring event itself to the AF or the local NEF that is the target of reporting", told := [("the PCC rule asks for the direct notification of the QoS monitoring event", true)], done := true }
  broken := { nfType := "UPF", deed := "reports the QoS monitoring event itself to the AF or the local NEF that is the target of reporting", told := [("the PCC rule asks for the direct notification of the QoS monitoring event", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReportsMonitoringDirectly.watch : Watch upfReportsMonitoringDirectly where read := policyDeeds "upf reports monitoring directly"

/-- The attribute for the large volumes is not used for a largest data burst of 4095 bytes or less, whatever features are in use. -/
abbrev smallBurstStaysInItsAttribute : Rule (CommonValue "small burst stays in its attribute") where
  sources := [⟨"29.512", "4.2.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := burstTypes.contains x.type && (burstToGive x).any (· ≤ 4095)
  demands x := !(givesAttribute x "extMaxDataBurstVol")
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":4000}", known := [("the burst volume to give", "4000")] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"extMaxDataBurstVol\":4000}", known := [("the burst volume to give", "4000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallBurstStaysInItsAttribute.watch : Watch smallBurstStaysInItsAttribute where read := valuesInMessages policyBook "small burst stays in its attribute"

/-- What is done, or rather is not, and when. -/
def chargingAddressesComeAtFirstTable : List CommonDuty := [
  ⟨"gives chargingInfo or chfGroupId for the PDU session", [["it is a later interaction than the initial one", "the PCF gave neither of them in the initial interaction"]]⟩]
/-- The PCF has one occasion to tell the SMF which CHF serves the PDU session: the initial interaction. It does not come with the addresses or the group afterwards, when the SMF has found a CHF otherwise. (`chargingAddressesComeAtFirstTable`) -/
abbrev chargingAddressesComeAtFirst : Rule (PolicyDeed "charging addresses come at first") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chargingAddressesComeAtFirstTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives chargingInfo or chfGroupId for the PDU session", told := [("it is a later interaction than the initial one", true), ("the PCF gave neither of them in the initial interaction", true)], done := false }
  broken := { nfType := "PCF", deed := "gives chargingInfo or chfGroupId for the PDU session", told := [("it is a later interaction than the initial one", true), ("the PCF gave neither of them in the initial interaction", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingAddressesComeAtFirst.watch : Watch chargingAddressesComeAtFirst where read := policyDeeds "charging addresses come at first"

/-- What is done, or rather is not, and when. -/
def chargingMethodComesAtFirstTable : List CommonDuty := [
  ⟨"gives a default charging method for the PDU session", [["it is a later interaction than the initial one", "the PCF gave no default charging method in the initial interaction"]]⟩]
/-- The default charging method belongs in the answer to the creation. A PCF that left it out there does not give one later. (`chargingMethodComesAtFirstTable`) -/
abbrev chargingMethodComesAtFirst : Rule (PolicyDeed "charging method comes at first") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chargingMethodComesAtFirstTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives a default charging method for the PDU session", told := [("it is a later interaction than the initial one", true), ("the PCF gave no default charging method in the initial interaction", true)], done := false }
  broken := { nfType := "PCF", deed := "gives a default charging method for the PDU session", told := [("it is a later interaction than the initial one", true), ("the PCF gave no default charging method in the initial interaction", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingMethodComesAtFirst.watch : Watch chargingMethodComesAtFirst where read := policyDeeds "charging method comes at first"

/-- What is done and when. -/
def healthCheckIsPassedToTheSmfTable : List CommonDuty := [
  ⟨"invokes Npcf_SMPolicyControl_UpdateNotify towards the SMF with sessionRecovStatus set to REST_REQUEST", [[(feature "CnHealthMonitor"), "a consumer asks the PCF to check for the PDU session whether network functions of the 5GC failed"]]⟩]
/-- A consumer that asks whether the core still works for a PDU session makes the PCF ask the SMF: it does not answer of its own, nor leave the request without effect. (`healthCheckIsPassedToTheSmfTable`) -/
abbrev healthCheckIsPassedToTheSmf : Rule (PolicyDeed "health check is passed to the smf") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled healthCheckIsPassedToTheSmfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "invokes Npcf_SMPolicyControl_UpdateNotify towards the SMF with sessionRecovStatus set to REST_REQUEST", told := [(feature "CnHealthMonitor", true), ("a consumer asks the PCF to check for the PDU session whether network functions of the 5GC failed", true)], done := true }
  broken := { nfType := "PCF", deed := "invokes Npcf_SMPolicyControl_UpdateNotify towards the SMF with sessionRecovStatus set to REST_REQUEST", told := [(feature "CnHealthMonitor", true), ("a consumer asks the PCF to check for the PDU session whether network functions of the 5GC failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def healthCheckIsPassedToTheSmf.watch : Watch healthCheckIsPassedToTheSmf where read := policyDeeds "health check is passed to the smf"

/-- What is done and when. -/
def healthCheckIsAnsweredWithTheStateTable : List CommonDuty := [
  ⟨"returns a UeCampingRep with sessionRecovStatus in its answer", [["the PCF asked with sessionRecovStatus set to REST_REQUEST", "the PDU session exists"]]⟩]
/-- For a PDU session that exists, being restored or not, the answer to the check has a UeCampingRep with the state of the recovery; an answer without it is not enough. (`healthCheckIsAnsweredWithTheStateTable`) -/
abbrev healthCheckIsAnsweredWithTheState : Rule (PolicyDeed "health check is answered with the state") where
  sources := [⟨"29.512", "4.2.3.34"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled healthCheckIsAnsweredWithTheStateTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "returns a UeCampingRep with sessionRecovStatus in its answer", told := [("the PCF asked with sessionRecovStatus set to REST_REQUEST", true), ("the PDU session exists", true)], done := true }
  broken := { nfType := "SMF", deed := "returns a UeCampingRep with sessionRecovStatus in its answer", told := [("the PCF asked with sessionRecovStatus set to REST_REQUEST", true), ("the PDU session exists", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def healthCheckIsAnsweredWithTheState.watch : Watch healthCheckIsAnsweredWithTheState where read := policyDeeds "health check is answered with the state"

/-- What is done, or rather is not, and when. -/
def unknownStartHasNoStopTable : List CommonDuty := [
  ⟨"reports the stop of the application to the PCF as 29.512 4.2.4.2 says", [[(notSo "the SMF reported the start of the application to the PCF")]]⟩]
/-- The PCF hears of the stop of an application only if it heard of its start. (`unknownStartHasNoStopTable`) -/
abbrev unknownStartHasNoStop : Rule (PolicyDeed "unknown start has no stop") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled unknownStartHasNoStopTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the stop of the application to the PCF as 29.512 4.2.4.2 says", told := [("the SMF reported the start of the application to the PCF", false)], done := false }
  broken := { nfType := "SMF", deed := "reports the stop of the application to the PCF as 29.512 4.2.4.2 says", told := [("the SMF reported the start of the application to the PCF", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownStartHasNoStop.watch : Watch unknownStartHasNoStop where read := policyDeeds "unknown start has no stop"

/-- What a value has not, and when. -/
def keptRuleIsNotInactiveTable : List PolicyContent := [
  ⟨"RuleReport", ["the report is on the failed modification of an active PCC rule", (notSo "the reason of the failure affects the existing rule too")], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"SessionRuleReport", [(feature "SessionRuleErrorHandling"), "the report is on the failed modification of a provisioned session rule", (notSo "the reason of the failure affects the existing rule too")], [(["ruleStatus"], "INACTIVE")]⟩]
example : contentsExist keptRuleIsNotInactiveTable = true := by decide +kernel
/-- A rule whose modification failed stays in force as it was, so the report does not say that it is inactive, unless the reason of the failure also strikes the rule as it was. (`keptRuleIsNotInactiveTable`) -/
abbrev keptRuleIsNotInactive : Rule (CommonValue "kept rule is not inactive") where
  sources := [⟨"29.512", "4.2.4.15"⟩, ⟨"29.512", "4.2.4.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn keptRuleIsNotInactiveTable x).isEmpty
  demands x := lacksContents keptRuleIsNotInactiveTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("the report is on the failed modification of an active PCC rule", true), ("the reason of the failure affects the existing rule too", false)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("the report is on the failed modification of an active PCC rule", true), ("the reason of the failure affects the existing rule too", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptRuleIsNotInactive.watch : Watch keptRuleIsNotInactive where read := valuesInMessages policyBook "kept rule is not inactive"

/-- What is done, or rather is not, and when. -/
def irrelevantAreasAreNotReportedTable : List CommonDuty := [
  ⟨"reports the presence of the UE in the area to the PCF", [["the serving node reported the presence in the area", (notSo "the presence reporting area is relevant for the PCF")]]⟩]
/-- A presence reporting area that the PCF did not ask about, as one of the CHF, is not reported to the PCF. (`irrelevantAreasAreNotReportedTable`) -/
abbrev irrelevantAreasAreNotReported : Rule (PolicyDeed "irrelevant areas are not reported") where
  sources := [⟨"29.512", "4.2.4.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled irrelevantAreasAreNotReportedTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the presence of the UE in the area to the PCF", told := [("the serving node reported the presence in the area", true), ("the presence reporting area is relevant for the PCF", false)], done := false }
  broken := { nfType := "SMF", deed := "reports the presence of the UE in the area to the PCF", told := [("the serving node reported the presence in the area", true), ("the presence reporting area is relevant for the PCF", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def irrelevantAreasAreNotReported.watch : Watch irrelevantAreasAreNotReported where read := policyDeeds "irrelevant areas are not reported"

/-! ## The request of a UE for resources -/

/-- What is done and when. -/
def refusedFiltersEndTheModificationTable : List CommonDuty := [
  ⟨"rejects the PDU session modification that led to the update", [["the PCF answered the update with ERROR_TRAFFIC_MAPPING_INFO_REJECTED"]]⟩]
/-- When the PCF does not accept the packet filters, the SMF rejects the modification that the UE asked for. (`refusedFiltersEndTheModificationTable`) -/
abbrev refusedFiltersEndTheModification : Rule (PolicyDeed "refused filters end the modification") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled refusedFiltersEndTheModificationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the PDU session modification that led to the update", told := [("the PCF answered the update with ERROR_TRAFFIC_MAPPING_INFO_REJECTED", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the PDU session modification that led to the update", told := [("the PCF answered the update with ERROR_TRAFFIC_MAPPING_INFO_REJECTED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedFiltersEndTheModification.watch : Watch refusedFiltersEndTheModification where read := policyDeeds "refused filters end the modification"

/-- What is done, or rather is not, and when. -/
def conflictNeedsCoveredFiltersTable : List CommonDuty := [
  ⟨"rejects the request for new PCC rules with ERROR_CONFLICTING_REQUEST", [[(notSo "PCC rules that the PCF is provisioning have filters that cover those of the request")]]⟩]
/-- The PCF refuses for a conflict only if there is one: PCC rules on their way to the SMF whose packet filters cover those that the UE asks for. (`conflictNeedsCoveredFiltersTable`) -/
abbrev conflictNeedsCoveredFilters : Rule (PolicyDeed "conflict needs covered filters") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled conflictNeedsCoveredFiltersTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "rejects the request for new PCC rules with ERROR_CONFLICTING_REQUEST", told := [("PCC rules that the PCF is provisioning have filters that cover those of the request", false)], done := false }
  broken := { nfType := "PCF", deed := "rejects the request for new PCC rules with ERROR_CONFLICTING_REQUEST", told := [("PCC rules that the PCF is provisioning have filters that cover those of the request", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conflictNeedsCoveredFilters.watch : Watch conflictNeedsCoveredFilters where read := policyDeeds "conflict needs covered filters"

/-- What is done, or rather is not, and when. -/
def oneFilterForEachElementTable : List CommonDuty := [
  ⟨"puts several packet filters of the UE in one PacketFilterInfo", [["the UE asks for a new QoS rule"], ["the UE asks to add packet filters to a QoS rule"], ["the UE asks to replace all packet filters of a QoS rule"]]⟩]
/-- Each new packet filter of the UE has a PacketFilterInfo of its own in `packFiltInfo`. (`oneFilterForEachElementTable`) -/
abbrev oneFilterForEachElement : Rule (PolicyDeed "one filter for each element") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled oneFilterForEachElementTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "puts several packet filters of the UE in one PacketFilterInfo", told := [("the UE asks for a new QoS rule", true)], done := false }
  broken := { nfType := "SMF", deed := "puts several packet filters of the UE in one PacketFilterInfo", told := [("the UE asks for a new QoS rule", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneFilterForEachElement.watch : Watch oneFilterForEachElement where read := policyDeeds "one filter for each element"

/-- To delete filters, to change a rule without its filters or to delete it, the SMF speaks of filters that the PCF knows: every element of `packFiltInfo` has the `packFiltId` that the PCF assigned, not one of them only. -/
abbrev knownFiltersAreNamed : Rule (CommonValue "known filters are named") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "UeInitiatedResourceRequest" && ["the UE asks to delete packet filters of a QoS rule", "the UE asks to modify a QoS rule without its packet filters", "the UE asks to delete a QoS rule"].any (fun c => holdsIn x [c]) && x.value.has "packFiltInfo"
  demands x := (valuesThrough ["packFiltInfo"] x.value).all fun f => textIn f "packFiltId" != ""
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"f1\"},{\"packFiltId\":\"f2\"}]}", told := [("the UE asks to delete packet filters of a QoS rule", true)] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"f1\"},{\"flowDirection\":\"UPLINK\"}]}", told := [("the UE asks to delete packet filters of a QoS rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownFiltersAreNamed.watch : Watch knownFiltersAreNamed where read := valuesInMessages policyBook "known filters are named"

/-! ## Reports -/

/-- What is done and when. -/
def oneVersionMayStandForSeveralTable : List CommonDuty := [
  ⟨"gives a single content version of the PCC rule in contVer of the QosNotificationControlInfo", [["the SMF combined several versions of the PCC rule in one operation on the QoS flow", (notSo (feature "RuleVersioning_Ext"))]]⟩]
/-- If the SMF enforced several versions of a PCC rule at once, it can give one version for the rule in the notification. (`oneVersionMayStandForSeveralTable`) -/
abbrev oneVersionMayStandForSeveral : Rule (PolicyDeed "one version may stand for several") where
  sources := [⟨"29.512", "4.2.4.20"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled oneVersionMayStandForSeveralTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives a single content version of the PCC rule in contVer of the QosNotificationControlInfo", told := [("the SMF combined several versions of the PCC rule in one operation on the QoS flow", true), (feature "RuleVersioning_Ext", false)], done := true }
  broken := { nfType := "SMF", deed := "gives a single content version of the PCC rule in contVer of the QosNotificationControlInfo", told := [("the SMF combined several versions of the PCC rule in one operation on the QoS flow", true), (feature "RuleVersioning_Ext", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneVersionMayStandForSeveral.watch : Watch oneVersionMayStandForSeveral where read := policyDeeds "one version may stand for several"

/-- What a value has, and when. -/
def nodeReportHasItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports a new port or management information of the TSC user plane node"], [(["repPolicyCtrlReqTriggers"], "TSN_BRIDGE_INFO")]⟩]
example : contentsExist nodeReportHasItsTriggerTable = true := by decide +kernel
/-- The update says which condition was met: beside the information on the node, it has the trigger for it. (`nodeReportHasItsTriggerTable`) -/
abbrev nodeReportHasItsTrigger : Rule (CommonValue "node report has its trigger") where
  sources := [⟨"29.512", "4.2.4.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn nodeReportHasItsTriggerTable x).isEmpty
  demands x := hasContents nodeReportHasItsTriggerTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"],\"tsnBridgeInfo\":{\"dsttPortNum\":3}}", told := [("the update reports a new port or management information of the TSC user plane node", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"tsnBridgeInfo\":{\"dsttPortNum\":3}}", told := [("the update reports a new port or management information of the TSC user plane node", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeReportHasItsTrigger.watch : Watch nodeReportHasItsTrigger where read := valuesInMessages policyBook "node report has its trigger"

/-! ## Messages and triggers -/

/-- An answer 308 to the creation of a policy has a Location header with a URI, whatever the reason of the redirection: without it the SMF does not know where to turn. -/
abbrev redirectedCreationSaysWhere : Rule (PolicySent "redirected creation says where") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && x.status == 308
  demands x := ((x.header "location").bind Http.Uri.read).isSome
  respected := { sent := policyAnswer .create 308 "" [("location", "https://pcf2.example.com")] }
  broken := { sent := policyAnswer .create 308 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedCreationSaysWhere.watch : Watch redirectedCreationSaysWhere where read := policyMessages "redirected creation says where"

/-- Where ES3XX is not in use, no operation is answered with 307 or 308. The one exception is 308 to a creation, which the feature SamePcf has for the binding of another PCF and for which another rule stands. -/
abbrev redirectionsNeedTheirFeature : Rule (PolicySent "redirections need their feature") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && x.isNot (feature "ES3XX")
  demands x := x.status != 307 && (x.status != 308 || x.opIn [.create])
  respected := { sent := policyAnswer .update 200 "{}", told := [(feature "ES3XX", false)] }
  broken := { sent := policyAnswer .update 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [(feature "ES3XX", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionsNeedTheirFeature.watch : Watch redirectionsNeedTheirFeature where read := policyMessages "redirections need their feature"

/-- A trigger that the SMF does not always watch is not reported if the PCF did not provision it, even when its event takes place. `about`: the trigger. -/
abbrev otherTriggersWaitForThePcf : Rule (PolicyDeed "other triggers wait for the pcf") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "reports the trigger to the PCF" && x.told.contains (provisioned x.about, false) && policyTriggers.any fun t => t.name == x.about && !t.always
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the trigger to the PCF", about := "RAT_TY_CH", told := [("the RAT type changes", true), (provisioned "RAT_TY_CH", false)], done := false }
  broken := { nfType := "SMF", deed := "reports the trigger to the PCF", about := "RAT_TY_CH", told := [("the RAT type changes", true), (provisioned "RAT_TY_CH", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTriggersWaitForThePcf.watch : Watch otherTriggersWaitForThePcf where read := policyDeeds "other triggers wait for the pcf"

/-! ## Data types -/

/-- What is done, or rather is not, and when. -/
def chargingIsLeftOutPerAccessTable : List CommonDuty := [
  ⟨"charges the traffic of the PCC rule over 3GPP access", [["the PDU session is an MA PDU session", "the PCC rule has refChgN3gData", (notSo "the PCC rule has refChgData")]]⟩]
/-- The two references are weighed each for itself. With a charging decision for the non-3GPP access alone, the traffic of the rule over 3GPP access is not charged. (`chargingIsLeftOutPerAccessTable`) -/
abbrev chargingIsLeftOutPerAccess : Rule (PolicyDeed "charging is left out per access") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled chargingIsLeftOutPerAccessTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "charges the traffic of the PCC rule over 3GPP access", told := [("the PDU session is an MA PDU session", true), ("the PCC rule has refChgN3gData", true), ("the PCC rule has refChgData", false)], done := false }
  broken := { nfType := "SMF", deed := "charges the traffic of the PCC rule over 3GPP access", told := [("the PDU session is an MA PDU session", true), ("the PCC rule has refChgN3gData", true), ("the PCC rule has refChgData", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIsLeftOutPerAccess.watch : Watch chargingIsLeftOutPerAccess where read := policyDeeds "charging is left out per access"

/-- What is done and when. -/
def nextThresholdsBeginAtTheirTimeTable : List CommonDuty := [
  ⟨"takes monitoringTime as the time from which the UPF applies the next thresholds", [["the usage monitoring decision has monitoringTime", "the usage monitoring decision has a next threshold"]]⟩]
/-- What the SMF has to understand by `monitoringTime`: until then the first thresholds apply at the UPF, and from then on those for the volume or the time that follow. (`nextThresholdsBeginAtTheirTimeTable`) -/
abbrev nextThresholdsBeginAtTheirTime : Rule (PolicyDeed "next thresholds begin at their time") where
  sources := [⟨"29.512", "5.6.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled nextThresholdsBeginAtTheirTimeTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes monitoringTime as the time from which the UPF applies the next thresholds", told := [("the usage monitoring decision has monitoringTime", true), ("the usage monitoring decision has a next threshold", true)], done := true }
  broken := { nfType := "SMF", deed := "takes monitoringTime as the time from which the UPF applies the next thresholds", told := [("the usage monitoring decision has monitoringTime", true), ("the usage monitoring decision has a next threshold", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextThresholdsBeginAtTheirTime.watch : Watch nextThresholdsBeginAtTheirTime where read := policyDeeds "next thresholds begin at their time"

/-- What is done and when. -/
def pathChangeNoticeHasItsCorrelationTable : List CommonDuty := [
  ⟨"sets the Notification Correlation ID of its notification on the UP path to the value of notifCorreId", [["the SMF notifies a change of the UP path that the PCC rule asked for"]]⟩]
/-- The AF recognizes the notification by the identity that it gave: the SMF copies `notifCorreId` into it. (`pathChangeNoticeHasItsCorrelationTable`) -/
abbrev pathChangeNoticeHasItsCorrelation : Rule (PolicyDeed "path change notice has its correlation") where
  sources := [⟨"29.512", "5.6.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled pathChangeNoticeHasItsCorrelationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the Notification Correlation ID of its notification on the UP path to the value of notifCorreId", told := [("the SMF notifies a change of the UP path that the PCC rule asked for", true)], done := true }
  broken := { nfType := "SMF", deed := "sets the Notification Correlation ID of its notification on the UP path to the value of notifCorreId", told := [("the SMF notifies a change of the UP path that the PCC rule asked for", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangeNoticeHasItsCorrelation.watch : Watch pathChangeNoticeHasItsCorrelation where read := policyDeeds "path change notice has its correlation"

/-- What a value has not, and when. -/
def undeducedFlowsAreNotGivenTable : List PolicyContent := [
  ⟨"AppDetectionInfo", [(notSo "the descriptions of the service data flow can be deduced")], [(["sdfDescriptions"], ""), (["instanceId"], "")]⟩]
example : contentsExist undeducedFlowsAreNotGivenTable = true := by decide +kernel
/-- Flow descriptions, and the instance that ties start and stop to them, are for an application whose flows can be told. Where they cannot, the report has the application only. (`undeducedFlowsAreNotGivenTable`) -/
abbrev undeducedFlowsAreNotGiven : Rule (CommonValue "undeduced flows are not given") where
  sources := [⟨"29.512", "5.6.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn undeducedFlowsAreNotGivenTable x).isEmpty
  demands x := lacksContents undeducedFlowsAreNotGivenTable x
  respected := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\"}", told := [("the descriptions of the service data flow can be deduced", false)] }
  broken := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\",\"instanceId\":\"i1\",\"sdfDescriptions\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [("the descriptions of the service data flow can be deduced", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def undeducedFlowsAreNotGiven.watch : Watch undeducedFlowsAreNotGiven where read := valuesInMessages policyBook "undeduced flows are not given"

/-- What a value has, and when. -/
def usedAlternativeIsReportedTable : List PolicyContent := [
  ⟨"RuleReport", [(feature "AuthorizationWithRequiredQoS"), "the report is on a successful allocation of resources", "the NG-RAN used an alternative QoS profile because it could not allocate the QoS asked for"], [(["altQosParamId"], "")]⟩]
example : contentsExist usedAlternativeIsReportedTable = true := by decide +kernel
/-- A success that the NG-RAN reached only with an alternative QoS profile is reported as such: the report names the parameter set that it can guarantee. (`usedAlternativeIsReportedTable`) -/
abbrev usedAlternativeIsReported : Rule (CommonValue "used alternative is reported") where
  sources := [⟨"29.512", "5.6.2.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn usedAlternativeIsReportedTable x).isEmpty
  demands x := hasContents usedAlternativeIsReportedTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\",\"altQosParamId\":\"q2\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("the report is on a successful allocation of resources", true), ("the NG-RAN used an alternative QoS profile because it could not allocate the QoS asked for", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("the report is on a successful allocation of resources", true), ("the NG-RAN used an alternative QoS profile because it could not allocate the QoS asked for", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedAlternativeIsReported.watch : Watch usedAlternativeIsReported where read := valuesInMessages policyBook "used alternative is reported"

/-- What is done and when. -/
def pcfNamesTheFiltersTable : List CommonDuty := [
  ⟨"assigns a packet filter identifier to the packet filter", [["the PCC rule is created for a resource modification that the UE initiated"]]⟩]
/-- For the PCC rules that come from a request of the UE, the PCF is the one that names the packet filters. (`pcfNamesTheFiltersTable`) -/
abbrev pcfNamesTheFilters : Rule (PolicyDeed "pcf names the filters") where
  sources := [⟨"29.512", "5.6.2.30"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfNamesTheFiltersTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "assigns a packet filter identifier to the packet filter", told := [("the PCC rule is created for a resource modification that the UE initiated", true)], done := true }
  broken := { nfType := "PCF", deed := "assigns a packet filter identifier to the packet filter", told := [("the PCC rule is created for a resource modification that the UE initiated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfNamesTheFilters.watch : Watch pcfNamesTheFilters where read := policyDeeds "pcf names the filters"

/-- What is done, or rather is not, and when. -/
def filterNamesAreNotUsedTwiceTable : List CommonDuty := [
  ⟨"assigns this packet filter identifier", [["the PCC rule is created for a resource modification that the UE initiated", "the same PCF instance uses the identifier for another packet filter of the UE"]]⟩]
/-- A name given by a PCF instance stands for one packet filter of the UE, over all its PDU sessions there. (`filterNamesAreNotUsedTwiceTable`) -/
abbrev filterNamesAreNotUsedTwice : Rule (PolicyDeed "filter names are not used twice") where
  sources := [⟨"29.512", "5.6.2.30"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled filterNamesAreNotUsedTwiceTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "assigns this packet filter identifier", told := [("the PCC rule is created for a resource modification that the UE initiated", true), ("the same PCF instance uses the identifier for another packet filter of the UE", true)], done := false }
  broken := { nfType := "PCF", deed := "assigns this packet filter identifier", told := [("the PCC rule is created for a resource modification that the UE initiated", true), ("the same PCF instance uses the identifier for another packet filter of the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterNamesAreNotUsedTwice.watch : Watch filterNamesAreNotUsedTwice where read := policyDeeds "filter names are not used twice"

/-- What a value has not, and when. -/
def missingSupportNeedsTheRequiredQosTable : List PolicyContent := [
  ⟨"QosNotificationControlInfo", [(notSo (feature "AuthorizationWithRequiredQoS"))], [(["altQosNotSuppInd"], "")]⟩]
example : contentsExist missingSupportNeedsTheRequiredQosTable = true := by decide +kernel
/-- The mark on missing support of alternative QoS profiles needs a second feature beside its own: without authorization with required QoS there are no such profiles to speak of. (`missingSupportNeedsTheRequiredQosTable`) -/
abbrev missingSupportNeedsTheRequiredQos : Rule (CommonValue "missing support needs the required qos") where
  sources := [⟨"29.512", "5.6.2.32"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn missingSupportNeedsTheRequiredQosTable x).isEmpty
  demands x := lacksContents missingSupportNeedsTheRequiredQosTable x
  respected := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}", told := [(feature "AuthorizationWithRequiredQoS", false)] }
  broken := { type := "QosNotificationControlInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\",\"altQosNotSuppInd\":true}", told := [(feature "AuthorizationWithRequiredQoS", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingSupportNeedsTheRequiredQos.watch : Watch missingSupportNeedsTheRequiredQos where read := valuesInMessages policyBook "missing support needs the required qos"

/-- The thresholds for packet delay: downlink, uplink and round trip. -/
def delayThresholds : List String := ["repThreshDl", "repThreshUl", "repThreshRp"]
/-- A threshold for a packet delay is a time, so not below zero. The OpenAPI file has an integer without limits here; the table alone gives the minimum. -/
abbrev delayThresholdsAreNotNegative : Rule (CommonValue "delay thresholds are not negative") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosMonitoringData" && delayThresholds.any (givesAttribute x)
  demands x := delayThresholds.all fun n => !(x.text n).startsWith "-"
  respected := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"EVENT_TRIGGERED\"],\"repThreshDl\":20}" }
  broken := { type := "QosMonitoringData", value := readJson "{\"qmId\":\"m1\",\"reqQosMonParams\":[\"DOWNLINK\"],\"repFreqs\":[\"EVENT_TRIGGERED\"],\"repThreshDl\":-1}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayThresholdsAreNotNegative.watch : Watch delayThresholdsAreNotNegative where read := valuesInMessages policyBook "delay thresholds are not negative"

/-- What is done and when. -/
def monitoringNoticeHasItsCorrelationTable : List CommonDuty := [
  ⟨"sets the Notification Correlation ID of its QoS monitoring notification to the value of notifyCorreId", [["the QoS monitoring data have notifyCorreId", "the node is the SMF"], ["the QoS monitoring data have notifyCorreId", "the node is the UPF", (feature "ExposureToEAS")]]⟩]
/-- Whoever sends the notification on QoS monitoring, the SMF or, with ExposureToEAS, the UPF itself, puts `notifyCorreId` in it. (`monitoringNoticeHasItsCorrelationTable`) -/
abbrev monitoringNoticeHasItsCorrelation : Rule (PolicyDeed "monitoring notice has its correlation") where
  sources := [⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.isNf ["SMF", "UPF"] && x.isCalled monitoringNoticeHasItsCorrelationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the Notification Correlation ID of its QoS monitoring notification to the value of notifyCorreId", told := [("the QoS monitoring data have notifyCorreId", true), ("the node is the SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "sets the Notification Correlation ID of its QoS monitoring notification to the value of notifyCorreId", told := [("the QoS monitoring data have notifyCorreId", true), ("the node is the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringNoticeHasItsCorrelation.watch : Watch monitoringNoticeHasItsCorrelation where read := policyDeeds "monitoring notice has its correlation"

/-- A FlowDescription is a string. The rule on the other simple types does not name this one. -/
abbrev flowDescriptionIsText : Rule (CommonValue "flow description is text") where
  sources := [⟨"29.512", "5.6.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.type == "FlowInformation" && givesAttribute x "flowDescription"
  demands x := x.value.one "flowDescription" (·.string?.isSome)
  respected := { type := "FlowInformation", value := readJson "{\"flowDescription\":\"permit out ip from any to assigned\"}" }
  broken := { type := "FlowInformation", value := readJson "{\"flowDescription\":[\"permit out ip from any to assigned\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowDescriptionIsText.watch : Watch flowDescriptionIsText where read := valuesInMessages policyBook "flow description is text"

/-- What is done and when. -/
def flowDescriptionIsSupportedTable : List CommonDuty := [
  ⟨"supports the simple data type FlowDescription", [[]]⟩]
/-- FlowDescription is one of the simple types that an SMF and a PCF support. (`flowDescriptionIsSupportedTable`) -/
abbrev flowDescriptionIsSupported : Rule (PolicyDeed "flow description is supported") where
  sources := [⟨"29.512", "5.6.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled flowDescriptionIsSupportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the simple data type FlowDescription", told := [], done := true }
  broken := { nfType := "SMF", deed := "supports the simple data type FlowDescription", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowDescriptionIsSupported.watch : Watch flowDescriptionIsSupported where read := policyDeeds "flow description is supported"

/-- The default is NO_INFORMATION: from a PCC rule that never had `afSigProtocol`, the SMF concludes nothing about the protocol between the UE and the AF. -/
abbrev absentSignallingSaysNothing : Rule (CommonConclusion "absent signalling says nothing") where
  sources := [⟨"29.512", "5.6.3.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PccRule" && x.field == "afSigProtocol" && !x.value.has "afSigProtocol" && x.beside.contains (suppliedBefore "afSigProtocol", "false")
  demands x := x.result == "nothing is said of the signalling protocol"
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", field := "afSigProtocol", beside := [("afSigProtocol was supplied before", "false")], result := "nothing is said of the signalling protocol" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", field := "afSigProtocol", beside := [("afSigProtocol was supplied before", "false")], result := "the signalling protocol is SIP" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentSignallingSaysNothing.watch : Watch absentSignallingSaysNothing where read := commonConclusions "absent signalling says nothing"

/-- The default is NOT_ALLOWED: when `mulAccCtrl` was never given, the SMF takes it that the flow is not allowed. -/
abbrev absentMulticastIsNotAllowed : Rule (CommonConclusion "absent multicast is not allowed") where
  sources := [⟨"29.512", "5.6.3.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "TrafficControlData" && x.field == "mulAccCtrl" && !x.value.has "mulAccCtrl" && x.beside.contains (suppliedBefore "mulAccCtrl", "false")
  demands x := x.result == "the multicast flow is not allowed"
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", field := "mulAccCtrl", beside := [("mulAccCtrl was supplied before", "false")], result := "the multicast flow is not allowed" }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", field := "mulAccCtrl", beside := [("mulAccCtrl was supplied before", "false")], result := "the multicast flow is allowed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentMulticastIsNotAllowed.watch : Watch absentMulticastIsNotAllowed where read := commonConclusions "absent multicast is not allowed"

/-! ## The rules together -/

def policyRepairSubject1 : Subject where
  title := "5G session policies: what the readings found missing: operations and charging (29.512)"
  members := [⟨ruleIdentityIsNotUsedTwice.watch⟩, ⟨boundRuleStaysOnTheDefaultFlow.watch⟩, ⟨servicesAreReportedApart.watch⟩, ⟨upfReportsMonitoringDirectly.watch⟩, ⟨smallBurstStaysInItsAttribute.watch⟩, ⟨chargingAddressesComeAtFirst.watch⟩, ⟨chargingMethodComesAtFirst.watch⟩, ⟨healthCheckIsPassedToTheSmf.watch⟩, ⟨healthCheckIsAnsweredWithTheState.watch⟩, ⟨unknownStartHasNoStop.watch⟩]
  scenario := courseOfPolicyDeed 1 ruleIdentityIsNotUsedTwice.respected ++
    courseOfPolicyDeed 2 boundRuleStaysOnTheDefaultFlow.respected ++
    courseOfPolicyDeed 3 servicesAreReportedApart.respected ++
    courseOfPolicyDeed 4 upfReportsMonitoringDirectly.respected ++
    courseOfPolicyValue 5 smallBurstStaysInItsAttribute.respected ++
    courseOfPolicyDeed 6 chargingAddressesComeAtFirst.respected ++
    courseOfPolicyDeed 7 chargingMethodComesAtFirst.respected ++
    courseOfPolicyDeed 8 healthCheckIsPassedToTheSmf.respected ++
    courseOfPolicyDeed 9 healthCheckIsAnsweredWithTheState.respected ++
    courseOfPolicyDeed 10 unknownStartHasNoStop.respected
  together := Or.inr (by decide +kernel)

def policyRepairSubject2 : Subject where
  title := "5G session policies: what the readings found missing: the request of a UE and its reports (29.512)"
  members := [⟨keptRuleIsNotInactive.watch⟩, ⟨irrelevantAreasAreNotReported.watch⟩, ⟨refusedFiltersEndTheModification.watch⟩, ⟨conflictNeedsCoveredFilters.watch⟩, ⟨oneFilterForEachElement.watch⟩, ⟨knownFiltersAreNamed.watch⟩, ⟨oneVersionMayStandForSeveral.watch⟩, ⟨nodeReportHasItsTrigger.watch⟩, ⟨redirectedCreationSaysWhere.watch⟩, ⟨redirectionsNeedTheirFeature.watch⟩]
  scenario := courseOfPolicyValue 1 keptRuleIsNotInactive.respected ++
    courseOfPolicyDeed 2 irrelevantAreasAreNotReported.respected ++
    courseOfPolicyDeed 3 refusedFiltersEndTheModification.respected ++
    courseOfPolicyDeed 4 conflictNeedsCoveredFilters.respected ++
    courseOfPolicyDeed 5 oneFilterForEachElement.respected ++
    courseOfPolicyValue 6 knownFiltersAreNamed.respected ++
    courseOfPolicyDeed 7 oneVersionMayStandForSeveral.respected ++
    courseOfPolicyValue 8 nodeReportHasItsTrigger.respected ++
    courseOfPolicyMessage 9 redirectedCreationSaysWhere.respected ++
    courseOfPolicyMessage 10 redirectionsNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

def policyRepairSubject3 : Subject where
  title := "5G session policies: what the readings found missing: messages, triggers and monitoring (29.512)"
  members := [⟨otherTriggersWaitForThePcf.watch⟩, ⟨chargingIsLeftOutPerAccess.watch⟩, ⟨nextThresholdsBeginAtTheirTime.watch⟩, ⟨pathChangeNoticeHasItsCorrelation.watch⟩, ⟨undeducedFlowsAreNotGiven.watch⟩, ⟨usedAlternativeIsReported.watch⟩, ⟨pcfNamesTheFilters.watch⟩, ⟨filterNamesAreNotUsedTwice.watch⟩, ⟨missingSupportNeedsTheRequiredQos.watch⟩, ⟨delayThresholdsAreNotNegative.watch⟩]
  scenario := courseOfPolicyDeed 1 otherTriggersWaitForThePcf.respected ++
    courseOfPolicyDeed 2 chargingIsLeftOutPerAccess.respected ++
    courseOfPolicyDeed 3 nextThresholdsBeginAtTheirTime.respected ++
    courseOfPolicyDeed 4 pathChangeNoticeHasItsCorrelation.respected ++
    courseOfPolicyValue 5 undeducedFlowsAreNotGiven.respected ++
    courseOfPolicyValue 6 usedAlternativeIsReported.respected ++
    courseOfPolicyDeed 7 pcfNamesTheFilters.respected ++
    courseOfPolicyDeed 8 filterNamesAreNotUsedTwice.respected ++
    courseOfPolicyValue 9 missingSupportNeedsTheRequiredQos.respected ++
    courseOfPolicyValue 10 delayThresholdsAreNotNegative.respected
  together := Or.inr (by decide +kernel)

def policyRepairSubject4 : Subject where
  title := "5G session policies: what the readings found missing: data types (29.512)"
  members := [⟨monitoringNoticeHasItsCorrelation.watch⟩, ⟨flowDescriptionIsText.watch⟩, ⟨flowDescriptionIsSupported.watch⟩, ⟨absentSignallingSaysNothing.watch⟩, ⟨absentMulticastIsNotAllowed.watch⟩]
  scenario := courseOfPolicyDeed 1 monitoringNoticeHasItsCorrelation.respected ++
    courseOfPolicyValue 2 flowDescriptionIsText.respected ++
    courseOfPolicyDeed 3 flowDescriptionIsSupported.respected ++
    courseOfPolicyConclusion 4 absentSignallingSaysNothing.respected ++
    courseOfPolicyConclusion 5 absentMulticastIsNotAllowed.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
