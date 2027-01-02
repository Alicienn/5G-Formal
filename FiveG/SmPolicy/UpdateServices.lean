import FiveG.SmPolicy.Procedures

/-! Updates of the policies for what the UE asks for, for the TSC user plane node, MA PDU sessions, downlink data notification, offloading and devices behind the UE, and the end that the PCF asks for in its answer (29.512 4.2.4.17, 4.2.4.19, 4.2.4.22, 4.2.4.23, 4.2.4.25, 4.2.4.27, 4.2.4.30, 4.2.4.32, 4.2.4.33). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## What the UE asks for -/

/-- What a value has, and when. -/
def ueRequestContents : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update passes on a resource modification that the UE initiated"], [(["repPolicyCtrlReqTriggers"], "RES_MO_RE")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update passes on a resource modification that the UE initiated"], [(["ueInitResReq"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks for a new QoS rule"], [(["ruleOp"], "CREATE_PCC_RULE")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to add packet filters to a QoS rule"], [(["ruleOp"], "MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to replace all packet filters of a QoS rule"], [(["ruleOp"], "MODIFY_ PCC_RULE_AND_REPLACE_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule"], [(["ruleOp"], "MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to modify a QoS rule without its packet filters"], [(["ruleOp"], "MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete a QoS rule"], [(["ruleOp"], "DELETE_PCC_RULE")]⟩, ⟨"UeInitiatedResourceRequest", ["the UE asks for a new QoS rule"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to add packet filters to a QoS rule"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to replace all packet filters of a QoS rule"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to modify a QoS rule without its packet filters"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete a QoS rule"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to add packet filters to a QoS rule"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to replace all packet filters of a QoS rule"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to modify a QoS rule without its packet filters"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete a QoS rule"], [(["pccRuleId"], "")]⟩, ⟨"UeInitiatedResourceRequest", ["the UE asks for a new QoS rule"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to modify a QoS rule without its packet filters"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to add packet filters to a QoS rule", "the request of the UE contains modified QoS information"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to replace all packet filters of a QoS rule", "the request of the UE contains modified QoS information"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule", "the request of the UE contains modified QoS information"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule"], [(["packFiltInfo", "packFiltId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to modify a QoS rule without its packet filters"], [(["packFiltInfo", "packFiltId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete a QoS rule"], [(["packFiltInfo", "packFiltId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks for a new QoS rule"], [(["precedence"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to add packet filters to a QoS rule"], [(["precedence"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to replace all packet filters of a QoS rule"], [(["precedence"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks to delete packet filters of a QoS rule"], [(["precedence"], "")]⟩]
example : contentsExist ueRequestContents = true := by decide +kernel

/-- When the UE asks for a modification of resources (24.501 6.4.2.2), the update has the trigger RES_MO_RE and the request in `ueInitResReq`: in `ruleOp` what the UE asks for; the packet filters in `packFiltInfo`; except for a new rule, the PCC rule of the QoS rule in `pccRuleId`; in `reqQos` the QoS, for a new rule, for a change of the QoS alone, and for other changes when the UE asks for another QoS. Filters to delete, and the one named when no filter changes or the rule is deleted, have their `packFiltId`. For a new or changed filter, the precedence of the QoS rule is in `precedence`. (`ueRequestContents`) -/
abbrev ueRequestIsPassedOn : Rule (CommonValue "ue request is passed on") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn ueRequestContents x).isEmpty
  demands x := hasContents ueRequestContents x
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"precedence\":10,\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\",\"flowDirection\":\"DOWNLINK\"}]}", told := [("the UE asks to add packet filters to a QoS rule", true)] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"precedence\":10,\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\",\"flowDirection\":\"DOWNLINK\"}]}", told := [("the UE asks for a new QoS rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestIsPassedOn.watch : Watch ueRequestIsPassedOn where read := valuesInMessages policyBook "ue request is passed on"

/-- When the UE changes only the QoS of a QoS rule, or deletes the rule, `packFiltInfo` has one element. -/
abbrev unchangedFiltersHaveOneElement : Rule (CommonValue "unchanged filters have one element") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "UeInitiatedResourceRequest" && ["MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS", "DELETE_PCC_RULE"].contains (x.text "ruleOp")
  demands x := (valuesThrough ["packFiltInfo"] x.value).length == 1
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"DELETE_PCC_RULE\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"1\"}]}" }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"DELETE_PCC_RULE\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"1\"},{\"packFiltId\":\"2\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedFiltersHaveOneElement.watch : Watch unchangedFiltersHaveOneElement where read := valuesInMessages policyBook "unchanged filters have one element"

/-- What the sender passes on when it knows it, and where. -/
def filtersAreDescribedAsTheUeDidTable : List PolicyGift := [
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE asks to add or to replace"], "the content of the packet filter", [["packFiltCont"]]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE asks to add or to replace"], "the type of service or traffic class of the packet filter", [["tosTrafficClass"]]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE asks to add or to replace"], "the security parameter index of the packet filter", [["spi"]]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE asks to add or to replace"], "the flow label of the packet filter", [["flowLabel"]]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE asks to add or to replace"], "the direction of the packet filter", [["flowDirection"]]⟩]
example : giftsExist filtersAreDescribedAsTheUeDidTable = true := by decide +kernel

/-- A PacketFilterInfo for a packet filter to add or to replace describes it with the values that the UE gave: its content in `packFiltCont`, the type of service or traffic class in `tosTrafficClass`, the security parameter index in `spi`, the flow label in `flowLabel`, and the direction in `flowDirection`. (`filtersAreDescribedAsTheUeDidTable`) -/
abbrev filtersAreDescribedAsTheUeDid : Rule (CommonValue "filters are described as the ue did") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn filtersAreDescribedAsTheUeDidTable x).isEmpty
  demands x := passesOn filtersAreDescribedAsTheUeDidTable x
  respected := { type := "PacketFilterInfo", value := readJson "{\"packFiltCont\":\"permit out ip from any to assigned\",\"flowDirection\":\"DOWNLINK\"}", told := [("it describes a packet filter that the UE asks to add or to replace", true)], known := [("the direction of the packet filter", "\"DOWNLINK\"")] }
  broken := { type := "PacketFilterInfo", value := readJson "{\"packFiltCont\":\"permit out ip from any to assigned\",\"flowDirection\":\"UPLINK\"}", told := [("it describes a packet filter that the UE asks to add or to replace", true)], known := [("the direction of the packet filter", "\"DOWNLINK\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filtersAreDescribedAsTheUeDid.watch : Watch filtersAreDescribedAsTheUeDid where read := valuesInMessages policyBook "filters are described as the ue did"

/-- What the SMF does, and when. -/
def requestedGbrIsCalculatedTable : List CommonDuty := [
  ⟨"calculates the requested GBR from the authorized GBR of the PCC rule and the change of the GBR of the QoS flow", [["the UE asks for a GBR 5QI", (notSo "the UE asks for a new QoS rule")]]⟩,
  ⟨"takes the GBR that the UE asks for the new QoS rule as the requested GBR", [["the UE asks for a GBR 5QI", "the UE asks for a new QoS rule"]]⟩]
/-- For a GBR 5QI, the SMF calculates the GBR that it asks for: that authorized before for the PCC rule, adjusted by the difference between what the UE asks for the QoS flow and what was negotiated for it. For a new QoS rule, it is the GBR that the UE asks for. (`requestedGbrIsCalculatedTable`) -/
abbrev requestedGbrIsCalculated : Rule (PolicyDeed "requested gbr is calculated") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled requestedGbrIsCalculatedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "calculates the requested GBR from the authorized GBR of the PCC rule and the change of the GBR of the QoS flow", told := [("the UE asks for a GBR 5QI", true), ("the UE asks for a new QoS rule", false)], done := true }
  broken := { nfType := "SMF", deed := "takes the GBR that the UE asks for the new QoS rule as the requested GBR", told := [("the UE asks for a GBR 5QI", true), ("the UE asks for a new QoS rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedGbrIsCalculated.watch : Watch requestedGbrIsCalculated where read := policyDeeds "requested gbr is calculated"

/-- What the SMF may do, and when. -/
def another5qiMayBeAskedForTable : List CommonDuty := [
  ⟨"requests a change of the 5QI for the existing PCC rules", [["the request covers all the PCC rules bound to the same QoS flow"]]⟩]
/-- When the request covers all the PCC rules bound to a QoS flow, the SMF may ask for another 5QI for these rules. (`another5qiMayBeAskedForTable`) -/
abbrev another5qiMayBeAskedFor : Rule (PolicyDeed "another 5 qi may be asked for") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled another5qiMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "requests a change of the 5QI for the existing PCC rules", told := [("the request covers all the PCC rules bound to the same QoS flow", true)], done := true }
  broken := { nfType := "SMF", deed := "requests a change of the 5QI for the existing PCC rules", told := [("the request covers all the PCC rules bound to the same QoS flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def another5qiMayBeAskedFor.watch : Watch another5qiMayBeAskedFor where read := policyDeeds "another 5 qi may be asked for"

/-- What the PCF does, and when. -/
def ueRequestIsCheckedTable : List CommonDuty := [
  ⟨"checks the set of services that the user is allowed to access", [["the PCF received a resource modification that the UE initiated"]]⟩,
  ⟨"checks whether the user is allowed to request resources for services not known to the PCF", [["the PCF received a resource modification that the UE initiated", (notSo "the user is allowed to access services based on AF sessions")]]⟩,
  ⟨"checks whether the requested QoS and packet filters can be authorized", [["the PCF received a resource modification that the UE initiated", (notSo "the user is allowed to access services based on AF sessions")]]⟩]
/-- The PCF checks which services the user may access; when services based on AF sessions are not among them, also whether the user may ask for resources for services that the PCF does not know, and whether the QoS and the packet filters can be authorized. (`ueRequestIsCheckedTable`) -/
abbrev ueRequestIsChecked : Rule (PolicyDeed "ue request is checked") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ueRequestIsCheckedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks the set of services that the user is allowed to access", told := [("the PCF received a resource modification that the UE initiated", true)], done := true }
  broken := { nfType := "PCF", deed := "checks whether the requested QoS and packet filters can be authorized", told := [("the PCF received a resource modification that the UE initiated", true), ("the user is allowed to access services based on AF sessions", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestIsChecked.watch : Watch ueRequestIsChecked where read := policyDeeds "ue request is checked"

/-- When the user may not ask for resources for services that the PCF does not know, the PCF refuses the request of the UE with 403 and POLICY_CONTEXT_DENIED. -/
abbrev unknownServicesAreRefused : Rule (PolicySent "unknown services are refused") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && standsAt x.askedJson (["repPolicyCtrlReqTriggers"], "RES_MO_RE") && x.isNot "the user is allowed to access services based on AF sessions" && x.isNot "the user is allowed to request resources for services not known to the PCF"
  demands x := x.status == 403 && errorGiven x == some "POLICY_CONTEXT_DENIED"
  respected := { sent := policyAnswer .update 403 "{\"cause\":\"POLICY_CONTEXT_DENIED\"}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"]}"), told := [("the user is allowed to access services based on AF sessions", false), ("the user is allowed to request resources for services not known to the PCF", false)] }
  broken := { sent := policyAnswer .update 200 "{}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"]}"), told := [("the user is allowed to access services based on AF sessions", false), ("the user is allowed to request resources for services not known to the PCF", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownServicesAreRefused.watch : Watch unknownServicesAreRefused where read := policyMessages "unknown services are refused"

/-- What the PCF does, and when. -/
def ueRequestDuties : List CommonDuty := [
  ⟨"constructs the PCC rules from the UeInitiatedResourceRequest", [["the PCF authorizes the request of the UE"]]⟩,
  ⟨"creates a PCC rule with the new packet filters in its service data flow template", [["the PCF authorizes the request of the UE", "the UE asks for a new QoS rule"]]⟩,
  ⟨"adds the new packet filters to the service data flow template of the PCC rule", [["the PCF authorizes the request of the UE", "the UE asks to add packet filters to a QoS rule"]]⟩,
  ⟨"replaces all packet filters of the service data flow template of the PCC rule by the new ones", [["the PCF authorizes the request of the UE", "the UE asks to replace all packet filters of a QoS rule"]]⟩,
  ⟨"removes the packet filters from the service data flow template of the PCC rule", [["the PCF authorizes the request of the UE", "the UE asks to delete packet filters of a QoS rule"]]⟩,
  ⟨"removes the PCC rule", [["the PCF received a resource modification that the UE initiated", "the UE asks to delete a QoS rule"]]⟩,
  ⟨"authorizes the QoS of the PCC rules as 29.512 4.2.6.6.2 says", [["the PCF authorizes the request of the UE", "the UE asks for QoS for a new or modified PCC rule"]]⟩]
/-- When the PCF authorizes the request of the UE, it builds the PCC rules from it: a new rule with the new packet filters in its template; an existing one with filters added, all replaced, or removed. It authorizes the QoS as 4.2.6.6.2 says when the UE asks for it. When the UE deletes the QoS rule, it removes the PCC rule. (`ueRequestDuties`) -/
abbrev authorizedRequestBecomesRules : Rule (PolicyDeed "authorized request becomes rules") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ueRequestDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "constructs the PCC rules from the UeInitiatedResourceRequest", told := [("the PCF authorizes the request of the UE", true)], done := true }
  broken := { nfType := "PCF", deed := "authorizes the QoS of the PCC rules as 29.512 4.2.6.6.2 says", told := [("the PCF authorizes the request of the UE", true), ("the UE asks for QoS for a new or modified PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedRequestBecomesRules.watch : Watch authorizedRequestBecomesRules where read := policyDeeds "authorized request becomes rules"

/-- What a value has, and when. -/
def addedFiltersHaveTheirIdentityTable : List PolicyContent := [
  ⟨"FlowInformation", ["it is for a packet filter that the UE asked to add"], [(["packFiltId"], "")]⟩]
example : contentsExist addedFiltersHaveTheirIdentityTable = true := by decide +kernel

/-- A FlowInformation for a packet filter that the UE asked to add has the identity that the PCF assigned in `packFiltId`. (`addedFiltersHaveTheirIdentityTable`) -/
abbrev addedFiltersHaveTheirIdentity : Rule (CommonValue "added filters have their identity") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn addedFiltersHaveTheirIdentityTable x).isEmpty
  demands x := hasContents addedFiltersHaveTheirIdentityTable x
  respected := { type := "FlowInformation", value := readJson "{\"flowDescription\":\"permit out ip from any to assigned\",\"packFiltId\":\"1\"}", told := [("it is for a packet filter that the UE asked to add", true)] }
  broken := { type := "FlowInformation", value := readJson "{\"flowDescription\":\"permit out ip from any to assigned\"}", told := [("it is for a packet filter that the UE asked to add", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addedFiltersHaveTheirIdentity.watch : Watch addedFiltersHaveTheirIdentity where read := valuesInMessages policyBook "added filters have their identity"

/-- What the SMF does, and when. -/
def smfDerivesTheQosRuleTable : List CommonDuty := [
  ⟨"derives the QoS rule from the PCC rule", [["the SMF received the PCC rule for the new QoS rule that the UE asked for"]]⟩,
  ⟨"assigns a new QoS rule identifier within the PDU session", [["the SMF received the PCC rule for the new QoS rule that the UE asked for"]]⟩,
  ⟨"keeps the mapping between the PCC rule identifier and the QoS rule identifier", [["the SMF received the PCC rule for the new QoS rule that the UE asked for"]]⟩,
  ⟨"assigns a new packet filter identifier to each added packet filter within the QoS rule", [["the SMF derives the QoS rule from a PCC rule with added packet filters"]]⟩,
  ⟨"keeps the mapping between the packet filter identifiers of the PCC rule and of the QoS rule", [["the SMF derives the QoS rule from a PCC rule with added packet filters"]]⟩]
/-- From the PCC rule for a new QoS rule, the SMF derives this QoS rule, assigns it an identity of its own in the PDU session, and keeps which PCC rule it belongs to. It assigns each added packet filter a new identity in the QoS rule, and keeps which filter of the PCC rule it stands for. (`smfDerivesTheQosRuleTable`) -/
abbrev smfDerivesTheQosRule : Rule (PolicyDeed "smf derives the qos rule") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfDerivesTheQosRuleTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the QoS rule from the PCC rule", told := [("the SMF received the PCC rule for the new QoS rule that the UE asked for", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the mapping between the packet filter identifiers of the PCC rule and of the QoS rule", told := [("the SMF derives the QoS rule from a PCC rule with added packet filters", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfDerivesTheQosRule.watch : Watch smfDerivesTheQosRule where read := policyDeeds "smf derives the qos rule"

/-- What the SMF does, and when. -/
def conflictingModificationIsIgnoredTable : List CommonDuty := [
  ⟨"ignores the PDU session modification as 24.501 6.3.2.5 says", [["the PCF answered the resource modification of the UE with ERROR_CONFLICTING_REQUEST"]]⟩]
/-- When the PCF answers a resource modification of the UE with ERROR_CONFLICTING_REQUEST, the SMF ignores the modification of the PDU session as 24.501 6.3.2.5 says. (`conflictingModificationIsIgnoredTable`) -/
abbrev conflictingModificationIsIgnored : Rule (PolicyDeed "conflicting modification is ignored") where
  sources := [⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled conflictingModificationIsIgnoredTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "ignores the PDU session modification as 24.501 6.3.2.5 says", told := [("the PCF answered the resource modification of the UE with ERROR_CONFLICTING_REQUEST", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores the PDU session modification as 24.501 6.3.2.5 says", told := [("the PCF answered the resource modification of the UE with ERROR_CONFLICTING_REQUEST", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conflictingModificationIsIgnored.watch : Watch conflictingModificationIsIgnored where read := policyDeeds "conflicting modification is ignored"

/-- What a value has, and when. -/
def imsSignallingFlowIsAcceptedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inUpdateAnswer, "the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", "the PCF accepts a QoS flow dedicated to IMS signalling"], [(["qosFlowUsage"], "IMS_SIG")]⟩]
example : contentsExist imsSignallingFlowIsAcceptedTable = true := by decide +kernel

/-- When the SMF asked with IMS_SIG in `qosFlowUsage` for a QoS flow for IMS signalling and the PCF accepts it, the answer has `qosFlowUsage` with IMS_SIG. (`imsSignallingFlowIsAcceptedTable`) -/
abbrev imsSignallingFlowIsAccepted : Rule (CommonValue "ims signalling flow is accepted") where
  sources := [⟨"29.512", "4.2.4.19"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn imsSignallingFlowIsAcceptedTable x).isEmpty
  demands x := hasContents imsSignallingFlowIsAcceptedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosFlowUsage\":\"IMS_SIG\"}", told := [(inUpdateAnswer, true), ("the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", true), ("the PCF accepts a QoS flow dedicated to IMS signalling", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inUpdateAnswer, true), ("the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", true), ("the PCF accepts a QoS flow dedicated to IMS signalling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsSignallingFlowIsAccepted.watch : Watch imsSignallingFlowIsAccepted where read := valuesInMessages policyBook "ims signalling flow is accepted"

/-- What the PCF does, and when. -/
def imsSignallingHasIts5qiTable : List CommonDuty := [
  ⟨"provides PCC rules with the 5QI applicable for IMS signalling", [["the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", "the PCF accepts a QoS flow dedicated to IMS signalling"]]⟩]
/-- The PCC rules that the PCF then provides have the 5QI for IMS signalling. (`imsSignallingHasIts5qiTable`) -/
abbrev imsSignallingHasIts5qi : Rule (PolicyDeed "ims signalling has its 5 qi") where
  sources := [⟨"29.512", "4.2.4.19"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled imsSignallingHasIts5qiTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides PCC rules with the 5QI applicable for IMS signalling", told := [("the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", true), ("the PCF accepts a QoS flow dedicated to IMS signalling", true)], done := true }
  broken := { nfType := "PCF", deed := "provides PCC rules with the 5QI applicable for IMS signalling", told := [("the SMF gave qosFlowUsage with IMS_SIG in an update for a resource modification of the UE", true), ("the PCF accepts a QoS flow dedicated to IMS signalling", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsSignallingHasIts5qi.watch : Watch imsSignallingHasIts5qi where read := policyDeeds "ims signalling has its 5 qi"

/-! ## The end asked for in the answer -/

/-- What a value may have, and when. -/
def answerMayAskForTheEndTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inUpdateAnswer, (feature "RespBasedSessionRel"), "the PCF wants to terminate the PDU session"], [(["relCause"], "")]⟩]
example : contentsExist answerMayAskForTheEndTable = true := by decide +kernel

/-- With RespBasedSessionRel, the PCF may ask in its answer to an update to end the PDU session, such as when a quota is used up, with `relCause`. (`answerMayAskForTheEndTable`) -/
abbrev answerMayAskForTheEnd : Rule (CommonValue "answer may ask for the end") where
  sources := [⟨"29.512", "4.2.4.22"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn answerMayAskForTheEndTable x).isEmpty
  demands x := hasContents answerMayAskForTheEndTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"relCause\":\"UNSPECIFIED\"}", told := [(inUpdateAnswer, true), (feature "RespBasedSessionRel", true), ("the PCF wants to terminate the PDU session", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inUpdateAnswer, true), (feature "RespBasedSessionRel", true), ("the PCF wants to terminate the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayAskForTheEnd.watch : Watch answerMayAskForTheEnd where read := valuesInMessages policyBook "answer may ask for the end"

/-- What a value has, and when. -/
def endInTheAnswerHasItsCauseTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inUpdateAnswer, (feature "RespBasedSessionRel"), "it asks to terminate the PDU session"], [(["relCause"], "")]⟩]
example : contentsExist endInTheAnswerHasItsCauseTable = true := by decide +kernel

/-- When the PCF does ask in its answer to an update to end the PDU session, the decision has `relCause`. (`endInTheAnswerHasItsCauseTable`) -/
abbrev endInTheAnswerHasItsCause : Rule (CommonValue "end in the answer has its cause") where
  sources := [⟨"29.512", "4.2.4.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn endInTheAnswerHasItsCauseTable x).isEmpty
  demands x := hasContents endInTheAnswerHasItsCauseTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"relCause\":\"UNSPECIFIED\"}", told := [(inUpdateAnswer, true), (feature "RespBasedSessionRel", true), ("it asks to terminate the PDU session", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inUpdateAnswer, true), (feature "RespBasedSessionRel", true), ("it asks to terminate the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endInTheAnswerHasItsCause.watch : Watch endInTheAnswerHasItsCause where read := valuesInMessages policyBook "end in the answer has its cause"

/-- What the SMF does, and when. -/
def endInTheAnswerIsCarriedOutTable : List CommonDuty := [
  ⟨"invokes Npcf_SMPolicyControl_Delete as 29.512 4.2.5 says", [["the PCF answered the update successfully with relCause"]]⟩,
  ⟨"initiates the termination of the PDU session as 29.502 says", [["the PCF answered the update successfully with relCause"]]⟩]
/-- After a successful answer with `relCause`, the SMF invokes the operation Delete of 4.2.5 and starts to end the PDU session as 29.502 says. (`endInTheAnswerIsCarriedOutTable`) -/
abbrev endInTheAnswerIsCarriedOut : Rule (PolicyDeed "end in the answer is carried out") where
  sources := [⟨"29.512", "4.2.4.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled endInTheAnswerIsCarriedOutTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes Npcf_SMPolicyControl_Delete as 29.512 4.2.5 says", told := [("the PCF answered the update successfully with relCause", true)], done := true }
  broken := { nfType := "SMF", deed := "initiates the termination of the PDU session as 29.502 says", told := [("the PCF answered the update successfully with relCause", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endInTheAnswerIsCarriedOut.watch : Watch endInTheAnswerIsCarriedOut where read := policyDeeds "end in the answer is carried out"

/-! ## The TSC user plane node -/

/-- What the SMF does, and when. -/
def tscNodeIsReportedTable : List CommonDuty := [
  ⟨"sends the PCF an update with the information on the TSC user plane node", [[(feature "TimeSensitiveNetworking"), (provisioned "TSN_BRIDGE_INFO"), "the SMF detected a new port of the TSC user plane node"], [(feature "TimeSensitiveNetworking"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a UMIC from the UPF/NW-TT"], [(feature "TimeSensitiveNetworking"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a PMIC from the DS-TT port"], [(feature "TimeSensitiveNetworking"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a PMIC for ports of the NW-TT"], [(feature "TimeSensitiveCommunication"), (provisioned "TSN_BRIDGE_INFO"), "the SMF detected a new port of the TSC user plane node"], [(feature "TimeSensitiveCommunication"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a UMIC from the UPF/NW-TT"], [(feature "TimeSensitiveCommunication"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a PMIC from the DS-TT port"], [(feature "TimeSensitiveCommunication"), (provisioned "TSN_BRIDGE_INFO"), "the SMF received a PMIC for ports of the NW-TT"]]⟩]
/-- With TimeSensitiveNetworking or TimeSensitiveCommunication, and TSN_BRIDGE_INFO provisioned, the SMF sends an update when it detects a new port of the TSC user plane node, or receives management information for the node, the DS-TT port or NW-TT ports. (`tscNodeIsReportedTable`) -/
abbrev tscNodeIsReported : Rule (PolicyDeed "tsc node is reported") where
  sources := [⟨"29.512", "4.2.4.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled tscNodeIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF an update with the information on the TSC user plane node", told := [(feature "TimeSensitiveNetworking", true), (provisioned "TSN_BRIDGE_INFO", true), ("the SMF detected a new port of the TSC user plane node", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF an update with the information on the TSC user plane node", told := [(feature "TimeSensitiveCommunication", true), (provisioned "TSN_BRIDGE_INFO", true), ("the SMF received a PMIC for ports of the NW-TT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscNodeIsReported.watch : Watch tscNodeIsReported where read := policyDeeds "tsc node is reported"

/-- What a value has, and when. -/
def tscReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", "the SMF has the number of the device side port"], [(["tsnBridgeInfo", "dsttPortNum"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", "the SMF has the identity of the TSC user plane node"], [(["tsnBridgeInfo", "bridgeId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", "the UE supports the transfer of port management information containers", "the SMF has the MAC address of the DS-TT port"], [(["tsnBridgeInfo", "dsttAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", "the UE supports the transfer of port management information containers", "the SMF has the residence time between the UE and the DS-TT"], [(["tsnBridgeInfo", "dsttResidTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", (feature "MTU_Size"), "the PDU session is for Deterministic Networking", "the SMF has the MTU size for IPv4 of the device side port"], [(["tsnBridgeInfo", "mtuIpv4"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it reports a new port of the TSC user plane node", (feature "MTU_Size"), "the PDU session is for Deterministic Networking", "the SMF has the MTU size for IPv6 of the device side port"], [(["tsnBridgeInfo", "mtuIpv6"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it passes on a UMIC"], [(["tsnBridgeManCont"], "")]⟩, ⟨"SmPolicyUpdateContextData", ["it passes on a PMIC of the DS-TT port"], [(["tsnPortManContDstt"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it passes on PMICs of NW-TT ports"], [(["tsnPortManContNwtts"], "")]⟩]
example : contentsExist tscReportHasItsContentTable = true := by decide +kernel

/-- What the update on the TSC user plane node has, as far as it is available. For a new port, in `tsnBridgeInfo`: the number of the device side port, the identity of the node and, with the DS-TT function, the MAC address of the port and the residence time; for Deterministic Networking with MTU_Size, the MTU size for IPv4 and for IPv6. Management information is passed on in `tsnBridgeManCont`, `tsnPortManContDstt` and `tsnPortManContNwtts`. (`tscReportHasItsContentTable`) -/
abbrev tscReportHasItsContent : Rule (CommonValue "tsc report has its content") where
  sources := [⟨"29.512", "4.2.4.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn tscReportHasItsContentTable x).isEmpty
  demands x := hasContents tscReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"],\"tsnBridgeInfo\":{\"dsttPortNum\":3}}", told := [("it reports a new port of the TSC user plane node", true), ("the SMF has the number of the device side port", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"],\"tsnBridgeInfo\":{\"dsttPortNum\":3}}", told := [("it reports a new port of the TSC user plane node", true), ("the UE supports the transfer of port management information containers", true), ("the SMF has the residence time between the UE and the DS-TT", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscReportHasItsContent.watch : Watch tscReportHasItsContent where read := valuesInMessages policyBook "tsc report has its content"

/-- What the sender passes on when it knows it, and where. -/
def tscContainersArePassedOnUnchangedTable : List PolicyGift := [
  ⟨"SmPolicyUpdateContextData", [], "the management information of the TSC user plane node", [["tsnBridgeManCont", "bridgeManCont"]]⟩,
  ⟨"SmPolicyUpdateContextData", [], "the management information of the DS-TT port", [["tsnPortManContDstt", "portManCont"]]⟩,
  ⟨"SmPolicyUpdateContextData", [], "the management information of a NW-TT port", [["tsnPortManContNwtts", "portManCont"]]⟩]
example : giftsExist tscContainersArePassedOnUnchangedTable = true := by decide +kernel

/-- The SMF passes the management information on unchanged. (`tscContainersArePassedOnUnchangedTable`) -/
abbrev tscContainersArePassedOnUnchanged : Rule (CommonValue "tsc containers are passed on unchanged") where
  sources := [⟨"29.512", "4.2.4.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn tscContainersArePassedOnUnchangedTable x).isEmpty
  demands x := passesOn tscContainersArePassedOnUnchangedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"],\"tsnBridgeManCont\":{\"bridgeManCont\":\"AAA=\"}}", known := [("the management information of the TSC user plane node", "\"AAA=\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"],\"tsnPortManContDstt\":{\"portManCont\":\"AAA=\",\"portNum\":3}}", known := [("the management information of the DS-TT port", "\"BBB=\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscContainersArePassedOnUnchanged.watch : Watch tscContainersArePassedOnUnchanged where read := valuesInMessages policyBook "tsc containers are passed on unchanged"

/-- What the SMF or the PCF does, and when. -/
def sessionOfTheNodeIsIdentifiedTable : List CommonDuty := [
  ⟨"identifies the PDU session of the information on the TSC user plane node by the IP address of the UE", [["the PDU session is of an IP type"]]⟩,
  ⟨"identifies the PDU session of the information on the TSC user plane node by the MAC address of the DS-TT port", [["the PDU session is of the Ethernet type"]]⟩]
/-- The PDU session to which the information on the TSC user plane node relates is identified by the IP address of the UE for a session of an IP type, and by the MAC address of the DS-TT port for an Ethernet session. (`sessionOfTheNodeIsIdentifiedTable`) -/
abbrev sessionOfTheNodeIsIdentified : Rule (PolicyDeed "session of the node is identified") where
  sources := [⟨"29.512", "4.2.4.23"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled sessionOfTheNodeIsIdentifiedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "identifies the PDU session of the information on the TSC user plane node by the IP address of the UE", told := [("the PDU session is of an IP type", true)], done := true }
  broken := { nfType := "SMF", deed := "identifies the PDU session of the information on the TSC user plane node by the MAC address of the DS-TT port", told := [("the PDU session is of the Ethernet type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOfTheNodeIsIdentified.watch : Watch sessionOfTheNodeIsIdentified where read := policyDeeds "session of the node is identified"

/-! ## Accesses of an MA PDU session -/

/-- What the SMF does, and when. -/
def accessesAreReportedTable : List CommonDuty := [
  ⟨"reports the change of the accesses of the MA PDU session to the PCF", [[(feature "ATSSS"), (provisioned "AC_TY_CH"), "the UE asks to add an access to the MA PDU session"], [(feature "ATSSS"), (provisioned "AC_TY_CH"), "the UE asks to release an access of the MA PDU session"]]⟩]
/-- With ATSSS and AC_TY_CH provisioned, the SMF reports to the PCF that the UE adds an access to the MA PDU session or releases one. (`accessesAreReportedTable`) -/
abbrev accessesAreReported : Rule (PolicyDeed "accesses are reported") where
  sources := [⟨"29.512", "4.2.4.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled accessesAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the change of the accesses of the MA PDU session to the PCF", told := [(feature "ATSSS", true), (provisioned "AC_TY_CH", true), ("the UE asks to add an access to the MA PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the change of the accesses of the MA PDU session to the PCF", told := [(feature "ATSSS", true), (provisioned "AC_TY_CH", true), ("the UE asks to release an access of the MA PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessesAreReported.watch : Watch accessesAreReported where read := policyDeeds "accesses are reported"

/-- What a value has, and when. -/
def accessReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access added to the MA PDU session"], [(["repPolicyCtrlReqTriggers"], "AC_TY_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access added to the MA PDU session"], [(["addAccessInfo", "accessType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access added to the MA PDU session", "the SMF has the RAT type of the access"], [(["addAccessInfo", "ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access released from the MA PDU session"], [(["repPolicyCtrlReqTriggers"], "AC_TY_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access released from the MA PDU session"], [(["relAccessInfo", "accessType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), "the update reports an access released from the MA PDU session", "the SMF has the RAT type of the access"], [(["relAccessInfo", "ratType"], "")]⟩]
example : contentsExist accessReportHasItsContentTable = true := by decide +kernel

/-- The update on an added or released access of the MA PDU session has the trigger AC_TY_CH, and the access type, with the RAT type if it is available, in `addAccessInfo` or `relAccessInfo`. (`accessReportHasItsContentTable`) -/
abbrev accessReportHasItsContent : Rule (CommonValue "access report has its content") where
  sources := [⟨"29.512", "4.2.4.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn accessReportHasItsContentTable x).isEmpty
  demands x := hasContents accessReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AC_TY_CH\"],\"addAccessInfo\":{\"accessType\":\"NON_3GPP_ACCESS\"}}", told := [(feature "ATSSS", true), ("the update reports an access added to the MA PDU session", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AC_TY_CH\"],\"addAccessInfo\":{\"accessType\":\"NON_3GPP_ACCESS\"}}", told := [(feature "ATSSS", true), ("the update reports an access released from the MA PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessReportHasItsContent.watch : Watch accessReportHasItsContent where read := valuesInMessages policyBook "access report has its content"

/-! ## Downlink data notification -/

/-- What the SMF does, and when. -/
def ddnSubscriptionsAreReportedTable : List CommonDuty := [
  ⟨"sends the PCF an update for the subscription", [[(feature "DDNEventPolicyControl"), (provisioned "DDN_FAILURE"), "the SMF received a subscription to DDN Failure events with traffic descriptors"], [(feature "DDNEventPolicyControl2"), (provisioned "DDN_FAILURE"), "the SMF received a subscription to DDN Failure events with traffic descriptors"], [(feature "DDNEventPolicyControl"), (provisioned "DDN_DELIVERY_STATUS"), "the SMF received a subscription to DDD Status events with traffic descriptors"], [(feature "DDNEventPolicyControl2"), (provisioned "DDN_DELIVERY_STATUS"), "the SMF received a subscription to DDD Status events with traffic descriptors"]]⟩,
  ⟨"sends the PCF an update for the cancelled subscription", [[(feature "DDNEventPolicyControl2"), (provisioned "DDN_FAILURE_CANCELLATION"), (provisioned "DDN_DELIVERY_STATUS_CANCELLATION"), "the SMF received the request to cancel a subscription to DDN Failure events"], [(feature "DDNEventPolicyControl2"), (provisioned "DDN_FAILURE_CANCELLATION"), (provisioned "DDN_DELIVERY_STATUS_CANCELLATION"), "the SMF received the request to cancel a subscription to DDD Status events"]]⟩]
/-- With DDNEventPolicyControl or DDNEventPolicyControl2, the SMF sends an update when it receives a subscription to DDN Failure or DDD Status events with traffic descriptors, and the trigger for it is provisioned. With DDNEventPolicyControl2, it also does when such a subscription is cancelled and both triggers for the cancellation are provisioned. (`ddnSubscriptionsAreReportedTable`) -/
abbrev ddnSubscriptionsAreReported : Rule (PolicyDeed "ddn subscriptions are reported") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled ddnSubscriptionsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF an update for the subscription", told := [(feature "DDNEventPolicyControl", true), (provisioned "DDN_FAILURE", true), ("the SMF received a subscription to DDN Failure events with traffic descriptors", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF an update for the cancelled subscription", told := [(feature "DDNEventPolicyControl2", true), (provisioned "DDN_FAILURE_CANCELLATION", true), (provisioned "DDN_DELIVERY_STATUS_CANCELLATION", true), ("the SMF received the request to cancel a subscription to DDD Status events", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ddnSubscriptionsAreReported.watch : Watch ddnSubscriptionsAreReported where read := policyDeeds "ddn subscriptions are reported"

/-- What a value has, and when. -/
def ddnReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update is for a new subscription to DDN Failure events"], [(["repPolicyCtrlReqTriggers"], "DDN_FAILURE")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a new subscription to DDN Failure events"], [(["trafficDescriptors"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a new subscription to DDD Status events"], [(["repPolicyCtrlReqTriggers"], "DDN_DELIVERY_STATUS")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a new subscription to DDD Status events"], [(["trafficDescriptors"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a new subscription to DDD Status events"], [(["typesOfNotif"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "DDNEventPolicyControl2"), "the update is for a cancelled subscription to DDN Failure events"], [(["repPolicyCtrlReqTriggers"], "DDN_FAILURE_CANCELLATION")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "DDNEventPolicyControl2"), "the update is for a cancelled subscription to DDN Failure events"], [(["pccRuleId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "DDNEventPolicyControl2"), "the update is for a cancelled subscription to DDD Status events"], [(["repPolicyCtrlReqTriggers"], "DDN_DELIVERY_STATUS_CANCELLATION")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "DDNEventPolicyControl2"), "the update is for a cancelled subscription to DDD Status events"], [(["pccRuleId"], "")]⟩]
example : contentsExist ddnReportHasItsContentTable = true := by decide +kernel

/-- The update for a new subscription has DDN_FAILURE or DDN_DELIVERY_STATUS with the traffic descriptors in `trafficDescriptors`, and for DDD Status the kinds of notification in `typesOfNotif`. The one for a cancelled subscription has DDN_FAILURE_CANCELLATION or DDN_DELIVERY_STATUS_CANCELLATION, and in `pccRuleId` the PCC rule that detects the traffic. (`ddnReportHasItsContentTable`) -/
abbrev ddnReportHasItsContent : Rule (CommonValue "ddn report has its content") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn ddnReportHasItsContentTable x).isEmpty
  demands x := hasContents ddnReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"DDN_FAILURE_CANCELLATION\"],\"pccRuleId\":\"r1\"}", told := [(feature "DDNEventPolicyControl2", true), ("the update is for a cancelled subscription to DDN Failure events", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"DDN_DELIVERY_STATUS\"],\"trafficDescriptors\":[{\"ipv4Addr\":\"192.0.2.1\"}]}", told := [("the update is for a new subscription to DDD Status events", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ddnReportHasItsContent.watch : Watch ddnReportHasItsContent where read := valuesInMessages policyBook "ddn report has its content"

/-- What the PCF does, and when. -/
def ddnDuties : List CommonDuty := [
  ⟨"updates the existing PCC rule for the detection of both events", [["the PCF received an update for a subscription to DDN Failure events", "the PCF has a PCC rule for the detection of the other event with the same traffic descriptors"], ["the PCF received an update for a subscription to DDD Status events", "the PCF has a PCC rule for the detection of the other event with the same traffic descriptors"]]⟩,
  ⟨"updates the existing PCC rule with the downlink data notification control information", [["the PCF received an update for a subscription to DDN Failure events", "the PCF has a PCC rule for policy and charging control with the same traffic descriptors"], ["the PCF received an update for a subscription to DDD Status events", "the PCF has a PCC rule for policy and charging control with the same traffic descriptors"]]⟩,
  ⟨"makes a new PCC rule for the detection of the event", [["the PCF received an update for a subscription to DDN Failure events", (notSo "the PCF has a PCC rule for the detection of the other event with the same traffic descriptors"), (notSo "the PCF has a PCC rule for policy and charging control with the same traffic descriptors")], ["the PCF received an update for a subscription to DDD Status events", (notSo "the PCF has a PCC rule for the detection of the other event with the same traffic descriptors"), (notSo "the PCF has a PCC rule for policy and charging control with the same traffic descriptors")]]⟩,
  ⟨"gives the new PCC rule a lower precedence value and the other information of the PCC rule that matched the traffic before", [["the PCF makes a new PCC rule for the detection of a DDN Failure or DDD Status event"]]⟩,
  ⟨"keeps the new PCC rule synchronized with the PCC rule that matched the traffic before", [["the PCF made a new PCC rule for the detection of a DDN Failure or DDD Status event"]]⟩]
/-- For a new subscription, the PCF updates the PCC rule with the same traffic descriptors that detects the other event, or that serves policy and charging control, and otherwise makes a new rule. This one has a lower value of precedence, and otherwise the values of the rule that matched the traffic before, with which the PCF keeps it in step from then on. (`ddnDuties`) -/
abbrev ddnSubscriptionFindsItsRule : Rule (PolicyDeed "ddn subscription finds its rule") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ddnDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates the existing PCC rule for the detection of both events", told := [("the PCF received an update for a subscription to DDN Failure events", true), ("the PCF has a PCC rule for the detection of the other event with the same traffic descriptors", true)], done := true }
  broken := { nfType := "PCF", deed := "keeps the new PCC rule synchronized with the PCC rule that matched the traffic before", told := [("the PCF made a new PCC rule for the detection of a DDN Failure or DDD Status event", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ddnSubscriptionFindsItsRule.watch : Watch ddnSubscriptionFindsItsRule where read := policyDeeds "ddn subscription finds its rule"

/-- What a value has, and when. -/
def ddnContents : List PolicyContent := [
  ⟨"PccRule", [(feature "DDNEventPolicyControl"), "the rule has to detect DDN Failure events"], [(["ddNotifCtrl", "notifCtrlInds"], "DDN_FAILURE")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl"), "the rule has to detect DDD Status events"], [(["ddNotifCtrl", "notifCtrlInds"], "DDD_STATUS")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl"), "the rule has to detect DDD Status events"], [(["ddNotifCtrl", "typesOfNotif"], "")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule has to detect DDN Failure events"], [(["ddNotifCtrl2", "notifCtrlInds"], "DDN_FAILURE")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule has to detect DDD Status events"], [(["ddNotifCtrl2", "notifCtrlInds"], "DDD_STATUS")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule has to detect DDD Status events"], [(["ddNotifCtrl2", "typesOfNotif"], "")]⟩,
  ⟨"PccRule", ["it is a new rule for the detection of a DDN Failure or DDD Status event"], [(["flowInfos"], "")]⟩,
  ⟨"PccRule", ["it is a new rule for the detection of a DDN Failure or DDD Status event"], [(["precedence"], "")]⟩,
  ⟨"QosData", ["it is for a new rule for the detection of a DDN Failure or DDD Status event", "the PCC rule has to be bound to the default QoS flow"], [(["defQosFlowIndication"], "true")]⟩]
example : contentsExist ddnContents = true := by decide +kernel

/-- The PCC rule says what to detect in `ddNotifCtrl` with DDNEventPolicyControl, in `ddNotifCtrl2` with DDNEventPolicyControl2: `notifCtrlInds` has DDN_FAILURE, DDD_STATUS or both, and for DDD_STATUS `typesOfNotif` has the kinds of notification. A new rule has the traffic descriptors in `flowInfos` and a `precedence`; when it is bound to the default QoS flow, its QosData has `defQosFlowIndication` with true. (`ddnContents`) -/
abbrev ddnRuleSaysWhatToDetect : Rule (CommonValue "ddn rule says what to detect") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ddnContents x).isEmpty
  demands x := hasContents ddnContents x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ddNotifCtrl\":{\"notifCtrlInds\":[\"DDN_FAILURE\"]}}", told := [(feature "DDNEventPolicyControl", true), ("the rule has to detect DDN Failure events", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":{\"notifCtrlInds\":[\"DDD_STATUS\"]}}", told := [(feature "DDNEventPolicyControl2", true), ("the rule has to detect DDD Status events", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ddnRuleSaysWhatToDetect.watch : Watch ddnRuleSaysWhatToDetect where read := valuesInMessages policyBook "ddn rule says what to detect"

/-- What the sender passes on when it knows it, and where. -/
def ddnRuleHasTheReportedTrafficTable : List PolicyGift := [
  ⟨"PccRule", ["it is a new rule for the detection of a DDN Failure or DDD Status event"], "a flow description that the SMF reported", [["flowInfos", "flowDescription"]]⟩]
example : giftsExist ddnRuleHasTheReportedTrafficTable = true := by decide +kernel

/-- The new PCC rule has the traffic descriptors that the SMF reported in `flowInfos`. (`ddnRuleHasTheReportedTrafficTable`) -/
abbrev ddnRuleHasTheReportedTraffic : Rule (CommonValue "ddn rule has the reported traffic") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn ddnRuleHasTheReportedTrafficTable x).isEmpty
  demands x := passesOn ddnRuleHasTheReportedTrafficTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"precedence\":5,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [("it is a new rule for the detection of a DDN Failure or DDD Status event", true)], known := [("a flow description that the SMF reported", "\"permit out ip from any to assigned\"")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"precedence\":5,\"flowInfos\":[{\"flowDescription\":\"permit out udp from any to assigned\"}]}", told := [("it is a new rule for the detection of a DDN Failure or DDD Status event", true)], known := [("a flow description that the SMF reported", "\"permit out ip from any to assigned\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ddnRuleHasTheReportedTraffic.watch : Watch ddnRuleHasTheReportedTraffic where read := valuesInMessages policyBook "ddn rule has the reported traffic"

/-- What the PCF does, and when. -/
def cancelledSubscriptionChangesItsRuleTable : List CommonDuty := [
  ⟨"removes the PCC rule locally", [["the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", "the PCC rule serves only the detection of the event of the cancelled subscription"]]⟩,
  ⟨"asks the SMF to remove the PCC rule", [["the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", "the PCC rule serves only the detection of the event of the cancelled subscription"]]⟩,
  ⟨"removes the control information for the event from the PCC rule", [["the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", "the PCC rule serves the detection of both events"], ["the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", "the PCC rule also serves policy and charging control"]]⟩]
/-- For a cancelled subscription, the PCF removes the PCC rule, its own and that of the SMF, when it only detects this event. When the rule detects both events, or also serves policy and charging control, it updates the rule by taking the control information for this out. (`cancelledSubscriptionChangesItsRuleTable`) -/
abbrev cancelledSubscriptionChangesItsRule : Rule (PolicyDeed "cancelled subscription changes its rule") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled cancelledSubscriptionChangesItsRuleTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the PCC rule locally", told := [("the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", true), ("the PCC rule serves only the detection of the event of the cancelled subscription", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the control information for the event from the PCC rule", told := [("the PCF received an update for a cancelled subscription to DDN Failure or DDD Status events", true), ("the PCC rule also serves policy and charging control", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancelledSubscriptionChangesItsRule.watch : Watch cancelledSubscriptionChangesItsRule where read := policyDeeds "cancelled subscription changes its rule"

/-- What a value has, and when. -/
def cancelledDetectionIsTakenOutTable : List PolicyContent := [
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule keeps only the detection of DDN Failure events after a cancellation"], [(["ddNotifCtrl2", "typesOfNotif"], "null")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the detection ends and the rule stays for policy and charging control"], [(["ddNotifCtrl2"], "null")]⟩]
example : contentsExist cancelledDetectionIsTakenOutTable = true := by decide +kernel

/-- How the PCC rule changes after a cancellation: when it detected both events and the one for DDD Status ends, `typesOfNotif` of `ddNotifCtrl2` is null; when the rule stays for policy and charging control, `ddNotifCtrl2` is null. (`cancelledDetectionIsTakenOutTable`) -/
abbrev cancelledDetectionIsTakenOut : Rule (CommonValue "cancelled detection is taken out") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn cancelledDetectionIsTakenOutTable x).isEmpty
  demands x := hasContents cancelledDetectionIsTakenOutTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":{\"notifCtrlInds\":[\"DDN_FAILURE\"],\"typesOfNotif\":null}}", told := [(feature "DDNEventPolicyControl2", true), ("the rule keeps only the detection of DDN Failure events after a cancellation", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "DDNEventPolicyControl2", true), ("the detection ends and the rule stays for policy and charging control", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancelledDetectionIsTakenOut.watch : Watch cancelledDetectionIsTakenOut where read := valuesInMessages policyBook "cancelled detection is taken out"

/-- What is not in a value, and when. -/
def cancelledEventIsNotDetectedTable : List PolicyContent := [
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule keeps only the detection of DDD Status events after a cancellation"], [(["ddNotifCtrl2", "notifCtrlInds"], "DDN_FAILURE")]⟩,
  ⟨"PccRule", [(feature "DDNEventPolicyControl2"), "the rule keeps only the detection of DDN Failure events after a cancellation"], [(["ddNotifCtrl2", "notifCtrlInds"], "DDD_STATUS")]⟩]
example : contentsExist cancelledEventIsNotDetectedTable = true := by decide +kernel

/-- When a PCC rule detected both events and one subscription is cancelled, `notifCtrlInds` of `ddNotifCtrl2` does not have the event of this one any more. (`cancelledEventIsNotDetectedTable`) -/
abbrev cancelledEventIsNotDetected : Rule (CommonValue "cancelled event is not detected") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn cancelledEventIsNotDetectedTable x).isEmpty
  demands x := lacksContents cancelledEventIsNotDetectedTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":{\"notifCtrlInds\":[\"DDD_STATUS\"]}}", told := [(feature "DDNEventPolicyControl2", true), ("the rule keeps only the detection of DDD Status events after a cancellation", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ddNotifCtrl2\":{\"notifCtrlInds\":[\"DDN_FAILURE\",\"DDD_STATUS\"],\"typesOfNotif\":null}}", told := [(feature "DDNEventPolicyControl2", true), ("the rule keeps only the detection of DDN Failure events after a cancellation", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancelledEventIsNotDetected.watch : Watch cancelledEventIsNotDetected where read := valuesInMessages policyBook "cancelled event is not detected"

/-- What the SMF does, and when. -/
def detectionDuties : List CommonDuty := [
  ⟨"derives a PDR and a FAR as 29.244 5.28 says for the report of the first buffered downlink packet", [["the PCC rule asks for the detection of DDD Status with the notification of buffered packets"]]⟩,
  ⟨"derives a PDR and a FAR as 29.244 5.28 says for the report of the first discarded downlink packet", [["the PCC rule asks for the detection of DDD Status with the notification of discarded packets"], ["the PCC rule asks for the detection of DDN Failure"]]⟩,
  ⟨"detects the event and sends the notification as 29.508 4.2.2.2 says", [["the PCC rule asks for the detection of DDD Status with the notification of transmitted packets"]]⟩,
  ⟨"notifies the NEF as 29.508 4.2.2.2 says", [["the PCC rule asks for the detection of DDD Status with the notification of buffered packets", "the UPF reported the first buffered downlink packet"], ["the PCC rule asks for the detection of DDD Status with the notification of discarded packets", "the UPF reported the first discarded downlink packet"]]⟩,
  ⟨"notifies the AMF as 29.502 5.2.2.5.1 says", [["the PCC rule asks for the detection of DDN Failure", "the UPF reported the first discarded downlink packet"]]⟩]
/-- How the SMF detects what the PCC rule asks for. For buffered packets, and for discarded packets or DDN Failure, it derives a PDR and a FAR as 29.244 5.28 says, so that the UPF reports the first such packet. On this report it notifies the NEF as 29.508 4.2.2.2 says for DDD Status, and the AMF as 29.502 5.2.2.5.1 says for DDN Failure. Transmitted packets it detects itself and notifies as 29.508 says. (`detectionDuties`) -/
abbrev smfDetectsTheEvents : Rule (PolicyDeed "smf detects the events") where
  sources := [⟨"29.512", "4.2.4.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled detectionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives a PDR and a FAR as 29.244 5.28 says for the report of the first buffered downlink packet", told := [("the PCC rule asks for the detection of DDD Status with the notification of buffered packets", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the AMF as 29.502 5.2.2.5.1 says", told := [("the PCC rule asks for the detection of DDN Failure", true), ("the UPF reported the first discarded downlink packet", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfDetectsTheEvents.watch : Watch smfDetectsTheEvents where read := policyDeeds "smf detects the events"

/-! ## Burst arrival time, offloading, devices -/

/-- What the SMF does, and when. -/
def batOffsetIsReportedTable : List CommonDuty := [
  ⟨"sends the PCF an update with the offset of the burst arrival time", [[(provisioned "BAT_OFFSET_INFO"), "the NG-RAN gave the offset of the burst arrival time"]]⟩,
  ⟨"adjusts the offset of the burst arrival time based on the clock drift", [[(provisioned "BAT_OFFSET_INFO"), "the NG-RAN gave the offset of the burst arrival time", "the UPF reported the clock drift"]]⟩,
  ⟨"gives the offset of the burst arrival time without adjustment", [[(provisioned "BAT_OFFSET_INFO"), "the NG-RAN gave the offset of the burst arrival time", (notSo "the UPF reported the clock drift")]]⟩]
/-- When BAT_OFFSET_INFO is provisioned and the NG-RAN gives the offset of the burst arrival time, the SMF sends an update. It adjusts the offset by the clock drift that the UPF reported; without such a report, it gives it as it is. (`batOffsetIsReportedTable`) -/
abbrev batOffsetIsReported : Rule (PolicyDeed "bat offset is reported") where
  sources := [⟨"29.512", "4.2.4.30"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled batOffsetIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF an update with the offset of the burst arrival time", told := [(provisioned "BAT_OFFSET_INFO", true), ("the NG-RAN gave the offset of the burst arrival time", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the offset of the burst arrival time without adjustment", told := [(provisioned "BAT_OFFSET_INFO", true), ("the NG-RAN gave the offset of the burst arrival time", true), ("the UPF reported the clock drift", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def batOffsetIsReported.watch : Watch batOffsetIsReported where read := policyDeeds "bat offset is reported"

/-- What a value has, and when. -/
def batOffsetHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports the offset of the burst arrival time"], [(["repPolicyCtrlReqTriggers"], "BAT_OFFSET_INFO")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the offset of the burst arrival time"], [(["batOffsetInfo", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the offset of the burst arrival time"], [(["batOffsetInfo", "ranBatOffsetNotif"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(provisioned "BAT_OFFSET_INFO"), "QoS notification control is enabled for the PCC rule", "the NG-RAN gave the offset together with the notification that the GFBR can no longer be guaranteed", (lists "QOS_NOTIF" "repPolicyCtrlReqTriggers")], [(["repPolicyCtrlReqTriggers"], "BAT_OFFSET_INFO")]⟩,
  ⟨"SmPolicyUpdateContextData", [(provisioned "BAT_OFFSET_INFO"), "QoS notification control is enabled for the PCC rule", "the NG-RAN gave the offset together with the notification that the GFBR can no longer be guaranteed", (lists "QOS_NOTIF" "repPolicyCtrlReqTriggers")], [(["batOffsetInfo"], "")]⟩]
example : contentsExist batOffsetHasItsContentTable = true := by decide +kernel

/-- The update on the offset has the trigger BAT_OFFSET_INFO and `batOffsetInfo`, with the PCC rules in `refPccRuleIds` and the offset in `ranBatOffsetNotif`. This is so, too, when the offset comes with the notification that the GFBR cannot be guaranteed and QoS notification control is enabled, beside what 4.2.4.20 asks for. (`batOffsetHasItsContentTable`) -/
abbrev batOffsetHasItsContent : Rule (CommonValue "bat offset has its content") where
  sources := [⟨"29.512", "4.2.4.30"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn batOffsetHasItsContentTable x).isEmpty
  demands x := hasContents batOffsetHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"BAT_OFFSET_INFO\"],\"batOffsetInfo\":{\"refPccRuleIds\":[\"r1\"],\"ranBatOffsetNotif\":5}}", told := [("the update reports the offset of the burst arrival time", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"QOS_NOTIF\"],\"qncReports\":[{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_GUARANTEED\"}]}", told := [(provisioned "BAT_OFFSET_INFO", true), ("QoS notification control is enabled for the PCC rule", true), ("the NG-RAN gave the offset together with the notification that the GFBR can no longer be guaranteed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def batOffsetHasItsContent.watch : Watch batOffsetHasItsContent where read := valuesInMessages policyBook "bat offset has its content"

/-- What a value may have, and when. -/
def adjustedPeriodicityMayBeGivenTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports the offset of the burst arrival time", "the NG-RAN gave an adjusted periodicity"], [(["batOffsetInfo", "adjPeriod"], "")]⟩]
example : contentsExist adjustedPeriodicityMayBeGivenTable = true := by decide +kernel

/-- When the NG-RAN also gave an adjusted periodicity, `batOffsetInfo` may have it in `adjPeriod`. (`adjustedPeriodicityMayBeGivenTable`) -/
abbrev adjustedPeriodicityMayBeGiven : Rule (CommonValue "adjusted periodicity may be given") where
  sources := [⟨"29.512", "4.2.4.30"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn adjustedPeriodicityMayBeGivenTable x).isEmpty
  demands x := hasContents adjustedPeriodicityMayBeGivenTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"BAT_OFFSET_INFO\"],\"batOffsetInfo\":{\"refPccRuleIds\":[\"r1\"],\"ranBatOffsetNotif\":5,\"adjPeriod\":1000}}", told := [("the update reports the offset of the burst arrival time", true), ("the NG-RAN gave an adjusted periodicity", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"BAT_OFFSET_INFO\"],\"batOffsetInfo\":{\"refPccRuleIds\":[\"r1\"],\"ranBatOffsetNotif\":5}}", told := [("the update reports the offset of the burst arrival time", true), ("the NG-RAN gave an adjusted periodicity", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adjustedPeriodicityMayBeGiven.watch : Watch adjustedPeriodicityMayBeGiven where read := valuesInMessages policyBook "adjusted periodicity may be given"

/-- What the PCF does, and when. -/
def offloadingIsReviewedTable : List CommonDuty := [
  ⟨"analyzes whether there is a new or updated offloading policy for the serving network", [[(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true"], [(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with PLMN_CH while HR-SBO is supported"]]⟩,
  ⟨"removes the existing offloading policy for the VPLMN", [[(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value false", "an offloading policy for the VPLMN is provisioned"]]⟩,
  ⟨"provisions the trigger PLMN_CH", [[(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true", (notSo (provisioned "PLMN_CH"))]]⟩]
/-- With HR-SBO in such a scenario: when the SMF reports that HR-SBO is supported now, or that the VPLMN changed while it is, the PCF checks whether there is a new or updated offloading policy for the serving network. When it is no longer supported, the PCF removes the policy if there is one. When it is supported now, the PCF subscribes to PLMN_CH if it has not yet. (`offloadingIsReviewedTable`) -/
abbrev offloadingIsReviewed : Rule (PolicyDeed "offloading is reviewed") where
  sources := [⟨"29.512", "4.2.4.32"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled offloadingIsReviewedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "analyzes whether there is a new or updated offloading policy for the serving network", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true), ("the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the trigger PLMN_CH", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true), ("the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true", true), (provisioned "PLMN_CH", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingIsReviewed.watch : Watch offloadingIsReviewed where read := policyDeeds "offloading is reviewed"

/-- What the PCF may do, and when. -/
def newOffloadingMayBeGivenTable : List CommonDuty := [
  ⟨"provisions, updates or removes the offloading policy for the VPLMN", [[(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true", "the PCF has a new or updated offloading policy for the serving network"], [(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario", "the PCF received an update with PLMN_CH while HR-SBO is supported", "the PCF has a new or updated offloading policy for the serving network"]]⟩]
/-- When there is a new or updated one, the PCF may provision, update or remove the offloading policy for the VPLMN. (`newOffloadingMayBeGivenTable`) -/
abbrev newOffloadingMayBeGiven : Rule (PolicyDeed "new offloading may be given") where
  sources := [⟨"29.512", "4.2.4.32"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled newOffloadingMayBeGivenTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions, updates or removes the offloading policy for the VPLMN", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true), ("the PCF received an update with HR_SBO_IND_CHG and hrsboInd with the value true", true), ("the PCF has a new or updated offloading policy for the serving network", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions, updates or removes the offloading policy for the VPLMN", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true), ("the PCF received an update with PLMN_CH while HR-SBO is supported", true), ("the PCF has a new or updated offloading policy for the serving network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newOffloadingMayBeGiven.watch : Watch newOffloadingMayBeGiven where read := policyDeeds "new offloading may be given"

/-- What the PCF may do, and when. -/
def devicePoliciesMayBeGivenTable : List CommonDuty := [
  ⟨"determines and provisions policies for the devices behind the UE", [[(feature "Non3gppDevice"), "the PCF received an update with N3G_DEV_INFO and n3gDevInfos"]]⟩]
/-- With Non3gppDevice, when the SMF reports devices behind the UE with N3G_DEV_INFO, the PCF may determine and provision policies for them, from the policies of the operator or from what an AF asked for, as the UDR gives it (29.519). (`devicePoliciesMayBeGivenTable`) -/
abbrev devicePoliciesMayBeGiven : Rule (PolicyDeed "device policies may be given") where
  sources := [⟨"29.512", "4.2.4.33"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled devicePoliciesMayBeGivenTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines and provisions policies for the devices behind the UE", told := [(feature "Non3gppDevice", true), ("the PCF received an update with N3G_DEV_INFO and n3gDevInfos", true)], done := true }
  broken := { nfType := "PCF", deed := "determines and provisions policies for the devices behind the UE", told := [(feature "Non3gppDevice", true), ("the PCF received an update with N3G_DEV_INFO and n3gDevInfos", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def devicePoliciesMayBeGiven.watch : Watch devicePoliciesMayBeGiven where read := policyDeeds "device policies may be given"

/-- With Non3gppDevice, when the PCF did not receive from the UDR the information for a device in `n3gDevInfos` of the update, it refuses the update with 403 and N3G_DEV_ID_UNAVAILABLE. -/
abbrev unknownDeviceIsRefused : Rule (PolicySent "unknown device is refused") where
  sources := [⟨"29.512", "4.2.4.33"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && x.is (feature "Non3gppDevice") && standsAt x.askedJson (["repPolicyCtrlReqTriggers"], "N3G_DEV_INFO") && standsAt x.askedJson (["n3gDevInfos"], "") && x.is "the identity of a device behind the UE is not available to the PCF"
  demands x := x.status == 403 && errorGiven x == some "N3G_DEV_ID_UNAVAILABLE"
  respected := { sent := policyAnswer .update 403 "{\"cause\":\"N3G_DEV_ID_UNAVAILABLE\"}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"N3G_DEV_INFO\"],\"n3gDevInfos\":[{\"n3gDevId\":\"d1\"}]}"), told := [(feature "Non3gppDevice", true), ("the identity of a device behind the UE is not available to the PCF", true)] }
  broken := { sent := policyAnswer .update 200 "{}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"N3G_DEV_INFO\"],\"n3gDevInfos\":[{\"n3gDevId\":\"d1\"}]}"), told := [(feature "Non3gppDevice", true), ("the identity of a device behind the UE is not available to the PCF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownDeviceIsRefused.watch : Watch unknownDeviceIsRefused where read := policyMessages "unknown device is refused"

/-- What the PCF does, and when. -/
def missingDevicesLoseTheirRulesTable : List CommonDuty := [
  ⟨"updates or removes the PCC rules of the devices that are missing", [[(feature "Non3gppDevice"), "the PCF received an update with n3gDevInfos that lacks a device provisioned before"]]⟩]
/-- With Non3gppDevice, when `n3gDevInfos` of an update lacks devices that were provisioned before, the PCF updates or removes the PCC rules concerned, so that the traffic of these devices is not treated apart any more. (`missingDevicesLoseTheirRulesTable`) -/
abbrev missingDevicesLoseTheirRules : Rule (PolicyDeed "missing devices lose their rules") where
  sources := [⟨"29.512", "4.2.4.33"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled missingDevicesLoseTheirRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates or removes the PCC rules of the devices that are missing", told := [(feature "Non3gppDevice", true), ("the PCF received an update with n3gDevInfos that lacks a device provisioned before", true)], done := true }
  broken := { nfType := "PCF", deed := "updates or removes the PCC rules of the devices that are missing", told := [(feature "Non3gppDevice", true), ("the PCF received an update with n3gDevInfos that lacks a device provisioned before", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingDevicesLoseTheirRules.watch : Watch missingDevicesLoseTheirRules where read := policyDeeds "missing devices lose their rules"

/-- What the PCF does not do, and when. -/
def missingDevicesNeedNoUdrTable : List CommonDuty := [
  ⟨"contacts the UDR to update or remove the PCC rules of the devices that are missing", [[(feature "Non3gppDevice"), "the PCF received an update with n3gDevInfos that lacks a device provisioned before"]]⟩]
/-- For this, the PCF does not contact the UDR. (`missingDevicesNeedNoUdrTable`) -/
abbrev missingDevicesNeedNoUdr : Rule (PolicyDeed "missing devices need no udr") where
  sources := [⟨"29.512", "4.2.4.33"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled missingDevicesNeedNoUdrTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "contacts the UDR to update or remove the PCC rules of the devices that are missing", told := [(feature "Non3gppDevice", true), ("the PCF received an update with n3gDevInfos that lacks a device provisioned before", true)], done := false }
  broken := { nfType := "PCF", deed := "contacts the UDR to update or remove the PCC rules of the devices that are missing", told := [(feature "Non3gppDevice", true), ("the PCF received an update with n3gDevInfos that lacks a device provisioned before", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingDevicesNeedNoUdr.watch : Watch missingDevicesNeedNoUdr where read := policyDeeds "missing devices need no udr"

end FiveG.SmPolicy
