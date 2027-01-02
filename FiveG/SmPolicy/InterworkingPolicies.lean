import FiveG.SmPolicy.EnforcementWords

/-! The policies and the procedures of the PCF and of the combined SMF and PGW-C in the interworking of 5GC and EPC (29.512 B.3.2 to B.3.6). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## QoS and packet filters of EPC -/

/-- What the SMF does, and when. -/
def qosIsMappedToEpsTable : List CommonDuty := [
  ⟨"maps the QoS of the PCF to the QoS of EPS", [["the UE is served by 5GC", "a PDU session is being established"], ["the UE is served by 5GC", "a GBR QoS flow is being established"], ["the UE is served by EPC", "a PDN connection is being established"], ["the UE is served by EPC", "a dedicated bearer is being established or modified"]]⟩,
  ⟨"allocates the TFT with the PCC rules of the PCF", [["the UE is served by 5GC", "a PDU session is being established"], ["the UE is served by 5GC", "a GBR QoS flow is being established"], ["the UE is served by EPC", "a PDN connection is being established"], ["the UE is served by EPC", "a dedicated bearer is being established or modified"]]⟩,
  ⟨"maps the QoS of the PCF to the QoS of EPS", [["the UE is served by EPC", "the PCF provisions QoS with a PCC rule or a session rule"]]⟩,
  ⟨"sends the mapped QoS parameters and the TFT to the UE in the PCO", [["the UE is served by 5GC", "a PDU session is being established"], ["the UE is served by 5GC", "a GBR QoS flow is being established"]]⟩,
  ⟨"sends the 5G QoS parameters of the PDN connection to the UE in the PCO", [["the UE is served by EPC", "a PDN connection is being established"], ["the UE is served by EPC", "a dedicated bearer is being established or modified"]]⟩,
  ⟨"allocates a TFT packet filter that disallows any useful uplink packet", [["a TFT is to be allocated for a downlink unidirectional EPS bearer", "the bearer is mapped from a QoS flow with downlink only"]]⟩]

/-- The SMF maps the QoS of PCC rules and session rules to the QoS of EPS as 23.502 4.11.1.1 and its annex C say, and allocates the TFT with the PCC rules: in 5GC, at the establishment of a session and of QoS flows with guaranteed bit rate; in EPC, at the establishment of a PDN connection and at the establishment or modification of dedicated bearers. In 5GC it sends the mapped QoS and the TFT to the UE in the PCO, and in EPC the other QoS parameters of 5G. For a downlink bearer from a flow with downlink only, it allocates a filter that lets no useful uplink packet pass, as 23.060 15.3.3.4 says. (`qosIsMappedToEpsTable`) -/
abbrev qosIsMappedToEps : Rule (PolicyDeed "qos is mapped to eps") where
  sources := [⟨"29.512", "B.3.3.0"⟩, ⟨"29.512", "B.3.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qosIsMappedToEpsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "maps the QoS of the PCF to the QoS of EPS", told := [("the UE is served by 5GC", true), ("a PDU session is being established", true)], done := true }
  broken := { nfType := "SMF", deed := "allocates a TFT packet filter that disallows any useful uplink packet", told := [("a TFT is to be allocated for a downlink unidirectional EPS bearer", true), ("the bearer is mapped from a QoS flow with downlink only", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosIsMappedToEps.watch : Watch qosIsMappedToEps where read := policyDeeds "qos is mapped to eps"

/-- What the SMF does not do, and when. -/
def mappingLeavesThesePartsOutTable : List CommonDuty := [
  ⟨"takes the notification control into account in the mapping to the QoS of EPS", [[]]⟩,
  ⟨"takes the indication of reflective QoS into account in the mapping to the QoS of EPS", [[]]⟩]

/-- In this mapping, the SMF does not take account of the notification control and the indication of reflective QoS. (`mappingLeavesThesePartsOutTable`) -/
abbrev mappingLeavesThesePartsOut : Rule (PolicyDeed "mapping leaves these parts out") where
  sources := [⟨"29.512", "B.3.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled mappingLeavesThesePartsOutTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "takes the notification control into account in the mapping to the QoS of EPS", told := [], done := false }
  broken := { nfType := "SMF", deed := "takes the indication of reflective QoS into account in the mapping to the QoS of EPS", told := [], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingLeavesThesePartsOut.watch : Watch mappingLeavesThesePartsOut where read := policyDeeds "mapping leaves these parts out"

/-- What the SMF does, and when. -/
def mappingFollowsThePolicyOfTheOperatorTable : List CommonDuty := [
  ⟨"derives the authorized QCI by the authorized 5QI and the policy of the operator", [["the authorized 5QI is not standardized"]]⟩,
  ⟨"sets the subscribed session AMBR by the policy of the operator", [["the SMF performs the EPS QoS mapping"]]⟩,
  ⟨"sets the authorized APN-AMBR by the policy of the operator", [["the SMF performs the EPS QoS mapping"]]⟩,
  ⟨"maps the R99 QoS to and from the EPS parameters as 23.401 annex E and 29.212 B.3.3.3 say", [[(feature "2G3GIWK"), "the UE uses GERAN or UTRAN"]]⟩,
  ⟨"handles the flags Upgrade QoS Supported and No QoS negotiation of the SGSN as 29.212 B.3.3.3 says", [[(feature "2G3GIWK"), "the UE uses GERAN or UTRAN", "the SGSN gave one of these flags"]]⟩]

/-- By the policy of the operator, the SMF derives the QCI of a 5QI that is not standardized, the subscribed session AMBR, for instance from the subscribed APN-AMBR, and the authorized APN-AMBR, for instance from the authorized session AMBR. With the feature 2G3GIWK it maps the R99 QoS of GERAN and UTRAN to and from the parameters of EPS, as annex E of 23.401 and B.3.3.3 of 29.212 say, and handles the two flags of the SGSN on upgraded QoS and on negotiation as 29.212 says. (`mappingFollowsThePolicyOfTheOperatorTable`) -/
abbrev mappingFollowsThePolicyOfTheOperator : Rule (PolicyDeed "mapping follows the policy of the operator") where
  sources := [⟨"29.512", "B.3.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled mappingFollowsThePolicyOfTheOperatorTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the authorized QCI by the authorized 5QI and the policy of the operator", told := [("the authorized 5QI is not standardized", true)], done := true }
  broken := { nfType := "SMF", deed := "handles the flags Upgrade QoS Supported and No QoS negotiation of the SGSN as 29.212 B.3.3.3 says", told := [(feature "2G3GIWK", true), ("the UE uses GERAN or UTRAN", true), ("the SGSN gave one of these flags", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingFollowsThePolicyOfTheOperator.watch : Watch mappingFollowsThePolicyOfTheOperator where read := policyDeeds "mapping follows the policy of the operator"

/-- The SMF maps a standardized authorized 5QI one to one to the QCI, unless it is one for delay-critical flows, for which the text gives no QCI; and the subscribed default QCI one to one to the subscribed default 5QI: both have the same number. `about`: the authorized or the subscribed default one. -/
abbrev standardizedQciIsThe5qi : Rule (PolicyDeed "standardized qci is the 5qi") where
  sources := [⟨"29.512", "B.3.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.done && x.deed == "maps a 5QI and a QCI" && (x.about == "subscribed default" || (x.about == "authorized" && x.holds ["the authorized 5QI is standardized", "the authorized 5QI is not delay critical"])) && !(x.knows "5QI").isEmpty
  demands x := x.knows "QCI" == x.knows "5QI"
  respected := { nfType := "SMF", deed := "maps a 5QI and a QCI", about := "subscribed default", told := [], known := [("5QI", "5"), ("QCI", "5")], done := true }
  broken := { nfType := "SMF", deed := "maps a 5QI and a QCI", about := "authorized", told := [("the authorized 5QI is standardized", true), ("the authorized 5QI is not delay critical", true)], known := [("5QI", "7"), ("QCI", "9")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def standardizedQciIsThe5qi.watch : Watch standardizedQciIsThe5qi where read := policyDeeds "standardized qci is the 5qi"

/-- What a value may have, and when. -/
def filterOrderMayBeGivenTable : List PolicyContent := [
  ⟨"PccRule", [(feature "PackFiltAllocPrecedence"), "the decision installs it", "the TFT packet filters may run out in the interworking with EPS over N26"], [(["packFiltAllPrec"], "")]⟩]
example : contentsExist filterOrderMayBeGivenTable = true := by decide +kernel

/-- With the feature PackFiltAllocPrecedence, the PCF may give in `packFiltAllPrec` of the PCC rules to be installed their order in the allocation of TFT packet filters, when the number of these filters may run out and the interworking with N26 is supported. (`filterOrderMayBeGivenTable`) -/
abbrev filterOrderMayBeGiven : Rule (CommonValue "filter order may be given") where
  sources := [⟨"29.512", "B.3.2.0"⟩, ⟨"29.512", "B.3.3.0"⟩, ⟨"29.512", "B.3.4.0"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn filterOrderMayBeGivenTable x).isEmpty
  demands x := hasContents filterOrderMayBeGivenTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"packFiltAllPrec\":1}", told := [(feature "PackFiltAllocPrecedence", true), ("the decision installs it", true), ("the TFT packet filters may run out in the interworking with EPS over N26", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "PackFiltAllocPrecedence", true), ("the decision installs it", true), ("the TFT packet filters may run out in the interworking with EPS over N26", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterOrderMayBeGiven.watch : Watch filterOrderMayBeGiven where read := valuesInMessages policyBook "filter order may be given"

/-- What the PCF may do, and when. -/
def devicesBehindTheUeMayLoseTheirRulesTable : List CommonDuty := [
  ⟨"updates the PCC rules for non-3GPP devices", [[(feature "Non3gppDevice"), "the PCF received the trigger AC_TY_CH", "the ratType received indicates that the UE moved from 5GS to EPS"], [(feature "Non3gppDevice"), "the PCF received the trigger RAT_TY_CH", "the ratType received indicates that the UE moved from 5GS to EPS"]]⟩,
  ⟨"removes the PCC rules for non-3GPP devices", [[(feature "Non3gppDevice"), "the PCF received the trigger AC_TY_CH", "the ratType received indicates that the UE moved from 5GS to EPS"], [(feature "Non3gppDevice"), "the PCF received the trigger RAT_TY_CH", "the ratType received indicates that the UE moved from 5GS to EPS"]]⟩]

/-- With the feature Non3gppDevice, when an update with the trigger AC_TY_CH or RAT_TY_CH shows by `ratType` that the UE moved from 5GS to EPS, the PCF may update or remove the PCC rules for non-3GPP devices, by the policy of the operator. (`devicesBehindTheUeMayLoseTheirRulesTable`) -/
abbrev devicesBehindTheUeMayLoseTheirRules : Rule (PolicyDeed "devices behind the ue may lose their rules") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled devicesBehindTheUeMayLoseTheirRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates the PCC rules for non-3GPP devices", told := [(feature "Non3gppDevice", true), ("the PCF received the trigger AC_TY_CH", true), ("the ratType received indicates that the UE moved from 5GS to EPS", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the PCC rules for non-3GPP devices", told := [(feature "Non3gppDevice", true), ("the PCF received the trigger RAT_TY_CH", true), ("the ratType received indicates that the UE moved from 5GS to EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def devicesBehindTheUeMayLoseTheirRules.watch : Watch devicesBehindTheUeMayLoseTheirRules where read := policyDeeds "devices behind the ue may lose their rules"

/-! ## Resources that the UE asks for over EPC -/

/-- What a value has, and when. -/
def bearerRequestsArePassedOnTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it passes on a request of the UE over EPC to allocate or modify resources"], [(["repPolicyCtrlReqTriggers"], "RES_MO_RE")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it passes on a request of the UE over EPC to allocate or modify resources"], [(["ueInitResReq"], "")]⟩]
example : contentsExist bearerRequestsArePassedOnTable = true := by decide +kernel

/-- When the UE starts a procedure of 24.301 6.5.3 or 6.5.4 to allocate or modify resources, the update of the SMF has the trigger RES_MO_RE and the request in `ueInitResReq`. (`bearerRequestsArePassedOnTable`) -/
abbrev bearerRequestsArePassedOn : Rule (CommonValue "bearer requests are passed on") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn bearerRequestsArePassedOnTable x).isEmpty
  demands x := hasContents bearerRequestsArePassedOnTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"],\"ueInitResReq\":\"x\"}", told := [("it passes on a request of the UE over EPC to allocate or modify resources", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("it passes on a request of the UE over EPC to allocate or modify resources", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestsArePassedOn.watch : Watch bearerRequestsArePassedOn where read := valuesInMessages policyBook "bearer requests are passed on"

/-- What a value has, and when. -/
def bearerRequestsHaveTheirPartsTable : List PolicyContent := [
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT"], [(["ruleOp"], "CREATE_PCC_RULE")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT"], [(["ruleOp"], "MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT"], [(["ruleOp"], "MODIFY_ PCC_RULE_AND_REPLACE_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT"], [(["packFiltInfo", "packFiltId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT"], [(["ruleOp"], "MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT"], [(["packFiltInfo", "packFiltId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC for no TFT operation"], [(["ruleOp"], "MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC for no TFT operation"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC for no TFT operation"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete an existing TFT"], [(["ruleOp"], "DELETE_PCC_RULE")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete an existing TFT"], [(["pccRuleId"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete an existing TFT"], [(["packFiltInfo"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT", "the request of the UE has modified QoS information"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT", "the request of the UE has modified QoS information"], [(["reqQos"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT", "the request of the UE has modified QoS information"], [(["reqQos"], "")]⟩]
example : contentsExist bearerRequestsHaveTheirPartsTable = true := by decide +kernel

/-- The request has the operation in `ruleOp` and what it needs: for a new TFT, the filters in `packFiltInfo` and the QoS in `reqQos`; to add, replace or delete filters, the PCC rule in `pccRuleId` and the filters, for the last two with the identity of the replaced or removed filter in `packFiltId`, and `reqQos` when the UE changes the QoS; without a TFT operation, the PCC rule and `reqQos`; to delete a TFT, the PCC rule and `packFiltInfo`. (`bearerRequestsHaveTheirPartsTable`) -/
abbrev bearerRequestsHaveTheirParts : Rule (CommonValue "bearer requests have their parts") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn bearerRequestsHaveTheirPartsTable x).isEmpty
  demands x := hasContents bearerRequestsHaveTheirPartsTable x
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"5qi\":9}}", told := [("the UE asks over EPC to create a new TFT", true)] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_ PCC_RULE_AND_DELETE_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"f1\"}]}", told := [("the UE asks over EPC to delete packet filters from an existing TFT", true), ("the request of the UE has modified QoS information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestsHaveTheirParts.watch : Watch bearerRequestsHaveTheirParts where read := valuesInMessages policyBook "bearer requests have their parts"

/-- What a value has, and when. -/
def newFiltersHaveTheirPrecedenceTable : List PolicyContent := [
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT", "the UE gave the precedence of the packet filters"], [(["precedence"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT", "the UE gave the precedence of the packet filters"], [(["precedence"], "")]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT", "the UE gave the precedence of the packet filters"], [(["precedence"], "")]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE creates, adds or replaces", "the packet filter of the UE has a content"], [(["packFiltCont"], "")]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE creates, adds or replaces", "the packet filter of the UE has a type of service or traffic class"], [(["tosTrafficClass"], "")]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE creates, adds or replaces", "the packet filter of the UE has a security parameter index"], [(["spi"], "")]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE creates, adds or replaces", "the packet filter of the UE has a flow label"], [(["flowLabel"], "")]⟩,
  ⟨"PacketFilterInfo", ["it describes a packet filter that the UE creates, adds or replaces", "the packet filter of the UE has a direction"], [(["flowDirection"], "")]⟩]
example : contentsExist newFiltersHaveTheirPrecedenceTable = true := by decide +kernel

/-- When filters are created, added or replaced, the request has their precedence in `precedence`, and each filter has the parts that describe the one of the UE: its content, its type of service or traffic class, its security parameter index, its flow label and its direction. (`newFiltersHaveTheirPrecedenceTable`) -/
abbrev newFiltersHaveTheirPrecedence : Rule (CommonValue "new filters have their precedence") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn newFiltersHaveTheirPrecedenceTable x).isEmpty
  demands x := hasContents newFiltersHaveTheirPrecedenceTable x
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"precedence\":10,\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"5qi\":9}}", told := [("the UE asks over EPC to create a new TFT", true), ("the UE gave the precedence of the packet filters", true)] }
  broken := { type := "PacketFilterInfo", value := readJson "{}", told := [("it describes a packet filter that the UE creates, adds or replaces", true), ("the packet filter of the UE has a direction", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newFiltersHaveTheirPrecedence.watch : Watch newFiltersHaveTheirPrecedence where read := valuesInMessages policyBook "new filters have their precedence"

/-- What a value passes on of what its sender knows, and when. -/
def bearerRequestsNameTheirRuleTable : List PolicyGift := [
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to add packet filters to an existing TFT"], "PCC rule that corresponds to the packet filter of the UE", [["pccRuleId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT"], "PCC rule that corresponds to the packet filter of the UE", [["pccRuleId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT"], "PCC rule that corresponds to the packet filter of the UE", [["pccRuleId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC for no TFT operation"], "PCC rule that corresponds to the packet filter of the UE", [["pccRuleId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete an existing TFT"], "PCC rule that corresponds to the packet filter of the UE", [["pccRuleId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to replace packet filters in an existing TFT"], "identity that the PCF assigned to the packet filter of the UE", [["packFiltInfo", "packFiltId"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to delete packet filters from an existing TFT"], "identity that the PCF assigned to the packet filter of the UE", [["packFiltInfo", "packFiltId"]]⟩]
example : giftsExist bearerRequestsNameTheirRuleTable = true := by decide +kernel

/-- `pccRuleId` is the PCC rule that corresponds to the identity of the filter that the UE gave. For a replacement or a deletion, `packFiltId` is the identity that the PCF assigned to this filter. (`bearerRequestsNameTheirRuleTable`) -/
abbrev bearerRequestsNameTheirRule : Rule (CommonValue "bearer requests name their rule") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn bearerRequestsNameTheirRuleTable x).isEmpty
  demands x := passesOn bearerRequestsNameTheirRuleTable x
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"pccRuleId\":\"r1\"}", told := [("the UE asks over EPC to add packet filters to an existing TFT", true)], known := [("PCC rule that corresponds to the packet filter of the UE", "\"r1\"")] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_PCC_RULE_AND_ADD_PACKET_FILTERS\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\",\"packFiltId\":\"f9\"}]}", told := [("the UE asks over EPC to delete packet filters from an existing TFT", true)], known := [("identity that the PCF assigned to the packet filter of the UE", "\"f1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerRequestsNameTheirRule.watch : Watch bearerRequestsNameTheirRule where read := valuesInMessages policyBook "bearer requests name their rule"

/-- Each entry of `packFiltInfo` has one packet filter of the UE. `number of packet filters in the request of the UE`: those to create, to add or to put in place of others. -/
abbrev eachFilterHasItsOwnEntry : Rule (CommonValue "each filter has its own entry") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "UeInitiatedResourceRequest" && ["the UE asks over EPC to create a new TFT", "the UE asks over EPC to add packet filters to an existing TFT", "the UE asks over EPC to replace packet filters in an existing TFT"].any (fun c => holdsIn x [c]) && !(x.knows "number of packet filters in the request of the UE").isEmpty
  demands x := (x.knows "number of packet filters in the request of the UE").all fun n => numberOf n == some (countIn x.value "packFiltInfo")
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"5qi\":9}}", told := [("the UE asks over EPC to create a new TFT", true)], known := [("number of packet filters in the request of the UE", "1")] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"5qi\":9}}", told := [("the UE asks over EPC to create a new TFT", true)], known := [("number of packet filters in the request of the UE", "2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachFilterHasItsOwnEntry.watch : Watch eachFilterHasItsOwnEntry where read := valuesInMessages policyBook "each filter has its own entry"

/-- The guaranteed bit rate to ask for, in bits per second: what was authorized for the PCC rule, with the change of the rate of the bearer. Each rate is known for the direction; `none` when one is not known. -/
def adjustedRate (known : String → List String) (direction : String) : Option Int :=
  match (known ("authorized guaranteed bit rate of the PCC rule, " ++ direction)).filterMap rateOf, (known ("requested guaranteed bit rate of the bearer, " ++ direction)).filterMap rateOf, (known ("negotiated guaranteed bit rate of the bearer, " ++ direction)).filterMap rateOf with
  | [a], [r], [n] => some ((a : Int) + r - n)
  | _, _, _ => none
def rateDirections : List (String × String) := [("gbrUl", "uplink"), ("gbrDl", "downlink")]
/-- A bit rate that the sender knows as a JSON string, without its quotation marks. -/
def knownRates {a : String} (x : CommonValue a) (name : String) : List String := (x.knows name).map fun k => plainText (readJson k)

/-- For a QCI with guaranteed bit rate, the rate in `reqQos` is the one authorized before for the PCC rule, plus the difference between the rate that the UE asks for the bearer and the one negotiated before for it, for each direction. -/
abbrev requestedRateIsAdjusted : Rule (CommonValue "requested rate is adjusted") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "UeInitiatedResourceRequest" && x.value.has "reqQos" && holdsIn x [notSo "the UE asks over EPC to create a new TFT"] && holdsIn x ["the QCI has a guaranteed bit rate"] && rateDirections.any fun (_, d) => (adjustedRate (knownRates x) d).isSome
  demands x := rateDirections.all fun (a, d) => (adjustedRate (knownRates x) d).all fun r => ((valuesThrough ["reqQos", a] x.value).map fun v => (rateOf (plainText v)).map fun n => (n : Int)) == [some r]
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"f1\"}],\"reqQos\":{\"5qi\":1,\"gbrUl\":\"12 Mbps\"}}", told := [("the UE asks over EPC to create a new TFT", false), ("the QCI has a guaranteed bit rate", true)], known := [("authorized guaranteed bit rate of the PCC rule, uplink", "\"10 Mbps\""), ("requested guaranteed bit rate of the bearer, uplink", "\"8 Mbps\""), ("negotiated guaranteed bit rate of the bearer, uplink", "\"6 Mbps\"")] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"MODIFY_PCC_RULE_WITHOUT_MODIFY_PACKET_FILTERS\",\"pccRuleId\":\"r1\",\"packFiltInfo\":[{\"packFiltId\":\"f1\"}],\"reqQos\":{\"5qi\":1,\"gbrUl\":\"8 Mbps\"}}", told := [("the UE asks over EPC to create a new TFT", false), ("the QCI has a guaranteed bit rate", true)], known := [("authorized guaranteed bit rate of the PCC rule, uplink", "\"10 Mbps\""), ("requested guaranteed bit rate of the bearer, uplink", "\"8 Mbps\""), ("negotiated guaranteed bit rate of the bearer, uplink", "\"6 Mbps\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedRateIsAdjusted.watch : Watch requestedRateIsAdjusted where read := valuesInMessages policyBook "requested rate is adjusted"

/-- What a value passes on of what its sender knows, and when. -/
def newTftHasTheRateOfTheUeTable : List PolicyGift := [
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT", "the QCI has a guaranteed bit rate"], "guaranteed bit rate that the UE asks for the packet filters, uplink", [["reqQos", "gbrUl"]]⟩,
  ⟨"UeInitiatedResourceRequest", ["the UE asks over EPC to create a new TFT", "the QCI has a guaranteed bit rate"], "guaranteed bit rate that the UE asks for the packet filters, downlink", [["reqQos", "gbrDl"]]⟩]
example : giftsExist newTftHasTheRateOfTheUeTable = true := by decide +kernel

/-- For a new TFT, the guaranteed bit rate is the one that the UE asks for these filters. (`newTftHasTheRateOfTheUeTable`) -/
abbrev newTftHasTheRateOfTheUe : Rule (CommonValue "new tft has the rate of the ue") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn newTftHasTheRateOfTheUeTable x).isEmpty
  demands x := passesOn newTftHasTheRateOfTheUeTable x
  respected := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"gbrUl\":\"10 Mbps\"}}", told := [("the UE asks over EPC to create a new TFT", true), ("the QCI has a guaranteed bit rate", true)], known := [("guaranteed bit rate that the UE asks for the packet filters, uplink", "\"10 Mbps\"")] }
  broken := { type := "UeInitiatedResourceRequest", value := readJson "{\"ruleOp\":\"CREATE_PCC_RULE\",\"packFiltInfo\":[{\"packFiltCont\":\"permit out ip from any to assigned\"}],\"reqQos\":{\"gbrDl\":\"20 Mbps\"}}", told := [("the UE asks over EPC to create a new TFT", true), ("the QCI has a guaranteed bit rate", true)], known := [("guaranteed bit rate that the UE asks for the packet filters, downlink", "\"10 Mbps\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTftHasTheRateOfTheUe.watch : Watch newTftHasTheRateOfTheUe where read := valuesInMessages policyBook "new tft has the rate of the ue"

/-- What the SMF may do, and when. -/
def qciMayChangeForTheWholeBearerTable : List CommonDuty := [
  ⟨"asks for a change of the QCI of existing packet filters", [["the request covers all the PCC rules bound to the same bearer"]]⟩]

/-- The SMF may ask for a change of the QCI of existing filters when the request covers all the PCC rules bound to the same bearer. (`qciMayChangeForTheWholeBearerTable`) -/
abbrev qciMayChangeForTheWholeBearer : Rule (PolicyDeed "qci may change for the whole bearer") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qciMayChangeForTheWholeBearerTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks for a change of the QCI of existing packet filters", told := [("the request covers all the PCC rules bound to the same bearer", true)], done := true }
  broken := { nfType := "SMF", deed := "asks for a change of the QCI of existing packet filters", told := [("the request covers all the PCC rules bound to the same bearer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qciMayChangeForTheWholeBearer.watch : Watch qciMayChangeForTheWholeBearer where read := policyDeeds "qci may change for the whole bearer"

/-- What the SMF does not do, and when. -/
def qciStaysForAPartOfTheBearerTable : List CommonDuty := [
  ⟨"asks for a change of the QCI of existing packet filters", [[(notSo "the request covers all the PCC rules bound to the same bearer")]]⟩]

/-- When the request does not cover all of them, the SMF does not ask for this change. (`qciStaysForAPartOfTheBearerTable`) -/
abbrev qciStaysForAPartOfTheBearer : Rule (PolicyDeed "qci stays for apart of the bearer") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qciStaysForAPartOfTheBearerTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "asks for a change of the QCI of existing packet filters", told := [("the request covers all the PCC rules bound to the same bearer", false)], done := false }
  broken := { nfType := "SMF", deed := "asks for a change of the QCI of existing packet filters", told := [("the request covers all the PCC rules bound to the same bearer", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qciStaysForAPartOfTheBearer.watch : Watch qciStaysForAPartOfTheBearer where read := policyDeeds "qci stays for apart of the bearer"

/-- What the PCF does, and when. -/
def authorizedBearerRequestsChangeTheRulesTable : List CommonDuty := [
  ⟨"constructs the PCC rules from ueInitResReq", [["the PCF authorizes the request of the UE"]]⟩,
  ⟨"creates a PCC rule with the new packet filters in its service data flow template", [["the PCF authorizes the request of the UE", "the UE asks over EPC to create a new TFT"]]⟩,
  ⟨"adds the new packet filters to the service data flow template of the PCC rule", [["the PCF authorizes the request of the UE", "the UE asks over EPC to add packet filters to an existing TFT"]]⟩,
  ⟨"replaces the existing packet filter by the new one in the service data flow template of the PCC rule", [["the PCF authorizes the request of the UE", "the UE asks over EPC to replace packet filters in an existing TFT"]]⟩,
  ⟨"removes the packet filters from the service data flow template of the PCC rule", [["the PCF authorizes the request of the UE", "the UE asks over EPC to delete packet filters from an existing TFT"]]⟩,
  ⟨"removes the PCC rule named in the request", [["the UE asks over EPC to delete an existing TFT"]]⟩]

/-- When the PCF authorizes the request, it builds the PCC rules from it: it creates a PCC rule with the new filters in its service data flow template, or adds the new filters to this template, replaces the existing filter by the new one, or takes the filters out. On the request to delete a TFT, it removes the PCC rule. (`authorizedBearerRequestsChangeTheRulesTable`) -/
abbrev authorizedBearerRequestsChangeTheRules : Rule (PolicyDeed "authorized bearer requests change the rules") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled authorizedBearerRequestsChangeTheRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "constructs the PCC rules from ueInitResReq", told := [("the PCF authorizes the request of the UE", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the PCC rule named in the request", told := [("the UE asks over EPC to delete an existing TFT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedBearerRequestsChangeTheRules.watch : Watch authorizedBearerRequestsChangeTheRules where read := policyDeeds "authorized bearer requests change the rules"

/-- What a value has, and when. -/
def newFiltersGetAnIdentityTable : List PolicyContent := [
  ⟨"FlowInformation", ["the PCF authorizes the request of the UE", "it has a packet filter of a request of the UE over EPC to create a new TFT"], [(["packFiltId"], "")]⟩,
  ⟨"FlowInformation", ["the PCF authorizes the request of the UE", "it has a packet filter of a request of the UE over EPC to add packet filters to an existing TFT"], [(["packFiltId"], "")]⟩]
example : contentsExist newFiltersGetAnIdentityTable = true := by decide +kernel

/-- For a PCC rule that is created, or to which filters are added, the PCF gives in `packFiltId` of the flow information the identity that it assigned to the filter. (`newFiltersGetAnIdentityTable`) -/
abbrev newFiltersGetAnIdentity : Rule (CommonValue "new filters get an identity") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn newFiltersGetAnIdentityTable x).isEmpty
  demands x := hasContents newFiltersGetAnIdentityTable x
  respected := { type := "FlowInformation", value := readJson "{\"packFiltId\":\"x\"}", told := [("the PCF authorizes the request of the UE", true), ("it has a packet filter of a request of the UE over EPC to create a new TFT", true)] }
  broken := { type := "FlowInformation", value := readJson "{}", told := [("the PCF authorizes the request of the UE", true), ("it has a packet filter of a request of the UE over EPC to add packet filters to an existing TFT", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newFiltersGetAnIdentity.watch : Watch newFiltersGetAnIdentity where read := valuesInMessages policyBook "new filters get an identity"

/-- What the SMF does, and when. -/
def filterIdentitiesAreMappedTable : List CommonDuty := [
  ⟨"assigns a new packet filter identity to each added packet filter in the TFT", [["the SMF derives the TFT from the PCC rule"]]⟩,
  ⟨"keeps the mapping between the packet filter identities of the PCC rule and of the TFT", [["the SMF derives the TFT from the PCC rule"]]⟩]

/-- When the SMF derives the TFT from the PCC rule, it assigns a new identity to each added filter, and keeps which identity in the PCC rule belongs to which one in the TFT sent to the UE. (`filterIdentitiesAreMappedTable`) -/
abbrev filterIdentitiesAreMapped : Rule (PolicyDeed "filter identities are mapped") where
  sources := [⟨"29.512", "B.3.4.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled filterIdentitiesAreMappedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "assigns a new packet filter identity to each added packet filter in the TFT", told := [("the SMF derives the TFT from the PCC rule", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the mapping between the packet filter identities of the PCC rule and of the TFT", told := [("the SMF derives the TFT from the PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterIdentitiesAreMapped.watch : Watch filterIdentitiesAreMapped where read := policyDeeds "filter identities are mapped"

/-! ## Fallback to EPS, charging and access information -/

/-- What the PCF does, and when. -/
def fallbackReportIsAskedForTable : List CommonDuty := [
  ⟨"provisions the PCC rules as 29.512 4.2.6.2.1 says", [[(feature "EPSFallbackReport"), "the AF asks for the report of EPS fallback for voice"]]⟩,
  ⟨"identifies the AF session whose voice medium triggered the EPS fallback", [[(feature "EPSFallbackReport"), "the SMF reported EPS_FALLBACK"]]⟩,
  ⟨"notifies the AF of the EPS fallback as 29.514 4.2.5.15 or 29.214 E.3 say", [[(feature "EPSFallbackReport"), "the SMF reported EPS_FALLBACK"]]⟩]

/-- With the feature EPSFallbackReport, when the AF asks for the report of an EPS fallback for voice, the PCF provisions the PCC rules as 4.2.6.2.1 says. When the SMF reports the fallback, the PCF finds the AF session whose voice medium caused it and notifies the AF as 29.514 4.2.5.15 or 29.214 E.3 say. (`fallbackReportIsAskedForTable`) -/
abbrev fallbackReportIsAskedFor : Rule (PolicyDeed "fallback report is asked for") where
  sources := [⟨"29.512", "B.3.3.2"⟩, ⟨"29.512", "B.3.4.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled fallbackReportIsAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the PCC rules as 29.512 4.2.6.2.1 says", told := [(feature "EPSFallbackReport", true), ("the AF asks for the report of EPS fallback for voice", true)], done := true }
  broken := { nfType := "PCF", deed := "notifies the AF of the EPS fallback as 29.514 4.2.5.15 or 29.214 E.3 say", told := [(feature "EPSFallbackReport", true), ("the SMF reported EPS_FALLBACK", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackReportIsAskedFor.watch : Watch fallbackReportIsAskedFor where read := policyDeeds "fallback report is asked for"

/-- What a value has, and when. -/
def fallbackRequestHasItsPartsTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "EPSFallbackReport"), "the AF asks for the report of EPS fallback for voice"], [(["lastReqRuleData", "reqData"], "EPS_FALLBACK")]⟩,
  ⟨"SmPolicyDecision", [(feature "EPSFallbackReport"), "the AF asks for the report of EPS fallback for voice"], [(["lastReqRuleData", "refPccRuleIds"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "EPSFallbackReport"), "the AF asks for the report of EPS fallback for voice", (notSo (provisioned "EPS_FALLBACK"))], [(["policyCtrlReqTriggers"], "EPS_FALLBACK")]⟩]
example : contentsExist fallbackRequestHasItsPartsTable = true := by decide +kernel

/-- With these rules, the decision has `lastReqRuleData` with EPS_FALLBACK in `reqData` and the PCC rules with the 5QI 1 in `refPccRuleIds`, and the trigger EPS_FALLBACK if it was not provided before. (`fallbackRequestHasItsPartsTable`) -/
abbrev fallbackRequestHasItsParts : Rule (CommonValue "fallback request has its parts") where
  sources := [⟨"29.512", "B.3.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn fallbackRequestHasItsPartsTable x).isEmpty
  demands x := hasContents fallbackRequestHasItsPartsTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"reqData\":[\"EPS_FALLBACK\"],\"refPccRuleIds\":[\"r1\"]},\"policyCtrlReqTriggers\":[\"EPS_FALLBACK\"]}", told := [(feature "EPSFallbackReport", true), ("the AF asks for the report of EPS fallback for voice", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "EPSFallbackReport", true), ("the AF asks for the report of EPS fallback for voice", true), (provisioned "EPS_FALLBACK", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackRequestHasItsParts.watch : Watch fallbackRequestHasItsParts where read := valuesInMessages policyBook "fallback request has its parts"

/-- What a value passes on of what its sender knows, and when. -/
def fallbackRequestNamesTheVoiceRulesTable : List PolicyGift := [
  ⟨"SmPolicyDecision", [(feature "EPSFallbackReport"), "the AF asks for the report of EPS fallback for voice"], "installed or modified PCC rule with the 5QI 1", [["lastReqRuleData", "refPccRuleIds"]]⟩]
example : giftsExist fallbackRequestNamesTheVoiceRulesTable = true := by decide +kernel

/-- `refPccRuleIds` has the installed or modified PCC rules with the 5QI 1. (`fallbackRequestNamesTheVoiceRulesTable`) -/
abbrev fallbackRequestNamesTheVoiceRules : Rule (CommonValue "fallback request names the voice rules") where
  sources := [⟨"29.512", "B.3.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn fallbackRequestNamesTheVoiceRulesTable x).isEmpty
  demands x := passesOn fallbackRequestNamesTheVoiceRulesTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"reqData\":[\"EPS_FALLBACK\"],\"refPccRuleIds\":[\"r1\"]},\"policyCtrlReqTriggers\":[\"EPS_FALLBACK\"]}", told := [(feature "EPSFallbackReport", true), ("the AF asks for the report of EPS fallback for voice", true)], known := [("installed or modified PCC rule with the 5QI 1", "\"r1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"reqData\":[\"EPS_FALLBACK\"],\"refPccRuleIds\":[\"r9\"]},\"policyCtrlReqTriggers\":[\"EPS_FALLBACK\"]}", told := [(feature "EPSFallbackReport", true), ("the AF asks for the report of EPS fallback for voice", true)], known := [("installed or modified PCC rule with the 5QI 1", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackRequestNamesTheVoiceRules.watch : Watch fallbackRequestNamesTheVoiceRules where read := valuesInMessages policyBook "fallback request names the voice rules"

/-- What the SMF does, and when. -/
def fallbackIsReportedTable : List CommonDuty := [
  ⟨"notifies the PCF of the EPS fallback", [[(feature "EPSFallbackReport"), (provisioned "EPS_FALLBACK"), "a PCC rule for which EPS_FALLBACK was asked in lastReqRuleData is concerned", "the access network rejected the QoS flow with the 5QI 1 because of an EPS fallback"]]⟩]

/-- When the trigger EPS_FALLBACK was provisioned and the access network rejects the QoS flow with the 5QI 1 because of an EPS fallback, the SMF notifies the PCF if `lastReqRuleData` asked for it for the PCC rule. (`fallbackIsReportedTable`) -/
abbrev fallbackIsReported : Rule (PolicyDeed "fallback is reported") where
  sources := [⟨"29.512", "B.3.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled fallbackIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the PCF of the EPS fallback", told := [(feature "EPSFallbackReport", true), (provisioned "EPS_FALLBACK", true), ("a PCC rule for which EPS_FALLBACK was asked in lastReqRuleData is concerned", true), ("the access network rejected the QoS flow with the 5QI 1 because of an EPS fallback", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the PCF of the EPS fallback", told := [(feature "EPSFallbackReport", true), (provisioned "EPS_FALLBACK", true), ("a PCC rule for which EPS_FALLBACK was asked in lastReqRuleData is concerned", true), ("the access network rejected the QoS flow with the 5QI 1 because of an EPS fallback", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackIsReported.watch : Watch fallbackIsReported where read := policyDeeds "fallback is reported"

/-- What a value has, and when. -/
def fallbackReportHasItsPartsTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "EPSFallbackReport"), "it reports the EPS fallback for voice"], [(["repPolicyCtrlReqTriggers"], "EPS_FALLBACK")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EPSFallbackReport"), "it reports the EPS fallback for voice"], [(["ruleReports", "pccRuleIds"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EPSFallbackReport"), "it reports the EPS fallback for voice"], [(["ruleReports", "ruleStatus"], "ACTIVE")]⟩]
example : contentsExist fallbackReportHasItsPartsTable = true := by decide +kernel

/-- This update has the trigger EPS_FALLBACK, and the PCC rules concerned in `ruleReports` with the status ACTIVE. (`fallbackReportHasItsPartsTable`) -/
abbrev fallbackReportHasItsParts : Rule (CommonValue "fallback report has its parts") where
  sources := [⟨"29.512", "B.3.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn fallbackReportHasItsPartsTable x).isEmpty
  demands x := hasContents fallbackReportHasItsPartsTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"EPS_FALLBACK\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\"}]}", told := [(feature "EPSFallbackReport", true), ("it reports the EPS fallback for voice", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "EPSFallbackReport", true), ("it reports the EPS fallback for voice", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackReportHasItsParts.watch : Watch fallbackReportHasItsParts where read := valuesInMessages policyBook "fallback report has its parts"

/-- What the PCF does, and when. -/
def bearerChargingIdentifierIsAskedForTable : List CommonDuty := [
  ⟨"asks for the access network charging identifier of dynamic PCC rules as 29.512 4.2.6.5.1 says", [["the SMF indicated that each EPS bearer or QoS flow has its own charging identifier", "the AF asks for access network information"], ["the access network charging identifier is unknown for an AF session", "the AF asks for access network information"]]⟩]

/-- When the AF asks for access network information, and either each bearer or QoS flow has its own charging identifier or the identifier is not known for the AF session, the PCF asks for the charging identifier of the dynamic PCC rules as 4.2.6.5.1 says. (`bearerChargingIdentifierIsAskedForTable`) -/
abbrev bearerChargingIdentifierIsAskedFor : Rule (PolicyDeed "bearer charging identifier is asked for") where
  sources := [⟨"29.512", "B.3.3.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled bearerChargingIdentifierIsAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for the access network charging identifier of dynamic PCC rules as 29.512 4.2.6.5.1 says", told := [("the SMF indicated that each EPS bearer or QoS flow has its own charging identifier", true), ("the AF asks for access network information", true)], done := true }
  broken := { nfType := "PCF", deed := "asks for the access network charging identifier of dynamic PCC rules as 29.512 4.2.6.5.1 says", told := [("the access network charging identifier is unknown for an AF session", true), ("the AF asks for access network information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerChargingIdentifierIsAskedFor.watch : Watch bearerChargingIdentifierIsAskedFor where read := policyDeeds "bearer charging identifier is asked for"

/-- What the PCF may do, and when. -/
def epcAccessInformationMayBeAskedForTable : List CommonDuty := [
  ⟨"asks for access network information as 29.512 4.2.6.5.4 says", [[(feature "NetLoc"), "the UE is served by EPC"]]⟩]

/-- With the feature NetLoc, the PCF may ask the SMF for the access network information as 4.2.6.5.4 says. (`epcAccessInformationMayBeAskedForTable`) -/
abbrev epcAccessInformationMayBeAskedFor : Rule (PolicyDeed "epc access information may be asked for") where
  sources := [⟨"29.512", "B.3.6.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled epcAccessInformationMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for access network information as 29.512 4.2.6.5.4 says", told := [(feature "NetLoc", true), ("the UE is served by EPC", true)], done := true }
  broken := { nfType := "PCF", deed := "asks for access network information as 29.512 4.2.6.5.4 says", told := [(feature "NetLoc", true), ("the UE is served by EPC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcAccessInformationMayBeAskedFor.watch : Watch epcAccessInformationMayBeAskedFor where read := policyDeeds "epc access information may be asked for"

/-- What a value has, and when. -/
def missingAccessInformationIsToldAtOnceTable : List PolicyContent := [
  ⟨"UeCampingRep", [(feature "NetLoc"), (provisioned "AN_INFO"), "it is in the answer 200 to a notification with this request", "the PCF asked for MS_TIME_ZONE", "the PCF asked for USER_LOC_INFO", (notSo "the access network supports the reporting of access network information")], [(["netLocAccSupp"], "ANR_NOT_SUPPORTED")]⟩,
  ⟨"UeCampingRep", [(feature "NetLoc"), (provisioned "AN_INFO"), "it is in the answer 200 to a notification with this request", "the PCF asked for MS_TIME_ZONE", (notSo "the PCF asked for USER_LOC_INFO"), (notSo "the access network supports the report of the time zone of the UE")], [(["netLocAccSupp"], "TZR_NOT_SUPPORTED")]⟩,
  ⟨"UeCampingRep", [(feature "NetLoc"), (provisioned "AN_INFO"), "it is in the answer 200 to a notification with this request", (notSo "the PCF asked for MS_TIME_ZONE"), "the PCF asked for USER_LOC_INFO", (notSo "the access network supports the report of the location of the UE")], [(["netLocAccSupp"], "LOC_NOT_SUPPORTED")]⟩]
example : contentsExist missingAccessInformationIsToldAtOnceTable = true := by decide +kernel

/-- When the PCF asked for the time zone, the location or both with the trigger AN_INFO set, and the access network cannot report what was asked, the 200 answer to the notification has `netLocAccSupp` in its `UeCampingRep`: ANR_NOT_SUPPORTED when both were asked and the access does not support this reporting, TZR_NOT_SUPPORTED when only the time zone was asked, LOC_NOT_SUPPORTED when only the location was asked. (`missingAccessInformationIsToldAtOnceTable`) -/
abbrev missingAccessInformationIsToldAtOnce : Rule (CommonValue "missing access information is told at once") where
  sources := [⟨"29.512", "B.3.6.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn missingAccessInformationIsToldAtOnceTable x).isEmpty
  demands x := hasContents missingAccessInformationIsToldAtOnceTable x
  respected := { type := "UeCampingRep", value := readJson "{\"netLocAccSupp\":\"ANR_NOT_SUPPORTED\"}", told := [(feature "NetLoc", true), (provisioned "AN_INFO", true), ("it is in the answer 200 to a notification with this request", true), ("the PCF asked for MS_TIME_ZONE", true), ("the PCF asked for USER_LOC_INFO", true), ("the access network supports the reporting of access network information", false)] }
  broken := { type := "UeCampingRep", value := readJson "{}", told := [(feature "NetLoc", true), (provisioned "AN_INFO", true), ("it is in the answer 200 to a notification with this request", true), ("the PCF asked for MS_TIME_ZONE", false), ("the PCF asked for USER_LOC_INFO", true), ("the access network supports the report of the location of the UE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingAccessInformationIsToldAtOnce.watch : Watch missingAccessInformationIsToldAtOnce where read := valuesInMessages policyBook "missing access information is told at once"

/-- What the SMF does, and when. -/
def epcAccessInformationIsObtainedTable : List CommonDuty := [
  ⟨"applies the procedures to the EPC access network to obtain the requested access network information", [[(feature "NetLoc"), (provisioned "AN_INFO"), "the PCF asked for MS_TIME_ZONE", "the PCF asked for USER_LOC_INFO", "the access network supports the report of the location of the UE"], [(feature "NetLoc"), (provisioned "AN_INFO"), "the PCF asked for MS_TIME_ZONE", "the PCF asked for USER_LOC_INFO", "the access network supports the report of the time zone of the UE"]]⟩,
  ⟨"reports the available access network information as 29.512 4.2.4.9 says", [[(feature "NetLoc"), (provisioned "AN_INFO"), "the PCF asked for MS_TIME_ZONE", "the PCF asked for USER_LOC_INFO", "the access network supports the report of the location of the UE"], [(feature "NetLoc"), (provisioned "AN_INFO"), "the PCF asked for MS_TIME_ZONE", "the PCF asked for USER_LOC_INFO", "the access network supports the report of the time zone of the UE"]]⟩]

/-- When both were asked and the access network supports the report of the location, the time zone or both, the SMF uses the procedures of EPC to get what was asked and is supported, and reports what it has as 4.2.4.9 says. (`epcAccessInformationIsObtainedTable`) -/
abbrev epcAccessInformationIsObtained : Rule (PolicyDeed "epc access information is obtained") where
  sources := [⟨"29.512", "B.3.6.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled epcAccessInformationIsObtainedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the procedures to the EPC access network to obtain the requested access network information", told := [(feature "NetLoc", true), (provisioned "AN_INFO", true), ("the PCF asked for MS_TIME_ZONE", true), ("the PCF asked for USER_LOC_INFO", true), ("the access network supports the report of the location of the UE", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the available access network information as 29.512 4.2.4.9 says", told := [(feature "NetLoc", true), (provisioned "AN_INFO", true), ("the PCF asked for MS_TIME_ZONE", true), ("the PCF asked for USER_LOC_INFO", true), ("the access network supports the report of the time zone of the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcAccessInformationIsObtained.watch : Watch epcAccessInformationIsObtained where read := policyDeeds "epc access information is obtained"

/-- What the SMF does not do, and when. -/
def fallbackDelaysTheReportTable : List CommonDuty := [
  ⟨"reports the available access network information as 29.512 4.2.4.9 says", [["the request for access network information comes in an EPS fallback for IMS voice", (notSo "the handover to EPS is completed")]]⟩]

/-- When the request comes in an EPS fallback for IMS voice, the SMF does not report the access network information before the handover to EPS is completed. (`fallbackDelaysTheReportTable`) -/
abbrev fallbackDelaysTheReport : Rule (PolicyDeed "fallback delays the report") where
  sources := [⟨"29.512", "B.3.6.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled fallbackDelaysTheReportTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the available access network information as 29.512 4.2.4.9 says", told := [("the request for access network information comes in an EPS fallback for IMS voice", true), ("the handover to EPS is completed", false)], done := false }
  broken := { nfType := "SMF", deed := "reports the available access network information as 29.512 4.2.4.9 says", told := [("the request for access network information comes in an EPS fallback for IMS voice", true), ("the handover to EPS is completed", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackDelaysTheReport.watch : Watch fallbackDelaysTheReport where read := policyDeeds "fallback delays the report"

/-! ## Policies of the UE through EPC -/

/-- What the SMF does, and when. -/
def urspSupportIsNegotiatedTable : List CommonDuty := [
  ⟨"selects a PCF that supports EpsUrsp", [[(feature "EpsUrsp"), "the UE indicated URSP provisioning in EPS in its PDN connectivity request"]]⟩,
  ⟨"creates the policy association as 29.512 B.3.2 says", [[(feature "EpsUrsp"), "the UE indicated URSP provisioning in EPS in its PDN connectivity request"]]⟩,
  ⟨"answers the UE in the PDN connectivity accept, as 24.301 says, that URSP provisioning in EPS is supported", [[(feature "EpsUrsp"), "the UE indicated URSP provisioning in EPS in its PDN connectivity request"]]⟩,
  ⟨"answers the UE in the PDU session establishment accept, as 24.501 says, that URSP provisioning in EPS is supported", [[(feature "EpsUrsp"), (notSo (feature "EnEpsUrsp")), "the PDU session is established in an interworking deployment of 5GS and EPC", "the UE indicated URSP provisioning in EPS in its PDU session establishment request"]]⟩]

/-- With the feature EpsUrsp, and EnEpsUrsp if the SMF has it, when the UE indicates in the PCO of its PDN connectivity request that it supports the provisioning of URSP in EPS, the SMF selects a PCF with this feature, creates the policy association as B.3.2 says and gives the UE the same indication in the accept message. With EpsUrsp alone, it gives this indication also in the PDU session establishment accept, if the UE gave it in its request. (`urspSupportIsNegotiatedTable`) -/
abbrev urspSupportIsNegotiated : Rule (PolicyDeed "ursp support is negotiated") where
  sources := [⟨"29.512", "B.3.2.0"⟩, ⟨"29.512", "B.3.4.11a"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled urspSupportIsNegotiatedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "selects a PCF that supports EpsUrsp", told := [(feature "EpsUrsp", true), ("the UE indicated URSP provisioning in EPS in its PDN connectivity request", true)], done := true }
  broken := { nfType := "SMF", deed := "answers the UE in the PDU session establishment accept, as 24.501 says, that URSP provisioning in EPS is supported", told := [(feature "EpsUrsp", true), (feature "EnEpsUrsp", false), ("the PDU session is established in an interworking deployment of 5GS and EPC", true), ("the UE indicated URSP provisioning in EPS in its PDU session establishment request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspSupportIsNegotiated.watch : Watch urspSupportIsNegotiated where read := policyDeeds "ursp support is negotiated"

/-- What the PCF does, and when. -/
def moveToEpsIsRecognisedTable : List CommonDuty := [
  ⟨"checks whether the policy association enables URSP provisioning in EPS", [[(feature "EnEpsUrsp"), "the PDU session is established in an interworking deployment of 5GS and EPC"]]⟩,
  ⟨"establishes a UE policy association with the PCF for the UE as 29.525 says", [[(feature "EpsUrsp"), "the PCF detects with a UE policy container that the policy association enables URSP provisioning in EPS"]]⟩]

/-- With EnEpsUrsp, the PCF first checks by the indicator whether the association enables the provisioning of URSP in EPS, and in this case subscribes to changes of the RAT type in its answer to the creation, if it did not before. With EpsUrsp alone, it subscribes to them in any case. When an association enables it, the PCF also establishes a UE policy association with the PCF for the UE, as 29.525 says, to pass on the container of the UE. (`moveToEpsIsRecognisedTable`) -/
abbrev moveToEpsIsRecognised : Rule (PolicyDeed "move to eps is recognised") where
  sources := [⟨"29.512", "B.3.2.0"⟩, ⟨"29.512", "B.3.4.11a"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled moveToEpsIsRecognisedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether the policy association enables URSP provisioning in EPS", told := [(feature "EnEpsUrsp", true), ("the PDU session is established in an interworking deployment of 5GS and EPC", true)], done := true }
  broken := { nfType := "PCF", deed := "establishes a UE policy association with the PCF for the UE as 29.525 says", told := [(feature "EpsUrsp", true), ("the PCF detects with a UE policy container that the policy association enables URSP provisioning in EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveToEpsIsRecognised.watch : Watch moveToEpsIsRecognised where read := policyDeeds "move to eps is recognised"

/-- What a value has, and when. -/
def changeOfTheRatIsFollowedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PDU session is established in an interworking deployment of 5GS and EPC", (feature "EnEpsUrsp"), "the policy association enables URSP provisioning in EPS", (notSo (provisioned "RAT_TY_CH"))], [(["policyCtrlReqTriggers"], "RAT_TY_CH")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PDU session is established in an interworking deployment of 5GS and EPC", (feature "EpsUrsp"), (notSo (feature "EnEpsUrsp")), (notSo (provisioned "RAT_TY_CH"))], [(["policyCtrlReqTriggers"], "RAT_TY_CH")]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), "the PCF detects with a UE policy container that the policy association enables URSP provisioning in EPS", (notSo (provisioned "RAT_TY_CH")), (notSo (provisioned "AC_TY_CH"))], [(["policyCtrlReqTriggers"], "RAT_TY_CH"), (["policyCtrlReqTriggers"], "AC_TY_CH")]⟩]
example : contentsExist changeOfTheRatIsFollowedTable = true := by decide +kernel

/-- This subscription is the trigger RAT_TY_CH in the answer to the creation. When a container of the UE shows that the association enables the provisioning of URSP in EPS, the PCF subscribes to changes of the RAT type, of the access type or of both, if it did not before. (`changeOfTheRatIsFollowedTable`) -/
abbrev changeOfTheRatIsFollowed : Rule (CommonValue "change of the rat is followed") where
  sources := [⟨"29.512", "B.3.2.0"⟩, ⟨"29.512", "B.3.4.11a"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn changeOfTheRatIsFollowedTable x).isEmpty
  demands x := hasContents changeOfTheRatIsFollowedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"RAT_TY_CH\"]}", told := [(inCreationAnswer, true), ("the PDU session is established in an interworking deployment of 5GS and EPC", true), (feature "EnEpsUrsp", true), ("the policy association enables URSP provisioning in EPS", true), (provisioned "RAT_TY_CH", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "EpsUrsp", true), ("the PCF detects with a UE policy container that the policy association enables URSP provisioning in EPS", true), (provisioned "RAT_TY_CH", false), (provisioned "AC_TY_CH", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeOfTheRatIsFollowed.watch : Watch changeOfTheRatIsFollowed where read := valuesInMessages policyBook "change of the rat is followed"

/-- What the PCF does, and when. -/
def moveToEpsIsCheckedTable : List CommonDuty := [
  ⟨"determines by the reported RAT type or access type whether the UE moves from 5GS to EPS", [[(feature "EpsUrsp"), "the SMF reported a change of the RAT type or the access type"]]⟩,
  ⟨"checks whether urspProvSuppInd with the value true was received for the policy association", [[(feature "EpsUrsp"), (feature "EnEpsUrsp"), "the reported RAT type or access type shows a move of the UE from 5GS to EPS"]]⟩,
  ⟨"checks the UE policy set in the UDR for the support of URSP provisioning in EPS as 29.519 says", [[(feature "EpsUrsp"), (notSo (feature "EnEpsUrsp")), "the reported RAT type or access type shows a move of the UE from 5GS to EPS"]]⟩,
  ⟨"establishes a UE policy association with the PCF for the UE as 29.525 says", [[(feature "EpsUrsp"), "the reported RAT type or access type shows a move of the UE from 5GS to EPS", "the policy association enables URSP provisioning in EPS", "a UE policy association is applicable"]]⟩]

/-- The PCF tells from the reported change of the RAT type or the access type whether the UE moves from 5GS to EPS. If so, it determines whether the association enables the provisioning of URSP in EPS: with EnEpsUrsp by `urspProvSuppInd` true, with EpsUrsp alone by the UE policy set in the UDR. If it does, the PCF establishes a UE policy association with the PCF for the UE, where applicable. (`moveToEpsIsCheckedTable`) -/
abbrev moveToEpsIsChecked : Rule (PolicyDeed "move to eps is checked") where
  sources := [⟨"29.512", "B.3.4.11a"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled moveToEpsIsCheckedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines by the reported RAT type or access type whether the UE moves from 5GS to EPS", told := [(feature "EpsUrsp", true), ("the SMF reported a change of the RAT type or the access type", true)], done := true }
  broken := { nfType := "PCF", deed := "establishes a UE policy association with the PCF for the UE as 29.525 says", told := [(feature "EpsUrsp", true), ("the reported RAT type or access type shows a move of the UE from 5GS to EPS", true), ("the policy association enables URSP provisioning in EPS", true), ("a UE policy association is applicable", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveToEpsIsChecked.watch : Watch moveToEpsIsChecked where read := policyDeeds "move to eps is checked"

/-- What the SMF does, and when. -/
def ueContainersComeWithAnUpdateTable : List CommonDuty := [
  ⟨"requests the update of the policy association for the UE policy container", [[(feature "EpsUrsp"), "the SMF received a UE policy container in EPC"], [(feature "EpsUrsp"), "the SMF received a failure report on the delivery of a UE policy container"]]⟩]

/-- With EpsUrsp, when the SMF receives a UE policy container or a failure report over a PDN connection in EPC, it asks for an update of the policy association. (`ueContainersComeWithAnUpdateTable`) -/
abbrev ueContainersComeWithAnUpdate : Rule (PolicyDeed "ue containers come with an update") where
  sources := [⟨"29.512", "B.3.4.11a"⟩, ⟨"29.512", "B.3.4.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled ueContainersComeWithAnUpdateTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "requests the update of the policy association for the UE policy container", told := [(feature "EpsUrsp", true), ("the SMF received a UE policy container in EPC", true)], done := true }
  broken := { nfType := "SMF", deed := "requests the update of the policy association for the UE policy container", told := [(feature "EpsUrsp", true), ("the SMF received a failure report on the delivery of a UE policy container", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContainersComeWithAnUpdate.watch : Watch ueContainersComeWithAnUpdate where read := policyDeeds "ue containers come with an update"

/-- What the PCF does, and when. -/
def ueContainersGoToTheOtherPcfTable : List CommonDuty := [
  ⟨"forwards the UE policy container to the PCF for the UE as 29.525 says", [[(feature "EpsUrsp"), "the PCF received a UE policy container from the SMF"]]⟩,
  ⟨"selects the policy association of the PDN connection for the delivery of UE policies as 29.525 says", [[(feature "EpsUrsp"), "the PCF for the UE gave a UE policy container"], [(feature "EpsUrsp"), "the PCF for the UE gave policy control request triggers"]]⟩,
  ⟨"sends what the PCF for the UE gave to the SMF as 29.512 4.2.3.2 says", [[(feature "EpsUrsp"), "the PCF for the UE gave a UE policy container"], [(feature "EpsUrsp"), "the PCF for the UE gave policy control request triggers"]]⟩]

/-- With EpsUrsp, the PCF forwards the container of the SMF to the PCF for the UE, as 29.525 says. What it receives from the PCF for the UE during the PDU session it sends to the SMF as 4.2.3.2 says, by the association of the PDN connection that it selects for this delivery as 29.525 says. (`ueContainersGoToTheOtherPcfTable`) -/
abbrev ueContainersGoToTheOtherPcf : Rule (PolicyDeed "ue containers go to the other pcf") where
  sources := [⟨"29.512", "B.3.3.5"⟩, ⟨"29.512", "B.3.4.11a"⟩, ⟨"29.512", "B.3.4.12"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ueContainersGoToTheOtherPcfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "forwards the UE policy container to the PCF for the UE as 29.525 says", told := [(feature "EpsUrsp", true), ("the PCF received a UE policy container from the SMF", true)], done := true }
  broken := { nfType := "PCF", deed := "sends what the PCF for the UE gave to the SMF as 29.512 4.2.3.2 says", told := [(feature "EpsUrsp", true), ("the PCF for the UE gave policy control request triggers", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContainersGoToTheOtherPcf.watch : Watch ueContainersGoToTheOtherPcf where read := policyDeeds "ue containers go to the other pcf"

/-- What a value has, and when. -/
def ueContainersHaveTheirPlaceTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp"), "the SMF received a UE policy container in EPC"], [(["repPolicyCtrlReqTriggers"], "UE_POL_CONT_IND")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp"), "the SMF received a UE policy container in EPC"], [(["uePolCont"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp"), "the SMF received a failure report on the delivery of a UE policy container"], [(["repPolicyCtrlReqTriggers"], "UE_POL_CONT_IND")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp"), "the SMF received a failure report on the delivery of a UE policy container"], [(["uePolFailReport"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), inNotice, "it forwards a UE policy container of the PCF for the UE"], [(["uePolCont"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), inNotice, "it forwards policy control request triggers of the PCF for the UE"], [(["policyCtrlReqTriggers"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), inNotice, "it forwards a UE policy container of the PCF for the UE", (notSo (provisioned "RAT_TY_CH"))], [(["policyCtrlReqTriggers"], "RAT_TY_CH")]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), inNotice, "it forwards policy control request triggers of the PCF for the UE", (notSo (provisioned "RAT_TY_CH"))], [(["policyCtrlReqTriggers"], "RAT_TY_CH")]⟩]
example : contentsExist ueContainersHaveTheirPlaceTable = true := by decide +kernel

/-- The update has the trigger UE_POL_CONT_IND, with the container in `uePolCont` or the failure report in `uePolFailReport`. The notification of the PCF has the container in `uePolCont`, the updated triggers if there are some, and RAT_TY_CH if it was not provided before. (`ueContainersHaveTheirPlaceTable`) -/
abbrev ueContainersHaveTheirPlace : Rule (CommonValue "ue containers have their place") where
  sources := [⟨"29.512", "B.3.3.5"⟩, ⟨"29.512", "B.3.4.11a"⟩, ⟨"29.512", "B.3.4.12"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(contentsIn ueContainersHaveTheirPlaceTable x).isEmpty
  demands x := hasContents ueContainersHaveTheirPlaceTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_POL_CONT_IND\"],\"uePolCont\":\"AQID\"}", told := [(feature "EpsUrsp", true), ("the SMF received a UE policy container in EPC", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "EpsUrsp", true), (inNotice, true), ("it forwards policy control request triggers of the PCF for the UE", true), (provisioned "RAT_TY_CH", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContainersHaveTheirPlace.watch : Watch ueContainersHaveTheirPlace where read := valuesInMessages policyBook "ue containers have their place"

/-- What a value passes on of what its sender knows, and when. -/
def ueContainersStayAsTheyAreTable : List PolicyGift := [
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp")], "UE policy container received from the UE", [["uePolCont"]]⟩,
  ⟨"SmPolicyDecision", [(feature "EpsUrsp"), inNotice], "UE policy container received from the PCF for the UE", [["uePolCont"]]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "EpsUrsp")], "failure report on the UE policy container", [["uePolFailReport"]]⟩]
example : giftsExist ueContainersStayAsTheyAreTable = true := by decide +kernel

/-- The container and the failure report are passed on unchanged. (`ueContainersStayAsTheyAreTable`) -/
abbrev ueContainersStayAsTheyAre : Rule (CommonValue "ue containers stay as they are") where
  sources := [⟨"29.512", "B.3.3.5"⟩, ⟨"29.512", "B.3.4.11a"⟩, ⟨"29.512", "B.3.4.12"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(giftsIn ueContainersStayAsTheyAreTable x).isEmpty
  demands x := passesOn ueContainersStayAsTheyAreTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"uePolCont\":\"AQID\"}", told := [(feature "EpsUrsp", true)], known := [("UE policy container received from the UE", "\"AQID\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"uePolFailReport\":\"REQUEST_NOT_ACCEPTED\"}", told := [(feature "EpsUrsp", true)], known := [("failure report on the UE policy container", "\"UNSPECIFIED\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContainersStayAsTheyAre.watch : Watch ueContainersStayAsTheyAre where read := valuesInMessages policyBook "ue containers stay as they are"

/-! ## Multi-access sessions with EPC -/

/-- What the SMF does, and when. -/
def multiAccessWithEpcFollowsTheMainPartTable : List CommonDuty := [
  ⟨"applies the traffic steering of 29.512 4.2.2.17, 4.2.3.21 and 4.2.4.2", [[(feature "EnATSSS"), "the MA PDU session has E-UTRAN in EPC as its 3GPP access"], [(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access"]]⟩,
  ⟨"derives the ATSSS rules from the PCC rules", [[(feature "EnATSSS"), "the MA PDU session has E-UTRAN in EPC as its 3GPP access"], [(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access"]]⟩,
  ⟨"provides the ATSSS rules to the UE over the non-3GPP access in 5GC", [[(feature "EnATSSS"), "the MA PDU session has E-UTRAN in EPC as its 3GPP access"]]⟩,
  ⟨"provides the ATSSS rules to the UE over the 3GPP access in 5GC", [[(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access"]]⟩]

/-- With EnATSSS for E-UTRAN in EPC beside non-3GPP access in 5GC, and with EnATSSS_v2 for 3GPP access in 5GC beside an ePDG in EPC, the steering of 4.2.2.17, 4.2.3.21 and 4.2.4.2 applies. The SMF derives the ATSSS rules from the PCC rules and gives them to the UE over the access in 5GC. (`multiAccessWithEpcFollowsTheMainPartTable`) -/
abbrev multiAccessWithEpcFollowsTheMainPart : Rule (PolicyDeed "multi access with epc follows the main part") where
  sources := [⟨"29.512", "B.3.6.4"⟩, ⟨"29.512", "B.3.6.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled multiAccessWithEpcFollowsTheMainPartTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the traffic steering of 29.512 4.2.2.17, 4.2.3.21 and 4.2.4.2", told := [(feature "EnATSSS", true), ("the MA PDU session has E-UTRAN in EPC as its 3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "provides the ATSSS rules to the UE over the 3GPP access in 5GC", told := [(feature "EnATSSS_v2", true), ("the MA PDU session has ePDG in EPC as its non-3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessWithEpcFollowsTheMainPart.watch : Watch multiAccessWithEpcFollowsTheMainPart where read := policyDeeds "multi access with epc follows the main part"

/-- What the SMF may do, and when. -/
def multiAccessWithEpcMayMoveTable : List CommonDuty := [
  ⟨"provides the ATSSS rules to the UE over the ePDG", [[(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access"]]⟩,
  ⟨"hands the PDN connection over to the 3GPP access in 5GC", [[(feature "EnATSSS"), "the MA PDU session has E-UTRAN in EPC as its 3GPP access", "the UE asked for the PDN connection in association with an MA PDU session"]]⟩,
  ⟨"hands the PDU session over to the 3GPP access in EPC", [[(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access", "the UE asked for the PDU session in association with an MA PDU session"]]⟩]

/-- With EnATSSS_v2, the ATSSS rules may also go to the UE over the ePDG. A PDN connection that the UE asked for in EPC in association with an MA PDU session may be handed over to the 3GPP access in 5GC, and such a PDU session in 5GS to the 3GPP access in EPC. (`multiAccessWithEpcMayMoveTable`) -/
abbrev multiAccessWithEpcMayMove : Rule (PolicyDeed "multi access with epc may move") where
  sources := [⟨"29.512", "B.3.6.4"⟩, ⟨"29.512", "B.3.6.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled multiAccessWithEpcMayMoveTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provides the ATSSS rules to the UE over the ePDG", told := [(feature "EnATSSS_v2", true), ("the MA PDU session has ePDG in EPC as its non-3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "hands the PDU session over to the 3GPP access in EPC", told := [(feature "EnATSSS_v2", true), ("the MA PDU session has ePDG in EPC as its non-3GPP access", true), ("the UE asked for the PDU session in association with an MA PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessWithEpcMayMove.watch : Watch multiAccessWithEpcMayMove where read := policyDeeds "multi access with epc may move"

/-- What the SMF does not do, and when. -/
def movesKeepTheSteeringTable : List CommonDuty := [
  ⟨"changes the control of the traffic steering because of the handover", [[(feature "EnATSSS"), "the MA PDU session has E-UTRAN in EPC as its 3GPP access", "the PDN connection is handed over to the 3GPP access in 5GC"], [(feature "EnATSSS_v2"), "the MA PDU session has ePDG in EPC as its non-3GPP access", "the PDU session is handed over to the 3GPP access in EPC"]]⟩]

/-- Such a handover does not change the control of the traffic steering. (`movesKeepTheSteeringTable`) -/
abbrev movesKeepTheSteering : Rule (PolicyDeed "moves keep the steering") where
  sources := [⟨"29.512", "B.3.6.4"⟩, ⟨"29.512", "B.3.6.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled movesKeepTheSteeringTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "changes the control of the traffic steering because of the handover", told := [(feature "EnATSSS", true), ("the MA PDU session has E-UTRAN in EPC as its 3GPP access", true), ("the PDN connection is handed over to the 3GPP access in 5GC", true)], done := false }
  broken := { nfType := "SMF", deed := "changes the control of the traffic steering because of the handover", told := [(feature "EnATSSS_v2", true), ("the MA PDU session has ePDG in EPC as its non-3GPP access", true), ("the PDU session is handed over to the 3GPP access in EPC", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movesKeepTheSteering.watch : Watch movesKeepTheSteering where read := policyDeeds "moves keep the steering"

end FiveG.SmPolicy
