import FiveG.SmPolicy.Procedures

/-! How the SMF asks for an update of the policies when a trigger is met, and what the PCF answers; revalidation, session AMBR and default QoS, application detection, 3GPP PS Data Off, access network information and accumulated usage (29.512 4.2.4.1 to 4.2.4.10).
Where a clause leaves the content of a policy to 4.2.6, its rule says only that the policy comes as that clause says. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## The request for an update -/

/-- The procedures of Npcf_SMPolicyControl_Update. -/
def updateProcedures : List String := [
  "provisioning of PCC rules", "provisioning of policy control request triggers", "request for policies because of the revalidation time", "authorized session AMBR", "authorized default
  QoS", "reports of detected applications", "what follows from the end of a QoS flow", "3GPP PS Data Off", "request and report of access network information", "request of usage monitoring
  control and report of accumulated usage", "IPv6 multi-homing", "request and report of the result of the removal of a PCC rule", "request and report of the access network charging
  identifier", "request and report that resources were allocated", "the QoS flow for IMS signalling", "reports on the QoS targets of service data flows", "request to end the policy
  association", "reports of management information of the TSC user plane node and its ports", "reports of QoS monitoring", "errors of policy decisions and condition data", "policies for
  events of downlink data notification", "data rate control of a slice", "reports of presence in areas", "reports of errors of PCC rules", "reports of errors of session rules", "modification
  of resources that the UE asks for", "control of traces", "data rate control of a group", "usage control of a slice", "offloading policy for a VPLMN", "reports on the enforcement of URSP
  rules", "reports on devices behind the UE"]

/-- The SMF and the PCF use the operation Update for each of its procedures (`updateProcedures`), as far as they support the features that the procedure needs. `about`: the procedure. -/
abbrev updateServesItsProcedures : Rule (PolicyDeed "update serves its procedures") where
  sources := [⟨"29.512", "4.2.4.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports the procedure with Npcf_SMPolicyControl_Update" && updateProcedures.contains x.about && x.holds ["it supports the features that the procedure needs"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the procedure with Npcf_SMPolicyControl_Update", about := "reports on devices behind the UE", told := [("it supports the features that the procedure needs", true)], done := true }
  broken := { nfType := "PCF", deed := "supports the procedure with Npcf_SMPolicyControl_Update", about := "provisioning of PCC rules", told := [("it supports the features that the procedure needs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateServesItsProcedures.watch : Watch updateServesItsProcedures where read := policyDeeds "update serves its procedures"

/-- When policy control request triggers are met, the SMF asks for an update with a POST on `/update` of the Individual SM Policy. The body is a SmPolicyUpdateContextData. -/
abbrev updateIsAPostOnThePolicy : Rule (PolicySent "update is a post on the policy") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && x.byNf && x.intent == some .update
  demands x := fitsPolicyOp x .update && hasItsBody x
  respected := { sent := policyAsk .update "{\"repPolicyCtrlReqTriggers\": [\"PLMN_CH\"], \"servingNetwork\": {\"mcc\": \"262\", \"mnc\": \"01\"}}", intent := some .update }
  broken := { sent := policyAsk .read, intent := some .update }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsAPostOnThePolicy.watch : Watch updateIsAPostOnThePolicy where read := policyMessages "update is a post on the policy"

/-- What the SMF does, and when. -/
def metTriggerStartsAnUpdateTable : List CommonDuty := [
  ⟨"sends the PCF a request to update the Individual SM Policy", [["a policy control request trigger is met"]]⟩]
/-- When the SMF detects that a policy control request trigger is met, it sends the PCF a request to update the policy. (`metTriggerStartsAnUpdateTable`) -/
abbrev metTriggerStartsAnUpdate : Rule (PolicyDeed "met trigger starts an update") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled metTriggerStartsAnUpdateTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF a request to update the Individual SM Policy", told := [("a policy control request trigger is met", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF a request to update the Individual SM Policy", told := [("a policy control request trigger is met", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metTriggerStartsAnUpdate.watch : Watch metTriggerStartsAnUpdate where read := policyDeeds "met trigger starts an update"

/-- `repPolicyCtrlReqTriggers` of the update has the policy control request triggers that are met, all those that the SMF knows to be met when it sends it. -/
abbrev updateNamesEveryMetTrigger : Rule (CommonValue "update names every met trigger") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && !(x.knows "a policy control request trigger that is met").isEmpty
  demands x := (x.knows "a policy control request trigger that is met").all fun t => standsAt x.value (["repPolicyCtrlReqTriggers"], t)
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SE_AMBR_CH\",\"PLMN_CH\"],\"servingNetwork\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"subsSessAmbr\":{\"uplink\":\"1 Mbps\",\"downlink\":\"1 Mbps\"}}", known := [("a policy control request trigger that is met", "SE_AMBR_CH"), ("a policy control request trigger that is met", "PLMN_CH")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"],\"servingNetwork\":{\"mcc\":\"262\",\"mnc\":\"01\"}}", known := [("a policy control request trigger that is met", "SE_AMBR_CH"), ("a policy control request trigger that is met", "PLMN_CH")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateNamesEveryMetTrigger.watch : Watch updateNamesEveryMetTrigger where read := valuesInMessages policyBook "update names every met trigger"

/-- What a value has, and when. -/
def updateContents : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the access type changes"], [(["accessType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the access type changes", "a RAT type applies to the access type"], [(["ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "RAT_TY_CH" "repPolicyCtrlReqTriggers"), (notSo "the PDU session is an MA PDU session")], [(["ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), "an IPv4 address is allocated"], [(["ipv4Address"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), "an IPv6 prefix is allocated"], [(["ipv6AddressPrefix"], ""), (["multiIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), (feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is allocated"], [(["addIpv6AddrPrefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), (feature "UnlimitedMultiIpv6Prefix"), "several IPv6 prefixes are allocated"], [(["multiIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), "an IPv4 address is released"], [(["relIpv4Address"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), "an IPv6 prefix is released"], [(["relIpv6AddressPrefix"], ""), (["multiRelIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), (feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is released"], [(["addRelIpv6AddrPrefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_IP_CH" "repPolicyCtrlReqTriggers"), (feature "UnlimitedMultiIpv6Prefix"), "several IPv6 prefixes are released"], [(["multiRelIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_MAC_CH" "repPolicyCtrlReqTriggers"), "a new MAC address of the UE is detected"], [(["ueMac"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_MAC_CH" "repPolicyCtrlReqTriggers"), "a MAC address of the UE is not used any more"], [(["relUeMac"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "REF_QOS_IND_CH" "repPolicyCtrlReqTriggers")], [(["refQosIndication"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_CH_COR" "repPolicyCtrlReqTriggers"), "the SMF has the access network charging identifier"], [(["accNetChIds"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "PS_DA_OFF" "repPolicyCtrlReqTriggers"), (feature "3GPP-PS-Data-Off")], [(["3gppPsDataOffStatus"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "UE_TZ_CH" "repPolicyCtrlReqTriggers")], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SE_AMBR_CH" "repPolicyCtrlReqTriggers")], [(["subsSessAmbr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "VPLMN_QOS_CH" "repPolicyCtrlReqTriggers"), (feature "VPLMN-QoS-Control"), "the VPLMN supports other QoS values"], [(["vplmnQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AUTH_PROF_CH" "repPolicyCtrlReqTriggers"), (feature "DN-Authorization")], [(["authProfIndex"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "DEF_QOS_CH" "repPolicyCtrlReqTriggers")], [(["subsDefQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "APP_STA" "repPolicyCtrlReqTriggers")], [(["appDetectionInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "APP_STO" "repPolicyCtrlReqTriggers")], [(["appDetectionInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "US_RE" "repPolicyCtrlReqTriggers"), (feature "UMC")], [(["accuUsageReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "PRA_CH" "repPolicyCtrlReqTriggers"), (feature "PRA")], [(["repPraInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "RES_MO_RE" "repPolicyCtrlReqTriggers"), "the SMF has the usage that is required of the default QoS flow"], [(["qosFlowUsage"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "QOS_NOTIF" "repPolicyCtrlReqTriggers")], [(["qncReports"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCELL_CH" "repPolicyCtrlReqTriggers"), "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "USER_LOCATION_CH" "repPolicyCtrlReqTriggers"), "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "GROUP_ID_LIST_CHG" "repPolicyCtrlReqTriggers"), (feature "GroupIdListChange")], [(["interGrpIds"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAT_CATEGORY_CHG" "repPolicyCtrlReqTriggers"), (feature "SatBackhaulCategoryChg")], [(["satBackhaulCategory"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "PCF_UE_NOTIF_IND" "repPolicyCtrlReqTriggers"), (feature "AMInfluence"), "the PCF for the UE asks to be notified of PDU sessions"], [(["pcfUeInfo", "callbackUri"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "PCF_UE_NOTIF_IND" "repPolicyCtrlReqTriggers"), (feature "AMInfluence"), "the PCF for the UE asks to be notified of PDU sessions", "its binding was received"], [(["pcfUeInfo", "bindingInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), "the serving network function is known"], [(["servNfId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "PLMN_CH" "repPolicyCtrlReqTriggers")], [(["servingNetwork"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "URSP_ENFORCEMENT_INFO" "repPolicyCtrlReqTriggers"), (feature "URSPEnforcement")], [(["urspEnfInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "URSP_ENFORCEMENT_INFO" "repPolicyCtrlReqTriggers"), (feature "URSPEnforcement"), "the SSC mode was not given before"], [(["sscMode"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "URSP_ENFORCEMENT_INFO" "repPolicyCtrlReqTriggers"), (feature "URSPEnforcement"), "the SMF knows the DNN that the UE asked for, and it is not the selected one", "the DNN that the UE asked for was not given before"], [(["ueReqDnn"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "URSP_ENFORCEMENT_INFO" "repPolicyCtrlReqTriggers"), (feature "URSPEnforcement"), "the SMF knows the PDU session type that the UE asked for, and it is not the selected one", "the PDU session type that the UE asked for was not given before"], [(["ueReqPduSessionType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "BAT_OFFSET_INFO" "repPolicyCtrlReqTriggers"), (feature "EnTSCAC")], [(["batOffsetInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "NWDAF_DATA_CHG" "repPolicyCtrlReqTriggers"), (feature "EneNA")], [(["nwdafDatas"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "NET_SLICE_REPL" "repPolicyCtrlReqTriggers"), (feature "NetSliceRepl"), "the alternative S-NSSAI replaces the initial one"], [(["altSliceInfo"], "")]⟩]
example : contentsExist updateContents = true := by decide +kernel

/-- What the SMF gives with each trigger that it reports, as far as the information is there and the feature for it is in use: the new value of what changed, in the attribute for it. With the trigger for the enforcement of URSP rules, it also gives the SSC mode and, where they differ from the selected ones, the DNN and the PDU session type that the UE asked for, unless it gave them before. (`updateContents`) -/
abbrev updateBringsWhatChanged : Rule (CommonValue "update brings what changed") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn updateContents x).isEmpty
  demands x := hasContents updateContents x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AC_TY_CH\"],\"accessType\":\"3GPP_ACCESS\"}", told := [("the access type changes", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SE_AMBR_CH\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateBringsWhatChanged.watch : Watch updateBringsWhatChanged where read := valuesInMessages policyBook "update brings what changed"

/-- What is not in a value, and when. -/
def returnToTheInitialSliceHasOnlyItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "NetSliceRepl"), (lists "NET_SLICE_REPL" "repPolicyCtrlReqTriggers"), "the PDU session goes back to the initial S-NSSAI"], [(["altSliceInfo"], "")]⟩]
example : contentsExist returnToTheInitialSliceHasOnlyItsTriggerTable = true := by decide +kernel

/-- With NetSliceRepl, when the PDU session goes back from the alternative S-NSSAI to the initial one, the update has the trigger NET_SLICE_REPL without `altSliceInfo`. (`returnToTheInitialSliceHasOnlyItsTriggerTable`) -/
abbrev returnToTheInitialSliceHasOnlyItsTrigger : Rule (CommonValue "return to the initial slice has only its trigger") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn returnToTheInitialSliceHasOnlyItsTriggerTable x).isEmpty
  demands x := lacksContents returnToTheInitialSliceHasOnlyItsTriggerTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"NET_SLICE_REPL\"]}", told := [(feature "NetSliceRepl", true), ("the PDU session goes back to the initial S-NSSAI", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"NET_SLICE_REPL\"],\"altSliceInfo\":{\"sst\":1}}", told := [(feature "NetSliceRepl", true), ("the PDU session goes back to the initial S-NSSAI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnToTheInitialSliceHasOnlyItsTrigger.watch : Watch returnToTheInitialSliceHasOnlyItsTrigger where read := valuesInMessages policyBook "return to the initial slice has only its trigger"

/-- What a value may have, and when. -/
def updateMayBringMoreTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the SMF has the identity of the IPv4 address domain"], [(["ipDomain"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario"], [(["hrsboInd"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "Non3gppDevice"), "the UE gave information on devices behind it that use the PDU session"], [(["n3gDevInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["tracing has to be activated, updated or deactivated"], [(["traceReq"], "")]⟩]
example : contentsExist updateMayBringMoreTable = true := by decide +kernel

/-- What the SMF may give in an update: the identity of the IPv4 address domain in `ipDomain`; with HR-SBO in such a scenario, whether HR-SBO is supported, in `hrsboInd`; with Non3gppDevice, the devices behind the UE that use the PDU session, when the UE told of them, in `n3gDevInfos`; and the parameters of a trace, to start, update or stop it, in `traceReq`. (`updateMayBringMoreTable`) -/
abbrev updateMayBringMore : Rule (CommonValue "update may bring more") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.18"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn updateMayBringMoreTable x).isEmpty
  demands x := hasContents updateMayBringMoreTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ipDomain\":\"d1\"}", told := [("the SMF has the identity of the IPv4 address domain", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayBringMore.watch : Watch updateMayBringMore where read := valuesInMessages policyBook "update may bring more"

/-! ## Answers to an update -/

/-- After a successful update, the PCF answers 200 with the updated policies in a SmPolicyDecision. -/
abbrev successfulUpdateBringsThePolicies : Rule (PolicySent "successful update brings the policies") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && x.is "the PCF updated the policies successfully"
  demands x := x.status == 200 && hasItsBody x
  respected := { sent := policyAnswer .update 200 "{}", told := [("the PCF updated the policies successfully", true)] }
  broken := { sent := policyAnswer .update 204, told := [("the PCF updated the policies successfully", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successfulUpdateBringsThePolicies.watch : Watch successfulUpdateBringsThePolicies where read := policyMessages "successful update brings the policies"

/-- What the PCF may do, and when. -/
def pcfMayUseTheUpdateTable : List CommonDuty := [
  ⟨"selects NWDAF instances from the list as 29.513 says", [["the update gave a new list of NWDAF instances with their analytics in nwdafDatas"]]⟩,
  ⟨"gives, updates or removes the offloading policy for the VPLMN as 29.512 4.2.4.32 says", [[(feature "HR-SBO"), "the PCF received information on the support of HR-SBO"]]⟩]
/-- What the PCF may do with an update: select NWDAF instances from the new list in `nwdafDatas`, as 29.513 says; with HR-SBO and information on its support, give, update or remove an offloading policy for the VPLMN, as 4.2.4.32 says. (`pcfMayUseTheUpdateTable`) -/
abbrev pcfMayUseTheUpdate : Rule (PolicyDeed "pcf may use the update") where
  sources := [⟨"29.512", "4.2.4.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayUseTheUpdateTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "selects NWDAF instances from the list as 29.513 says", told := [("the update gave a new list of NWDAF instances with their analytics in nwdafDatas", true)], done := true }
  broken := { nfType := "PCF", deed := "gives, updates or removes the offloading policy for the VPLMN as 29.512 4.2.4.32 says", told := [(feature "HR-SBO", true), ("the PCF received information on the support of HR-SBO", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayUseTheUpdate.watch : Watch pcfMayUseTheUpdate where read := policyDeeds "pcf may use the update"

/-- What the PCF does, and when. -/
def errorsOfLaterRequestsAreAnsweredTable : List CommonDuty := [
  ⟨"sends an HTTP error response as 29.512 5.7 says", [["an error occurs while the PCF processes the update"], ["an error occurs while the PCF processes the deletion"]]⟩]
/-- When an error occurs while the PCF processes a request to update or to delete the policy association, it sends an error answer as 5.7 says. (`errorsOfLaterRequestsAreAnsweredTable`) -/
abbrev errorsOfLaterRequestsAreAnswered : Rule (PolicyDeed "errors of later requests are answered") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled errorsOfLaterRequestsAreAnsweredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "sends an HTTP error response as 29.512 5.7 says", told := [("an error occurs while the PCF processes the update", true)], done := true }
  broken := { nfType := "PCF", deed := "sends an HTTP error response as 29.512 5.7 says", told := [("an error occurs while the PCF processes the deletion", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorsOfLaterRequestsAreAnswered.watch : Watch errorsOfLaterRequestsAreAnswered where read := policyDeeds "errors of later requests are answered"

/-- With ES3XX, when the PCF finds that an update or a deletion has to go elsewhere, it answers with a redirection, 307 or 308 with a Location header, as 29.500 6.10.9 says. -/
abbrev laterRequestsAreRedirected : Rule (PolicySent "later requests are redirected") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update, .delete] && x.byPcf && x.is (feature "ES3XX") && x.is "the PCF determined that the request has to be redirected"
  demands x := (x.status == 307 || x.status == 308) && (x.header "location").isSome
  respected := { sent := policyAnswer .update 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7/update")], told := [(feature "ES3XX", true), ("the PCF determined that the request has to be redirected", true)] }
  broken := { sent := policyAnswer .delete 204, told := [(feature "ES3XX", true), ("the PCF determined that the request has to be redirected", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRequestsAreRedirected.watch : Watch laterRequestsAreRedirected where read := policyMessages "later requests are redirected"

/-- The PCF may refuse an update: with 400 and ERROR_INITIAL_PARAMETERS when it cannot decide on policies because information is incomplete, wrong or missing; with 400 and ERROR_TRIGGER_EVENT when the information for the trigger does not fit what it had before for the session; with 403 and ERROR_CONFLICTING_REQUEST when PCC rules that it is provisioning already have packet filters that cover those of the request. -/
abbrev updateMayBeRefused : Rule (PolicySent "update may be refused") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && failsOnlyFor x ["ERROR_INITIAL_PARAMETERS", "ERROR_TRIGGER_EVENT", "ERROR_CONFLICTING_REQUEST"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .update 400 "{\"cause\":\"ERROR_INITIAL_PARAMETERS\"}", told := [("the information about the session or the subscriber that the PCF needs is incomplete, wrong or not available", true)] }
  broken := { sent := policyAnswer .update 200 "{}", told := [("the network is already allocating resources with packet filters that cover those of the request of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayBeRefused.watch : Watch updateMayBeRefused where read := policyMessages "update may be refused"

/-- When the PCF does refuse an update for one of these reasons, the answer has the code and the cause of the reason: 400 with ERROR_INITIAL_PARAMETERS or ERROR_TRIGGER_EVENT, 403 with ERROR_CONFLICTING_REQUEST. -/
abbrev refusedUpdateSaysWhy : Rule (PolicySent "refused update says why") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && 400 ≤ x.status && failsOnlyFor x ["ERROR_INITIAL_PARAMETERS", "ERROR_TRIGGER_EVENT", "ERROR_CONFLICTING_REQUEST"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .update 400 "{\"cause\":\"ERROR_TRIGGER_EVENT\"}", told := [("the information given for a trigger does not fit what was given before for the session", true)] }
  broken := { sent := policyAnswer .update 400 "{\"cause\":\"ERROR_CONFLICTING_REQUEST\"}", told := [("the network is already allocating resources with packet filters that cover those of the request of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedUpdateSaysWhy.watch : Watch refusedUpdateSaysWhy where read := policyMessages "refused update says why"

/-- When the PCF does not accept a traffic mapping filter of the update, it refuses the update with 403 and ERROR_TRAFFIC_MAPPING_INFO_REJECTED. -/
abbrev unacceptedFiltersAreRefused : Rule (PolicySent "unaccepted filters are refused") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && failsOnlyFor x ["ERROR_TRAFFIC_MAPPING_INFO_REJECTED"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .update 403 "{\"cause\":\"ERROR_TRAFFIC_MAPPING_INFO_REJECTED\"}", told := [("the PCF does not accept one of the traffic mapping filters", true)] }
  broken := { sent := policyAnswer .update 200 "{}", told := [("the PCF does not accept one of the traffic mapping filters", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unacceptedFiltersAreRefused.watch : Watch unacceptedFiltersAreRefused where read := policyMessages "unaccepted filters are refused"

/-- What the SMF does, and when. -/
def modificationIsRejectedAfterAnErrorTable : List CommonDuty := [
  ⟨"rejects the PDU session modification that led to the update", [["the PCF answered the update with ERROR_INITIAL_PARAMETERS"], ["the PCF answered the update with ERROR_TRIGGER_EVENT"], ["the PCF answered the update with ERROR_CONFLICTING_REQUEST"], ["the PCF answered the update with ERROR_TRAFFIC_MAPPING_INFO_REJECTED"]]⟩]
/-- When the PCF refuses an update with one of these errors, the SMF rejects the modification of the PDU session that led to it. (4.2.4.17 asks for this with ERROR_TRAFFIC_MAPPING_INFO_REJECTED only.) (`modificationIsRejectedAfterAnErrorTable`) -/
abbrev modificationIsRejectedAfterAnError : Rule (PolicyDeed "modification is rejected after an error") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled modificationIsRejectedAfterAnErrorTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the PDU session modification that led to the update", told := [("the PCF answered the update with ERROR_INITIAL_PARAMETERS", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the PDU session modification that led to the update", told := [("the PCF answered the update with ERROR_TRAFFIC_MAPPING_INFO_REJECTED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationIsRejectedAfterAnError.watch : Watch modificationIsRejectedAfterAnError where read := policyDeeds "modification is rejected after an error"

/-- An answer that refuses an update has no operations on PCC rules. -/
abbrev refusalBringsNoPccRules : Rule (PolicySent "refusal brings no pcc rules") where
  sources := [⟨"29.512", "4.2.4.2"⟩, ⟨"29.512", "4.2.4.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && 400 ≤ x.status
  demands x := !x.json.has "pccRules"
  respected := { sent := policyAnswer .update 403 "{\"cause\":\"ERROR_TRAFFIC_MAPPING_INFO_REJECTED\"}" }
  broken := { sent := policyAnswer .update 403 "{\"cause\":\"ERROR_TRAFFIC_MAPPING_INFO_REJECTED\",\"pccRules\":{\"r1\":null}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalBringsNoPccRules.watch : Watch refusalBringsNoPccRules where read := policyMessages "refusal brings no pcc rules"

/-! ## Revalidation -/

/-- What the SMF does, and when. -/
def revalidationComesInTimeTable : List CommonDuty := [
  ⟨"asks the PCF for PCC rules before the revalidation time", [["the revalidation timer is running"]]⟩,
  ⟨"stops the revalidation timer", [["the SMF sent the request for PCC rules because of the revalidation time"]]⟩]
/-- While the revalidation timer runs, the SMF asks for PCC rules before the revalidation time. It stops the timer once it has sent the request. (`revalidationComesInTimeTable`) -/
abbrev revalidationComesInTime : Rule (PolicyDeed "revalidation comes in time") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled revalidationComesInTimeTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the PCF for PCC rules before the revalidation time", told := [("the revalidation timer is running", true)], done := true }
  broken := { nfType := "SMF", deed := "stops the revalidation timer", told := [("the SMF sent the request for PCC rules because of the revalidation time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationComesInTime.watch : Watch revalidationComesInTime where read := policyDeeds "revalidation comes in time"

/-- What a value has, and when. -/
def revalidationHasItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update asks for PCC rules because of the revalidation time"], [(["repPolicyCtrlReqTriggers"], "RE_TIMEOUT")]⟩]
example : contentsExist revalidationHasItsTriggerTable = true := by decide +kernel

/-- The update that the SMF sends because of the revalidation time has RE_TIMEOUT in `repPolicyCtrlReqTriggers`. (`revalidationHasItsTriggerTable`) -/
abbrev revalidationHasItsTrigger : Rule (CommonValue "revalidation has its trigger") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn revalidationHasItsTriggerTable x).isEmpty
  demands x := hasContents revalidationHasItsTriggerTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RE_TIMEOUT\"]}", told := [("the update asks for PCC rules because of the revalidation time", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [("the update asks for PCC rules because of the revalidation time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationHasItsTrigger.watch : Watch revalidationHasItsTrigger where read := valuesInMessages policyBook "revalidation has its trigger"

/-- What a value may have, and when. -/
def answerMayAskForRevalidationTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inUpdateAnswer, "the PCF wants the SMF to ask again for PCC rules"], [(["revalidationTime"], "")]⟩]
example : contentsExist answerMayAskForRevalidationTable = true := by decide +kernel

/-- In its answer to an update, the PCF may ask the SMF to revalidate the PCC rules, with `revalidationTime`. (`answerMayAskForRevalidationTable`) -/
abbrev answerMayAskForRevalidation : Rule (CommonValue "answer may ask for revalidation") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn answerMayAskForRevalidationTable x).isEmpty
  demands x := hasContents answerMayAskForRevalidationTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\"}", told := [(inUpdateAnswer, true), ("the PCF wants the SMF to ask again for PCC rules", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inUpdateAnswer, true), ("the PCF wants the SMF to ask again for PCC rules", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayAskForRevalidation.watch : Watch answerMayAskForRevalidation where read := valuesInMessages policyBook "answer may ask for revalidation"

/-- What the SMF does, and when. -/
def revalidationTimerIsStartedTable : List CommonDuty := [
  ⟨"starts the timer based on the revalidation time", [["the answer to the update has a revalidation time", (provisioned "RE_TIMEOUT")]]⟩,
  ⟨"ignores the revalidation time", [["the answer to the update has a revalidation time", (notSo (provisioned "RE_TIMEOUT"))]]⟩]
/-- When the answer to an update has a revalidation time, and the revalidation is not disabled, the SMF starts the timer from it. When the PCF disabled the revalidation by removing the trigger RE_TIMEOUT, the SMF ignores the time. (`revalidationTimerIsStartedTable`) -/
abbrev revalidationTimerIsStarted : Rule (PolicyDeed "revalidation timer is started") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled revalidationTimerIsStartedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "starts the timer based on the revalidation time", told := [("the answer to the update has a revalidation time", true), (provisioned "RE_TIMEOUT", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores the revalidation time", told := [("the answer to the update has a revalidation time", true), (provisioned "RE_TIMEOUT", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationTimerIsStarted.watch : Watch revalidationTimerIsStarted where read := policyDeeds "revalidation timer is started"

/-- What the SMF does not do, and when. -/
def disabledRevalidationHasNoTimerTable : List CommonDuty := [
  ⟨"starts the timer based on the revalidation time", [[(notSo (provisioned "RE_TIMEOUT"))]]⟩]
/-- When the revalidation is disabled, the SMF does not start the timer. (`disabledRevalidationHasNoTimerTable`) -/
abbrev disabledRevalidationHasNoTimer : Rule (PolicyDeed "disabled revalidation has no timer") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled disabledRevalidationHasNoTimerTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "starts the timer based on the revalidation time", told := [(provisioned "RE_TIMEOUT", false)], done := false }
  broken := { nfType := "SMF", deed := "starts the timer based on the revalidation time", told := [(provisioned "RE_TIMEOUT", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disabledRevalidationHasNoTimer.watch : Watch disabledRevalidationHasNoTimer where read := policyDeeds "disabled revalidation has no timer"

/-- What the PCF may do, and when. -/
def answerMayDisableRevalidationTable : List CommonDuty := [
  ⟨"removes the trigger RE_TIMEOUT in the answer to the update", [[(provisioned "RE_TIMEOUT")]]⟩]
/-- In its answer to an update, the PCF may disable the revalidation by removing the trigger RE_TIMEOUT. (`answerMayDisableRevalidationTable`) -/
abbrev answerMayDisableRevalidation : Rule (PolicyDeed "answer may disable revalidation") where
  sources := [⟨"29.512", "4.2.4.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled answerMayDisableRevalidationTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the trigger RE_TIMEOUT in the answer to the update", told := [(provisioned "RE_TIMEOUT", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the trigger RE_TIMEOUT in the answer to the update", told := [(provisioned "RE_TIMEOUT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayDisableRevalidation.watch : Watch answerMayDisableRevalidation where read := policyDeeds "answer may disable revalidation"

/-! ## Changes of the session AMBR and the default QoS -/

/-- What the SMF does, and when. -/
def changesOfAmbrAndQosAreNotifiedTable : List CommonDuty := [
  ⟨"notifies the PCF of the change as 29.512 4.2.4.2 says", [["the SMF detected that the session AMBR changed"], ["the SMF detected that the default QoS of the subscription changed"], [(feature "VPLMN-QoS-Control"), "the PDU session is home routed", "the SMF detected that the session AMBR supported in the VPLMN changed"], [(feature "VPLMN-QoS-Control"), "the PDU session is home routed", "the SMF detected that the default QoS supported in the VPLMN changed"], [(feature "VPLMN-QoS-Control"), "the UE moved from a VPLMN with QoS limits to the HPLMN or to a VPLMN without them"]]⟩]
/-- The SMF tells the PCF with the procedure of 4.2.4.2 that the session AMBR or the default QoS of the subscription changed; with VPLMN-QoS-Control, in a home routed session, that the ones supported in the VPLMN changed; and that the limits of the VPLMN do not apply any more. (`changesOfAmbrAndQosAreNotifiedTable`) -/
abbrev changesOfAmbrAndQosAreNotified : Rule (PolicyDeed "changes of ambr and qos are notified") where
  sources := [⟨"29.512", "4.2.4.4"⟩, ⟨"29.512", "4.2.4.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled changesOfAmbrAndQosAreNotifiedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the PCF of the change as 29.512 4.2.4.2 says", told := [("the SMF detected that the session AMBR changed", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the PCF of the change as 29.512 4.2.4.2 says", told := [(feature "VPLMN-QoS-Control", true), ("the UE moved from a VPLMN with QoS limits to the HPLMN or to a VPLMN without them", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesOfAmbrAndQosAreNotified.watch : Watch changesOfAmbrAndQosAreNotified where read := policyDeeds "changes of ambr and qos are notified"

/-- What a value has, and when. -/
def changesOfAmbrAndQosHaveTheirAttributesTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports another session AMBR"], [(["subsSessAmbr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports another session AMBR"], [(["repPolicyCtrlReqTriggers"], "SE_AMBR_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports another default QoS of the subscription"], [(["subsDefQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports another default QoS of the subscription"], [(["repPolicyCtrlReqTriggers"], "DEF_QOS_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports another session AMBR of the VPLMN"], [(["vplmnQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports another session AMBR of the VPLMN"], [(["repPolicyCtrlReqTriggers"], "VPLMN_QOS_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports another default QoS of the VPLMN"], [(["vplmnQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports another default QoS of the VPLMN"], [(["repPolicyCtrlReqTriggers"], "VPLMN_QOS_CH")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports that the QoS limits of the VPLMN do not apply any more"], [(["vplmnQosNotApp"], "true")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "VPLMN-QoS-Control"), "the update reports that the QoS limits of the VPLMN do not apply any more"], [(["repPolicyCtrlReqTriggers"], "VPLMN_QOS_CH")]⟩]
example : contentsExist changesOfAmbrAndQosHaveTheirAttributesTable = true := by decide +kernel

/-- How the update reports these changes: the session AMBR in `subsSessAmbr` with SE_AMBR_CH; the default QoS of the subscription in `subsDefQos` with DEF_QOS_CH; with VPLMN-QoS-Control, the values of the VPLMN in `vplmnQos` with VPLMN_QOS_CH, and the end of its limits by `vplmnQosNotApp` with true and the same trigger. (`changesOfAmbrAndQosHaveTheirAttributesTable`) -/
abbrev changesOfAmbrAndQosHaveTheirAttributes : Rule (CommonValue "changes of ambr and qos have their attributes") where
  sources := [⟨"29.512", "4.2.4.4"⟩, ⟨"29.512", "4.2.4.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn changesOfAmbrAndQosHaveTheirAttributesTable x).isEmpty
  demands x := hasContents changesOfAmbrAndQosHaveTheirAttributesTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SE_AMBR_CH\"],\"subsSessAmbr\":{\"uplink\":\"1 Mbps\",\"downlink\":\"1 Mbps\"}}", told := [("the update reports another session AMBR", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"VPLMN_QOS_CH\"],\"vplmnQosNotApp\":false}", told := [(feature "VPLMN-QoS-Control", true), ("the update reports that the QoS limits of the VPLMN do not apply any more", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesOfAmbrAndQosHaveTheirAttributes.watch : Watch changesOfAmbrAndQosHaveTheirAttributes where read := valuesInMessages policyBook "changes of ambr and qos have their attributes"

/-- What the SMF does, and when. -/
def dnAaaAmbrComesFirstTable : List CommonDuty := [
  ⟨"takes the session AMBR of the DN-AAA server over that of the subscription", [[(feature "DN-Authorization"), "the SMF has the session AMBR of the subscription and that of the DN-AAA server"]]⟩]
/-- With DN-Authorization, when the SMF has a session AMBR both from the UDM and from the DN-AAA server, the one of the DN-AAA server comes before changes of the other. (`dnAaaAmbrComesFirstTable`) -/
abbrev dnAaaAmbrComesFirst : Rule (PolicyDeed "dn aaa ambr comes first") where
  sources := [⟨"29.512", "4.2.4.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled dnAaaAmbrComesFirstTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the session AMBR of the DN-AAA server over that of the subscription", told := [(feature "DN-Authorization", true), ("the SMF has the session AMBR of the subscription and that of the DN-AAA server", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the session AMBR of the DN-AAA server over that of the subscription", told := [(feature "DN-Authorization", true), ("the SMF has the session AMBR of the subscription and that of the DN-AAA server", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnAaaAmbrComesFirst.watch : Watch dnAaaAmbrComesFirst where read := policyDeeds "dn aaa ambr comes first"

/-- What the PCF does, and when. -/
def changedAmbrAndQosAreAuthorizedTable : List CommonDuty := [
  ⟨"keeps the authorized session AMBR within that of the VPLMN", [["the PCF received the change of the session AMBR", "the VPLMN has limits for the session AMBR"]]⟩,
  ⟨"provisions the authorized session AMBR in the answer as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [["the PCF received the change of the session AMBR"]]⟩,
  ⟨"authorizes a 5QI and an ARP that the VPLMN supports", [["the PCF received the change of the default QoS", "the VPLMN has limits for the default QoS"]]⟩,
  ⟨"provisions the authorized default QoS in the answer as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [["the PCF received the change of the default QoS"]]⟩]
/-- After the change of the session AMBR, the PCF keeps the authorized one within that of the VPLMN, where this applies, and gives it in its answer as 4.2.6.3.1 and 4.2.6.3.2 say. After the change of the default QoS, it does the same for the authorized default QoS, whose 5QI and ARP are supported by the VPLMN where this applies. (`changedAmbrAndQosAreAuthorizedTable`) -/
abbrev changedAmbrAndQosAreAuthorized : Rule (PolicyDeed "changed ambr and qos are authorized") where
  sources := [⟨"29.512", "4.2.4.4"⟩, ⟨"29.512", "4.2.4.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled changedAmbrAndQosAreAuthorizedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "keeps the authorized session AMBR within that of the VPLMN", told := [("the PCF received the change of the session AMBR", true), ("the VPLMN has limits for the session AMBR", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the authorized default QoS in the answer as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", told := [("the PCF received the change of the default QoS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAmbrAndQosAreAuthorized.watch : Watch changedAmbrAndQosAreAuthorized where read := policyDeeds "changed ambr and qos are authorized"

/-! ## Detected applications -/

/-- What the SMF does, and when. -/
def upfReportsApplicationsTable : List CommonDuty := [
  ⟨"instructs the UPF as 29.244 says to report the start and the stop of the traffic of the application", [[(feature "ADC"), "the SMF received a PCC rule for application detection and control"]]⟩]
/-- With ADC, when the SMF receives a PCC rule for application detection and control, it has the UPF report, as 29.244 says, when the traffic of the application starts and stops, with the identity of the instance and the service data flows when these can be deduced. (`upfReportsApplicationsTable`) -/
abbrev upfReportsApplications : Rule (PolicyDeed "upf reports applications") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled upfReportsApplicationsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "instructs the UPF as 29.244 says to report the start and the stop of the traffic of the application", told := [(feature "ADC", true), ("the SMF received a PCC rule for application detection and control", true)], done := true }
  broken := { nfType := "SMF", deed := "instructs the UPF as 29.244 says to report the start and the stop of the traffic of the application", told := [(feature "ADC", true), ("the SMF received a PCC rule for application detection and control", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReportsApplications.watch : Watch upfReportsApplications where read := policyDeeds "upf reports applications"

/-- What the SMF does, and when. -/
def startAndStopAreReportedTable : List CommonDuty := [
  ⟨"reports the start of the application to the PCF as 29.512 4.2.4.2 says", [["the UPF reported the start of the application", (provisioned "APP_STA"), (notSo "the PCC rule mutes the notifications on the start and stop of the application")]]⟩,
  ⟨"reports the stop of the application to the PCF as 29.512 4.2.4.2 says", [["the UPF reported the stop of the application", "the SMF reported the start of the application to the PCF"]]⟩]
/-- The SMF reports to the PCF that an application started, when the trigger for it is provisioned and the PCC rule does not mute it, even if the traffic is discarded. It reports the stop when it reported the start; also when a packet flow description that detected the traffic was removed or modified, and the UPF reports the stop. (`startAndStopAreReportedTable`) -/
abbrev startAndStopAreReported : Rule (PolicyDeed "start and stop are reported") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled startAndStopAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the start of the application to the PCF as 29.512 4.2.4.2 says", told := [("the UPF reported the start of the application", true), (provisioned "APP_STA", true), ("the PCC rule mutes the notifications on the start and stop of the application", false)], done := true }
  broken := { nfType := "SMF", deed := "reports the stop of the application to the PCF as 29.512 4.2.4.2 says", told := [("the UPF reported the stop of the application", true), ("the SMF reported the start of the application to the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startAndStopAreReported.watch : Watch startAndStopAreReported where read := policyDeeds "start and stop are reported"

/-- What the SMF does not do, and when. -/
def mutedStartIsNotReportedTable : List CommonDuty := [
  ⟨"reports the start of the application to the PCF as 29.512 4.2.4.2 says", [["the PCC rule mutes the notifications on the start and stop of the application"], [(notSo (provisioned "APP_STA"))]]⟩]
/-- The SMF does not report the start of an application when the PCC rule mutes this, nor when the trigger for it is not provisioned. (`mutedStartIsNotReportedTable`) -/
abbrev mutedStartIsNotReported : Rule (PolicyDeed "muted start is not reported") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled mutedStartIsNotReportedTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the start of the application to the PCF as 29.512 4.2.4.2 says", told := [("the PCC rule mutes the notifications on the start and stop of the application", true)], done := false }
  broken := { nfType := "SMF", deed := "reports the start of the application to the PCF as 29.512 4.2.4.2 says", told := [(provisioned "APP_STA", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutedStartIsNotReported.watch : Watch mutedStartIsNotReported where read := policyDeeds "muted start is not reported"

/-- What a value has, and when. -/
def detectionReportHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports the start of an application"], [(["appDetectionInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the start of an application"], [(["repPolicyCtrlReqTriggers"], "APP_STA")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the stop of an application"], [(["appDetectionInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update reports the stop of an application"], [(["repPolicyCtrlReqTriggers"], "APP_STO")]⟩, ⟨"AppDetectionInfo", [], [(["appId"], "")]⟩,
  ⟨"AppDetectionInfo", ["it reports the stop of an application", "the instance was given with the start of the application"], [(["instanceId"], "")]⟩,
  ⟨"AppDetectionInfo", [(has "sdfDescriptions")], [(["sdfDescriptions", "flowDescription"], "")]⟩, ⟨"AppDetectionInfo", [(has "sdfDescriptions")], [(["sdfDescriptions", "flowDirection"], "")]⟩]
example : contentsExist detectionReportHasItsContentTable = true := by decide +kernel

/-- The report of a start or stop has `appDetectionInfos` with APP_STA or APP_STO. Each AppDetectionInfo has the application in `appId`; for a stop also the `instanceId` if it was given with the start; a flow in `sdfDescriptions` has `flowDescription` and `flowDirection`. (`detectionReportHasItsContentTable`) -/
abbrev detectionReportHasItsContent : Rule (CommonValue "detection report has its content") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn detectionReportHasItsContentTable x).isEmpty
  demands x := hasContents detectionReportHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"APP_STA\"],\"appDetectionInfos\":[{\"appId\":\"a1\"}]}", told := [("the update reports the start of an application", true)] }
  broken := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\"}", told := [("it reports the stop of an application", true), ("the instance was given with the start of the application", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionReportHasItsContent.watch : Watch detectionReportHasItsContent where read := valuesInMessages policyBook "detection report has its content"

/-- What a value may have, and when. -/
def startMayComeWithItsFlowsTable : List PolicyContent := [
  ⟨"AppDetectionInfo", ["it reports the start of an application", "the SMF received the service data flows of the application"], [(["sdfDescriptions"], "")]⟩,
  ⟨"AppDetectionInfo", ["it reports the start of an application", "the SMF received the service data flows of the application"], [(["instanceId"], "")]⟩]
example : contentsExist startMayComeWithItsFlowsTable = true := by decide +kernel

/-- With the start of an application, the SMF may give the service data flows, when they can be deduced and it received them, in `sdfDescriptions`, and the instance allocated for them in `instanceId`. (`startMayComeWithItsFlowsTable`) -/
abbrev startMayComeWithItsFlows : Rule (CommonValue "start may come with its flows") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn startMayComeWithItsFlowsTable x).isEmpty
  demands x := hasContents startMayComeWithItsFlowsTable x
  respected := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\",\"instanceId\":\"i1\",\"sdfDescriptions\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"flowDirection\":\"DOWNLINK\"}]}", told := [("it reports the start of an application", true), ("the SMF received the service data flows of the application", true)] }
  broken := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"a1\"}", told := [("it reports the start of an application", true), ("the SMF received the service data flows of the application", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startMayComeWithItsFlows.watch : Watch startMayComeWithItsFlows where read := valuesInMessages policyBook "start may come with its flows"

/-- What the PCF may do, and when. -/
def pcfMayDecideOnApplicationsTable : List CommonDuty := [
  ⟨"makes policy decisions and sends the updated PCC rules to the SMF", [["the SMF reported the start or the stop of an application"]]⟩]
/-- From the report on an application, the PCF may make policy decisions and send updated PCC rules to the SMF. (`pcfMayDecideOnApplicationsTable`) -/
abbrev pcfMayDecideOnApplications : Rule (PolicyDeed "pcf may decide on applications") where
  sources := [⟨"29.512", "4.2.4.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayDecideOnApplicationsTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes policy decisions and sends the updated PCC rules to the SMF", told := [("the SMF reported the start or the stop of an application", true)], done := true }
  broken := { nfType := "PCF", deed := "makes policy decisions and sends the updated PCC rules to the SMF", told := [("the SMF reported the start or the stop of an application", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayDecideOnApplications.watch : Watch pcfMayDecideOnApplications where read := policyDeeds "pcf may decide on applications"

/-! ## QoS flows that end -/

/-- What the SMF does, and when. -/
def lostQosFlowIsReportedTable : List CommonDuty := [
  ⟨"removes the PCC rules concerned", [["a dedicated QoS flow could not be activated"], ["a dedicated QoS flow was terminated"], ["the RAN asked the SMF to deactivate the QoS flow"], ["the SMF removed or deactivated PCC rules without a request of the PCF"]]⟩,
  ⟨"sends the PCF an update that reports the PCC rules concerned", [["a dedicated QoS flow could not be activated"], ["a dedicated QoS flow was terminated"], ["the RAN asked the SMF to deactivate the QoS flow"], ["the SMF removed or deactivated PCC rules without a request of the PCF"]]⟩]
/-- When a dedicated QoS flow could not be activated or ended, because the RAN asked for its deactivation or the SMF removed PCC rules without the PCF, the SMF removes the PCC rules concerned and sends an update to the PCF. (`lostQosFlowIsReportedTable`) -/
abbrev lostQosFlowIsReported : Rule (PolicyDeed "lost qos flow is reported") where
  sources := [⟨"29.512", "4.2.4.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled lostQosFlowIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "removes the PCC rules concerned", told := [("a dedicated QoS flow could not be activated", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF an update that reports the PCC rules concerned", told := [("the SMF removed or deactivated PCC rules without a request of the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostQosFlowIsReported.watch : Watch lostQosFlowIsReported where read := policyDeeds "lost qos flow is reported"

/-- What a value has, and when. -/
def lostQosFlowHasItsReportTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["it reports PCC rules whose dedicated QoS flow could not be activated or ended"], [(["ruleReports"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose dedicated QoS flow could not be activated or ended"], [(["pccRuleIds"], "")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose dedicated QoS flow could not be activated or ended"], [(["ruleStatus"], "INACTIVE")]⟩,
  ⟨"RuleReport", ["it reports PCC rules whose dedicated QoS flow could not be activated or ended"], [(["failureCode"], "RES_ALLO_FAIL")]⟩]
example : contentsExist lostQosFlowHasItsReportTable = true := by decide +kernel

/-- The update on a dedicated QoS flow that could not be activated or ended has `ruleReports`, with the PCC rules concerned in `pccRuleIds`, INACTIVE as `ruleStatus` and RES_ALLO_FAIL as `failureCode`. (`lostQosFlowHasItsReportTable`) -/
abbrev lostQosFlowHasItsReport : Rule (CommonValue "lost qos flow has its report") where
  sources := [⟨"29.512", "4.2.4.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn lostQosFlowHasItsReportTable x).isEmpty
  demands x := hasContents lostQosFlowHasItsReportTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("it reports PCC rules whose dedicated QoS flow could not be activated or ended", true)] }
  broken := { type := "RuleReport", value := readJson "{\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}", told := [("it reports PCC rules whose dedicated QoS flow could not be activated or ended", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostQosFlowHasItsReport.watch : Watch lostQosFlowHasItsReport where read := valuesInMessages policyBook "lost qos flow has its report"

/-- What a value has, and when. -/
def availableAccessInformation : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that failed or can no longer be enforced", "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that failed or can no longer be enforced", "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), "it reports PCC rules that failed or can no longer be enforced", "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), (feature "UeSatUeComm"), "it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "RAN-NAS-Cause"), (feature "UeSatUeComm"), "it reports PCC rules that failed or can no longer be enforced", "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩]
example : contentsExist availableAccessInformation = true := by decide +kernel

/-- With RAN-NAS-Cause, what the SMF has of access network information goes with its reports: when a QoS flow ends, and when PCC rules were removed or failed. It gives the location, its time and the time zone; and, except on the end of a QoS flow, with UeSatUeComm the serving satellite. (`availableAccessInformation`) -/
abbrev availableAccessInformationIsGiven : Rule (CommonValue "available access information is given") where
  sources := [⟨"29.512", "4.2.4.7"⟩, ⟨"29.512", "4.2.4.12"⟩, ⟨"29.512", "4.2.4.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn availableAccessInformation x).isEmpty
  demands x := hasContents availableAccessInformation x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}],\"ueTimeZone\":\"+01:00\"}", told := [(feature "RAN-NAS-Cause", true), ("it reports PCC rules whose dedicated QoS flow could not be activated or ended", true), ("the SMF has the time zone of the UE", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_RELEASE\"],\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}]}", told := [(feature "RAN-NAS-Cause", true), ("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true), ("the SMF has the time zone of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableAccessInformationIsGiven.watch : Watch availableAccessInformationIsGiven where read := valuesInMessages policyBook "available access information is given"

/-- What a value has, and when. -/
def releaseCausesArePassedOnTable : List PolicyContent := [
  ⟨"RuleReport", [(feature "RAN-NAS-Cause"), "it reports PCC rules whose dedicated QoS flow could not be activated or ended", "the access network gave causes of the release"], [(["ranNasRelCauses"], "")]⟩,
  ⟨"RuleReport", [(feature "RAN-NAS-Cause"), "it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", "the access network gave causes of the release"], [(["ranNasRelCauses"], "")]⟩,
  ⟨"RuleReport", [(feature "RAN-NAS-Cause"), "it reports PCC rules that failed or can no longer be enforced", "the access network gave causes of the release"], [(["ranNasRelCauses"], "")]⟩]
example : contentsExist releaseCausesArePassedOnTable = true := by decide +kernel

/-- With RAN-NAS-Cause, the causes of the RAN or NAS that the access network gave are passed on in `ranNasRelCauses`: of the RuleReport when a QoS flow ends or PCC rules were removed or failed. (`releaseCausesArePassedOnTable`) -/
abbrev releaseCausesArePassedOn : Rule (CommonValue "release causes are passed on") where
  sources := [⟨"29.512", "4.2.4.7"⟩, ⟨"29.512", "4.2.4.12"⟩, ⟨"29.512", "4.2.4.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn releaseCausesArePassedOnTable x).isEmpty
  demands x := hasContents releaseCausesArePassedOnTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"ranNasRelCauses\":[{\"ngApCause\":{\"group\":1,\"value\":2}}]}", told := [(feature "RAN-NAS-Cause", true), ("it reports PCC rules that were removed on request of the PCF with a notification of the release of resources", true), ("the access network gave causes of the release", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\"}", told := [(feature "RAN-NAS-Cause", true), ("it reports PCC rules that failed or can no longer be enforced", true), ("the access network gave causes of the release", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCausesArePassedOn.watch : Watch releaseCausesArePassedOn where read := valuesInMessages policyBook "release causes are passed on"

/-! ## 3GPP PS Data Off -/

/-- What the SMF does, and when. -/
def dataOffIsReportedToThePcfTable : List CommonDuty := [
  ⟨"sends the PCF an update with the new status of 3GPP PS Data Off", [["the SMF was informed that the 3GPP PS Data Off status of the UE changed"]]⟩]
/-- When the SMF learns that the status of 3GPP PS Data Off of the UE changed, it sends an update to the PCF. (`dataOffIsReportedToThePcfTable`) -/
abbrev dataOffIsReportedToThePcf : Rule (PolicyDeed "data off is reported to the pcf") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled dataOffIsReportedToThePcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF an update with the new status of 3GPP PS Data Off", told := [("the SMF was informed that the 3GPP PS Data Off status of the UE changed", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF an update with the new status of 3GPP PS Data Off", told := [("the SMF was informed that the 3GPP PS Data Off status of the UE changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffIsReportedToThePcf.watch : Watch dataOffIsReportedToThePcf where read := policyDeeds "data off is reported to the pcf"

/-- What the sender passes on when it knows it, and where. -/
def dataOffHasItsStatusTable : List PolicyGift := [
  ⟨"SmPolicyUpdateContextData", [(lists "PS_DA_OFF" "repPolicyCtrlReqTriggers")], "the 3GPP PS Data Off status that the UE gave", [["3gppPsDataOffStatus"]]⟩]
example : giftsExist dataOffHasItsStatusTable = true := by decide +kernel

/-- The update on 3GPP PS Data Off has the status that the UE gave in `3gppPsDataOffStatus`. (`dataOffHasItsStatusTable`) -/
abbrev dataOffHasItsStatus : Rule (CommonValue "data off has its status") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn dataOffHasItsStatusTable x).isEmpty
  demands x := passesOn dataOffHasItsStatusTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PS_DA_OFF\"],\"3gppPsDataOffStatus\":true}", known := [("the 3GPP PS Data Off status that the UE gave", "true")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PS_DA_OFF\"],\"3gppPsDataOffStatus\":false}", known := [("the 3GPP PS Data Off status that the UE gave", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffHasItsStatus.watch : Watch dataOffHasItsStatus where read := valuesInMessages policyBook "data off has its status"

/-- What a value has, and when. -/
def changedDataOffHasItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update reports another 3GPP PS Data Off status"], [(["repPolicyCtrlReqTriggers"], "PS_DA_OFF")]⟩]
example : contentsExist changedDataOffHasItsTriggerTable = true := by decide +kernel

/-- The update on a changed status of 3GPP PS Data Off has the trigger PS_DA_OFF. (`changedDataOffHasItsTriggerTable`) -/
abbrev changedDataOffHasItsTrigger : Rule (CommonValue "changed data off has its trigger") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn changedDataOffHasItsTriggerTable x).isEmpty
  demands x := hasContents changedDataOffHasItsTriggerTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PS_DA_OFF\"],\"3gppPsDataOffStatus\":true}", told := [("the update reports another 3GPP PS Data Off status", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AC_TY_CH\"],\"3gppPsDataOffStatus\":true}", told := [("the update reports another 3GPP PS Data Off status", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedDataOffHasItsTrigger.watch : Watch changedDataOffHasItsTrigger where read := valuesInMessages policyBook "changed data off has its trigger"

/-- What the PCF does, and when. -/
def pcfDeterminesWhetherDataOffIsActiveTable : List CommonDuty := [
  ⟨"determines whether the handling of 3GPP PS Data Off becomes active or inactive", [["the PCF received an update with PS_DA_OFF"], ["the PCF received an update with AC_TY_CH"]]⟩,
  ⟨"handles 3GPP PS Data Off as active", [["the latest 3gppPsDataOffStatus that the PCF received is true", (notSo "the PDU session is an MA PDU session"), "accessType is 3GPP_ACCESS"], ["the latest 3gppPsDataOffStatus that the PCF received is true", "the PDU session is an MA PDU session", "accessType is 3GPP_ACCESS", (notSo "relAccessInfo has 3GPP_ACCESS")], ["the latest 3gppPsDataOffStatus that the PCF received is true", "the PDU session is an MA PDU session", "addAccessInfo has 3GPP_ACCESS", (notSo "relAccessInfo has 3GPP_ACCESS")]]⟩]
/-- On an update with PS_DA_OFF or AC_TY_CH, the PCF determines whether its handling of 3GPP PS Data Off becomes active or inactive. It is active when the latest status is true and the UE uses 3GPP access: for a session that is not MA PDU, when `accessType` says so; for an MA PDU session, when `accessType` or `addAccessInfo` does and `relAccessInfo` does not. (`pcfDeterminesWhetherDataOffIsActiveTable`) -/
abbrev pcfDeterminesWhetherDataOffIsActive : Rule (PolicyDeed "pcf determines whether data off is active") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfDeterminesWhetherDataOffIsActiveTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether the handling of 3GPP PS Data Off becomes active or inactive", told := [("the PCF received an update with PS_DA_OFF", true)], done := true }
  broken := { nfType := "PCF", deed := "handles 3GPP PS Data Off as active", told := [("the latest 3gppPsDataOffStatus that the PCF received is true", true), ("the PDU session is an MA PDU session", true), ("addAccessInfo has 3GPP_ACCESS", true), ("relAccessInfo has 3GPP_ACCESS", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfDeterminesWhetherDataOffIsActive.watch : Watch pcfDeterminesWhetherDataOffIsActive where read := policyDeeds "pcf determines whether data off is active"

/-- What the PCF does not do, and when. -/
def dataOffIsActiveOnlyThenTable : List CommonDuty := [
  ⟨"handles 3GPP PS Data Off as active", [[(notSo "the latest 3gppPsDataOffStatus that the PCF received is true")], [(notSo "the PDU session is an MA PDU session"), (notSo "accessType is 3GPP_ACCESS")], ["the PDU session is an MA PDU session", (notSo "accessType is 3GPP_ACCESS"), (notSo "addAccessInfo has 3GPP_ACCESS")], ["the PDU session is an MA PDU session", "relAccessInfo has 3GPP_ACCESS"]]⟩]
/-- The handling of 3GPP PS Data Off is not active when the latest status is not true or the UE does not use 3GPP access. (`dataOffIsActiveOnlyThenTable`) -/
abbrev dataOffIsActiveOnlyThen : Rule (PolicyDeed "data off is active only then") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataOffIsActiveOnlyThenTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "handles 3GPP PS Data Off as active", told := [("the latest 3gppPsDataOffStatus that the PCF received is true", false)], done := false }
  broken := { nfType := "PCF", deed := "handles 3GPP PS Data Off as active", told := [("the PDU session is an MA PDU session", true), ("relAccessInfo has 3GPP_ACCESS", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffIsActiveOnlyThen.watch : Watch dataOffIsActiveOnlyThen where read := policyDeeds "data off is active only then"

/-- What the PCF does, and when. -/
def onlyExemptServicesStayTable : List CommonDuty := [
  ⟨"has only packets of exempt services forwarded over 3GPP access", [["the PCF determined that the handling of 3GPP PS Data Off becomes active"]]⟩,
  ⟨"has the other downlink packets discarded by modifying, removing or deactivating their PCC rules", [["the PCF determined that the handling of 3GPP PS Data Off becomes active", (notSo "the PDU session is an MA PDU session")], ["the PCF determined that the handling of 3GPP PS Data Off becomes active", "the PDU session is an MA PDU session", (notSo "non-3GPP access is available")]]⟩,
  ⟨"has the other downlink packets forwarded only over non-3GPP access", [["the PCF determined that the handling of 3GPP PS Data Off becomes active", "the PDU session is an MA PDU session", "non-3GPP access is available", "the policy for ATSSS control ensures it"]]⟩]
/-- When the handling of 3GPP PS Data Off becomes active, the PCF has the SMF forward only packets of exempt services over 3GPP access. The other downlink packets are discarded, by changed, removed or deactivated PCC rules; in an MA PDU session with non-3GPP access, they go over this access only, if the ATSSS policy of 4.2.6.2.17 ensures it. (`onlyExemptServicesStayTable`) -/
abbrev onlyExemptServicesStay : Rule (PolicyDeed "only exempt services stay") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled onlyExemptServicesStayTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has only packets of exempt services forwarded over 3GPP access", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes active", true)], done := true }
  broken := { nfType := "PCF", deed := "has the other downlink packets forwarded only over non-3GPP access", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes active", true), ("the PDU session is an MA PDU session", true), ("non-3GPP access is available", true), ("the policy for ATSSS control ensures it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyExemptServicesStay.watch : Watch onlyExemptServicesStay where read := policyDeeds "only exempt services stay"

/-- What the PCF may do, and when. -/
def uplinkMayFollowTheDownlinkTable : List CommonDuty := [
  ⟨"has the other uplink packets discarded by modifying, removing or deactivating their PCC rules", [["the PCF determined that the handling of 3GPP PS Data Off becomes active", (notSo "the PDU session is an MA PDU session")], ["the PCF determined that the handling of 3GPP PS Data Off becomes active", "the PDU session is an MA PDU session", (notSo "non-3GPP access is available")]]⟩,
  ⟨"has the other uplink packets forwarded only over non-3GPP access", [["the PCF determined that the handling of 3GPP PS Data Off becomes active", "the PDU session is an MA PDU session", "non-3GPP access is available", "the policy for ATSSS control ensures it"]]⟩]
/-- The PCF may treat the other uplink packets in the same way. (`uplinkMayFollowTheDownlinkTable`) -/
abbrev uplinkMayFollowTheDownlink : Rule (PolicyDeed "uplink may follow the downlink") where
  sources := [⟨"29.512", "4.2.4.8"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled uplinkMayFollowTheDownlinkTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has the other uplink packets discarded by modifying, removing or deactivating their PCC rules", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes active", true), ("the PDU session is an MA PDU session", false)], done := true }
  broken := { nfType := "PCF", deed := "has the other uplink packets forwarded only over non-3GPP access", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes active", true), ("the PDU session is an MA PDU session", true), ("non-3GPP access is available", true), ("the policy for ATSSS control ensures it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkMayFollowTheDownlink.watch : Watch uplinkMayFollowTheDownlink where read := policyDeeds "uplink may follow the downlink"

end FiveG.SmPolicy
