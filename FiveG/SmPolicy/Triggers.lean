import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared

/-! The policy control request triggers: which the PCF provisions, when the SMF reports one, and what it gives with it (29.512 4.1.5, 5.6.3.6). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- A policy control request trigger. `always`: the SMF reports it without being asked. `features`: it needs one of these, if there are any. `events`: the cases in which it is met. `clause`: the clause of 29.512 that says how it is reported, if 5.6.3.6 leaves this to another one.
From: 29.512 5.6.3.6 -/
structure PolicyTrigger where
  name : String
  always : Bool
  features : List String
  events : List (List String)
  clause : String
def policyTriggers : List PolicyTrigger := [
  ⟨"PLMN_CH", false, [], [["the serving network changes"]], ""⟩,
  ⟨"RES_MO_RE", true, [], [["the UE asks for a modification of resources"]], "4.2.4.17"⟩,
  ⟨"AC_TY_CH", false, [], [["the access type changes"], [(feature "ATSSS"), "an access is added to the MA PDU session or released from it"]], ""⟩,
  ⟨"UE_IP_CH", true, [], [["an IPv4 address or an IPv6 prefix is allocated or released"]], ""⟩,
  ⟨"UE_MAC_CH", false, [], [["a new MAC address of the UE is detected, or one is not used any more"]], ""⟩,
  ⟨"AN_CH_COR", false, [], [["PCC rules were provisioned as 4.2.6.5.1 says"]], "4.2.4.13"⟩,
  ⟨"US_RE", false, ["UMC"], [["the UPF reports usage"]], "4.2.4.10"⟩,
  ⟨"APP_STA", false, ["ADC"], [["the UPF reports the start of an application"]], "4.2.4.6"⟩,
  ⟨"APP_STO", false, ["ADC"], [["the UPF reports the stop of an application"]], "4.2.4.6"⟩,
  ⟨"AN_INFO", false, ["NetLoc"], [["the access network reports access network information"]], "4.2.4.9"⟩,
  ⟨"CM_SES_FAIL", false, [], [["the CHF reports a transient or permanent failure"]], ""⟩,
  ⟨"PS_DA_OFF", true, ["3GPP-PS-Data-Off"], [["the UE changes its status of 3GPP PS Data Off"]], "4.2.4.8"⟩,
  ⟨"DEF_QOS_CH", true, [], [["the subscribed default QoS changes"]], ""⟩,
  ⟨"SE_AMBR_CH", true, [], [["the session AMBR changes"]], ""⟩,
  ⟨"QOS_NOTIF", false, [], [["the access network tells that QoS targets cannot be guaranteed, or can again"]], "4.2.4.20"⟩,
  ⟨"NO_CREDIT", false, [], [["there is no credit for PCC rules any more"]], ""⟩,
  ⟨"REALLO_OF_CREDIT", false, ["ReallocationOfCredit"], [["there is credit for PCC rules again"]], ""⟩,
  ⟨"PRA_CH", false, ["PRA", "ePRA"], [["the serving node reports the presence in a reporting area"]], "4.2.4.16"⟩,
  ⟨"SAREA_CH", false, [], [["the serving area changes"]], ""⟩,
  ⟨"SCNN_CH", false, [], [["the serving network function changes"]], ""⟩,
  ⟨"RE_TIMEOUT", false, [], [["the PCF gave a revalidation time, and it is about to be reached"]], "4.2.4.3"⟩,
  ⟨"RES_RELEASE", false, ["RAN-NAS-Cause"], [["PCC rules are removed as 4.2.6.5.2 says"]], "4.2.4.12"⟩,
  ⟨"SUCC_RES_ALLO", false, [], [["resources are allocated for PCC rules provisioned as 4.2.6.5.5 says"]], "4.2.4.14"⟩,
  ⟨"RAT_TY_CH", false, [], [["the RAT type changes"]], ""⟩,
  ⟨"REF_QOS_IND_CH", false, [], [["the UE changes its indication of reflective QoS"]], ""⟩,
  ⟨"NUM_OF_PACKET_FILTER", true, [], [["the UE gives its number of supported packet filters after the first change from EPS to 5GS of a PDU session that was set up in EPS and moved with N26"]], ""⟩,
  ⟨"UE_STATUS_RESUME", false, ["PolicyUpdateWhenUESuspends"], [["the UE is not suspended any more"]], ""⟩,
  ⟨"UE_TZ_CH", false, [], [["the time zone of the UE changes"]], ""⟩,
  ⟨"AUTH_PROF_CH", true, ["DN-Authorization"], [["the index of the authorization profile of the DN-AAA server changes"]], ""⟩,
  ⟨"TSN_BRIDGE_INFO", false, ["TimeSensitiveNetworking", "TimeSensitiveCommunication"], [["there is information on a new port of the TSC user plane node"], ["a UMIC or a PMIC is detected"]], ""⟩,
  ⟨"QOS_MONITORING", false, ["QosMonitoring", "EnQoSMon"], [["the UPF reports on QoS monitoring"]], "4.2.4.24"⟩,
  ⟨"SCELL_CH", false, [], [["the serving cell changes"]], ""⟩,
  ⟨"USER_LOCATION_CH", false, ["AggregatedUELocChanges"], [["the serving cell or the serving area changes"]], ""⟩,
  ⟨"EPS_FALLBACK", false, ["EPSFallbackReport"], [["the QoS flow with the 5QI 1 is rejected, and an installed PCC rule asks to report it"]], "B.3.4.6"⟩,
  ⟨"MA_PDU", true, [], [["the UE asks for an MA PDU session, or allows an upgrade to one, with its ATSSS capability, after the first change from EPS to 5GS of a PDU session that was set up in EPS and moved with N26"]], ""⟩,
  ⟨"5G_RG_JOIN", false, ["WWC"], [["the 5G-RG joins an IP multicast group"]], ""⟩,
  ⟨"5G_RG_LEAVE", false, ["WWC"], [["the 5G-RG leaves an IP multicast group"]], ""⟩,
  ⟨"DDN_FAILURE", false, ["DDNEventPolicyControl"], [["a subscription to failures of downlink data notification with traffic descriptors is received"]], ""⟩,
  ⟨"DDN_DELIVERY_STATUS", false, ["DDNEventPolicyControl"], [["a subscription to the delivery status of downlink data with traffic descriptors is received"]], ""⟩,
  ⟨"GROUP_ID_LIST_CHG", true, ["GroupIdListChange"], [["the UDM gives other internal groups of the UE"]], ""⟩,
  ⟨"DDN_FAILURE_CANCELLATION", false, ["DDNEventPolicyControl2"], [["the subscription to failures of downlink data notification is cancelled"]], ""⟩,
  ⟨"DDN_DELIVERY_STATUS_CANCELLATION", false, ["DDNEventPolicyControl2"], [["the subscription to the delivery status of downlink data is cancelled"]], ""⟩,
  ⟨"VPLMN_QOS_CH", true, ["VPLMN-QoS-Control"], [["the VPLMN supports other QoS values"], ["the UE moves from a VPLMN with QoS limits to the HPLMN or to a VPLMN without them"]], ""⟩,
  ⟨"SUCC_QOS_UPDATE", false, ["MPSforDTS"], [["the resources for the invocation or the revocation of MPS for DTS are allocated"]], ""⟩,
  ⟨"SAT_CATEGORY_CHG", false, ["SatBackhaulCategoryChg"], [["the backhaul changes between kinds of satellite backhaul, or between satellite and other backhaul"]], ""⟩,
  ⟨"PCF_UE_NOTIF_IND", true, ["AMInfluence"], [["the PCF for the UE asks to be notified of PDU sessions"], ["the PCF for the UE asks not to be notified any more"], ["the binding of the PCF for the UE changes"]], ""⟩,
  ⟨"NWDAF_DATA_CHG", true, ["EneNA"], [["the NWDAF instances of the PDU session or their analytics change"]], ""⟩,
  ⟨"UE_POL_CONT_IND", true, ["EpsUrsp"], [["a UE policy container comes from the UE in EPC over a PDN connection"], ["the report comes that a UE policy container was not delivered"]], ""⟩,
  ⟨"URSP_ENFORCEMENT_INFO", true, ["URSPEnforcement"], [["the UE reports the enforcement of URSP rules in its modification request"]], ""⟩,
  ⟨"HR_SBO_IND_CHG", true, ["HR-SBO"], [["the support of HR-SBO changes"]], ""⟩,
  ⟨"L4S_SUPP", false, ["L4S"], [["ECN marking for L4S, explicitly asked for in PCC rules, is not available any more, or is again"]], "4.2.6.2.21"⟩,
  ⟨"NET_SLICE_REPL", true, ["NetSliceRepl"], [["the initial S-NSSAI of the PDU session and the alternative one replace each other"]], ""⟩,
  ⟨"BAT_OFFSET_INFO", false, ["EnTSCAC"], [["the offset of the burst arrival time is received, with or without an adjusted periodicity"]], ""⟩,
  ⟨"UE_REACH_STATUS_CH", false, ["UEUnreachable"], [["the AMF tells that the reachability of the UE changed"]], ""⟩,
  ⟨"QOS_MON_CAP_REPO", false, ["QoSMonCapRepo"], [["the network can no longer monitor QoS, or can again"]], "4.2.4.24"⟩,
  ⟨"N3G_DEV_INFO", true, ["Non3gppDevice"], [["the UE gives information on a device behind it"]], ""⟩]
/-- Each trigger of the enumeration has its row, and no other one. -/
example : (let names := policyTriggers.map (·.name); let values := (policyBook.enumerations.filter (·.name == "PolicyControlRequestTrigger")).flatMap fun e => e.values.map (·.1)
  names.all values.contains && values.all names.contains) = true := by decide +kernel
/-- The trigger of this name is met for this deed: an event of its row takes place, the SMF always reports it or the PCF provisioned it, and one of its features is in use. -/
def metTrigger {a : String} (x : PolicyDeed a) : Option PolicyTrigger := policyTriggers.find? fun t => t.name == x.about && t.events.any x.holds && (t.always || x.holds [provisioned t.name]) && (t.features.isEmpty || t.features.any fun f => x.holds [feature f])

/-- When a policy control request trigger is met, the SMF turns to the PCF and reports the trigger. The SMF always watches for some of them; for the others, only the PCF makes it do so, by provisioning them (`policyTriggers`). `about`: the trigger. -/
abbrev metTriggersAreReported : Rule (PolicyDeed "met triggers are reported") where
  sources := [⟨"29.512", "4.1.5"⟩, ⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "reports the trigger to the PCF" && (metTrigger x).isSome
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the trigger to the PCF", about := "PLMN_CH", told := [("the serving network changes", true), (provisioned "PLMN_CH", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the trigger to the PCF", about := "SE_AMBR_CH", told := [("the session AMBR changes", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metTriggersAreReported.watch : Watch metTriggersAreReported where read := policyDeeds "met triggers are reported"

/-- For the triggers whose report another clause describes, the SMF reports as this clause says (`clause` in `policyTriggers`). `about`: the trigger. -/
abbrev triggersFollowTheirClause : Rule (PolicyDeed "triggers follow their clause") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "reports as the clause of the trigger says" && (metTrigger x).any (·.clause != "")
  demands x := x.done && (metTrigger x).any fun t => x.knows "the clause" == [t.clause]
  respected := { nfType := "SMF", deed := "reports as the clause of the trigger says", about := "US_RE", told := [("the UPF reports usage", true), (provisioned "US_RE", true), (feature "UMC", true)], known := [("the clause", "4.2.4.10")], done := true }
  broken := { nfType := "SMF", deed := "reports as the clause of the trigger says", about := "US_RE", told := [("the UPF reports usage", true), (provisioned "US_RE", true), (feature "UMC", true)], known := [("the clause", "4.2.4.6")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersFollowTheirClause.watch : Watch triggersFollowTheirClause where read := policyDeeds "triggers follow their clause"

/-- The PCF may provision, as 4.2.6.4 says, each trigger that the SMF does not always report, in an array of `policyCtrlReqTriggers`. `about`: the trigger. -/
abbrev pcfMayProvisionTriggers : Rule (PolicyDeed "pcf may provision triggers") where
  sources := [⟨"29.512", "4.1.5"⟩, ⟨"29.512", "5.6.3.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "provisions the trigger as 29.512 4.2.6.4 says" && policyTriggers.any fun t => t.name == x.about && !t.always
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the trigger as 29.512 4.2.6.4 says", about := "PLMN_CH", done := true }
  broken := { nfType := "PCF", deed := "provisions the trigger as 29.512 4.2.6.4 says", about := "APP_STA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayProvisionTriggers.watch : Watch pcfMayProvisionTriggers where read := policyDeeds "pcf may provision triggers"

/-! ## What comes with a trigger -/

/-- What the SMF gives with a trigger, in a case or always: an attribute at one of the `places`, each a path of attributes, with this value if one is given. An IPv6 prefix may be in the attribute for one prefix or in the array for several.
From: 29.512 5.6.3.6 -/
structure TriggerContent where
  trigger : String
  case : List String
  places : List (List String × String)
def triggerContents : List TriggerContent := [
  ⟨"PLMN_CH", [], [(["servingNetwork"], "")]⟩, ⟨"AC_TY_CH", ["the access type changes"], [(["accessType"], "")]⟩,
  ⟨"AC_TY_CH", ["the access type changes", "a RAT type applies to the access type"], [(["ratType"], "")]⟩,
  ⟨"AC_TY_CH", [(feature "ATSSS"), "an access is added to the MA PDU session"], [(["addAccessInfo", "accessType"], "")]⟩,
  ⟨"AC_TY_CH", [(feature "ATSSS"), "an access is released from the MA PDU session"], [(["relAccessInfo", "accessType"], "")]⟩,
  ⟨"AC_TY_CH", [(feature "ATSSS"), "an access is added to the MA PDU session", "a RAT type applies to the access type"], [(["addAccessInfo", "ratType"], "")]⟩,
  ⟨"AC_TY_CH", [(feature "ATSSS"), "an access is released from the MA PDU session", "a RAT type applies to the access type"], [(["relAccessInfo", "ratType"], "")]⟩,
  ⟨"UE_IP_CH", ["an IPv4 address is allocated"], [(["ipv4Address"], "")]⟩, ⟨"UE_IP_CH", ["an IPv4 address is released"], [(["relIpv4Address"], "")]⟩,
  ⟨"UE_IP_CH", ["an IPv6 prefix is allocated"], [(["ipv6AddressPrefix"], ""), (["multiIpv6Prefixes"], "")]⟩,
  ⟨"UE_IP_CH", ["an IPv6 prefix is released"], [(["relIpv6AddressPrefix"], ""), (["multiRelIpv6Prefixes"], "")]⟩,
  ⟨"UE_IP_CH", [(feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is allocated"], [(["addIpv6AddrPrefixes"], "")]⟩,
  ⟨"UE_IP_CH", [(feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is released"], [(["addRelIpv6AddrPrefixes"], "")]⟩,
  ⟨"UE_IP_CH", [(feature "UnlimitedMultiIpv6Prefix"), "several IPv6 prefixes are allocated"], [(["multiIpv6Prefixes"], "")]⟩,
  ⟨"UE_IP_CH", [(feature "UnlimitedMultiIpv6Prefix"), "several IPv6 prefixes are released"], [(["multiRelIpv6Prefixes"], "")]⟩,
  ⟨"UE_MAC_CH", ["a new MAC address of the UE is detected"], [(["ueMac"], "")]⟩, ⟨"UE_MAC_CH", ["a MAC address of the UE is not used any more"], [(["relUeMac"], "")]⟩,
  ⟨"CM_SES_FAIL", ["the failure concerns only some PCC rules"], [(["ruleReports", "ruleStatus"], "ACTIVE")]⟩,
  ⟨"CM_SES_FAIL", ["the failure concerns only some PCC rules"], [(["ruleReports", "failureCode"], "")]⟩, ⟨"CM_SES_FAIL", ["the failure concerns the session"], [(["creditManageStatus"], "")]⟩,
  ⟨"DEF_QOS_CH", [], [(["subsDefQos"], "")]⟩, ⟨"SE_AMBR_CH", [], [(["subsSessAmbr"], "")]⟩, ⟨"NO_CREDIT", [], [(["ruleReports", "pccRuleIds"], "")]⟩,
  ⟨"NO_CREDIT", [], [(["ruleReports", "finUnitAct"], "")]⟩, ⟨"REALLO_OF_CREDIT", [], [(["ruleReports", "pccRuleIds"], "")]⟩, ⟨"REALLO_OF_CREDIT", [], [(["ruleReports", "ruleStatus"], "ACTIVE")]⟩,
  ⟨"SAREA_CH", ["the serving area is a tracking area"], [(["userLocationInfo", "eutraLocation"], ""), (["userLocationInfo", "nrLocation"], "")]⟩,
  ⟨"SAREA_CH", [(feature "2G3GIWK"), "the serving area is a routing area", "the access is UTRAN"], [(["userLocationInfo", "utraLocation"], "")]⟩,
  ⟨"SAREA_CH", [(feature "2G3GIWK"), "the serving area is a routing area", "the access is GERAN"], [(["userLocationInfo", "geraLocation"], "")]⟩,
  ⟨"SAREA_CH", ["the location is of non-3GPP access"], [(["userLocationInfo", "n3gaLocation"], "")]⟩, ⟨"SCNN_CH", ["the serving network function is known"], [(["servNfId"], "")]⟩,
  ⟨"SCNN_CH", ["the serving network function is an AMF"], [(["servNfId", "servNfInstId"], "")]⟩, ⟨"SCNN_CH", ["the serving network function is an AMF"], [(["servNfId", "guami"], "")]⟩,
  ⟨"RAT_TY_CH", [], [(["ratType"], ""), (["addAccessInfo", "ratType"], ""), (["relAccessInfo", "ratType"], "")]⟩, ⟨"RAT_TY_CH", [(notSo "the PDU session is an MA PDU session")], [(["ratType"], "")]⟩,
  ⟨"RAT_TY_CH", ["the PDU session is an MA PDU session", (has "ratType")], [(["accessType"], "")]⟩, ⟨"REF_QOS_IND_CH", [], [(["refQosIndication"], "")]⟩,
  ⟨"NUM_OF_PACKET_FILTER", [], [(["numOfPackFilter"], "")]⟩, ⟨"UE_TZ_CH", [], [(["ueTimeZone"], "")]⟩, ⟨"AUTH_PROF_CH", [], [(["authProfIndex"], "")]⟩,
  ⟨"TSN_BRIDGE_INFO", ["there is information on a new port of the TSC user plane node"], [(["tsnBridgeInfo"], "")]⟩, ⟨"TSN_BRIDGE_INFO", ["a UMIC is available"], [(["tsnBridgeManCont"], "")]⟩,
  ⟨"TSN_BRIDGE_INFO", ["a PMIC of the DS-TT is available"], [(["tsnPortManContDstt"], "")]⟩, ⟨"TSN_BRIDGE_INFO", ["a PMIC of the NW-TT is available"], [(["tsnPortManContNwtts"], "")]⟩,
  ⟨"SCELL_CH", ["the access is E-UTRAN"], [(["userLocationInfo", "eutraLocation"], "")]⟩, ⟨"SCELL_CH", ["the access is NR"], [(["userLocationInfo", "nrLocation"], "")]⟩,
  ⟨"SCELL_CH", ["the access is GERAN"], [(["userLocationInfo", "geraLocation"], "")]⟩, ⟨"SCELL_CH", ["the access is UTRAN"], [(["userLocationInfo", "utraLocation"], "")]⟩,
  ⟨"USER_LOCATION_CH", [], [(["userLocationInfo", "eutraLocation"], ""), (["userLocationInfo", "nrLocation"], ""), (["userLocationInfo", "utraLocation"], ""), (["userLocationInfo", "geraLocation"], "")]⟩,
  ⟨"MA_PDU", [], [(["maPduInd"], "")]⟩, ⟨"MA_PDU", [(notSo (feature "EnATSSS_v3"))], [(["atsssCapab"], "")]⟩, ⟨"MA_PDU", [(feature "EnATSSS_v3")], [(["atsssCapabs"], ""), (["atsssCapab"], "")]⟩,
  ⟨"5G_RG_JOIN", [], [(["mulAddrInfos"], "")]⟩, ⟨"5G_RG_LEAVE", [], [(["mulAddrInfos"], "")]⟩, ⟨"DDN_FAILURE", [], [(["trafficDescriptors"], "")]⟩,
  ⟨"DDN_DELIVERY_STATUS", [], [(["trafficDescriptors"], "")]⟩, ⟨"DDN_DELIVERY_STATUS", [], [(["typesOfNotif"], "")]⟩, ⟨"GROUP_ID_LIST_CHG", [], [(["interGrpIds"], "")]⟩,
  ⟨"DDN_FAILURE_CANCELLATION", [], [(["pccRuleId"], "")]⟩, ⟨"DDN_DELIVERY_STATUS_CANCELLATION", [], [(["pccRuleId"], "")]⟩,
  ⟨"VPLMN_QOS_CH", ["the VPLMN supports other QoS values"], [(["vplmnQos"], "")]⟩,
  ⟨"VPLMN_QOS_CH", ["the UE moves from a VPLMN with QoS limits to the HPLMN or to a VPLMN without them"], [(["vplmnQosNotApp"], "true")]⟩, ⟨"SAT_CATEGORY_CHG", [], [(["satBackhaulCategory"], "")]⟩,
  ⟨"PCF_UE_NOTIF_IND", ["the PCF for the UE asks to be notified of PDU sessions"], [(["pcfUeInfo", "callbackUri"], "")]⟩,
  ⟨"PCF_UE_NOTIF_IND", ["the PCF for the UE asks to be notified of PDU sessions", "its binding was received"], [(["pcfUeInfo", "bindingInfo"], "")]⟩,
  ⟨"PCF_UE_NOTIF_IND", ["the PCF for the UE asks not to be notified any more"], [(["pcfUeInfo"], "null")]⟩,
  ⟨"PCF_UE_NOTIF_IND", ["the binding of the PCF for the UE changes"], [(["pcfUeInfo", "bindingInfo"], "")]⟩, ⟨"NWDAF_DATA_CHG", [], [(["nwdafDatas", "nwdafInstanceId"], "")]⟩,
  ⟨"NWDAF_DATA_CHG", [], [(["nwdafDatas", "nwdafEvents"], "")]⟩, ⟨"UE_POL_CONT_IND", ["a UE policy container comes from the UE"], [(["uePolCont"], "")]⟩,
  ⟨"UE_POL_CONT_IND", ["the report comes that a UE policy container was not delivered"], [(["uePolFailReport"], "")]⟩, ⟨"URSP_ENFORCEMENT_INFO", [], [(["urspEnfInfo"], "")]⟩,
  ⟨"URSP_ENFORCEMENT_INFO", ["the SSC mode was not given before"], [(["sscMode"], "")]⟩,
  ⟨"URSP_ENFORCEMENT_INFO", ["the SMF knows the DNN that the UE asked for, and it is not the selected one", "the DNN that the UE asked for was not given before"], [(["ueReqDnn"], "")]⟩,
  ⟨"URSP_ENFORCEMENT_INFO", ["the SMF knows the PDU session type that the UE asked for, and it is not the selected one", "the PDU session type that the UE asked for was not given before"], [(["ueReqPduSessionType"], "")]⟩,
  ⟨"HR_SBO_IND_CHG", ["HR-SBO is supported"], [(["hrsboInd"], "true")]⟩, ⟨"HR_SBO_IND_CHG", ["HR-SBO is not supported"], [(["hrsboInd"], "false")]⟩,
  ⟨"NET_SLICE_REPL", ["the alternative S-NSSAI replaces the initial one"], [(["altSliceInfo"], "")]⟩, ⟨"BAT_OFFSET_INFO", [], [(["batOffsetInfo"], "")]⟩,
  ⟨"UE_REACH_STATUS_CH", [], [(["ueReachStatus"], "")]⟩, ⟨"QOS_MON_CAP_REPO", [], [(["qosMonCapRepos"], "")]⟩, ⟨"N3G_DEV_INFO", [], [(["n3gDevInfos"], "")]⟩]
example : triggerContents.all (fun r => (policyTriggers.map (·.name)).contains r.trigger) = true := by decide +kernel
/-- The contents called for when the update reports these triggers. -/
def contentsFor {a : String} (x : CommonValue a) (triggers : List String) : List TriggerContent := triggerContents.filter fun r => triggers.contains r.trigger && holdsIn x r.case
/-- The contents called for by the triggers that an update reports. -/
def contentsDue {a : String} (x : CommonValue a) : List TriggerContent := contentsFor x ((valuesAlong ["repPolicyCtrlReqTriggers"] x.value).map plainText)
def isAtPlace (j : Json) (place : List String × String) : Bool := (valuesAlong place.1 j).any fun v => place.2 == "" || plainText v == place.2

/-- An update that reports a trigger also has what changed: for each row of `triggerContents` whose trigger it lists and whose case is there, the attribute, with the value of the row if there is one. -/
abbrev triggersComeWithTheirAttributes : Rule (CommonValue "triggers come with their attributes") where
  sources := [⟨"29.512", "4.1.5"⟩, ⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && !(contentsDue x).isEmpty
  demands x := (contentsDue x).all fun r => r.places.any (isAtPlace x.value)
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"],\"servingNetwork\":{\"mcc\":\"262\",\"mnc\":\"01\"}}" }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SE_AMBR_CH\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersComeWithTheirAttributes.watch : Watch triggersComeWithTheirAttributes where read := valuesInMessages policyBook "triggers come with their attributes"

/-- When the SMF reports with UE_REACH_STATUS_CH that the UE is unreachable, it may also give `retryAfter` as the AMF gave it. -/
abbrev unreachableTimeMayComeWithTheStatus : Rule (CommonValue "unreachable time may come with the status") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && holdsIn x [lists "UE_REACH_STATUS_CH" "repPolicyCtrlReqTriggers", gives "UNREACHABLE" "ueReachStatus", "the AMF gave the time for which the UE is unreachable"]
  demands x := x.value.has "retryAfter"
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_REACH_STATUS_CH\"],\"ueReachStatus\":\"UNREACHABLE\",\"retryAfter\":60}", told := [("the AMF gave the time for which the UE is unreachable", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"UE_REACH_STATUS_CH\"],\"ueReachStatus\":\"UNREACHABLE\"}", told := [("the AMF gave the time for which the UE is unreachable", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unreachableTimeMayComeWithTheStatus.watch : Watch unreachableTimeMayComeWithTheStatus where read := valuesInMessages policyBook "unreachable time may come with the status"

/-- With EnSatBackhaulCatChg, the SMF may give a dynamic kind of satellite backhaul in `satBackhaulCategory`: in the request for a policy association, in an update, as with SAT_CATEGORY_CHG, and in a UeCampingRep. -/
abbrev dynamicBackhaulMayBeReported : Rule (CommonValue "dynamic backhaul may be reported") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.3.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.value.has "satBackhaulCategory" && attributeValueFeatures.any (fun (t, n, _, _) => t == x.type && n == "satBackhaulCategory") && x.told.contains (feature "EnSatBackhaulCatChg", true)
  demands x := attributeValueFeatures.any fun (t, n, l, _) => t == x.type && l.contains (x.text n)
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SAT_CATEGORY_CHG\"],\"satBackhaulCategory\":\"DYNAMIC_GEO\"}", told := [(feature "EnSatBackhaulCatChg", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SAT_CATEGORY_CHG\"],\"satBackhaulCategory\":\"GEO\"}", told := [(feature "EnSatBackhaulCatChg", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicBackhaulMayBeReported.watch : Watch dynamicBackhaulMayBeReported where read := valuesInMessages policyBook "dynamic backhaul may be reported"

/-! ## What follows a trigger -/

/-- What the PCF does after UE_STATUS_RESUME. -/
def resumedDuties : List CommonDuty := [
  ⟨"updates the SMF with PCC rules or session rules", [["the SMF reported UE_STATUS_RESUME", "the rules have to be updated"]]⟩]

/-- After the report that the UE is not suspended any more, the PCF updates the SMF with PCC rules or session rules if this is necessary. -/
abbrev resumedUeGetsItsRules : Rule (PolicyDeed "resumed ue gets its rules") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue resumedDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [("the SMF reported UE_STATUS_RESUME", true), ("the rules have to be updated", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the SMF with PCC rules or session rules", told := [("the SMF reported UE_STATUS_RESUME", true), ("the rules have to be updated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumedUeGetsItsRules.watch : Watch resumedUeGetsItsRules where read := policyDeeds "resumed ue gets its rules"

/-- What belongs to the report of presence for PRA_CH. -/
def presenceDuties : List CommonDuty := [
  ⟨"reports the initial presence in the reporting area", [[(provisioned "PRA_CH"), (feature "PRA")], [(provisioned "PRA_CH"), (feature "ePRA")]]⟩]

/-- With PRA_CH and PRA or ePRA, the SMF also reports the status of presence at the time when the reports were asked for. -/
abbrev initialPresenceIsReported : Rule (PolicyDeed "initial presence is reported") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue presenceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the initial presence in the reporting area", told := [(provisioned "PRA_CH", true), (feature "PRA", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the initial presence in the reporting area", told := [(provisioned "PRA_CH", true), (feature "PRA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialPresenceIsReported.watch : Watch initialPresenceIsReported where read := policyDeeds "initial presence is reported"

/-- What the PCF refrains from while the UE is unreachable: before `retryAfter` expired and before the SMF reported that the UE is reachable. -/
def unreachableRestraint : List CommonDuty := [
  ⟨"tries to install PCC rules", [["the SMF reported the UE as unreachable with retryAfter", "retryAfter has not expired", "the SMF has not reported the UE as reachable"]]⟩,
  ⟨"tries to install PCC rules again", [["the SMF reported the UE as unreachable with retryAfter", "retryAfter has not expired", "the SMF has not reported the UE as reachable"]]⟩,
  ⟨"tries to modify PCC rules", [["the SMF reported the UE as unreachable with retryAfter", "retryAfter has not expired", "the SMF has not reported the UE as reachable"]]⟩]

/-- After the report that the UE is unreachable, with a `retryAfter`, the PCF does not try to install, install again or modify PCC rules until this time expired or the SMF reported that the UE is reachable. -/
abbrev pcfWaitsForTheUe : Rule (PolicyDeed "pcf waits for the ue") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue unreachableRestraint
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "tries to install PCC rules", told := [("the SMF reported the UE as unreachable with retryAfter", true), ("retryAfter has not expired", true), ("the SMF has not reported the UE as reachable", true)], done := false }
  broken := { nfType := "PCF", deed := "tries to modify PCC rules", told := [("the SMF reported the UE as unreachable with retryAfter", true), ("retryAfter has not expired", true), ("the SMF has not reported the UE as reachable", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfWaitsForTheUe.watch : Watch pcfWaitsForTheUe where read := policyDeeds "pcf waits for the ue"

/-- What the PCF gives with PRA_CH. -/
def areaDuties : List CommonDuty := [
  ⟨"provisions the presence reporting areas as 29.512 4.2.6.5.6 says", [[(provisioned "PRA_CH"), (feature "PRA")], [(provisioned "PRA_CH"), (feature "ePRA")]]⟩]

/-- When the PCF provisions PRA_CH, with PRA or ePRA, it provisions the SMF with the presence reporting areas as 4.2.6.5.6 says. -/
abbrev areasComeWithTheirTrigger : Rule (PolicyDeed "areas come with their trigger") where
  sources := [⟨"29.512", "5.6.3.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue areaDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the presence reporting areas as 29.512 4.2.6.5.6 says", told := [(provisioned "PRA_CH", true), (feature "PRA", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the presence reporting areas as 29.512 4.2.6.5.6 says", told := [(provisioned "PRA_CH", true), (feature "PRA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areasComeWithTheirTrigger.watch : Watch areasComeWithTheirTrigger where read := policyDeeds "areas come with their trigger"

end FiveG.SmPolicy
