import FiveG.SmPolicy.EnforcementWords

/-! What differs when a residential gateway (5G-RG or FN-RG) is connected over wireline access (29.512 annex C). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Triggers over wireline access -/

/-- The policy control request triggers that are not supported over W-5GAN.
From: 29.512 C.2.1.5 -/
def triggersWithoutWireline : List String := [
  "PLMN_CH", "SAREA_CH", "SCNN_CH", "PRA_CH", "PS_DA_OFF", "QOS_NOTIF", "RES_RELEASE", "UE_STATUS_RESUME", "TSN_BRIDGE_INFO", "QOS_MONITORING", "SCELL_CH", "EPS_FALLBACK", "DDN_FAILURE",
    "DDN_DELIVERY_STATUS", "DDN_FAILURE_CANCELLATION", "DDN_DELIVERY_STATUS_CANCELLATION", "USER_LOCATION_CH", "UE_POL_CONT_IND", "URSP_ENFORCEMENT_INFO", "VPLMN_QOS_CH", "SAT_CATEGORY_CHG",
    "NWDAF_DATA_CHG", "BAT_OFFSET_INFO", "HR_SBO_IND_CHG", "QOS_MON_CAP_REPO"]
/-- The enumeration of 29.512 5.6.3.6 has each of them. -/
example : (policyBook.enumerations.any fun e => e.name == "PolicyControlRequestTrigger" && triggersWithoutWireline.all fun t => e.values.any (·.1 == t)) = true := by decide +kernel
/-- The trigger may not be used for this PDU session over W-5GAN. PS_DA_OFF may be for a 5G-RG in hybrid access. RES_MO_RE is not for an FN-RG. -/
def outOfUse {a : String} (x : CommonValue a) (t : String) : Bool := (triggersWithoutWireline.contains t && !(t == "PS_DA_OFF" && !holdsIn x [notSo "the 5G-RG uses hybrid access"])) || (t == "RES_MO_RE" && holdsIn x ["the gateway is an FN-RG"])

/-- Over W-5GAN, the PCF provisions none of the triggers that are not supported there (`triggersWithoutWireline`), and the SMF reports none of them. PS_DA_OFF is excepted for a 5G-RG in hybrid access; RES_MO_RE is not supported for an FN-RG either. In a PDU session over NG-RAN, all the triggers are supported. -/
abbrev wirelineHasFewerTriggers : Rule (CommonValue "wireline has fewer triggers") where
  sources := [⟨"29.512", "C.2.1.5"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := (x.type == "SmPolicyDecision" && x.value.has "policyCtrlReqTriggers" || x.type == "SmPolicyUpdateContextData" && x.value.has "repPolicyCtrlReqTriggers") && holdsIn x ["the 5G-RG or FN-RG connects over W-5GAN"]
  demands x := (valuesThrough ["policyCtrlReqTriggers"] x.value ++ valuesThrough ["repPolicyCtrlReqTriggers"] x.value).all fun t => !outOfUse x (plainText t)
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"UE_IP_CH\",\"PS_DA_OFF\"]}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true), ("the 5G-RG uses hybrid access", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"]}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true), ("the gateway is an FN-RG", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineHasFewerTriggers.watch : Watch wirelineHasFewerTriggers where read := valuesInMessages policyBook "wireline has fewer triggers"

/-- What a value may have, and when. -/
def dataOffMayComeOverWirelineTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the 5G-RG or FN-RG connects over W-5GAN", "the 5G-RG uses hybrid access"], [(["policyCtrlReqTriggers"], "PS_DA_OFF")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the 5G-RG or FN-RG connects over W-5GAN", "the 5G-RG uses hybrid access"], [(["repPolicyCtrlReqTriggers"], "PS_DA_OFF")]⟩]
example : contentsExist dataOffMayComeOverWirelineTable = true := by decide +kernel

/-- In hybrid access, the trigger PS_DA_OFF may be used for a 5G-RG that connects over W-5GAN. (`dataOffMayComeOverWirelineTable`) -/
abbrev dataOffMayComeOverWireline : Rule (CommonValue "data off may come over wireline") where
  sources := [⟨"29.512", "C.2.1.5"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := !(contentsIn dataOffMayComeOverWirelineTable x).isEmpty
  demands x := hasContents dataOffMayComeOverWirelineTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PS_DA_OFF\"]}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true), ("the 5G-RG uses hybrid access", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true), ("the 5G-RG uses hybrid access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffMayComeOverWireline.watch : Watch dataOffMayComeOverWireline where read := valuesInMessages policyBook "data off may come over wireline"

/-! ## What does not apply over wireline access -/

/-- What is not in a value, and when. -/
def wirelineHasNoLossRateNorNotificationTable : List PolicyContent := [
  ⟨"QosData", ["the PDU session uses wireline access"], [(["maxPacketLossRateUl"], "")]⟩,
  ⟨"QosData", ["the PDU session uses wireline access"], [(["maxPacketLossRateDl"], "")]⟩,
  ⟨"QosData", ["the PDU session uses wireline access"], [(["qnc"], "")]⟩]
example : contentsExist wirelineHasNoLossRateNorNotificationTable = true := by decide +kernel

/-- For the traffic of a PDU session over wireline access, the QoS data has neither maximum packet loss rates nor the notification control. (`wirelineHasNoLossRateNorNotificationTable`) -/
abbrev wirelineHasNoLossRateNorNotification : Rule (CommonValue "wireline has no loss rate nor notification") where
  sources := [⟨"29.512", "C.2.1.4.1"⟩, ⟨"29.512", "C.3.6.0"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn wirelineHasNoLossRateNorNotificationTable x).isEmpty
  demands x := lacksContents wirelineHasNoLossRateNorNotificationTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("the PDU session uses wireline access", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"qnc\":\"x\"}", told := [("the PDU session uses wireline access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineHasNoLossRateNorNotification.watch : Watch wirelineHasNoLossRateNorNotification where read := valuesInMessages policyBook "wireline has no loss rate nor notification"

/-- What the PCF does not do, and when. -/
def wirelineHasNoPriorityServicesTable : List CommonDuty := [
  ⟨"provisions PCC rules for multimedia priority services as 29.512 4.2.6.2.12 says", [["the PDU session uses wireline access"]]⟩,
  ⟨"provisions PCC rules for mission critical services as 29.512 4.2.6.2.19 says", [["the PDU session uses wireline access"]]⟩,
  ⟨"determines the maximum packet loss rates of the service data flow", [["the PDU session uses wireline access"]]⟩,
  ⟨"asks for a notification when the guaranteed bit rate cannot be guaranteed or can be again", [["the PDU session uses wireline access"]]⟩,
  ⟨"applies the roaming functionality to the session policy control", [["the 5G-RG or FN-RG connects over W-5GAN"]]⟩,
  ⟨"requests the report of changes of presence in presence reporting areas", [["the 5G-RG or FN-RG connects over W-5GAN"]]⟩,
  ⟨"asks for the result of the removal of PCC rules", [["the 5G-RG or FN-RG connects over W-5GAN"]]⟩]

/-- For the traffic of a PDU session over wireline access, the PCF provisions no PCC rules for multimedia priority services nor for mission critical services, determines no maximum packet loss rate, and asks for no notification on the guaranteed bit rate. For a session over W-5GAN it applies no roaming, and asks for no report on presence reporting areas nor for the result of the removal of PCC rules. (`wirelineHasNoPriorityServicesTable`) -/
abbrev wirelineHasNoPriorityServices : Rule (PolicyDeed "wireline has no priority services") where
  sources := [⟨"29.512", "C.2.1.2"⟩, ⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.3.1"⟩, ⟨"29.512", "C.3.6.0"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled wirelineHasNoPriorityServicesTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provisions PCC rules for multimedia priority services as 29.512 4.2.6.2.12 says", told := [("the PDU session uses wireline access", true)], done := false }
  broken := { nfType := "PCF", deed := "asks for the result of the removal of PCC rules", told := [("the 5G-RG or FN-RG connects over W-5GAN", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineHasNoPriorityServices.watch : Watch wirelineHasNoPriorityServices where read := policyDeeds "wireline has no priority services"

/-- What is not in a value, and when. -/
def wirelineRequestsLeaveThisOutTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the 5G-RG or FN-RG connects over W-5GAN"], [(["praInfos", "*", "praId"], "")]⟩,
  ⟨"SmPolicyDecision", ["the 5G-RG or FN-RG connects over W-5GAN"], [(["lastReqRuleData", "reqData"], "RES_RELEASE")]⟩,
  ⟨"RuleReport", ["the 5G-RG or FN-RG connects over W-5GAN"], [(["ranNasRelCauses"], "")]⟩,
  ⟨"SmPolicyDeleteData", ["the 5G-RG or FN-RG connects over W-5GAN"], [(["ranNasRelCauses"], "")]⟩]
example : contentsExist wirelineRequestsLeaveThisOutTable = true := by decide +kernel

/-- For a PDU session over W-5GAN, the decision has no presence reporting areas and asks for no result of a removal; what the SMF sends has no cause of the RAN or the NAS. (`wirelineRequestsLeaveThisOutTable`) -/
abbrev wirelineRequestsLeaveThisOut : Rule (CommonValue "wireline requests leave this out") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.3.1"⟩, ⟨"29.512", "C.3.4.1"⟩, ⟨"29.512", "C.3.5.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(contentsIn wirelineRequestsLeaveThisOutTable x).isEmpty
  demands x := lacksContents wirelineRequestsLeaveThisOutTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{\"ranNasRelCauses\":[{\"epsCause\":\"AQ==\"}]}", told := [("the 5G-RG or FN-RG connects over W-5GAN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineRequestsLeaveThisOut.watch : Watch wirelineRequestsLeaveThisOut where read := valuesInMessages policyBook "wireline requests leave this out"

/-- What is not in a value, and when. -/
def gatewaysAreNotOnboardedTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the UE is a residential gateway"], [(["onboardInd"], "true")]⟩,
  ⟨"SmPolicyContextData", ["the UE is a residential gateway"], [(["pvsInfo"], "")]⟩]
example : contentsExist gatewaysAreNotOnboardedTable = true := by decide +kernel

/-- The onboarding of 23.501 5.30.2.10 is not for a residential gateway: the request that creates the policy association has neither `onboardInd` true nor `pvsInfo`. (`gatewaysAreNotOnboardedTable`) -/
abbrev gatewaysAreNotOnboarded : Rule (CommonValue "gateways are not onboarded") where
  sources := [⟨"29.512", "C.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn gatewaysAreNotOnboardedTable x).isEmpty
  demands x := lacksContents gatewaysAreNotOnboardedTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the UE is a residential gateway", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"pvsInfo\":\"x\"}", told := [("the UE is a residential gateway", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaysAreNotOnboarded.watch : Watch gatewaysAreNotOnboarded where read := valuesInMessages policyBook "gateways are not onboarded"

/-- What the SMF or the PCF does not do, and when. -/
def gatewaysSteerOnlyInHybridAccessTable : List CommonDuty := [
  ⟨"applies the access traffic steering, switching and splitting of 29.512 4.2.2.17", [["the UE is a residential gateway", (notSo "the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN"), (notSo "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN")]]⟩,
  ⟨"applies the access traffic steering, switching and splitting of 29.512 4.2.3.21", [["the UE is a residential gateway", (notSo "the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN"), (notSo "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN")]]⟩,
  ⟨"applies the access traffic steering, switching and splitting of 29.512 4.2.4.25", [["the UE is a residential gateway", (notSo "the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN"), (notSo "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN")]]⟩]

/-- For a residential gateway, the steering of traffic over several accesses applies only when a 5G-RG has hybrid access with an MA PDU session over W-5GAN and NG-RAN, or over W-5GAN and E-UTRAN in EPC. (`gatewaysSteerOnlyInHybridAccessTable`) -/
abbrev gatewaysSteerOnlyInHybridAccess : Rule (PolicyDeed "gateways steer only in hybrid access") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.3.1"⟩, ⟨"29.512", "C.3.4.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled gatewaysSteerOnlyInHybridAccessTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "applies the access traffic steering, switching and splitting of 29.512 4.2.2.17", told := [("the UE is a residential gateway", true), ("the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN", false), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", false)], done := false }
  broken := { nfType := "SMF", deed := "applies the access traffic steering, switching and splitting of 29.512 4.2.4.25", told := [("the UE is a residential gateway", true), ("the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN", false), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaysSteerOnlyInHybridAccess.watch : Watch gatewaysSteerOnlyInHybridAccess where read := policyDeeds "gateways steer only in hybrid access"

/-! ## Addresses and identities of a gateway -/

/-- What a value passes on of what its sender knows, and when. -/
def gatewayPrefixesAreGivenTable : List PolicyGift := [
  ⟨"SmPolicyContextData", [inCreation, "the UE is a residential gateway"], "allocated IPv6 address or prefix", [["ipv6AddressPrefix"]]⟩,
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (notSo (feature "MultiIpv6AddrPrefix")), (notSo (feature "UnlimitedMultiIpv6Prefix"))], "released IPv6 address or prefix", [["relIpv6AddressPrefix"]]⟩]
example : giftsExist gatewayPrefixesAreGivenTable = true := by decide +kernel

/-- The request that creates the policy association has the allocated IPv6 address or prefix in `ipv6AddressPrefix`, and the update the released one in `relIpv6AddressPrefix`: an address /128, a prefix /64 or a shorter one. (`gatewayPrefixesAreGivenTable`) -/
abbrev gatewayPrefixesAreGiven : Rule (CommonValue "gateway prefixes are given") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn gatewayPrefixesAreGivenTable x).isEmpty
  demands x := passesOn gatewayPrefixesAreGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ipv6AddressPrefix\":\"2001:db8:1::/56\"}", told := [(inCreation, true), ("the UE is a residential gateway", true)], known := [("allocated IPv6 address or prefix", "\"2001:db8:1::/56\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"relIpv6AddressPrefix\":\"2001:db8:2::/56\"}", told := [("the UE is a residential gateway", true), (feature "MultiIpv6AddrPrefix", false), (feature "UnlimitedMultiIpv6Prefix", false)], known := [("released IPv6 address or prefix", "\"2001:db8:1::/56\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayPrefixesAreGiven.watch : Watch gatewayPrefixesAreGiven where read := valuesInMessages policyBook "gateway prefixes are given"

/-- What a value may have, and when. -/
def gatewayMayHaveAnotherPrefixTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is allocated"], [(["addIpv6AddrPrefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "MultiIpv6AddrPrefix"), "an additional IPv6 prefix is released"], [(["addRelIpv6AddrPrefixes"], "")]⟩]
example : contentsExist gatewayMayHaveAnotherPrefixTable = true := by decide +kernel

/-- With the feature MultiIpv6AddrPrefix, the update may have one more allocated prefix in `addIpv6AddrPrefixes` and one more released prefix in `addRelIpv6AddrPrefixes`. (`gatewayMayHaveAnotherPrefixTable`) -/
abbrev gatewayMayHaveAnotherPrefix : Rule (CommonValue "gateway may have another prefix") where
  sources := [⟨"29.512", "C.3.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn gatewayMayHaveAnotherPrefixTable x).isEmpty
  demands x := hasContents gatewayMayHaveAnotherPrefixTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"addIpv6AddrPrefixes\":\"2001:db8:2::/64\"}", told := [("the UE is a residential gateway", true), (feature "MultiIpv6AddrPrefix", true), ("an additional IPv6 prefix is allocated", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the UE is a residential gateway", true), (feature "MultiIpv6AddrPrefix", true), ("an additional IPv6 prefix is released", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayMayHaveAnotherPrefix.watch : Watch gatewayMayHaveAnotherPrefix where read := valuesInMessages policyBook "gateway may have another prefix"

/-- What a value has, and when. -/
def manyPrefixesAreGivenTogetherTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "UnlimitedMultiIpv6Prefix"), "the SMF detected several allocated IPv6 prefixes"], [(["multiIpv6Prefixes"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "UnlimitedMultiIpv6Prefix"), "the SMF detected several released IPv6 prefixes"], [(["multiRelIpv6Prefixes"], "")]⟩]
example : contentsExist manyPrefixesAreGivenTogetherTable = true := by decide +kernel

/-- With the feature UnlimitedMultiIpv6Prefix, several allocated prefixes are in `multiIpv6Prefixes` and several released ones in `multiRelIpv6Prefixes`. (`manyPrefixesAreGivenTogetherTable`) -/
abbrev manyPrefixesAreGivenTogether : Rule (CommonValue "many prefixes are given together") where
  sources := [⟨"29.512", "C.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn manyPrefixesAreGivenTogetherTable x).isEmpty
  demands x := hasContents manyPrefixesAreGivenTogetherTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"multiIpv6Prefixes\":[\"2001:db8:1::/64\",\"2001:db8:2::/64\"]}", told := [("the UE is a residential gateway", true), (feature "UnlimitedMultiIpv6Prefix", true), ("the SMF detected several allocated IPv6 prefixes", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the UE is a residential gateway", true), (feature "UnlimitedMultiIpv6Prefix", true), ("the SMF detected several released IPv6 prefixes", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def manyPrefixesAreGivenTogether.watch : Watch manyPrefixesAreGivenTogether where read := valuesInMessages policyBook "many prefixes are given together"

/-- What a value passes on of what its sender knows, and when. -/
def manyPrefixesAreAllGivenTable : List PolicyGift := [
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "UnlimitedMultiIpv6Prefix"), "the SMF detected several allocated IPv6 prefixes"], "allocated IPv6 prefix of the gateway", [["multiIpv6Prefixes"]]⟩,
  ⟨"SmPolicyUpdateContextData", ["the UE is a residential gateway", (feature "UnlimitedMultiIpv6Prefix"), "the SMF detected several released IPv6 prefixes"], "released IPv6 prefix of the gateway", [["multiRelIpv6Prefixes"]]⟩]
example : giftsExist manyPrefixesAreAllGivenTable = true := by decide +kernel

/-- These arrays have each of the new allocated and each of the released prefixes. (`manyPrefixesAreAllGivenTable`) -/
abbrev manyPrefixesAreAllGiven : Rule (CommonValue "many prefixes are all given") where
  sources := [⟨"29.512", "C.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn manyPrefixesAreAllGivenTable x).isEmpty
  demands x := passesOn manyPrefixesAreAllGivenTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"multiIpv6Prefixes\":[\"2001:db8:1::/64\"]}", told := [("the UE is a residential gateway", true), (feature "UnlimitedMultiIpv6Prefix", true), ("the SMF detected several allocated IPv6 prefixes", true)], known := [("allocated IPv6 prefix of the gateway", "\"2001:db8:1::/64\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"multiRelIpv6Prefixes\":[\"2001:db8:9::/64\"]}", told := [("the UE is a residential gateway", true), (feature "UnlimitedMultiIpv6Prefix", true), ("the SMF detected several released IPv6 prefixes", true)], known := [("released IPv6 prefix of the gateway", "\"2001:db8:1::/64\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def manyPrefixesAreAllGiven.watch : Watch manyPrefixesAreAllGiven where read := valuesInMessages policyBook "many prefixes are all given"

/-- What the SMF or the PCF may do, and when. -/
def gatewaysMayHaveManyAddressesTable : List CommonDuty := [
  ⟨"assigns an IPv6 prefix other than /64 with DHCPv6", [["the UE is a residential gateway"]]⟩,
  ⟨"assigns several IPv6 addresses /128 to the PDU session", [["the UE is a residential gateway"]]⟩,
  ⟨"assigns a default prefix /64 and shorter prefixes for prefix delegation to the PDU session", [["the UE is a residential gateway", (notSo "the shorter prefixes contain the default prefix /64")]]⟩]

/-- For the IPv6 address allocation with DHCPv6, a prefix other than /64 may be assigned to a residential gateway, a single /128 address included. A PDU session may have more than one IP address, and the PCF may receive them: several /128 addresses, or a /64 prefix for stateless autoconfiguration with shorter prefixes for prefix delegation that do not contain it. (`gatewaysMayHaveManyAddressesTable`) -/
abbrev gatewaysMayHaveManyAddresses : Rule (PolicyDeed "gateways may have many addresses") where
  sources := [⟨"29.512", "C.2.1.6"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled gatewaysMayHaveManyAddressesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "assigns an IPv6 prefix other than /64 with DHCPv6", told := [("the UE is a residential gateway", true)], done := true }
  broken := { nfType := "SMF", deed := "assigns a default prefix /64 and shorter prefixes for prefix delegation to the PDU session", told := [("the UE is a residential gateway", true), ("the shorter prefixes contain the default prefix /64", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaysMayHaveManyAddresses.watch : Watch gatewaysMayHaveManyAddresses where read := policyDeeds "gateways may have many addresses"

/-- What a value has, and when. -/
def gatewayLocationHasItsPlaceTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the gateway connects over W-5GBAN", inCreation], [(["userLocationInfo", "n3gaLocation", "gli"], "")]⟩,
  ⟨"SmPolicyContextData", ["the gateway connects over W-5GCAN", inCreation], [(["userLocationInfo", "n3gaLocation", "hfcNodeId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the gateway connects over W-5GBAN", "it reports the user location among the access network information"], [(["userLocationInfo", "n3gaLocation", "gli"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the gateway connects over W-5GCAN", "it reports the user location among the access network information"], [(["userLocationInfo", "n3gaLocation", "hfcNodeId"], "")]⟩,
  ⟨"SmPolicyDeleteData", ["the gateway connects over W-5GBAN", inDeletion], [(["userLocationInfo", "n3gaLocation", "gli"], "")]⟩,
  ⟨"SmPolicyDeleteData", ["the gateway connects over W-5GCAN", inDeletion], [(["userLocationInfo", "n3gaLocation", "hfcNodeId"], "")]⟩]
example : contentsExist gatewayLocationHasItsPlaceTable = true := by decide +kernel

/-- The location of a gateway over wireline access is in `n3gaLocation` of `userLocationInfo`: the Global Line Identifier in `gli` over W-5GBAN, the HFC Node Identifier in `hfcNodeId` over W-5GCAN. This holds at the creation, in an update that reports the location among the access network information, and at the end of the policy association. (`gatewayLocationHasItsPlaceTable`) -/
abbrev gatewayLocationHasItsPlace : Rule (CommonValue "gateway location has its place") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.4.1"⟩, ⟨"29.512", "C.3.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn gatewayLocationHasItsPlaceTable x).isEmpty
  demands x := hasContents gatewayLocationHasItsPlaceTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"userLocationInfo\":{\"n3gaLocation\":{\"gli\":\"x\"}}}", told := [("the gateway connects over W-5GBAN", true), (inCreation, true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{}", told := [("the gateway connects over W-5GCAN", true), (inDeletion, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayLocationHasItsPlace.watch : Watch gatewayLocationHasItsPlace where read := valuesInMessages policyBook "gateway location has its place"

/-- What a value may have, and when. -/
def gatewayLocationMayHaveMoreTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the gateway connects over W-5GBAN", "it reports the user location among the access network information"], [(["userLocationInfo", "n3gaLocation", "w5gbanLineType"], "")]⟩,
  ⟨"SmPolicyDeleteData", ["the gateway connects over W-5GBAN", inDeletion], [(["userLocationInfo", "n3gaLocation", "w5gbanLineType"], "")]⟩,
  ⟨"SmPolicyDeleteData", ["the gateway connects over W-5GCAN", inDeletion], [(["userLocationInfo", "n3gaLocation", "gci"], "")]⟩]
example : contentsExist gatewayLocationMayHaveMoreTable = true := by decide +kernel

/-- Over W-5GBAN, the update and the deletion may have the kind of line, DSL or PON, in `w5gbanLineType`; over W-5GCAN, the deletion may have the Global Cable Identifier in `gci`. (`gatewayLocationMayHaveMoreTable`) -/
abbrev gatewayLocationMayHaveMore : Rule (CommonValue "gateway location may have more") where
  sources := [⟨"29.512", "C.3.4.1"⟩, ⟨"29.512", "C.3.5.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn gatewayLocationMayHaveMoreTable x).isEmpty
  demands x := hasContents gatewayLocationMayHaveMoreTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"userLocationInfo\":{\"n3gaLocation\":{\"gli\":\"AQID\",\"w5gbanLineType\":\"DSL\"}}}", told := [("the gateway connects over W-5GBAN", true), ("it reports the user location among the access network information", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{}", told := [("the gateway connects over W-5GCAN", true), (inDeletion, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayLocationMayHaveMore.watch : Watch gatewayLocationMayHaveMore where read := valuesInMessages policyBook "gateway location may have more"

/-- How the PEI of a gateway begins: with a MAC address when it has wireline access only, with an IMEI or an IMEISV when it has a 3GPP access technology. -/
def gatewayPeis : List (String × List String) := [("the gateway supports only wireline access", ["mac-"]), ("the gateway supports a 3GPP access technology", ["imei-", "imeisv-"])]

/-- When `pei` is there, it is a MAC address for a gateway that supports wireline access only, and the allocated IMEI or IMEISV for one that supports at least one 3GPP access technology. -/
abbrev gatewayPeiFitsItsAccesses : Rule (CommonValue "gateway pei fits its accesses") where
  sources := [⟨"29.512", "C.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyContextData" && x.value.has "pei" && gatewayPeis.any fun (c, _) => holdsIn x [c]
  demands x := gatewayPeis.all fun (c, l) => !holdsIn x [c] || l.any (startsWith (x.text "pei"))
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pei\":\"mac-00-00-5E-00-53-00\"}", told := [("the gateway supports only wireline access", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pei\":\"mac-00-00-5E-00-53-00\"}", told := [("the gateway supports a 3GPP access technology", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayPeiFitsItsAccesses.watch : Watch gatewayPeiFitsItsAccesses where read := valuesInMessages policyBook "gateway pei fits its accesses"

/-- What a value may have, and when. -/
def wirelineTechnologyMayBeGivenTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the PDU session uses wireline access"], [(["ratType"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session uses wireline access", "access traffic steering, switching and splitting is supported"], [(["addAccessInfo", "ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the PDU session uses wireline access"], [(["ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the PDU session uses wireline access", "access traffic steering, switching and splitting is supported"], [(["addAccessInfo", "ratType"], "")]⟩]
example : contentsExist wirelineTechnologyMayBeGivenTable = true := by decide +kernel

/-- The transmission technology of the wireline access may be in `ratType` of the creation or the update, or, when the steering over several accesses is supported, in `ratType` of the additional access information. (`wirelineTechnologyMayBeGivenTable`) -/
abbrev wirelineTechnologyMayBeGiven : Rule (CommonValue "wireline technology may be given") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn wirelineTechnologyMayBeGivenTable x).isEmpty
  demands x := hasContents wirelineTechnologyMayBeGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ratType\":\"EUTRA\"}", told := [("the PDU session uses wireline access", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the PDU session uses wireline access", true), ("access traffic steering, switching and splitting is supported", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineTechnologyMayBeGiven.watch : Watch wirelineTechnologyMayBeGiven where read := valuesInMessages policyBook "wireline technology may be given"

/-! ## IPTV -/

/-- What the PCF does, and when. -/
def multicastControlBecomesPccRulesTable : List CommonDuty := [
  ⟨"authorizes the Multicast Access Control information", [[(feature "WWC"), "the PCF has Multicast Access Control information of the UDR for the PDU session"]]⟩,
  ⟨"determines the PCC rules for the allowed and for the not allowed multicast channels", [[(feature "WWC"), "the PCF has Multicast Access Control information of the UDR for the PDU session"]]⟩,
  ⟨"provisions these PCC rules in the answer to the creation of the policy association", [[(feature "WWC"), "the PCF has Multicast Access Control information of the UDR for the PDU session", "the PCF fetched the information during the establishment of the PDU session"]]⟩,
  ⟨"provisions these PCC rules with a notification to the SMF", [[(feature "WWC"), "the PCF has Multicast Access Control information of the UDR for the PDU session", "the PCF received the information for an established PDU session"]]⟩]

/-- With the feature WWC, when the PCF gets the Multicast Access Control information from the UDR at the establishment of a session, or a notification of it later, it authorizes this information, determines for each session concerned the PCC rules for the channels that are allowed and for those that are not, and provisions them: in its answer to the creation, or with a notification. (`multicastControlBecomesPccRulesTable`) -/
abbrev multicastControlBecomesPccRules : Rule (PolicyDeed "multicast control becomes pcc rules") where
  sources := [⟨"29.512", "C.3.2.2"⟩, ⟨"29.512", "C.3.3.2"⟩, ⟨"29.512", "C.3.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multicastControlBecomesPccRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the Multicast Access Control information", told := [(feature "WWC", true), ("the PCF has Multicast Access Control information of the UDR for the PDU session", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions these PCC rules with a notification to the SMF", told := [(feature "WWC", true), ("the PCF has Multicast Access Control information of the UDR for the PDU session", true), ("the PCF received the information for an established PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastControlBecomesPccRules.watch : Watch multicastControlBecomesPccRules where read := policyDeeds "multicast control becomes pcc rules"

/-- What a value has, and when. -/
def multicastRulesHaveTheirPartsTable : List PolicyContent := [
  ⟨"PccRule", [(feature "WWC"), "it is for multicast channels of the Multicast Access Control information"], [(["flowInfos"], "")]⟩,
  ⟨"PccRule", [(feature "WWC"), "it is for multicast channels of the Multicast Access Control information"], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", [(feature "WWC"), "it is for multicast channels that are allowed"], [(["mulAccCtrl"], "ALLOWED")]⟩,
  ⟨"TrafficControlData", [(feature "WWC"), "it is for multicast channels that are not allowed"], [(["mulAccCtrl"], "NOT_ALLOWED")]⟩]
example : contentsExist multicastRulesHaveTheirPartsTable = true := by decide +kernel

/-- The PCC rule for these channels has their multicast addresses in `flowInfos` and refers to traffic control data, in which `mulAccCtrl` is ALLOWED for the channels that are allowed and NOT_ALLOWED for those that are not. (`multicastRulesHaveTheirPartsTable`) -/
abbrev multicastRulesHaveTheirParts : Rule (CommonValue "multicast rules have their parts") where
  sources := [⟨"29.512", "C.2.1.4.2"⟩, ⟨"29.512", "C.3.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn multicastRulesHaveTheirPartsTable x).isEmpty
  demands x := hasContents multicastRulesHaveTheirPartsTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"refTcData\":[\"t1\"]}", told := [(feature "WWC", true), ("it is for multicast channels of the Multicast Access Control information", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "WWC", true), ("it is for multicast channels that are not allowed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastRulesHaveTheirParts.watch : Watch multicastRulesHaveTheirParts where read := valuesInMessages policyBook "multicast rules have their parts"

/-- The text has this part. -/
def hasPart (text part : String) : Bool := (List.range (text.length + 1)).any fun n => (afterText part.toList (text.toList.drop n)).isSome

/-- The flow descriptions of this PCC rule have the address of each of its channels. `multicast address of the channels`: one of these addresses, as the description writes it. -/
abbrev multicastAddressesAreInTheRule : Rule (CommonValue "multicast addresses are in the rule") where
  sources := [⟨"29.512", "C.3.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && holdsIn x [feature "WWC"] && !(x.knows "multicast address of the channels").isEmpty
  demands x := (x.knows "multicast address of the channels").all fun k => (valuesThrough ["flowInfos", "flowDescription"] x.value).any fun d => hasPart (plainText d) (plainText (readJson k))
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to 239.0.0.1\"}],\"refTcData\":[\"t1\"]}", told := [(feature "WWC", true)], known := [("multicast address of the channels", "\"239.0.0.1\"")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to 239.0.0.2\"}],\"refTcData\":[\"t1\"]}", told := [(feature "WWC", true)], known := [("multicast address of the channels", "\"239.0.0.1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastAddressesAreInTheRule.watch : Watch multicastAddressesAreInTheRule where read := valuesInMessages policyBook "multicast addresses are in the rule"

/-- What is not in a value, and when. -/
def multicastIsNotGatedByTheFlowStatusTable : List PolicyContent := [
  ⟨"TrafficControlData", ["the PDU session uses wireline access", "it is for the IPTV service"], [(["flowStatus"], "")]⟩]
example : contentsExist multicastIsNotGatedByTheFlowStatusTable = true := by decide +kernel

/-- For IPTV over wireline access, `mulAccCtrl` takes the place of `flowStatus`, which the traffic control data does not have. (`multicastIsNotGatedByTheFlowStatusTable`) -/
abbrev multicastIsNotGatedByTheFlowStatus : Rule (CommonValue "multicast is not gated by the flow status") where
  sources := [⟨"29.512", "C.2.1.4.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn multicastIsNotGatedByTheFlowStatusTable x).isEmpty
  demands x := lacksContents multicastIsNotGatedByTheFlowStatusTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"mulAccCtrl\":\"ALLOWED\"}", told := [("the PDU session uses wireline access", true), ("it is for the IPTV service", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"x\"}", told := [("the PDU session uses wireline access", true), ("it is for the IPTV service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastIsNotGatedByTheFlowStatus.watch : Watch multicastIsNotGatedByTheFlowStatus where read := valuesInMessages policyBook "multicast is not gated by the flow status"

/-- What a value has, and when. -/
def multicastGateIsInTheControlDataTable : List PolicyContent := [
  ⟨"TrafficControlData", ["the PDU session uses wireline access", "it is for the IPTV service"], [(["mulAccCtrl"], "")]⟩]
example : contentsExist multicastGateIsInTheControlDataTable = true := by decide +kernel

/-- For IPTV over wireline access, `mulAccCtrl` of the traffic control data says whether the gate is open. (`multicastGateIsInTheControlDataTable`) -/
abbrev multicastGateIsInTheControlData : Rule (CommonValue "multicast gate is in the control data") where
  sources := [⟨"29.512", "C.2.1.4.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn multicastGateIsInTheControlDataTable x).isEmpty
  demands x := hasContents multicastGateIsInTheControlDataTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"mulAccCtrl\":\"x\"}", told := [("the PDU session uses wireline access", true), ("it is for the IPTV service", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the PDU session uses wireline access", true), ("it is for the IPTV service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGateIsInTheControlData.watch : Watch multicastGateIsInTheControlData where read := valuesInMessages policyBook "multicast gate is in the control data"

/-- What the SMF does, and when. -/
def multicastJoinsAreReportedTable : List CommonDuty := [
  ⟨"sends a request to update the policy association as 29.512 4.2.4.2 says", [[(feature "WWC"), (provisioned "5G_RG_JOIN"), "the SMF detected that a 5G-RG joined an IP multicast group"], [(feature "WWC"), (provisioned "5G_RG_LEAVE"), "the SMF detected that a 5G-RG left an IP multicast group"]]⟩]

/-- With WWC, when 5G_RG_JOIN or 5G_RG_LEAVE is provisioned and the SMF detects that a 5G-RG joined or left an IP multicast group, it sends an update as 4.2.4.2 says. (`multicastJoinsAreReportedTable`) -/
abbrev multicastJoinsAreReported : Rule (PolicyDeed "multicast joins are reported") where
  sources := [⟨"29.512", "C.3.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled multicastJoinsAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a request to update the policy association as 29.512 4.2.4.2 says", told := [(feature "WWC", true), (provisioned "5G_RG_JOIN", true), ("the SMF detected that a 5G-RG joined an IP multicast group", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a request to update the policy association as 29.512 4.2.4.2 says", told := [(feature "WWC", true), (provisioned "5G_RG_LEAVE", true), ("the SMF detected that a 5G-RG left an IP multicast group", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastJoinsAreReported.watch : Watch multicastJoinsAreReported where read := policyDeeds "multicast joins are reported"

/-- What a value has, and when. -/
def multicastJoinsHaveTheirAddressesTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "WWC"), (provisioned "5G_RG_JOIN"), "it reports that a 5G-RG joined an IP multicast group"], [(["repPolicyCtrlReqTriggers"], "5G_RG_JOIN")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "WWC"), (provisioned "5G_RG_JOIN"), "it reports that a 5G-RG joined an IP multicast group"], [(["mulAddrInfos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "WWC"), (provisioned "5G_RG_LEAVE"), "it reports that a 5G-RG left an IP multicast group"], [(["repPolicyCtrlReqTriggers"], "5G_RG_LEAVE")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "WWC"), (provisioned "5G_RG_LEAVE"), "it reports that a 5G-RG left an IP multicast group"], [(["mulAddrInfos"], "")]⟩,
  ⟨"IpMulticastAddressInfo", [(feature "WWC"), "it is for an IPv4 multicast flow"], [(["ipv4MulAddr"], "")]⟩,
  ⟨"IpMulticastAddressInfo", [(feature "WWC"), "it is for an IPv4 multicast flow", "the source address of the multicast flow is available"], [(["srcIpv4Addr"], "")]⟩,
  ⟨"IpMulticastAddressInfo", [(feature "WWC"), "it is for an IPv6 multicast flow"], [(["ipv6MulAddr"], "")]⟩,
  ⟨"IpMulticastAddressInfo", [(feature "WWC"), "it is for an IPv6 multicast flow", "the source address of the multicast flow is available"], [(["srcIpv6Addr"], "")]⟩]
example : contentsExist multicastJoinsHaveTheirAddressesTable = true := by decide +kernel

/-- This update has the trigger for joining or for leaving, and the multicast addresses in `mulAddrInfos`. Each of these has the multicast address of the downlink flow, in `ipv4MulAddr` or `ipv6MulAddr`, and its source, if available, in `srcIpv4Addr` or `srcIpv6Addr`. (`multicastJoinsHaveTheirAddressesTable`) -/
abbrev multicastJoinsHaveTheirAddresses : Rule (CommonValue "multicast joins have their addresses") where
  sources := [⟨"29.512", "C.3.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn multicastJoinsHaveTheirAddressesTable x).isEmpty
  demands x := hasContents multicastJoinsHaveTheirAddressesTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"5G_RG_JOIN\"],\"mulAddrInfos\":[{\"ipv4MulAddr\":\"239.0.0.1\"}]}", told := [(feature "WWC", true), (provisioned "5G_RG_JOIN", true), ("it reports that a 5G-RG joined an IP multicast group", true)] }
  broken := { type := "IpMulticastAddressInfo", value := readJson "{}", told := [(feature "WWC", true), ("it is for an IPv6 multicast flow", true), ("the source address of the multicast flow is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastJoinsHaveTheirAddresses.watch : Watch multicastJoinsHaveTheirAddresses where read := valuesInMessages policyBook "multicast joins have their addresses"

/-! ## Hybrid access and trusted access points -/

/-- What the SMF or the PCF does, and when. -/
def mainPartHoldsForGatewaysTable : List CommonDuty := [
  ⟨"follows 29.512 4.1.3.1 for the functions of the PCF", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.1.3.2 for the functions of the SMF", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.1 for the service operations", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.2.2 for the creation of the policy association", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.3.1 for the notification of policies", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.4.2 for the update of the policy association", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.5.1 for the deletion of the policy association", [["the UE is a residential gateway"]]⟩,
  ⟨"follows 29.512 4.2.6 for the policy decisions", [["the UE is a residential gateway"]]⟩]

/-- For a residential gateway, the clauses of the main part on the functions of the PCF and of the SMF and on the operations and the policies apply, with the differences of annex C. (`mainPartHoldsForGatewaysTable`) -/
abbrev mainPartHoldsForGateways : Rule (PolicyDeed "main part holds for gateways") where
  sources := [⟨"29.512", "C.2.1.3.1"⟩, ⟨"29.512", "C.2.1.3.2"⟩, ⟨"29.512", "C.3.1"⟩, ⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.3.1"⟩, ⟨"29.512", "C.3.4.1"⟩, ⟨"29.512", "C.3.5.1"⟩, ⟨"29.512", "C.3.6.0"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled mainPartHoldsForGatewaysTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "follows 29.512 4.1.3.1 for the functions of the PCF", told := [("the UE is a residential gateway", true)], done := true }
  broken := { nfType := "SMF", deed := "follows 29.512 4.2.6 for the policy decisions", told := [("the UE is a residential gateway", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mainPartHoldsForGateways.watch : Watch mainPartHoldsForGateways where read := policyDeeds "main part holds for gateways"

/-- What the SMF or the PCF does, and when. -/
def singleSessionFollowsItsOtherAccessTable : List CommonDuty := [
  ⟨"applies the procedures of the main part with the 5G-RG as the UE and wireline access as the non-3GPP access", [[(feature "WWC"), "the 5G-RG has hybrid access with a single PDU session", "the 5G-RG can connect to NG-RAN and to wireline access"]]⟩,
  ⟨"applies the procedures of 29.512 annex B with the 5G-RG as the UE and wireline access as the non-3GPP access", [[(feature "WWC"), "the 5G-RG has hybrid access with a single PDU session", "the 5G-RG can connect to wireline access and to E-UTRAN in EPC"]]⟩]

/-- With WWC, a 5G-RG in hybrid access with a single PDU session is treated as a UE, and wireline access as non-3GPP access: with NG-RAN as the other access by the procedures of the main part, with E-UTRAN in EPC by those of annex B. (`singleSessionFollowsItsOtherAccessTable`) -/
abbrev singleSessionFollowsItsOtherAccess : Rule (PolicyDeed "single session follows its other access") where
  sources := [⟨"29.512", "C.3.2.1"⟩, ⟨"29.512", "C.3.3.1"⟩, ⟨"29.512", "C.3.4.1"⟩, ⟨"29.512", "C.3.6.2.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled singleSessionFollowsItsOtherAccessTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the procedures of the main part with the 5G-RG as the UE and wireline access as the non-3GPP access", told := [(feature "WWC", true), ("the 5G-RG has hybrid access with a single PDU session", true), ("the 5G-RG can connect to NG-RAN and to wireline access", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the procedures of 29.512 annex B with the 5G-RG as the UE and wireline access as the non-3GPP access", told := [(feature "WWC", true), ("the 5G-RG has hybrid access with a single PDU session", true), ("the 5G-RG can connect to wireline access and to E-UTRAN in EPC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleSessionFollowsItsOtherAccess.watch : Watch singleSessionFollowsItsOtherAccess where read := policyDeeds "single session follows its other access"

/-- What the SMF does not do, and when. -/
def singleSessionUsesOneAccessTable : List CommonDuty := [
  ⟨"uses both accesses at once for the PDU session", [["the 5G-RG has hybrid access with a single PDU session"]]⟩,
  ⟨"applies hybrid access", [["the gateway is an FN-RG"]]⟩]

/-- In hybrid access, a single PDU session uses only one of the two accesses at a time. Hybrid access is not for an FN-RG. (`singleSessionUsesOneAccessTable`) -/
abbrev singleSessionUsesOneAccess : Rule (PolicyDeed "single session uses one access") where
  sources := [⟨"29.512", "C.3.6.2.1"⟩, ⟨"29.512", "C.3.6.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled singleSessionUsesOneAccessTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses both accesses at once for the PDU session", told := [("the 5G-RG has hybrid access with a single PDU session", true)], done := false }
  broken := { nfType := "SMF", deed := "applies hybrid access", told := [("the gateway is an FN-RG", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleSessionUsesOneAccess.watch : Watch singleSessionUsesOneAccess where read := policyDeeds "single session uses one access"

/-- What the SMF may do, and when. -/
def singleSessionMayMoveTable : List CommonDuty := [
  ⟨"hands the PDU session over between wireline access and the 3GPP access", [["the 5G-RG has hybrid access with a single PDU session"]]⟩]

/-- A single PDU session in hybrid access may be handed over between the two accesses. (`singleSessionMayMoveTable`) -/
abbrev singleSessionMayMove : Rule (PolicyDeed "single session may move") where
  sources := [⟨"29.512", "C.3.6.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled singleSessionMayMoveTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "hands the PDU session over between wireline access and the 3GPP access", told := [("the 5G-RG has hybrid access with a single PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "hands the PDU session over between wireline access and the 3GPP access", told := [("the 5G-RG has hybrid access with a single PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleSessionMayMove.watch : Watch singleSessionMayMove where read := policyDeeds "single session may move"

/-- What the SMF or the PCF does, and when. -/
def gatewaySessionsAreSteeredTable : List CommonDuty := [
  ⟨"applies the traffic steering of the main part with the 5G-RG as the UE and wireline access as the non-3GPP access", [[(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN"], [(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN"]]⟩]

/-- With WWC and ATSSS, an MA PDU session of a 5G-RG uses the steering of 4.2.2.17, 4.2.3.21 and the update clauses, with the 5G-RG as the UE and wireline access as the non-3GPP access. (`gatewaySessionsAreSteeredTable`) -/
abbrev gatewaySessionsAreSteered : Rule (PolicyDeed "gateway sessions are steered") where
  sources := [⟨"29.512", "C.3.6.2.3"⟩, ⟨"29.512", "C.3.6.2.4"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled gatewaySessionsAreSteeredTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the traffic steering of the main part with the 5G-RG as the UE and wireline access as the non-3GPP access", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over NG-RAN and W-5GAN", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the traffic steering of the main part with the 5G-RG as the UE and wireline access as the non-3GPP access", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaySessionsAreSteered.watch : Watch gatewaySessionsAreSteered where read := policyDeeds "gateway sessions are steered"

/-- What the SMF does, and when. -/
def gatewayGetsItsSteeringRulesTable : List CommonDuty := [
  ⟨"derives the ATSSS rules from the PCC rules", [[(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN"]]⟩,
  ⟨"provides the ATSSS rules to the 5G-RG over wireline access", [[(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN"]]⟩]

/-- With E-UTRAN in EPC as the other access, the SMF derives the ATSSS rules from the PCC rules and gives them to the 5G-RG over the wireline access in 5GC. (`gatewayGetsItsSteeringRulesTable`) -/
abbrev gatewayGetsItsSteeringRules : Rule (PolicyDeed "gateway gets its steering rules") where
  sources := [⟨"29.512", "C.3.6.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled gatewayGetsItsSteeringRulesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the ATSSS rules from the PCC rules", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true)], done := true }
  broken := { nfType := "SMF", deed := "provides the ATSSS rules to the 5G-RG over wireline access", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayGetsItsSteeringRules.watch : Watch gatewayGetsItsSteeringRules where read := policyDeeds "gateway gets its steering rules"

/-- What the SMF may do, and when. -/
def gatewaySessionMayMoveTo5gcTable : List CommonDuty := [
  ⟨"hands the PDN connection over to the 3GPP access in 5GC", [[(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", "the 5G-RG asked for the PDN connection in association with an MA PDU session"]]⟩]

/-- A PDN connection that the 5G-RG asked for in EPC in association with an MA PDU session may be handed over to the 3GPP access in 5GC. (`gatewaySessionMayMoveTo5gcTable`) -/
abbrev gatewaySessionMayMoveTo5gc : Rule (PolicyDeed "gateway session may move to 5gc") where
  sources := [⟨"29.512", "C.3.6.2.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled gatewaySessionMayMoveTo5gcTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "hands the PDN connection over to the 3GPP access in 5GC", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true), ("the 5G-RG asked for the PDN connection in association with an MA PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "hands the PDN connection over to the 3GPP access in 5GC", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true), ("the 5G-RG asked for the PDN connection in association with an MA PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaySessionMayMoveTo5gc.watch : Watch gatewaySessionMayMoveTo5gc where read := policyDeeds "gateway session may move to 5gc"

/-- What the SMF does not do, and when. -/
def gatewayHasNoEthernetWithEpcTable : List CommonDuty := [
  ⟨"changes the control of the traffic steering because of the handover", [[(feature "WWC"), (feature "ATSSS"), "the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", "the PDN connection is handed over to the 3GPP access in 5GC"]]⟩,
  ⟨"sets up an MA PDU session of the type Ethernet with E-UTRAN in EPC as its 3GPP access", [["the UE is a 5G-RG"]]⟩]

/-- This handover does not change the control of the traffic steering. An MA PDU session of the type Ethernet with E-UTRAN in EPC as its 3GPP access is not for a 5G-RG. (`gatewayHasNoEthernetWithEpcTable`) -/
abbrev gatewayHasNoEthernetWithEpc : Rule (PolicyDeed "gateway has no ethernet with epc") where
  sources := [⟨"29.512", "C.3.6.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled gatewayHasNoEthernetWithEpcTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "changes the control of the traffic steering because of the handover", told := [(feature "WWC", true), (feature "ATSSS", true), ("the 5G-RG has hybrid access with an MA PDU session over E-UTRAN in EPC and W-5GAN", true), ("the PDN connection is handed over to the 3GPP access in 5GC", true)], done := false }
  broken := { nfType := "SMF", deed := "sets up an MA PDU session of the type Ethernet with E-UTRAN in EPC as its 3GPP access", told := [("the UE is a 5G-RG", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayHasNoEthernetWithEpc.watch : Watch gatewayHasNoEthernetWithEpc where read := policyDeeds "gateway has no ethernet with epc"

/-- What the PCF may do, and when. -/
def policiesMayDependOnTheAccessPointTable : List CommonDuty := [
  ⟨"obtains the lists of TNAPs from the UDR as 29.519 says", [["the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG"]]⟩,
  ⟨"compares the TNAP identities of the UDR with the one in the user location information", [["the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", "the PCF received TNAP identities from the UDR", "the user location information has a TNAP identity"]]⟩,
  ⟨"applies different policies by whether the UE is at a TNAP of the UDR", [["the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", "the PCF received TNAP identities from the UDR"]]⟩]

/-- For a UE behind such an access point, the PCF may take the list of TNAPs of the AF, that of the session management policy data, or both from the UDR, or be notified of them, compare them with the TNAP in the location of the UE, and apply different policies when the UE is at one of them or not. (`policiesMayDependOnTheAccessPointTable`) -/
abbrev policiesMayDependOnTheAccessPoint : Rule (PolicyDeed "policies may depend on the access point") where
  sources := [⟨"29.512", "C.3.6.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled policiesMayDependOnTheAccessPointTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "obtains the lists of TNAPs from the UDR as 29.519 says", told := [("the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", true)], done := true }
  broken := { nfType := "PCF", deed := "applies different policies by whether the UE is at a TNAP of the UDR", told := [("the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", true), ("the PCF received TNAP identities from the UDR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesMayDependOnTheAccessPoint.watch : Watch policiesMayDependOnTheAccessPoint where read := policyDeeds "policies may depend on the access point"

/-- What the PCF does, and when. -/
def bothListsAreWeighedTable : List CommonDuty := [
  ⟨"decides by its configuration whether to apply both lists of TNAPs or one of them", [["the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", "the PCF received TNAP identities in the policy data and in the service parameter data"]]⟩]

/-- When the PCF received TNAPs both in the policy data and in the service parameter data, it decides by its configuration whether to apply both or one of them. (`bothListsAreWeighedTable`) -/
abbrev bothListsAreWeighed : Rule (PolicyDeed "both lists are weighed") where
  sources := [⟨"29.512", "C.3.6.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled bothListsAreWeighedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "decides by its configuration whether to apply both lists of TNAPs or one of them", told := [("the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", true), ("the PCF received TNAP identities in the policy data and in the service parameter data", true)], done := true }
  broken := { nfType := "PCF", deed := "decides by its configuration whether to apply both lists of TNAPs or one of them", told := [("the UE connects over trusted non-3GPP access through a TNAP collocated with a 5G-RG", true), ("the PCF received TNAP identities in the policy data and in the service parameter data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothListsAreWeighed.watch : Watch bothListsAreWeighed where read := policyDeeds "both lists are weighed"

end FiveG.SmPolicy
