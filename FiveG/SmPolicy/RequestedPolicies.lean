import FiveG.SmPolicy.EnforcementWords

/-! PCC rules on preliminary service information, ECN marking for L4S, round-trip latency, QoS for UEs without an address, and the handling of payload headers (29.512 4.2.6.2.20 to 4.2.6.2.24). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Preliminary service information -/

/-- What the PCF may do, and when. -/
def graceMayBeGivenTable : List CommonDuty := [
  ⟨"authorizes the requested QoS for a grace period under a timer", [["the SMF asked for PCC rules for the PDU session", (notSo "the PCF has suitable PCC rules, configured or derived from service information of an AF"), "the user is allowed to use services based on AF sessions"]]⟩,
  ⟨"applies a charging key that marks the charging as preliminary", [["the PCF provides preliminary PCC rules"]]⟩,
  ⟨"derives PCC rules from the service information and updates or replaces the preliminary ones", [["the grace period is running", "the PCF received service information from the AF"]]⟩,
  ⟨"downgrades or revokes the authorization of the preliminary PCC rules by the policy for unknown services", [["the timer of the grace period expired without service information"]]⟩]

/-- When the SMF asks for PCC rules and the PCF has no suitable ones, neither configured nor from service information of an AF, but the user may use services based on AF sessions, the PCF may authorize the requested QoS for a period under a timer, which starts with the request, to wait for the AF. Its preliminary rules may have a charging key that says so. When service information comes in this period, it may derive PCC rules from it and update or replace the preliminary ones; when the timer expires without any, it may reduce or revoke the authorization. (`graceMayBeGivenTable`) -/
abbrev graceMayBeGiven : Rule (PolicyDeed "grace may be given") where
  sources := [⟨"29.512", "4.2.6.2.20"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled graceMayBeGivenTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the requested QoS for a grace period under a timer", told := [("the SMF asked for PCC rules for the PDU session", true), ("the PCF has suitable PCC rules, configured or derived from service information of an AF", false), ("the user is allowed to use services based on AF sessions", true)], done := true }
  broken := { nfType := "PCF", deed := "downgrades or revokes the authorization of the preliminary PCC rules by the policy for unknown services", told := [("the timer of the grace period expired without service information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def graceMayBeGiven.watch : Watch graceMayBeGiven where read := policyDeeds "grace may be given"

/-- What the PCF does not do, and when. -/
def graceIsForUsersWithAfServicesTable : List CommonDuty := [
  ⟨"authorizes the requested QoS for a grace period under a timer", [["the PCF has suitable PCC rules, configured or derived from service information of an AF"], [(notSo "the user is allowed to use services based on AF sessions")]]⟩]

/-- The PCF does not give this period of grace when it has suitable PCC rules, or when the user is not allowed to use services based on AF sessions. (`graceIsForUsersWithAfServicesTable`) -/
abbrev graceIsForUsersWithAfServices : Rule (PolicyDeed "grace is for users with af services") where
  sources := [⟨"29.512", "4.2.6.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled graceIsForUsersWithAfServicesTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "authorizes the requested QoS for a grace period under a timer", told := [("the PCF has suitable PCC rules, configured or derived from service information of an AF", true)], done := false }
  broken := { nfType := "PCF", deed := "authorizes the requested QoS for a grace period under a timer", told := [("the user is allowed to use services based on AF sessions", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def graceIsForUsersWithAfServices.watch : Watch graceIsForUsersWithAfServices where read := policyDeeds "grace is for users with af services"

/-- What the PCF does, and when. -/
def preliminaryInformationIsUsedTable : List CommonDuty := [
  ⟨"bases the authorization of the requested QoS on the preliminary service information", [["the SMF asked for PCC rules for the PDU session", "only preliminary service information was received in an ongoing AF session of the PDU session"]]⟩,
  ⟨"provides preliminary PCC rules for the QoS and packet filters that the UE requested", [["the SMF asked for PCC rules for the PDU session", "the PCF authorizes the requested QoS for a grace period", (notSo "preliminary service information is available")], ["the SMF asked for PCC rules for the PDU session", "the PCF authorizes the requested QoS for a grace period", (notSo "the preliminary service information is sufficient for appropriate PCC rules")]]⟩,
  ⟨"stops the timer of the grace period", [["the grace period is running", "the PCF received service information from the AF"]]⟩]

/-- If an AF session of the PDU session has so far only preliminary service information, the PCF authorizes the requested QoS on this information. If there is none, or not enough for appropriate PCC rules, it provides preliminary PCC rules that authorize the QoS and the packet filters that the UE asked for. When service information comes while the timer runs, it stops the timer. (`preliminaryInformationIsUsedTable`) -/
abbrev preliminaryInformationIsUsed : Rule (PolicyDeed "preliminary information is used") where
  sources := [⟨"29.512", "4.2.6.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled preliminaryInformationIsUsedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "bases the authorization of the requested QoS on the preliminary service information", told := [("the SMF asked for PCC rules for the PDU session", true), ("only preliminary service information was received in an ongoing AF session of the PDU session", true)], done := true }
  broken := { nfType := "PCF", deed := "stops the timer of the grace period", told := [("the grace period is running", true), ("the PCF received service information from the AF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preliminaryInformationIsUsed.watch : Watch preliminaryInformationIsUsed where read := policyDeeds "preliminary information is used"

/-- A preliminary PCC rule has flow information: a flow description with wildcards, or one derived from the packet filters of the request. `flow description with wildcards`, `flow description from a requested packet filter`: those that the PCF can use. -/
abbrev preliminaryRulesAreWide : Rule (CommonValue "preliminary rules are wide") where
  sources := [⟨"29.512", "4.2.6.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && holdsIn x ["it is a preliminary PCC rule"] && (x.value.has "flowInfos" || holdsIn x [notSo "the attributes were supplied before"])
  demands x := (valuesThrough ["flowInfos", "flowDescription"] x.value).any fun f => (x.knows "flow description with wildcards" ++ x.knows "flow description from a requested packet filter").any fun k => plainText (readJson k) == plainText f
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [("it is a preliminary PCC rule", true)], known := [("flow description with wildcards", "\"permit out ip from any to assigned\"")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out 17 from 192.0.2.1 to assigned 99\"}]}", told := [("it is a preliminary PCC rule", true)], known := [("flow description with wildcards", "\"permit out ip from any to assigned\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preliminaryRulesAreWide.watch : Watch preliminaryRulesAreWide where read := valuesInMessages policyBook "preliminary rules are wide"

/-- What the PCF should do, and when. -/
def expiredGraceFollowsTheUnknownTable : List CommonDuty := [
  ⟨"applies the policy for services not known to the PCF", [["the timer of the grace period expired without service information"]]⟩,
  ⟨"adjusts the charging keys of the preliminary PCC rules", [["the timer of the grace period expired without service information"]]⟩,
  ⟨"downgrades the authorized QoS to the value allowed for unknown services", [["the timer of the grace period expired without service information", "the authorized QoS is above the value allowed for unknown services"]]⟩]

/-- When the timer expires and no service information came, the PCF should apply its policy for services that it does not know, change the charging keys of the PCC rules, and reduce the authorized QoS to what this policy allows, where this is needed. (`expiredGraceFollowsTheUnknownTable`) -/
abbrev expiredGraceFollowsTheUnknown : Rule (PolicyDeed "expired grace follows the unknown") where
  sources := [⟨"29.512", "4.2.6.2.20"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled expiredGraceFollowsTheUnknownTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "applies the policy for services not known to the PCF", told := [("the timer of the grace period expired without service information", true)], done := true }
  broken := { nfType := "PCF", deed := "downgrades the authorized QoS to the value allowed for unknown services", told := [("the timer of the grace period expired without service information", true), ("the authorized QoS is above the value allowed for unknown services", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredGraceFollowsTheUnknown.watch : Watch expiredGraceFollowsTheUnknown where read := policyDeeds "expired grace follows the unknown"

/-! ## ECN marking for L4S -/

/-- What the PCF or the SMF may do, and when. -/
def markingMayBeAskedForTable : List CommonDuty := [
  ⟨"indicates explicitly to enable ECN marking for L4S", [[(feature "L4S"), "the PCF is configured to give an explicit indication of ECN marking for L4S", "the AF said that the service data flow supports ECN marking for L4S"], [(feature "L4S"), "the PCF is configured to give an explicit indication of ECN marking for L4S", "the PCF determines by its configuration that the traffic supports ECN marking for L4S"]]⟩,
  ⟨"indicates implicitly to enable ECN marking for L4S", [[(feature "L4S"), (notSo "the PCF is configured to give an explicit indication of ECN marking for L4S"), "the AF said that the service data flow supports ECN marking for L4S"], [(feature "L4S"), (notSo "the PCF is configured to give an explicit indication of ECN marking for L4S"), "the PCF determines by its configuration that the traffic supports ECN marking for L4S"]]⟩,
  ⟨"enables ECN marking for L4S in the access network as 29.502 says", [[(feature "L4S"), "the PCC rule is for traffic that supports ECN marking for L4S"]]⟩,
  ⟨"enables ECN marking for L4S in the PSA UPF as 29.244 says", [[(feature "L4S"), "the PCC rule is for traffic that supports ECN marking for L4S"], [(feature "L4S"), "ECN marking was enabled in the source access network", "the target access network does not support ECN marking for L4S"]]⟩,
  ⟨"notifies the PCF that ECN marking is not supported any more", [[(feature "L4S"), "the trigger L4S_SUPP is provisioned", "ECN marking for L4S is no longer available after a change of access network or PSA UPF"]]⟩,
  ⟨"notifies the PCF that ECN marking is supported again", [[(feature "L4S"), "the trigger L4S_SUPP is provisioned", "ECN marking for L4S is available again after a change of access network or PSA UPF"]]⟩,
  ⟨"notifies the affected AF of the support of ECN marking as 29.514 says", [[(feature "L4S"), "the SMF reported a change of the support of ECN marking"]]⟩]

/-- With the feature L4S, when the AF says that the uplink or the downlink flow supports ECN marking for L4S, or the PCF determines this by its configuration, the PCF may indicate to the SMF to enable the marking: explicitly, when it is so configured, or implicitly. The SMF may by the configuration and the policies of the network enable it for the QoS flow in the access network or in the PSA UPF; when the UE moves to an access network that does not support it, it may enable it in the PSA UPF. It may tell the PCF, which provisioned L4S_SUPP, that the marking is not supported any more, and later that it is again. The PCF may then tell the AF. (`markingMayBeAskedForTable`) -/
abbrev markingMayBeAskedFor : Rule (PolicyDeed "marking may be asked for") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .may
  actors := ["PCF", "SMF"]
  applies x := x.isNf ["PCF", "SMF"] && x.isCalled markingMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "indicates explicitly to enable ECN marking for L4S", told := [(feature "L4S", true), ("the PCF is configured to give an explicit indication of ECN marking for L4S", true), ("the AF said that the service data flow supports ECN marking for L4S", true)], done := true }
  broken := { nfType := "PCF", deed := "notifies the affected AF of the support of ECN marking as 29.514 says", told := [(feature "L4S", true), ("the SMF reported a change of the support of ECN marking", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingMayBeAskedFor.watch : Watch markingMayBeAskedFor where read := policyDeeds "marking may be asked for"

/-- What the PCF does not do, and when. -/
def markingNeedsItsSupportTable : List CommonDuty := [
  ⟨"indicates explicitly to enable ECN marking for L4S", [[(notSo (feature "L4S"))], [(notSo "the AF said that the service data flow supports ECN marking for L4S"), (notSo "the PCF determines by its configuration that the traffic supports ECN marking for L4S")]]⟩,
  ⟨"indicates implicitly to enable ECN marking for L4S", [[(notSo (feature "L4S"))], [(notSo "the AF said that the service data flow supports ECN marking for L4S"), (notSo "the PCF determines by its configuration that the traffic supports ECN marking for L4S")]]⟩]

/-- The PCF indicates to enable ECN marking for L4S only with the feature L4S, and only when the AF said, or the PCF determined, that the traffic supports it. (`markingNeedsItsSupportTable`) -/
abbrev markingNeedsItsSupport : Rule (PolicyDeed "marking needs its support") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled markingNeedsItsSupportTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "indicates explicitly to enable ECN marking for L4S", told := [(feature "L4S", false)], done := false }
  broken := { nfType := "PCF", deed := "indicates implicitly to enable ECN marking for L4S", told := [("the AF said that the service data flow supports ECN marking for L4S", false), ("the PCF determines by its configuration that the traffic supports ECN marking for L4S", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingNeedsItsSupport.watch : Watch markingNeedsItsSupport where read := policyDeeds "marking needs its support"

/-- What the PCF does, and when. -/
def markingComesWithPccRulesTable : List CommonDuty := [
  ⟨"installs the PCC rules for ECN marking", [[(feature "L4S"), "the PCF indicates explicitly to enable ECN marking for L4S"]]⟩,
  ⟨"installs or activates the PCC rules for ECN marking", [[(feature "L4S"), "the PCF indicates implicitly to enable ECN marking for L4S"]]⟩]

/-- The PCF gives the explicit indication of ECN marking for L4S by installing PCC rules, and the implicit one by installing or activating PCC rules. (`markingComesWithPccRulesTable`) -/
abbrev markingComesWithPccRules : Rule (PolicyDeed "marking comes with pcc rules") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled markingComesWithPccRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "installs the PCC rules for ECN marking", told := [(feature "L4S", true), ("the PCF indicates explicitly to enable ECN marking for L4S", true)], done := true }
  broken := { nfType := "PCF", deed := "installs or activates the PCC rules for ECN marking", told := [(feature "L4S", true), ("the PCF indicates implicitly to enable ECN marking for L4S", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingComesWithPccRules.watch : Watch markingComesWithPccRules where read := policyDeeds "marking comes with pcc rules"

/-- What a value has, and when. -/
def markingSaysItsDirectionTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "L4S"), "the PCF gives an explicit indication of ECN marking for the uplink only"], [(["l4sInd"], "UL")]⟩,
  ⟨"TrafficControlData", [(feature "L4S"), "the PCF gives an explicit indication of ECN marking for the downlink only"], [(["l4sInd"], "DL")]⟩,
  ⟨"TrafficControlData", [(feature "L4S"), "the PCF gives an explicit indication of ECN marking for the uplink and the downlink"], [(["l4sInd"], "UL_DL")]⟩]
example : contentsExist markingSaysItsDirectionTable = true := by decide +kernel

/-- The explicit indication of ECN marking for L4S is `l4sInd` in the traffic control data of the PCC rule: UL for the uplink, DL for the downlink, UL_DL for both. (`markingSaysItsDirectionTable`) -/
abbrev markingSaysItsDirection : Rule (CommonValue "marking says its direction") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn markingSaysItsDirectionTable x).isEmpty
  demands x := hasContents markingSaysItsDirectionTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"l4sInd\":\"UL\"}", told := [(feature "L4S", true), ("the PCF gives an explicit indication of ECN marking for the uplink only", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "L4S", true), ("the PCF gives an explicit indication of ECN marking for the uplink and the downlink", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingSaysItsDirection.watch : Watch markingSaysItsDirection where read := valuesInMessages policyBook "marking says its direction"

/-- What the new access network or the new PSA UPF should do, and when. -/
def congestionExposureIsKeptTable : List CommonDuty := [
  ⟨"keeps the current method of congestion exposure", [[(feature "L4S"), "the PSA UPF or the access network changed", "the current method of congestion exposure is available"]]⟩]

/-- When the PSA UPF or the access network changes, the new ones should keep the method of exposing congestion that was in use, if they have it. (`congestionExposureIsKeptTable`) -/
abbrev congestionExposureIsKept : Rule (PolicyDeed "congestion exposure is kept") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .should
  actors := ["NG-RAN", "UPF"]
  applies x := x.isNf ["NG-RAN", "UPF"] && x.isCalled congestionExposureIsKeptTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "keeps the current method of congestion exposure", told := [(feature "L4S", true), ("the PSA UPF or the access network changed", true), ("the current method of congestion exposure is available", true)], done := true }
  broken := { nfType := "UPF", deed := "keeps the current method of congestion exposure", told := [(feature "L4S", true), ("the PSA UPF or the access network changed", true), ("the current method of congestion exposure is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionExposureIsKept.watch : Watch congestionExposureIsKept where read := policyDeeds "congestion exposure is kept"

/-- What a value has, and when. -/
def markingReportsHaveTheirPartsTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "L4S"), "it reports a change of the support of ECN marking for L4S"], [(["repPolicyCtrlReqTriggers"], "L4S_SUPP")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "L4S"), "it reports a change of the support of ECN marking for L4S"], [(["l4sReports", "notifType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "L4S"), "it reports a change of the support of ECN marking for L4S"], [(["l4sReports", "refPccRuleIds"], "")]⟩]
example : contentsExist markingReportsHaveTheirPartsTable = true := by decide +kernel

/-- To report that ECN marking is not available, or is again, the SMF sends an update of the policy association with L4S_SUPP in `repPolicyCtrlReqTriggers` and `l4sReports`, where each L4sSupportInfo says in `notifType` which of the two it is and has the PCC rules concerned in `refPccRuleIds`. (`markingReportsHaveTheirPartsTable`) -/
abbrev markingReportsHaveTheirParts : Rule (CommonValue "marking reports have their parts") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn markingReportsHaveTheirPartsTable x).isEmpty
  demands x := hasContents markingReportsHaveTheirPartsTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"L4S_SUPP\"],\"l4sReports\":[{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"NOT_AVAILABLE\"}]}", told := [(feature "L4S", true), ("it reports a change of the support of ECN marking for L4S", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "L4S", true), ("it reports a change of the support of ECN marking for L4S", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingReportsHaveTheirParts.watch : Watch markingReportsHaveTheirParts where read := valuesInMessages policyBook "marking reports have their parts"

/-- What a value passes on of what its sender knows, and when. -/
def markingReportsAreTrueTable : List PolicyGift := [
  ⟨"L4sSupportInfo", [(feature "L4S")], "PCC rule concerned by ECN marking", [["refPccRuleIds"]]⟩,
  ⟨"L4sSupportInfo", [(feature "L4S")], "availability of ECN marking", [["notifType"]]⟩]
example : giftsExist markingReportsAreTrueTable = true := by decide +kernel

/-- `notifType` of an L4sSupportInfo says what the SMF found, NOT_AVAILABLE or AVAILABLE, and `refPccRuleIds` has the PCC rules concerned. (`markingReportsAreTrueTable`) -/
abbrev markingReportsAreTrue : Rule (CommonValue "marking reports are true") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn markingReportsAreTrueTable x).isEmpty
  demands x := passesOn markingReportsAreTrueTable x
  respected := { type := "L4sSupportInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"]}", told := [(feature "L4S", true)], known := [("PCC rule concerned by ECN marking", "\"r1\"")] }
  broken := { type := "L4sSupportInfo", value := readJson "{\"notifType\":\"NOT_AVAILABLE\"}", told := [(feature "L4S", true)], known := [("availability of ECN marking", "\"AVAILABLE\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingReportsAreTrue.watch : Watch markingReportsAreTrue where read := valuesInMessages policyBook "marking reports are true"

/-! ## Round-trip latency -/

/-- What the PCF may do, and when. -/
def latencyMayBeSplitTable : List CommonDuty := [
  ⟨"splits the round-trip latency requirement into an uplink and a downlink packet delay budget", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement"]]⟩,
  ⟨"gives the uplink and the downlink unequal packet delay budgets", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement"]]⟩,
  ⟨"adjusts the packet delay budgets of the PCC rules", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement", "the results of the QoS monitoring were reported"]]⟩]

/-- With the feature RTLatency, when the AF gave a round-trip latency requirement, the PCF may split it into the packet delay budgets of two PCC rules, one for the uplink and one for the downlink, which may be unequal. When results of the monitoring come, it may change one or both of these budgets. (`latencyMayBeSplitTable`) -/
abbrev latencyMayBeSplit : Rule (PolicyDeed "latency may be split") where
  sources := [⟨"29.512", "4.2.6.2.22"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled latencyMayBeSplitTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "splits the round-trip latency requirement into an uplink and a downlink packet delay budget", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true)], done := true }
  broken := { nfType := "PCF", deed := "adjusts the packet delay budgets of the PCC rules", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true), ("the results of the QoS monitoring were reported", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latencyMayBeSplit.watch : Watch latencyMayBeSplit where read := policyDeeds "latency may be split"

/-- The two packet delay budgets into which the PCF splits a round-trip latency requirement do not add up to more than this requirement. For one service data flow the requirement is twice the delay required in one direction; for two flows it is the sum of the uplink and the downlink requirement. The times are in milliseconds. -/
abbrev splitLatencyStaysInTheRequirement : Rule (PolicyDeed "split latency stays in the requirement") where
  sources := [⟨"29.512", "4.2.6.2.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.done && x.deed == "splits the round-trip latency requirement into an uplink and a downlink packet delay budget" && !(x.knows "required delay of a direction").isEmpty && !(x.knows "packet delay budget of a direction").isEmpty
  demands x := let need := (x.knows "required delay of a direction").filterMap numberOf; ((x.knows "packet delay budget of a direction").filterMap numberOf).sum ≤ if need.length == 1 then 2 * need.sum else need.sum
  respected := { nfType := "PCF", deed := "splits the round-trip latency requirement into an uplink and a downlink packet delay budget", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true)], known := [("required delay of a direction", "50"), ("packet delay budget of a direction", "30"), ("packet delay budget of a direction", "70")], done := true }
  broken := { nfType := "PCF", deed := "splits the round-trip latency requirement into an uplink and a downlink packet delay budget", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true)], known := [("required delay of a direction", "40"), ("required delay of a direction", "50"), ("packet delay budget of a direction", "40"), ("packet delay budget of a direction", "60")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitLatencyStaysInTheRequirement.watch : Watch splitLatencyStaysInTheRequirement where read := policyDeeds "split latency stays in the requirement"

/-- What the PCF does, and when. -/
def splitLatencyIsTrackedTable : List CommonDuty := [
  ⟨"generates QoS monitoring policies for the uplink and downlink packet delay as 29.512 4.2.3.25 says", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement", "the PCF tracks the round-trip latency requirement"]]⟩,
  ⟨"tracks the uplink and the downlink packet delay independently", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement", "the PCF tracks the round-trip latency requirement"]]⟩,
  ⟨"uses the same reporting period for the uplink and the downlink packet delay", [[(feature "RTLatency"), "the AF gave a round-trip latency indication and requirement", "the PCF tracks the round-trip latency requirement"]]⟩]

/-- To follow a round-trip latency requirement, the PCF makes QoS monitoring policies for the uplink and the downlink packet delay in the two PCC rules, as 4.2.3.25 says, and follows the two delays apart, with the same reporting period. (`splitLatencyIsTrackedTable`) -/
abbrev splitLatencyIsTracked : Rule (PolicyDeed "split latency is tracked") where
  sources := [⟨"29.512", "4.2.6.2.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled splitLatencyIsTrackedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "generates QoS monitoring policies for the uplink and downlink packet delay as 29.512 4.2.3.25 says", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true), ("the PCF tracks the round-trip latency requirement", true)], done := true }
  broken := { nfType := "PCF", deed := "uses the same reporting period for the uplink and the downlink packet delay", told := [(feature "RTLatency", true), ("the AF gave a round-trip latency indication and requirement", true), ("the PCF tracks the round-trip latency requirement", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitLatencyIsTracked.watch : Watch splitLatencyIsTracked where read := policyDeeds "split latency is tracked"

/-! ## QoS for UEs that are not identified by an address -/

/-- What the PCF does, and when. -/
def requestedQosIsConsideredTable : List CommonDuty := [
  ⟨"takes the QoS data requested by the AF into consideration", [["the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR", "the PCF makes policy decisions for a PDU session of the UE", "the QoS data is applicable"]]⟩]

/-- When the PCF makes policy decisions for a session of a UE, or of a UE in a group, for which an AF requested QoS, it takes this QoS data into account, if it applies. (`requestedQosIsConsideredTable`) -/
abbrev requestedQosIsConsidered : Rule (PolicyDeed "requested qos is considered") where
  sources := [⟨"29.512", "4.2.6.2.23"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled requestedQosIsConsideredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the QoS data requested by the AF into consideration", told := [("the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR", true), ("the PCF makes policy decisions for a PDU session of the UE", true), ("the QoS data is applicable", true)], done := true }
  broken := { nfType := "PCF", deed := "takes the QoS data requested by the AF into consideration", told := [("the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR", true), ("the PCF makes policy decisions for a PDU session of the UE", true), ("the QoS data is applicable", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedQosIsConsidered.watch : Watch requestedQosIsConsidered where read := policyDeeds "requested qos is considered"

/-- What the PCF may do, and when. -/
def requestedQosMayBringTriggersTable : List CommonDuty := [
  ⟨"provides the policy control request triggers of the events subscribed by the AF as 29.512 4.2.6.4 says", [["the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR"]]⟩,
  ⟨"activates, modifies or removes PCC rules for the requested QoS as 29.512 4.2.3.2 says", [["the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR"]]⟩,
  ⟨"notifies the TSCTSF of the event", [["the SMF reported the trigger of an event subscribed by the AF", "the requested QoS data came from the TSCTSF"]]⟩,
  ⟨"notifies the AF or the NEF of the event", [["the SMF reported the trigger of an event subscribed by the AF", "the requested QoS data came from the UDR"]]⟩]

/-- For QoS that an AF requested for a UE or a group, the PCF may provide the triggers of the events to which the AF subscribed, as 4.2.6.4 says, or activate, modify or remove PCC rules, as 4.2.3.2 says. When the SMF reports these triggers, it may notify the TSCTSF, if the data came from there, or the AF or the NEF, if it came from the UDR. (`requestedQosMayBringTriggersTable`) -/
abbrev requestedQosMayBringTriggers : Rule (PolicyDeed "requested qos may bring triggers") where
  sources := [⟨"29.512", "4.2.6.2.23"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled requestedQosMayBringTriggersTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the policy control request triggers of the events subscribed by the AF as 29.512 4.2.6.4 says", told := [("the PCF has QoS data that an AF requested for the UE or its group, from the TSCTSF or the UDR", true)], done := true }
  broken := { nfType := "PCF", deed := "notifies the AF or the NEF of the event", told := [("the SMF reported the trigger of an event subscribed by the AF", true), ("the requested QoS data came from the UDR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedQosMayBringTriggers.watch : Watch requestedQosMayBringTriggers where read := policyDeeds "requested qos may bring triggers"

/-- What the PCF does not do, and when. -/
def eventsGoBackWhereTheyCameFromTable : List CommonDuty := [
  ⟨"notifies the TSCTSF of the event", [["the SMF reported the trigger of an event subscribed by the AF", "the requested QoS data came from the UDR"]]⟩,
  ⟨"notifies the AF or the NEF of the event", [["the SMF reported the trigger of an event subscribed by the AF", "the requested QoS data came from the TSCTSF"]]⟩]

/-- The PCF does not notify the TSCTSF of such an event when the QoS data came from the UDR, nor the AF or the NEF when it came from the TSCTSF. (`eventsGoBackWhereTheyCameFromTable`) -/
abbrev eventsGoBackWhereTheyCameFrom : Rule (PolicyDeed "events go back where they came from") where
  sources := [⟨"29.512", "4.2.6.2.23"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled eventsGoBackWhereTheyCameFromTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "notifies the TSCTSF of the event", told := [("the SMF reported the trigger of an event subscribed by the AF", true), ("the requested QoS data came from the UDR", true)], done := false }
  broken := { nfType := "PCF", deed := "notifies the AF or the NEF of the event", told := [("the SMF reported the trigger of an event subscribed by the AF", true), ("the requested QoS data came from the TSCTSF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsGoBackWhereTheyCameFrom.watch : Watch eventsGoBackWhereTheyCameFrom where read := policyDeeds "events go back where they came from"

/-! ## Payload headers -/

/-- What the PCF does, and when. -/
def headerRequestsFindTheirSessionTable : List CommonDuty := [
  ⟨"determines whether payload headers are to be handled for the PDU session", [[(feature "HeaderHandling")]]⟩,
  ⟨"stores the header handling information of the AF", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"does the session binding of 29.513 6.2", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"takes the header handling information from the UDR as 29.519 says", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", (notSo "the AF request names the address or prefix of one UE or its MAC address")]]⟩,
  ⟨"authorizes the request on payload headers", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers"]]⟩,
  ⟨"takes the payload header indication of the UDR into account", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", "the UDR has the payload header indication"]]⟩,
  ⟨"generates PCC rules with the handling of payload headers", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", "the payload header indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"provides the PCC rules of the header handling as 29.512 4.2.6.2.1 says", [[(feature "HeaderHandling"), "an AF asks for the handling of payload headers", "the payload header indication of the UDR allows PCC rules from the AF request"]]⟩]

/-- With the feature HeaderHandling, the PCF determines whether payload headers are to be handled for a session. If the AF request names the address or the prefix of one UE or its MAC address, the PCF stores the information and does the session binding of 29.513 6.2; otherwise it takes from the UDR, as 29.519 says, the information for a UE, for any UE or for internal groups of the SMF's request. It then authorizes the request and takes the indication of the UDR into account, if there is one. If this allows it, it generates PCC rules with the handling and their traffic control data, and gives them as 4.2.6.2.1 says. (`headerRequestsFindTheirSessionTable`) -/
abbrev headerRequestsFindTheirSession : Rule (PolicyDeed "header requests find their session") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headerRequestsFindTheirSessionTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether payload headers are to be handled for the PDU session", told := [(feature "HeaderHandling", true)], done := true }
  broken := { nfType := "PCF", deed := "provides the PCC rules of the header handling as 29.512 4.2.6.2.1 says", told := [(feature "HeaderHandling", true), ("an AF asks for the handling of payload headers", true), ("the payload header indication of the UDR allows PCC rules from the AF request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRequestsFindTheirSession.watch : Watch headerRequestsFindTheirSession where read := policyDeeds "header requests find their session"

/-- What the PCF does not do, and when. -/
def headerHandlingHasItsConditionsTable : List CommonDuty := [
  ⟨"generates PCC rules with the handling of payload headers", [[(notSo (feature "HeaderHandling"))], ["the PDU session breaks out locally in a visited PLMN"], ["the UDR has the payload header indication", (notSo "the payload header indication of the UDR allows PCC rules from the AF request")]]⟩]

/-- The PCF makes no PCC rules for the handling of payload headers without the feature HeaderHandling, for a session with local breakout in a visited PLMN, or when the indication of the UDR does not allow it. (`headerHandlingHasItsConditionsTable`) -/
abbrev headerHandlingHasItsConditions : Rule (PolicyDeed "header handling has its conditions") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headerHandlingHasItsConditionsTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "generates PCC rules with the handling of payload headers", told := [(feature "HeaderHandling", false)], done := false }
  broken := { nfType := "PCF", deed := "generates PCC rules with the handling of payload headers", told := [("the UDR has the payload header indication", true), ("the payload header indication of the UDR allows PCC rules from the AF request", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerHandlingHasItsConditions.watch : Watch headerHandlingHasItsConditions where read := policyDeeds "header handling has its conditions"

/-- What a value has, and when. -/
def headerRulesHaveTheirPartsTable : List PolicyContent := [
  ⟨"PccRule", [(feature "HeaderHandling"), "it has payload headers handled", (notSo "the attributes were supplied before")], [(["flowInfos"], ""), (["appId"], "")]⟩,
  ⟨"PccRule", [(feature "HeaderHandling"), "it has payload headers handled", (notSo "the attributes were supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", [(feature "HeaderHandling"), "it has payload headers handled", (notSo "the attributes were supplied before")], [(["payloadHdrReq"], "")]⟩]
example : contentsExist headerRulesHaveTheirPartsTable = true := by decide +kernel

/-- A PCC rule for the handling of payload headers has its traffic in `flowInfos` or `appId` and refers to traffic control data that has the handling in `payloadHdrReq`. (`headerRulesHaveTheirPartsTable`) -/
abbrev headerRulesHaveTheirParts : Rule (CommonValue "header rules have their parts") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn headerRulesHaveTheirPartsTable x).isEmpty
  demands x := hasContents headerRulesHaveTheirPartsTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"refTcData\":[\"t1\"]}", told := [(feature "HeaderHandling", true), ("it has payload headers handled", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "HeaderHandling", true), ("it has payload headers handled", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRulesHaveTheirParts.watch : Watch headerRulesHaveTheirParts where read := valuesInMessages policyBook "header rules have their parts"

/-- `payloadHdrReq` has the information of the AF on the handling of payload headers, except the temporal and the spatial validity, which stay with the PCF. `header handling information of the AF` and `validity condition of the AF`: the name of an attribute and its value, as `key` and `value`. -/
abbrev headerHandlingIsThatOfTheAf : Rule (CommonValue "header handling is that of the af") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && x.value.has "payloadHdrReq" && !(x.knows "header handling information of the AF" ++ x.knows "validity condition of the AF").isEmpty
  demands x := (x.value.values "payloadHdrReq").all fun p => (x.knows "header handling information of the AF").all (addsEntry p) && (x.knows "validity condition of the AF").all (leavesOut p)
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"payloadHdrReq\":{\"hdrAction\":\"DETECT\"}}", told := [], known := [("header handling information of the AF", "{\"map\":\"\",\"key\":\"hdrAction\",\"value\":\"DETECT\"}"), ("validity condition of the AF", "{\"map\":\"\",\"key\":\"tempValidities\"}")] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"payloadHdrReq\":{\"hdrAction\":\"DETECT\",\"tempValidities\":[]}}", told := [], known := [("header handling information of the AF", "{\"map\":\"\",\"key\":\"hdrAction\",\"value\":\"DETECT\"}"), ("validity condition of the AF", "{\"map\":\"\",\"key\":\"tempValidities\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerHandlingIsThatOfTheAf.watch : Watch headerHandlingIsThatOfTheAf where read := valuesInMessages policyBook "header handling is that of the af"

/-- What the PCF does, and when. -/
def headerValidityIsEvaluatedTable : List CommonDuty := [
  ⟨"evaluates the temporal validity condition", [["the AF request on payload headers has a temporal validity condition"]]⟩,
  ⟨"has the PCC rules of the AF request installed", [["the AF request on payload headers has a temporal validity condition", "the temporal validity condition is fulfilled"], ["the AF request on payload headers has a spatial validity condition", "the SMF reported that the UE entered the area of interest"]]⟩,
  ⟨"has the PCC rules of the AF request removed", [["the AF request on payload headers has a temporal validity condition", "the temporal validity condition is no longer fulfilled"]]⟩,
  ⟨"considers the latest known location of the UE for the PCC rules", [["the AF request on payload headers has a spatial validity condition"]]⟩,
  ⟨"asks for reports on the presence of the UE in an area of interest as 29.512 4.2.2.13 and 4.2.3.19 say", [["the AF request on payload headers has a spatial validity condition"]]⟩,
  ⟨"lets the policies of the PDU session go before the general ones", [["an AF asks for the handling of payload headers", "policies for the PDU session and for several PDU sessions exist"]]⟩]

/-- With a temporal validity condition, the PCF evaluates it and has the SMF install or remove the PCC rules accordingly. With a spatial one, it determines the rules from the latest known location of the UE, and asks the SMF, as 4.2.2.13 and 4.2.3.19 say, to report the presence in an area of interest; when the UE entered this area, it gives the PCC rules. Policies for the session come before general ones for several sessions. (`headerValidityIsEvaluatedTable`) -/
abbrev headerValidityIsEvaluated : Rule (PolicyDeed "header validity is evaluated") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headerValidityIsEvaluatedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "evaluates the temporal validity condition", told := [("the AF request on payload headers has a temporal validity condition", true)], done := true }
  broken := { nfType := "PCF", deed := "lets the policies of the PDU session go before the general ones", told := [("an AF asks for the handling of payload headers", true), ("policies for the PDU session and for several PDU sessions exist", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerValidityIsEvaluated.watch : Watch headerValidityIsEvaluated where read := policyDeeds "header validity is evaluated"

/-- What the PCF may do, and when. -/
def headerAreaMayBeSmallerTable : List CommonDuty := [
  ⟨"subscribes to the whole area of the spatial validity condition", [["the AF request on payload headers has a spatial validity condition"]]⟩,
  ⟨"subscribes to a part of the area of the spatial validity condition chosen by the latest known location", [["the AF request on payload headers has a spatial validity condition"]]⟩,
  ⟨"removes the PCC rules of the AF request", [["the AF request on payload headers has a spatial validity condition", "the SMF reported that the UE left the area of interest"]]⟩,
  ⟨"provides updated PCC rules for the AF request", [["the AF request on payload headers has a spatial validity condition", "the SMF reported that the UE left the area of interest"]]⟩]

/-- The area of interest may be that of the spatial condition or a part of it chosen by the latest known location. When the UE left it, the PCF may remove the PCC rules or give updated ones. (`headerAreaMayBeSmallerTable`) -/
abbrev headerAreaMayBeSmaller : Rule (PolicyDeed "header area may be smaller") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headerAreaMayBeSmallerTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "subscribes to the whole area of the spatial validity condition", told := [("the AF request on payload headers has a spatial validity condition", true)], done := true }
  broken := { nfType := "PCF", deed := "provides updated PCC rules for the AF request", told := [("the AF request on payload headers has a spatial validity condition", true), ("the SMF reported that the UE left the area of interest", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerAreaMayBeSmaller.watch : Watch headerAreaMayBeSmaller where read := policyDeeds "header area may be smaller"

/-- What the SMF does, and when. -/
def headerAreaIsReportedTable : List CommonDuty := [
  ⟨"notifies the PCF of the presence of the UE in the area of interest", [[(feature "HeaderHandling"), "the UE entered the area of interest"], [(feature "HeaderHandling"), "the UE left the area of interest"]]⟩]

/-- When the UE enters or leaves the area of interest to which the PCF subscribed for the handling of payload headers, the SMF notifies the PCF. (`headerAreaIsReportedTable`) -/
abbrev headerAreaIsReported : Rule (PolicyDeed "header area is reported") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled headerAreaIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the PCF of the presence of the UE in the area of interest", told := [(feature "HeaderHandling", true), ("the UE entered the area of interest", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the PCF of the presence of the UE in the area of interest", told := [(feature "HeaderHandling", true), ("the UE left the area of interest", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerAreaIsReported.watch : Watch headerAreaIsReported where read := policyDeeds "header area is reported"

/-- What the SMF or the PCF may do, and when. -/
def headersMayBeHandledWithSteeringTable : List CommonDuty := [
  ⟨"starts the header handling procedure towards the UPF as 29.244 says", [[(feature "HeaderHandling"), "a PCC rule with the handling of payload headers is installed"]]⟩,
  ⟨"has the handling of payload headers applied together with the traffic steering of 29.512 4.2.6.2.6", [[(feature "HeaderHandling"), "the PDU session does not roam", (feature "TSC")], [(feature "HeaderHandling"), "the PDU session does not roam", (feature "SFC")], [(feature "HeaderHandling"), "the PDU session is home-routed in a visited PLMN", (feature "SFC")]]⟩]

/-- With such PCC rules, the SMF may start the handling of headers in the UPF, as 29.244 says. The PCF may order it together with the traffic steering of 4.2.6.2.6: without roaming with the feature TSC or SFC, and for a home-routed session with SFC. (`headersMayBeHandledWithSteeringTable`) -/
abbrev headersMayBeHandledWithSteering : Rule (PolicyDeed "headers may be handled with steering") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled headersMayBeHandledWithSteeringTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "starts the header handling procedure towards the UPF as 29.244 says", told := [(feature "HeaderHandling", true), ("a PCC rule with the handling of payload headers is installed", true)], done := true }
  broken := { nfType := "SMF", deed := "has the handling of payload headers applied together with the traffic steering of 29.512 4.2.6.2.6", told := [(feature "HeaderHandling", true), ("the PDU session is home-routed in a visited PLMN", true), (feature "SFC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersMayBeHandledWithSteering.watch : Watch headersMayBeHandledWithSteering where read := policyDeeds "headers may be handled with steering"

/-- What the PCF does not do, and when. -/
def headersAndSteeringNeedTheirFeatureTable : List CommonDuty := [
  ⟨"has the handling of payload headers applied together with the traffic steering of 29.512 4.2.6.2.6", [["the PDU session is home-routed in a visited PLMN", (notSo (feature "SFC"))], ["the PDU session does not roam", (notSo (feature "TSC")), (notSo (feature "SFC"))]]⟩]

/-- For a home-routed session, the PCF orders the handling of payload headers together with traffic steering only with the feature SFC; without roaming, only with TSC or SFC. (`headersAndSteeringNeedTheirFeatureTable`) -/
abbrev headersAndSteeringNeedTheirFeature : Rule (PolicyDeed "headers and steering need their feature") where
  sources := [⟨"29.512", "4.2.6.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headersAndSteeringNeedTheirFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "has the handling of payload headers applied together with the traffic steering of 29.512 4.2.6.2.6", told := [("the PDU session is home-routed in a visited PLMN", true), (feature "SFC", false)], done := false }
  broken := { nfType := "PCF", deed := "has the handling of payload headers applied together with the traffic steering of 29.512 4.2.6.2.6", told := [("the PDU session does not roam", true), (feature "TSC", false), (feature "SFC", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersAndSteeringNeedTheirFeature.watch : Watch headersAndSteeringNeedTheirFeature where read := policyDeeds "headers and steering need their feature"

end FiveG.SmPolicy
