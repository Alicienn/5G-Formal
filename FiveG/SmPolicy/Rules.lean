import FiveG.Nrf.BootstrapApi
import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared
import FiveG.CommonData.Readings

/-! A PCC rule, beyond the table of its attributes: its place in the order of rules, its references, what does not go together (29.512 5.6.2.6), and the filters that it has (5.6.2.14, 5.6.3.3). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Nrf (entriesOf)

/-- `precedence` of a PCC rule is from 0 to 255, and from 70 to 99 for a PCC rule subject to reflective QoS. -/
abbrev precedenceIsInItsRange : Rule (CommonValue "precedence is in its range") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && (decimalNumber (x.text "precedence").toList).isSome
  demands x := (decimalNumber (x.text "precedence").toList).any fun n => n ≤ 255 && (!x.holds ["the PCC rule is subject to reflective QoS"] || (70 ≤ n && n ≤ 99))
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"precedence\":80}", told := [("the PCC rule is subject to reflective QoS", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"precedence\":10}", told := [("the PCC rule is subject to reflective QoS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceIsInItsRange.watch : Watch precedenceIsInItsRange where read := valuesInMessages policyBook "precedence is in its range"

/-- The PCC rule gives one of its TSCAI inputs with a burst arrival time window. -/
def hasBurstWindow (j : Json) : Bool := ["tscaiInputUl", "tscaiInputDl"].any fun n => hasAlong [n, "burstArrivalTimeWnd"] j

/-- A PCC rule with a `burstArrivalTimeWnd` in `tscaiInputUl` or `tscaiInputDl` has no `capBatAdaptation`. -/
abbrev burstWindowShutsOutAdaptation : Rule (CommonValue "burst window shuts out adaptation") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && (hasBurstWindow x.value || x.value.has "capBatAdaptation")
  demands x := !(hasBurstWindow x.value && x.value.has "capBatAdaptation")
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"capBatAdaptation\":true}" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"capBatAdaptation\":true,\"tscaiInputUl\":{\"burstArrivalTimeWnd\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstWindowShutsOutAdaptation.watch : Watch burstWindowShutsOutAdaptation where read := valuesInMessages policyBook "burst window shuts out adaptation"

/-- When EnQoSMon is not in use, `refQosMon` of a PCC rule has one element. -/
abbrev oneMonitoringDecisionWithoutEnQoSMon : Rule (CommonValue "one monitoring decision without en qo s mon") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && x.value.has "refQosMon" && x.text "refQosMon" != "null" && x.told.contains (feature "EnQoSMon", false)
  demands x := (valuesAlong ["refQosMon"] x.value).length == 1
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosMon\":[\"m1\"]}", told := [(feature "EnQoSMon", false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosMon\":[\"m1\",\"m2\"]}", told := [(feature "EnQoSMon", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneMonitoringDecisionWithoutEnQoSMon.watch : Watch oneMonitoringDecisionWithoutEnQoSMon where read := valuesInMessages policyBook "one monitoring decision without en qo s mon"

/-- The name of a service of the 5GC, as 29.510 writes it: small letters, digits and hyphens, beginning with `n`. -/
def isServiceName (s : String) : Bool := s.toList.head? == some 'n' && s.toList.contains '-' && s.toList.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-'

/-- The keys of `nscSuppFeats` are names of services as 29.510 has them: for Nsmf_EventExposure, `nsmf-event-exposure`. -/
abbrev consumerFeaturesAreKeyedByService : Rule (CommonValue "consumer features are keyed by service") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && x.value.has "nscSuppFeats"
  demands x := (entriesOf ((x.value.values "nscSuppFeats").headD .null)).all fun (k, _) => isServiceName k
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"nscSuppFeats\":{\"nsmf-event-exposure\":\"1\"}}" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"nscSuppFeats\":{\"Nsmf_EventExposure\":\"1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerFeaturesAreKeyedByService.watch : Watch consumerFeaturesAreKeyedByService where read := valuesInMessages policyBook "consumer features are keyed by service"

/-- What the SMF does because of the attributes of a PCC rule. For an MA PDU session, a decision on charging or usage without a second one for non-3GPP access holds for both accesses; with a second one, each holds for its access. -/
def pccRuleDuties : List CommonDuty := [
  ⟨"applies the PCC rule with the lower precedence value first", [["two PCC rules of the PDU session have precedence values"]]⟩,
  ⟨"uses the precedence of the PCF and not its preconfigured one", [["the PCF gave precedence for a PCC rule with appId"]]⟩,
  ⟨"uses the preconfigured precedence of the PCC rule", [["the PCF gave no precedence for a PCC rule with appId"]]⟩,
  ⟨"applies the charging decision of refChgData to both accesses", [["the PDU session is an MA PDU session", "refChgN3gData is absent"]]⟩,
  ⟨"applies the charging decision of refChgN3gData to non-3GPP access and that of refChgData to 3GPP access", [["the PDU session is an MA PDU session", "refChgN3gData is there"]]⟩,
  ⟨"applies the usage monitoring decision of refUmData to both accesses", [["the PDU session is an MA PDU session", "refUmN3gData is absent"]]⟩,
  ⟨"applies the usage monitoring decision of refUmN3gData to non-3GPP access and that of refUmData to 3GPP access", [["the PDU session is an MA PDU session", "refUmN3gData is there", "it is for a PCC rule"]]⟩,
  ⟨"prefers the alternative QoS parameter set that comes earlier in refAltQosParams", [["refAltQosParams has several sets"]]⟩]

/-- The SMF applies a PCC rule as its attributes say: the order of the rules, the charging and usage decisions of an MA PDU session by access, for a session rule too where its usage decision has no second one, and the order of the alternative QoS parameter sets (`pccRuleDuties`). -/
abbrev smfAppliesThePccRule : Rule (PolicyDeed "smf applies the pcc rule") where
  sources := [⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue pccRuleDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the PCC rule with the lower precedence value first", told := [("two PCC rules of the PDU session have precedence values", true)], done := true }
  broken := { nfType := "SMF", deed := "prefers the alternative QoS parameter set that comes earlier in refAltQosParams", told := [("refAltQosParams has several sets", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAppliesThePccRule.watch : Watch smfAppliesThePccRule where read := policyDeeds "smf applies the pcc rule"

/-- What the PCF does not do with a PCC rule. -/
def pccRuleLimits : List CommonDuty := [
  ⟨"changes the appId of a PCC rule", [["the PCF supplied an appId for the PCC rule"]]⟩,
  ⟨"gives the charging decision of refChgN3gData other values than that of refChgData, beside chgId", [["the PDU session is an MA PDU session"]]⟩]

/-- The PCF does not change the `appId` that it supplied for a PCC rule, and the charging decision for non-3GPP access has the same values as that of `refChgData`, all but `chgId` (`pccRuleLimits`). -/
abbrev pcfKeepsPccRulesConsistent : Rule (PolicyDeed "pcf keeps pcc rules consistent") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue pccRuleLimits
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "changes the appId of a PCC rule", told := [("the PCF supplied an appId for the PCC rule", true)], done := false }
  broken := { nfType := "PCF", deed := "gives the charging decision of refChgN3gData other values than that of refChgData, beside chgId", told := [("the PDU session is an MA PDU session", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfKeepsPccRulesConsistent.watch : Watch pcfKeepsPccRulesConsistent where read := policyDeeds "pcf keeps pcc rules consistent"

/-- What the SMF does not do with `easRedisInd`. -/
def rediscoveryLimits : List CommonDuty := [
  ⟨"applies the indication to discover the EAS again", [["the indication was applied", "the PCF has not given it again"]]⟩]

/-- Once `easRedisInd` was applied, it does not count any more: the SMF does not apply it again unless it is given again. -/
abbrev rediscoveryIsAppliedOnce : Rule (PolicyDeed "rediscovery is applied once") where
  sources := [⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue rediscoveryLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "applies the indication to discover the EAS again", told := [("the indication was applied", true), ("the PCF has not given it again", true)], done := false }
  broken := { nfType := "SMF", deed := "applies the indication to discover the EAS again", told := [("the indication was applied", true), ("the PCF has not given it again", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rediscoveryIsAppliedOnce.watch : Watch rediscoveryIsAppliedOnce where read := policyDeeds "rediscovery is applied once"

/-- What equal sharing keys allow. -/
def sharingFreedoms : List CommonDuty := [
  ⟨"lets the PCC rules share downlink resources", [["the PCC rules have the same sharingKeyDl"]]⟩, ⟨"lets the PCC rules share uplink resources", [["the PCC rules have the same sharingKeyUl"]]⟩]

/-- PCC rules whose QoS decisions have the same `sharingKeyDl` may share resources in downlink, and those with the same `sharingKeyUl` in uplink (`sharingFreedoms`). -/
abbrev equalKeysMayShare : Rule (PolicyDeed "equal keys may share") where
  sources := [⟨"29.512", "5.6.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue sharingFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "lets the PCC rules share downlink resources", told := [("the PCC rules have the same sharingKeyDl", true)], done := true }
  broken := { nfType := "SMF", deed := "lets the PCC rules share uplink resources", told := [("the PCC rules have the same sharingKeyUl", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalKeysMayShare.watch : Watch equalKeysMayShare where read := policyDeeds "equal keys may share"

/-! ## Filters -/

/-- In `ethFlowDescription` of a packet filter, `fDir` is DOWNLINK when it is there. When it was never given, the addresses are still those of the downlink direction. -/
abbrev ethernetFilterIsDownlink : Rule (CommonValue "ethernet filter is downlink") where
  sources := [⟨"29.512", "5.6.2.14"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "FlowInformation" && x.value.has "ethFlowDescription"
  demands x := ((valuesAlong ["ethFlowDescription", "fDir"] x.value).all fun v => plainText v == "DOWNLINK") && !x.told.contains ("the addresses are written for the downlink direction", false)
  respected := { type := "FlowInformation", value := readJson "{\"ethFlowDescription\":{\"ethType\":\"0800\",\"fDir\":\"DOWNLINK\"}}" }
  broken := { type := "FlowInformation", value := readJson "{\"ethFlowDescription\":{\"ethType\":\"0800\",\"fDir\":\"UPLINK\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetFilterIsDownlink.watch : Watch ethernetFilterIsDownlink where read := valuesInMessages policyBook "ethernet filter is downlink"

/-- A range of MAC addresses in a traffic filter needs the feature MacAddressRange: when it is not in use, `srcMacAddrEnd` and `destMacAddrEnd` are absent. -/
abbrev macRangesNeedTheirFeature : Rule (CommonValue "mac ranges need their feature") where
  sources := [⟨"29.512", "5.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "FlowInformation" && x.value.has "ethFlowDescription" && x.told.contains (feature "MacAddressRange", false)
  demands x := !hasAlong ["ethFlowDescription", "srcMacAddrEnd"] x.value && !hasAlong ["ethFlowDescription", "destMacAddrEnd"] x.value
  respected := { type := "FlowInformation", value := readJson "{\"ethFlowDescription\":{\"ethType\":\"0800\"}}", told := [(feature "MacAddressRange", false)] }
  broken := { type := "FlowInformation", value := readJson "{\"ethFlowDescription\":{\"ethType\":\"0800\",\"srcMacAddrEnd\":\"00-11-22-33-44-66\"}}", told := [(feature "MacAddressRange", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macRangesNeedTheirFeature.watch : Watch macRangesNeedTheirFeature where read := valuesInMessages policyBook "mac ranges need their feature"

/-- When the PCF leaves the direction UNSPECIFIED out of its filters: the network started the procedure, or the UE did and the SMF did not give this value. -/
def specifiedFilters : List (List String) := [["the network created the filter in a procedure that it started"], ["the filter belongs to a procedure that the UE started", "the SMF did not give UNSPECIFIED for it"]]

/-- The PCF gives a filter the direction UNSPECIFIED only in a procedure that the UE started and when it received this value from the SMF; never in a filter that the network creates in a procedure of its own (`specifiedFilters`). -/
abbrev directionStaysSpecified : Rule (CommonValue "direction stays specified") where
  sources := [⟨"29.512", "5.6.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := ["FlowDirection", "FlowDirectionRm"].contains x.type && specifiedFilters.any x.holds
  demands x := x.text != "UNSPECIFIED"
  respected := { type := "FlowDirection", value := readJson "\"DOWNLINK\"", told := [("the network created the filter in a procedure that it started", true)] }
  broken := { type := "FlowDirection", value := readJson "\"UNSPECIFIED\"", told := [("the filter belongs to a procedure that the UE started", true), ("the SMF did not give UNSPECIFIED for it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directionStaysSpecified.watch : Watch directionStaysSpecified where read := valuesInMessages policyBook "direction stays specified"

/-- How a filter with the direction UNSPECIFIED is applied. -/
def filterDuties : List CommonDuty := [
  ⟨"applies the filter to uplink traffic", [["the direction of the filter is UNSPECIFIED"]]⟩]

/-- For uplink traffic, a filter with the direction UNSPECIFIED is applied as if it were bidirectional when service data flows are detected. -/
abbrev unspecifiedFilterIsBidirectional : Rule (PolicyDeed "unspecified filter is bidirectional") where
  sources := [⟨"29.512", "5.6.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue filterDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the filter to uplink traffic", told := [("the direction of the filter is UNSPECIFIED", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the filter to uplink traffic", told := [("the direction of the filter is UNSPECIFIED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unspecifiedFilterIsBidirectional.watch : Watch unspecifiedFilterIsBidirectional where read := policyDeeds "unspecified filter is bidirectional"

end FiveG.SmPolicy
