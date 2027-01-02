import FiveG.SmPolicy.EnforcementWords

/-! How the PCF has traffic redirected, steered through service functions or to a local access of the data network, and applications detected, and what the SMF does with it (29.512 4.2.6.2.4, 4.2.6.2.6, 4.2.6.2.11). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Redirection -/

/-- What a value has, and when. -/
def redirectionStartsEnabledTable : List PolicyContent := [
  ⟨"TrafficControlData", ["the redirection is provisioned for the first time"], [(["redirectInfo", "redirectEnabled"], "true")]⟩]
example : contentsExist redirectionStartsEnabledTable = true := by decide +kernel

/-- When the PCF provisions a redirection for the first time, `redirectInfo` has `redirectEnabled` true. (`redirectionStartsEnabledTable`) -/
abbrev redirectionStartsEnabled : Rule (CommonValue "redirection starts enabled") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn redirectionStartsEnabledTable x).isEmpty
  demands x := hasContents redirectionStartsEnabledTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"redirectInfo\":{\"redirectEnabled\":true}}", told := [("the redirection is provisioned for the first time", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the redirection is provisioned for the first time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionStartsEnabled.watch : Watch redirectionStartsEnabled where read := valuesInMessages policyBook "redirection starts enabled"

/-- What a value may have, and when. -/
def redirectionMayBeSwitchedLaterTable : List PolicyContent := [
  ⟨"TrafficControlData", ["the update enables or disables the redirection"], [(["redirectInfo", "redirectEnabled"], "true"), (["redirectInfo", "redirectEnabled"], "false")]⟩]
example : contentsExist redirectionMayBeSwitchedLaterTable = true := by decide +kernel

/-- A later update of the redirection may have `redirectEnabled`, to enable it or to disable it. (`redirectionMayBeSwitchedLaterTable`) -/
abbrev redirectionMayBeSwitchedLater : Rule (CommonValue "redirection may be switched later") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn redirectionMayBeSwitchedLaterTable x).isEmpty
  demands x := hasContents redirectionMayBeSwitchedLaterTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"redirectInfo\":{\"redirectEnabled\":true}}", told := [("the update enables or disables the redirection", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the update enables or disables the redirection", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayBeSwitchedLater.watch : Watch redirectionMayBeSwitchedLater where read := valuesInMessages policyBook "redirection may be switched later"

/-- What a value may have, and when. -/
def redirectionMayGiveItsAddressTable : List PolicyContent := [
  ⟨"TrafficControlData", ["the PCF provides the redirect address"], [(["redirectInfo", "redirectAddressType"], "")]⟩,
  ⟨"TrafficControlData", ["the PCF provides the redirect address"], [(["redirectInfo", "redirectServerAddress"], "")]⟩]
example : contentsExist redirectionMayGiveItsAddressTable = true := by decide +kernel

/-- The redirect address may be given with its type and the address, if it is not one configured beforehand in the SMF or the UPF. (`redirectionMayGiveItsAddressTable`) -/
abbrev redirectionMayGiveItsAddress : Rule (CommonValue "redirection may give its address") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn redirectionMayGiveItsAddressTable x).isEmpty
  demands x := hasContents redirectionMayGiveItsAddressTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"redirectInfo\":{\"redirectAddressType\":\"x\",\"redirectServerAddress\":\"x\"}}", told := [("the PCF provides the redirect address", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the PCF provides the redirect address", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayGiveItsAddress.watch : Watch redirectionMayGiveItsAddress where read := valuesInMessages policyBook "redirection may give its address"

/-- What the PCF may do, and when. -/
def redirectionMayBeAskedForTable : List CommonDuty := [
  ⟨"provides redirect instructions for a dynamic PCC rule", [[(feature "ADC")]]⟩]

/-- With the feature ADC, the PCF may give redirect instructions for dynamic PCC rules. (`redirectionMayBeAskedForTable`) -/
abbrev redirectionMayBeAskedFor : Rule (PolicyDeed "redirection may be asked for") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled redirectionMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides redirect instructions for a dynamic PCC rule", told := [(feature "ADC", true)], done := true }
  broken := { nfType := "PCF", deed := "provides redirect instructions for a dynamic PCC rule", told := [(feature "ADC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayBeAskedFor.watch : Watch redirectionMayBeAskedFor where read := policyDeeds "redirection may be asked for"

/-- What the PCF does not do, and when. -/
def redirectionOrdersNeedTheirFeatureTable : List CommonDuty := [
  ⟨"provides redirect instructions for a dynamic PCC rule", [[(notSo (feature "ADC"))]]⟩,
  ⟨"provides additional redirect instructions in addRedirectInfo", [[(notSo (feature "ADCmultiRedirection"))], [(notSo "the flow information has the IPv4 address and IPv6 prefixes of the UE for the same application identity")]]⟩]

/-- Redirect instructions are given only with the feature ADC, and more than one of them at a time, in `addRedirectInfo`, only with the feature ADCmultiRedirection and for a rule whose flow information has an IPv4 address and IPv6 prefixes of the UE for the same application identity. (`redirectionOrdersNeedTheirFeatureTable`) -/
abbrev redirectionOrdersNeedTheirFeature : Rule (PolicyDeed "redirection orders need their feature") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled redirectionOrdersNeedTheirFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provides redirect instructions for a dynamic PCC rule", told := [(feature "ADC", false)], done := false }
  broken := { nfType := "PCF", deed := "provides additional redirect instructions in addRedirectInfo", told := [("the flow information has the IPv4 address and IPv6 prefixes of the UE for the same application identity", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionOrdersNeedTheirFeature.watch : Watch redirectionOrdersNeedTheirFeature where read := policyDeeds "redirection orders need their feature"

/-- What a value has, and when. -/
def redirectedRuleRefersToItsInstructionsTable : List PolicyContent := [
  ⟨"PccRule", ["it is a dynamic PCC rule", "redirection is to be applied to the PCC rule", (notSo "the reference was supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", ["the PCF gives redirect instructions with it"], [(["redirectInfo"], "")]⟩]
example : contentsExist redirectedRuleRefersToItsInstructionsTable = true := by decide +kernel

/-- The instructions for a redirection are in `redirectInfo` of traffic control data, and the dynamic PCC rule to redirect refers to this data. (`redirectedRuleRefersToItsInstructionsTable`) -/
abbrev redirectedRuleRefersToItsInstructions : Rule (CommonValue "redirected rule refers to its instructions") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn redirectedRuleRefersToItsInstructionsTable x).isEmpty
  demands x := hasContents redirectedRuleRefersToItsInstructionsTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refTcData\":[\"t1\"]}", told := [("it is a dynamic PCC rule", true), ("redirection is to be applied to the PCC rule", true), ("the reference was supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the PCF gives redirect instructions with it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedRuleRefersToItsInstructions.watch : Watch redirectedRuleRefersToItsInstructions where read := valuesInMessages policyBook "redirected rule refers to its instructions"

/-- What a value may have, and when. -/
def severalRedirectionsMayBeGivenTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "ADCmultiRedirection"), "the flow information has the IPv4 address and IPv6 prefixes of the UE for the same application identity"], [(["addRedirectInfo", "redirectEnabled"], "")]⟩]
example : contentsExist severalRedirectionsMayBeGivenTable = true := by decide +kernel

/-- With the feature ADCmultiRedirection, when the flow information of a dynamic PCC rule has an IPv4 address and IPv6 prefixes of the UE for the same application identity, `addRedirectInfo` may come with the redirection, with more than one RedirectInformation. (`severalRedirectionsMayBeGivenTable`) -/
abbrev severalRedirectionsMayBeGiven : Rule (CommonValue "several redirections may be given") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn severalRedirectionsMayBeGivenTable x).isEmpty
  demands x := hasContents severalRedirectionsMayBeGivenTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"addRedirectInfo\":{\"redirectEnabled\":\"x\"}}", told := [(feature "ADCmultiRedirection", true), ("the flow information has the IPv4 address and IPv6 prefixes of the UE for the same application identity", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "ADCmultiRedirection", true), ("the flow information has the IPv4 address and IPv6 prefixes of the UE for the same application identity", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalRedirectionsMayBeGiven.watch : Watch severalRedirectionsMayBeGiven where read := valuesInMessages policyBook "several redirections may be given"

/-- When `addRedirectInfo` is given, it has more than one RedirectInformation, and comes together with `redirectInfo`, which is in the same data or was supplied before. -/
abbrev additionalRedirectionsAreSeveral : Rule (CommonValue "additional redirections are several") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && countIn x.value "addRedirectInfo" != 0
  demands x := 2 ≤ countIn x.value "addRedirectInfo" && (x.value.has "redirectInfo" || holdsIn x [suppliedBefore "redirectInfo"])
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"redirectInfo\":{\"redirectEnabled\":true},\"addRedirectInfo\":[{\"redirectEnabled\":true},{\"redirectEnabled\":true}]}", told := [] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"redirectInfo\":{\"redirectEnabled\":true},\"addRedirectInfo\":[{\"redirectEnabled\":true}]}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalRedirectionsAreSeveral.watch : Watch additionalRedirectionsAreSeveral where read := valuesInMessages policyBook "additional redirections are several"

/-- What the SMF does, and when. -/
def redirectionIsOrderedTable : List CommonDuty := [
  ⟨"orders the UPF to redirect the traffic as 29.244 says", [["the dynamic PCC rule has redirectInfo", "the redirection is enabled"]]⟩,
  ⟨"uses the redirect address of the PCF and not the one configured beforehand", [["the dynamic PCC rule has redirectServerAddress"]]⟩,
  ⟨"has the redirection in the definition of the PCC rule", [["the PCC rule is predefined", "redirection applies to the PCC rule"]]⟩,
  ⟨"keeps the redirection active", [["the PCC rule is predefined", "redirection applies to the PCC rule", "the PCC rule is active"]]⟩]

/-- For a dynamic PCC rule with `redirectInfo`, the SMF orders the UPF to redirect the traffic as 29.244 says, and an address given in `redirectServerAddress` takes the place of the one configured beforehand. For a predefined PCC rule, the redirection is in the definition of the rule in the SMF or the UPF, and is active while the rule is. (`redirectionIsOrderedTable`) -/
abbrev redirectionIsOrdered : Rule (PolicyDeed "redirection is ordered") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled redirectionIsOrderedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "orders the UPF to redirect the traffic as 29.244 says", told := [("the dynamic PCC rule has redirectInfo", true), ("the redirection is enabled", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the redirection active", told := [("the PCC rule is predefined", true), ("redirection applies to the PCC rule", true), ("the PCC rule is active", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsOrdered.watch : Watch redirectionIsOrdered where read := policyDeeds "redirection is ordered"

/-- What the PCF does not do, and when. -/
def redirectionIsNotLeftOnTable : List CommonDuty := [
  ⟨"ends the redirection of the installed PCC rule", [[(notSo "the PCF gives the PCC rule a reference to traffic control data without redirectInfo"), (notSo "the PCF sets redirectEnabled to false in the traffic control data to which the PCC rule refers")]]⟩]

/-- To end the redirection of installed PCC rules, the PCF either gives the rule a reference to other traffic control data, existing or new, without `redirectInfo`, or sets `redirectEnabled` to false in the data to which the rule refers. It does not end the redirection in another way. (`redirectionIsNotLeftOnTable`) -/
abbrev redirectionIsNotLeftOn : Rule (PolicyDeed "redirection is not left on") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled redirectionIsNotLeftOnTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "ends the redirection of the installed PCC rule", told := [("the PCF gives the PCC rule a reference to traffic control data without redirectInfo", false), ("the PCF sets redirectEnabled to false in the traffic control data to which the PCC rule refers", false)], done := false }
  broken := { nfType := "PCF", deed := "ends the redirection of the installed PCC rule", told := [("the PCF gives the PCC rule a reference to traffic control data without redirectInfo", false), ("the PCF sets redirectEnabled to false in the traffic control data to which the PCC rule refers", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsNotLeftOn.watch : Watch redirectionIsNotLeftOn where read := policyDeeds "redirection is not left on"

/-- What the PCF does not do, and when. -/
def sharedRedirectionIsNotSwitchedOffTable : List CommonDuty := [
  ⟨"sets redirectEnabled to false in the traffic control data to which the PCC rule refers", [[(notSo "the PCF ends the redirection of all the PCC rules that refer to the traffic control data")]]⟩]

/-- The PCF sets `redirectEnabled` to false in shared traffic control data only if it ends the redirection of all the PCC rules that refer to this data. (`sharedRedirectionIsNotSwitchedOffTable`) -/
abbrev sharedRedirectionIsNotSwitchedOff : Rule (PolicyDeed "shared redirection is not switched off") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sharedRedirectionIsNotSwitchedOffTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "sets redirectEnabled to false in the traffic control data to which the PCC rule refers", told := [("the PCF ends the redirection of all the PCC rules that refer to the traffic control data", false)], done := false }
  broken := { nfType := "PCF", deed := "sets redirectEnabled to false in the traffic control data to which the PCC rule refers", told := [("the PCF ends the redirection of all the PCC rules that refer to the traffic control data", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedRedirectionIsNotSwitchedOff.watch : Watch sharedRedirectionIsNotSwitchedOff where read := policyDeeds "shared redirection is not switched off"

/-! ## What traffic steering may be for -/

/-- What the PCF may do, and when. -/
def steeringMayBeOrderedTable : List CommonDuty := [
  ⟨"has the traffic steered to service functions by the policy of the operator", [[(feature "TSC")]]⟩,
  ⟨"has the traffic steered to service functions by what an AF says on service function chaining", [[(feature "TSC"), (feature "SFC")]]⟩,
  ⟨"has the traffic routed to a local data network at the request of an AF", [[(feature "TSC")]]⟩,
  ⟨"asks for a common EAS or a common DNAI for the UEs of a traffic correlation", [[(feature "TSC"), (feature "CommonEASDNAI")]]⟩,
  ⟨"gives the endpoint of the NEF for notifications on the UEs of a traffic correlation", [[(feature "TSC"), (feature "CommonEASDNAI")]]⟩,
  ⟨"has the traffic steered to service functions and to a local data network at once", [[(feature "TSC"), (feature "SFC")]]⟩,
  ⟨"combines the handling of payload headers with the steering of traffic", [[(feature "TSC"), (feature "HeaderHandling"), "the PDU session does not roam"]]⟩,
  ⟨"combines the handling of payload headers with the service function chaining asked by an AF", [[(feature "TSC"), (feature "HeaderHandling"), "the PDU session is home-routed in a visited PLMN"]]⟩,
  ⟨"subscribes to events of the user plane path as 29.512 4.2.6.2.6.2 says", [[(feature "TSC"), (feature "UeSatUeComm")]]⟩]

/-- With the feature TSC, the PCF may have traffic steered to service functions in the N6-LAN or in services of 5G-LAN type, by the policy of the operator or, with the feature SFC, by what an AF says on service function chaining; and it may have traffic routed to a local data network at the request of an AF. With CommonEASDNAI it may also ask for a common EAS or a common DNAI for a set of UEs with the same traffic correlation, and give the NEF's endpoint for notifications on these UEs. With SFC it may order both steerings at once. With HeaderHandling it may combine the handling of payload headers with these steerings without roaming, and with the service function chaining asked by an AF for a home-routed session. With UeSatUeComm it may subscribe to events of the user plane path. (`steeringMayBeOrderedTable`) -/
abbrev steeringMayBeOrdered : Rule (PolicyDeed "steering may be ordered") where
  sources := [⟨"29.512", "4.2.6.2.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled steeringMayBeOrderedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has the traffic steered to service functions by the policy of the operator", told := [(feature "TSC", true)], done := true }
  broken := { nfType := "PCF", deed := "subscribes to events of the user plane path as 29.512 4.2.6.2.6.2 says", told := [(feature "TSC", true), (feature "UeSatUeComm", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringMayBeOrdered.watch : Watch steeringMayBeOrdered where read := policyDeeds "steering may be ordered"

/-- What the PCF does not do, and when. -/
def steeringNeedsItsFeatureTable : List CommonDuty := [
  ⟨"has the traffic steered to service functions by the policy of the operator", [[(notSo (feature "TSC"))], ["the PDU session breaks out locally in a visited PLMN"]]⟩,
  ⟨"has the traffic steered to service functions by what an AF says on service function chaining", [[(notSo (feature "TSC"))], [(notSo (feature "SFC"))], ["the PDU session breaks out locally in a visited PLMN"]]⟩,
  ⟨"has the traffic routed to a local data network at the request of an AF", [[(notSo (feature "TSC"))], ["the PDU session is home-routed in a visited PLMN"]]⟩,
  ⟨"asks for a common EAS or a common DNAI for the UEs of a traffic correlation", [[(notSo (feature "CommonEASDNAI"))]]⟩,
  ⟨"has the traffic steered to service functions and to a local data network at once", [[(notSo (feature "SFC"))]]⟩,
  ⟨"combines the handling of payload headers with the steering of traffic", [[(notSo (feature "HeaderHandling"))]]⟩,
  ⟨"combines the handling of payload headers with the service function chaining asked by an AF", [[(notSo (feature "HeaderHandling"))]]⟩]

/-- Traffic steering needs the feature TSC; the steering by what an AF says on service function chaining, and both steerings at once, need SFC too; the common EAS or DNAI needs CommonEASDNAI; the combination with the handling of payload headers needs HeaderHandling. Steering to service functions is for sessions without roaming or home-routed ones; steering to a local data network is for sessions without roaming or with local breakout. (`steeringNeedsItsFeatureTable`) -/
abbrev steeringNeedsItsFeature : Rule (PolicyDeed "steering needs its feature") where
  sources := [⟨"29.512", "4.2.6.2.6"⟩, ⟨"29.512", "4.2.6.2.6.1"⟩, ⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled steeringNeedsItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "has the traffic steered to service functions by the policy of the operator", told := [(feature "TSC", false)], done := false }
  broken := { nfType := "PCF", deed := "combines the handling of payload headers with the service function chaining asked by an AF", told := [(feature "HeaderHandling", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringNeedsItsFeature.watch : Watch steeringNeedsItsFeature where read := policyDeeds "steering needs its feature"

/-! ## Steering to service functions -/

/-- What a value has, and when. -/
def steeringToFunctionsHasItsPolicyTable : List PolicyContent := [
  ⟨"PccRule", ["it steers traffic to service functions", (notSo "the attributes were supplied before")], [(["appId"], ""), (["flowInfos"], "")]⟩,
  ⟨"PccRule", ["it steers traffic to service functions", (notSo "the attributes were supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", ["it steers traffic to service functions", (notSo "the attributes were supplied before")], [(["trafficSteeringPolIdDl"], ""), (["trafficSteeringPolIdUl"], "")]⟩]
example : contentsExist steeringToFunctionsHasItsPolicyTable = true := by decide +kernel

/-- To steer traffic to service functions, the PCC rule has its traffic in `appId` or `flowInfos` and a reference to traffic control data, and this data has a steering policy identity for the downlink, for the uplink, or for both. (`steeringToFunctionsHasItsPolicyTable`) -/
abbrev steeringToFunctionsHasItsPolicy : Rule (CommonValue "steering to functions has its policy") where
  sources := [⟨"29.512", "4.2.6.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn steeringToFunctionsHasItsPolicyTable x).isEmpty
  demands x := hasContents steeringToFunctionsHasItsPolicyTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"x\",\"refTcData\":[\"t1\"]}", told := [("it steers traffic to service functions", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("it steers traffic to service functions", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringToFunctionsHasItsPolicy.watch : Watch steeringToFunctionsHasItsPolicy where read := valuesInMessages policyBook "steering to functions has its policy"

/-- What the PCF does, and when. -/
def chainingRequestsFindTheirSessionTable : List CommonDuty := [
  ⟨"determines whether the PDU session is concerned by the service function chaining", [[(feature "SFC"), "the AF asks for service function chaining"]]⟩,
  ⟨"stores the steering information of the AF", [[(feature "SFC"), "the AF asks for service function chaining", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"does the session binding of 29.513 6.2", [[(feature "SFC"), "the AF asks for service function chaining", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"takes the steering information from the UDR as 29.519 says", [[(feature "SFC"), "the AF asks for service function chaining", (notSo "the AF request names the address or prefix of one UE or its MAC address")]]⟩,
  ⟨"authorizes the request on service function chaining", [[(feature "SFC"), "the AF asks for service function chaining"]]⟩,
  ⟨"takes the service function chaining indication of the UDR into account", [[(feature "SFC"), "the AF asks for service function chaining", "the UDR has the service function chaining indication"]]⟩,
  ⟨"generates PCC rules with the steering information", [[(feature "SFC"), "the AF asks for service function chaining", "the service function chaining indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"provides the traffic control data of the steering", [[(feature "SFC"), "the AF asks for service function chaining", "the service function chaining indication of the UDR allows PCC rules from the AF request"]]⟩]

/-- With the feature SFC, for a request of an AF on service function chaining, the PCF determines which sessions it concerns. If the request names the address or the prefix of one UE or its MAC address, the PCF stores the steering information and does the session binding of 29.513 6.2; otherwise it takes from the UDR, as 29.519 says, the steering information for a UE, for any UE or for an internal group of the SMF's request. The PCF then authorizes the request. It takes the indication of the UDR on service function chaining into account, if there is one, to determine whether PCC rules may come from the request. If they may, it generates PCC rules with the steering information and gives their traffic control data. (`chainingRequestsFindTheirSessionTable`) -/
abbrev chainingRequestsFindTheirSession : Rule (PolicyDeed "chaining requests find their session") where
  sources := [⟨"29.512", "4.2.6.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chainingRequestsFindTheirSessionTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether the PDU session is concerned by the service function chaining", told := [(feature "SFC", true), ("the AF asks for service function chaining", true)], done := true }
  broken := { nfType := "PCF", deed := "provides the traffic control data of the steering", told := [(feature "SFC", true), ("the AF asks for service function chaining", true), ("the service function chaining indication of the UDR allows PCC rules from the AF request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chainingRequestsFindTheirSession.watch : Watch chainingRequestsFindTheirSession where read := policyDeeds "chaining requests find their session"

/-- What the PCF does not do, and when. -/
def chainingNeedsItsPermissionTable : List CommonDuty := [
  ⟨"generates PCC rules with the steering information", [[(feature "SFC"), "the AF asks for service function chaining", "the UDR has the service function chaining indication", (notSo "the service function chaining indication of the UDR allows PCC rules from the AF request")]]⟩]

/-- The PCF generates no PCC rules from the request of an AF on service function chaining when the indication of the UDR does not allow it. (`chainingNeedsItsPermissionTable`) -/
abbrev chainingNeedsItsPermission : Rule (PolicyDeed "chaining needs its permission") where
  sources := [⟨"29.512", "4.2.6.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chainingNeedsItsPermissionTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "generates PCC rules with the steering information", told := [(feature "SFC", true), ("the AF asks for service function chaining", true), ("the UDR has the service function chaining indication", true), ("the service function chaining indication of the UDR allows PCC rules from the AF request", false)], done := false }
  broken := { nfType := "PCF", deed := "generates PCC rules with the steering information", told := [(feature "SFC", true), ("the AF asks for service function chaining", true), ("the UDR has the service function chaining indication", true), ("the service function chaining indication of the UDR allows PCC rules from the AF request", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chainingNeedsItsPermission.watch : Watch chainingNeedsItsPermission where read := policyDeeds "chaining needs its permission"

/-- What the PCF may do, and when. -/
def chainingMayUseTheAfsWordsTable : List CommonDuty := [
  ⟨"derives the steering policy identities from the service function chains of the AF", [[(feature "SFC"), "the AF asks for service function chaining", "the service function chaining indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"has the metadata of the AF in the traffic control data", [[(feature "SFC"), "the AF asks for service function chaining", "the service function chaining indication of the UDR allows PCC rules from the AF request", "the AF gives metadata"]]⟩,
  ⟨"gives the steering information by activating predefined PCC rules", [[]]⟩]

/-- The steering policy identities may be derived from the service function chain identities of the AF, the traffic control data may have the metadata of the AF, and the PCF may give the steering information by activating predefined PCC rules of the SMF. (`chainingMayUseTheAfsWordsTable`) -/
abbrev chainingMayUseTheAfsWords : Rule (PolicyDeed "chaining may use the afs words") where
  sources := [⟨"29.512", "4.2.6.2.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chainingMayUseTheAfsWordsTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the steering policy identities from the service function chains of the AF", told := [(feature "SFC", true), ("the AF asks for service function chaining", true), ("the service function chaining indication of the UDR allows PCC rules from the AF request", true)], done := true }
  broken := { nfType := "PCF", deed := "gives the steering information by activating predefined PCC rules", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chainingMayUseTheAfsWords.watch : Watch chainingMayUseTheAfsWords where read := policyDeeds "chaining may use the afs words"

/-! ## Requests of an AF for routing -/

/-- What the PCF does, and when. -/
def routingRequestsFindTheirSessionTable : List CommonDuty := [
  ⟨"determines whether the PDU session is concerned by the routing of traffic", [["the AF asks to influence the routing of traffic to a local access"]]⟩,
  ⟨"stores the routing information of the AF", [["the AF asks to influence the routing of traffic to a local access", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"does the session binding of 29.513 6.2", [["the AF asks to influence the routing of traffic to a local access", "the AF request names the address or prefix of one UE or its MAC address"]]⟩,
  ⟨"takes the routing information from the UDR as 29.519 says", [["the AF asks to influence the routing of traffic to a local access", (notSo "the AF request names the address or prefix of one UE or its MAC address")]]⟩,
  ⟨"authorizes the request on the routing of traffic", [["the AF asks to influence the routing of traffic to a local access"]]⟩,
  ⟨"takes the local routing indication of the UDR into account", [["the AF asks to influence the routing of traffic to a local access", "the UDR has the local routing indication"]]⟩,
  ⟨"generates PCC rules with the routing information", [["the AF asks to influence the routing of traffic to a local access", "the local routing indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"provides the PCC rules of the routing as 29.512 4.2.6.2.1 says", [["the AF asks to influence the routing of traffic to a local access", "the local routing indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"determines the traffic steering policy for each DNAI", [["the AF asks to influence the routing of traffic to a local access", "the local routing indication of the UDR allows PCC rules from the AF request"]]⟩,
  ⟨"derives the traffic steering policy identity from the routing profile of the AF", [["the AF asks to influence the routing of traffic to a local access", "the local routing indication of the UDR allows PCC rules from the AF request", "the AF gives a routing profile"]]⟩]

/-- For a request of an AF on the routing of traffic to a local access, the PCF determines which sessions it concerns. If the request names the address or the prefix of one UE or its MAC address, the PCF stores the routing information and does the session binding of 29.513 6.2; otherwise it takes from the UDR, as 29.519 says, the routing information for a UE, for any UE, for internal groups of the SMF's request or for subscriber categories. The PCF then authorizes the request and takes the local routing indication of the UDR into account, if there is one. If this allows it, PCC rules are generated from the request, and given as 4.2.6.2.1 says. (`routingRequestsFindTheirSessionTable`) -/
abbrev routingRequestsFindTheirSession : Rule (PolicyDeed "routing requests find their session") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled routingRequestsFindTheirSessionTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether the PDU session is concerned by the routing of traffic", told := [("the AF asks to influence the routing of traffic to a local access", true)], done := true }
  broken := { nfType := "PCF", deed := "derives the traffic steering policy identity from the routing profile of the AF", told := [("the AF asks to influence the routing of traffic to a local access", true), ("the local routing indication of the UDR allows PCC rules from the AF request", true), ("the AF gives a routing profile", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingRequestsFindTheirSession.watch : Watch routingRequestsFindTheirSession where read := policyDeeds "routing requests find their session"

/-- What the PCF does not do, and when. -/
def routingNeedsItsPermissionTable : List CommonDuty := [
  ⟨"generates PCC rules with the routing information", [["the AF asks to influence the routing of traffic to a local access", "the UDR has the local routing indication", (notSo "the local routing indication of the UDR allows PCC rules from the AF request")]]⟩]

/-- The PCF generates no PCC rules from the request of an AF on routing when the local routing indication of the UDR does not allow it. (`routingNeedsItsPermissionTable`) -/
abbrev routingNeedsItsPermission : Rule (PolicyDeed "routing needs its permission") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled routingNeedsItsPermissionTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "generates PCC rules with the routing information", told := [("the AF asks to influence the routing of traffic to a local access", true), ("the UDR has the local routing indication", true), ("the local routing indication of the UDR allows PCC rules from the AF request", false)], done := false }
  broken := { nfType := "PCF", deed := "generates PCC rules with the routing information", told := [("the AF asks to influence the routing of traffic to a local access", true), ("the UDR has the local routing indication", true), ("the local routing indication of the UDR allows PCC rules from the AF request", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingNeedsItsPermission.watch : Watch routingNeedsItsPermission where read := policyDeeds "routing needs its permission"

/-- What a value has, and when. -/
def routedTrafficHasItsPlacesTable : List PolicyContent := [
  ⟨"PccRule", ["it routes traffic to a local access at the request of an AF", (notSo "the attributes were supplied before")], [(["flowInfos"], ""), (["appId"], "")]⟩,
  ⟨"PccRule", ["it routes traffic to a local access at the request of an AF", (notSo "the attributes were supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", ["it routes traffic to a local access at the request of an AF", (notSo "the attributes were supplied before")], [(["routeToLocs", "dnai"], "")]⟩,
  ⟨"TrafficControlData", ["it routes traffic to a local access at the request of an AF", (notSo "the attributes were supplied before")], [(["routeToLocs", "routeProfId"], ""), (["routeToLocs", "routeInfo"], "")]⟩,
  ⟨"TrafficControlData", ["it routes traffic to a local access at the request of an AF", (feature "AF_latency"), "the maximum user plane latency is available"], [(["maxAllowedUpLat"], "")]⟩,
  ⟨"TrafficControlData", ["it routes traffic to a local access at the request of an AF", (feature "EASIPreplacement"), "information on the replacement of EAS addresses is available"], [(["easIpReplaceInfos", "source"], "")]⟩]
example : contentsExist routedTrafficHasItsPlacesTable = true := by decide +kernel

/-- For the routing to a local access, the PCC rule has its traffic in `flowInfos` or `appId`, and its traffic control data lists the places in `routeToLocs`, each with its DNAI and with a steering policy identity in `routeProfId`, explicit N6 routing in `routeInfo`, or both; with the feature AF_latency it has the maximum latency, and with EASIPreplacement the replacement of EAS addresses, when they are available. (`routedTrafficHasItsPlacesTable`) -/
abbrev routedTrafficHasItsPlaces : Rule (CommonValue "routed traffic has its places") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn routedTrafficHasItsPlacesTable x).isEmpty
  demands x := hasContents routedTrafficHasItsPlacesTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"refTcData\":[\"t1\"]}", told := [("it routes traffic to a local access at the request of an AF", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("it routes traffic to a local access at the request of an AF", true), (feature "EASIPreplacement", true), ("information on the replacement of EAS addresses is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routedTrafficHasItsPlaces.watch : Watch routedTrafficHasItsPlaces where read := valuesInMessages policyBook "routed traffic has its places"

/-- Each entry of `routeToLocs` has a DNAI, and a steering policy identity, explicit N6 routing, or both. -/
abbrev everyPlaceHasItsPolicy : Rule (CommonValue "every place has its policy") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && countIn x.value "routeToLocs" != 0
  demands x := (valuesThrough ["routeToLocs"] x.value).all fun l => l.has "dnai" && (l.has "routeProfId" || l.has "routeInfo")
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"routeToLocs\":[{\"dnai\":\"edge1\",\"routeProfId\":\"p1\"},{\"dnai\":\"edge1\",\"routeInfo\":{\"portNumber\":1}}]}", told := [] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"routeToLocs\":[{\"dnai\":\"edge1\",\"routeProfId\":\"p1\"},{\"dnai\":\"edge2\"}]}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyPlaceHasItsPolicy.watch : Watch everyPlaceHasItsPolicy where read := valuesInMessages policyBook "every place has its policy"

/-- What the PCF may do, and when. -/
def doubleRoutingMayBeSplitTable : List CommonDuty := [
  ⟨"has one entry of routeToLocs with both for the DNAI", [["the AF gives a routing profile and N6 routing information for the DNAI"]]⟩,
  ⟨"has two entries of routeToLocs for the DNAI, one with each", [["the AF gives a routing profile and N6 routing information for the DNAI"]]⟩]

/-- When the AF gives both a routing profile and N6 routing for a DNAI, the PCF may put them in one entry of `routeToLocs`, or in two entries with the same DNAI, one with `routeProfId` and the other with `routeInfo`. (`doubleRoutingMayBeSplitTable`) -/
abbrev doubleRoutingMayBeSplit : Rule (PolicyDeed "double routing may be split") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled doubleRoutingMayBeSplitTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has one entry of routeToLocs with both for the DNAI", told := [("the AF gives a routing profile and N6 routing information for the DNAI", true)], done := true }
  broken := { nfType := "PCF", deed := "has two entries of routeToLocs for the DNAI, one with each", told := [("the AF gives a routing profile and N6 routing information for the DNAI", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doubleRoutingMayBeSplit.watch : Watch doubleRoutingMayBeSplit where read := policyDeeds "double routing may be split"

/-! ## Events for the AF -/

/-- What a value has, and when. -/
def eventsOfTheAfAreInTheirAttributeTable : List PolicyContent := [
  ⟨"PccRule", ["it asks for events for an AF", (notSo "the attributes were supplied before")], [(["flowInfos"], ""), (["appId"], "")]⟩,
  ⟨"PccRule", ["it asks for events for an AF", (notSo "the attributes were supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for changes of the user plane path", (notSo "the attributes were supplied before")], [(["upPathChgEvent", "notificationUri"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for changes of the user plane path", (notSo "the attributes were supplied before")], [(["upPathChgEvent", "notifCorreId"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for the outcome of the traffic routing requirements", (notSo "the attributes were supplied before"), (feature "TraffRouteReqOutcome")], [(["outcomeEvent", "notificationUri"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for the outcome of the traffic routing requirements", (notSo "the attributes were supplied before"), (feature "TraffRouteReqOutcome")], [(["outcomeEvent", "notifCorreId"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for failures of simultaneous connectivity", (notSo "the attributes were supplied before"), (feature "SimConnFailure")], [(["simConnFailEvent", "notificationUri"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for failures of simultaneous connectivity", (notSo "the attributes were supplied before"), (feature "SimConnFailure")], [(["simConnFailEvent", "notifCorreId"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for changes of the user plane path", (notSo "the attributes were supplied before")], [(["upPathChgEvent", "dnaiChgType"], "")]⟩,
  ⟨"TrafficControlData", ["the AF asks for changes of the user plane path", "an acknowledgement of the AF is expected", (feature "URLLC")], [(["upPathChgEvent", "afAckInd"], "true")]⟩,
  ⟨"TrafficControlData", ["the AF asks for changes of the user plane path", "an acknowledgement of the AF is expected", (feature "UeSatUeComm")], [(["upPathChgEvent", "afAckInd"], "true")]⟩]
example : contentsExist eventsOfTheAfAreInTheirAttributeTable = true := by decide +kernel

/-- When an AF asks for events, the PCC rule has its traffic in `flowInfos` or `appId`, and its traffic control data has the subscription: `upPathChgEvent` for changes of the user plane path, `outcomeEvent` for the outcome of the routing requirements, `simConnFailEvent` for failures of simultaneous connectivity. Each has the notification URI and the correlation identity, for the second with the feature TraffRouteReqOutcome and for the third with SimConnFailure; the first has the type of notification too, and with URLLC or UeSatUeComm whether an acknowledgement of the AF is expected, when one is. (`eventsOfTheAfAreInTheirAttributeTable`) -/
abbrev eventsOfTheAfAreInTheirAttribute : Rule (CommonValue "events of the af are in their attribute") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn eventsOfTheAfAreInTheirAttributeTable x).isEmpty
  demands x := hasContents eventsOfTheAfAreInTheirAttributeTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"refTcData\":[\"t1\"]}", told := [("it asks for events for an AF", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the AF asks for changes of the user plane path", true), ("an acknowledgement of the AF is expected", true), (feature "UeSatUeComm", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsOfTheAfAreInTheirAttribute.watch : Watch eventsOfTheAfAreInTheirAttribute where read := valuesInMessages policyBook "events of the af are in their attribute"

/-- What a value passes on of what its sender knows, and when. -/
def eventsGoWhereTheRequestSaysTable : List PolicyGift := [
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "upPathChgNotifUri of TrafficInfluData for upPathChgEvent", [["upPathChgEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "upPathChgNotifCorreId of TrafficInfluData for upPathChgEvent", [["upPathChgEvent", "notifCorreId"]]⟩,
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "notifUri of TrafficInfluData for outcomeEvent", [["outcomeEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "notifCorreId of TrafficInfluData for outcomeEvent", [["outcomeEvent", "notifCorreId"]]⟩,
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "notifUri of TrafficInfluData for simConnFailEvent", [["simConnFailEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF took the routing information from the UDR"], "notifCorreId of TrafficInfluData for simConnFailEvent", [["simConnFailEvent", "notifCorreId"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5", (notSo "the request comes from the P-CSCF and the feature UeSatUeComm is in use")], "notification URI of upPathChgSub in AfRoutingRequirement", [["upPathChgEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5", (notSo "the request comes from the P-CSCF and the feature UeSatUeComm is in use")], "notification correlation of upPathChgSub in AfRoutingRequirement", [["upPathChgEvent", "notifCorreId"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5"], "notification URI of outcomeSub in AfRoutingRequirement", [["outcomeEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5"], "notification correlation of outcomeSub in AfRoutingRequirement", [["outcomeEvent", "notifCorreId"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5"], "notification URI of simConnFailSub in AfRoutingRequirement", [["simConnFailEvent", "notificationUri"]]⟩,
  ⟨"TrafficControlData", ["the PCF received the routing information from the AF over N5"], "notification correlation of simConnFailSub in AfRoutingRequirement", [["simConnFailEvent", "notifCorreId"]]⟩]
example : giftsExist eventsGoWhereTheRequestSaysTable = true := by decide +kernel

/-- The notification URI and the correlation identity of each subscription are those of the request, so that the AF recognizes it. From the UDR, they are `upPathChgNotifUri` and `upPathChgNotifCorreId` of TrafficInfluData for changes of the path, and its `notifUri` and `notifCorreId` for the two other events. From the AF over N5, they are those of `upPathChgSub`, `outcomeSub` and `simConnFailSub` of AfRoutingRequirement; a request of the P-CSCF with the feature UeSatUeComm is apart. `known`: the value, named after its place. (`eventsGoWhereTheRequestSaysTable`) -/
abbrev eventsGoWhereTheRequestSays : Rule (CommonValue "events go where the request says") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn eventsGoWhereTheRequestSaysTable x).isEmpty
  demands x := passesOn eventsGoWhereTheRequestSaysTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"upPathChgEvent\":{\"notificationUri\":\"https://af.example.com/up\"}}", told := [("the PCF took the routing information from the UDR", true)], known := [("upPathChgNotifUri of TrafficInfluData for upPathChgEvent", "\"https://af.example.com/up\"")] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"simConnFailEvent\":{\"notifCorreId\":\"x\"}}", told := [("the PCF received the routing information from the AF over N5", true)], known := [("notification correlation of simConnFailSub in AfRoutingRequirement", "\"c7\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsGoWhereTheRequestSays.watch : Watch eventsGoWhereTheRequestSays where read := valuesInMessages policyBook "events go where the request says"

/-- What the PCF does, and when. -/
def satelliteEventsComeToThePcfTable : List CommonDuty := [
  ⟨"makes a notification address and a correlation identity of its own for upPathChgEvent", [["the PCF received the routing information from the AF over N5", "the request comes from the P-CSCF and the feature UeSatUeComm is in use"]]⟩]

/-- With the feature UeSatUeComm, when the routing information comes from an AF that is a P-CSCF, the PCF makes a notification address and a correlation identity of its own and sets them in `upPathChgEvent`. (`satelliteEventsComeToThePcfTable`) -/
abbrev satelliteEventsComeToThePcf : Rule (PolicyDeed "satellite events come to the pcf") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled satelliteEventsComeToThePcfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes a notification address and a correlation identity of its own for upPathChgEvent", told := [("the PCF received the routing information from the AF over N5", true), ("the request comes from the P-CSCF and the feature UeSatUeComm is in use", true)], done := true }
  broken := { nfType := "PCF", deed := "makes a notification address and a correlation identity of its own for upPathChgEvent", told := [("the PCF received the routing information from the AF over N5", true), ("the request comes from the P-CSCF and the feature UeSatUeComm is in use", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteEventsComeToThePcf.watch : Watch satelliteEventsComeToThePcf where read := policyDeeds "satellite events come to the pcf"

/-- What a value may have, and when. -/
def featuresOfTheAfMayBePassedOnTable : List PolicyContent := [
  ⟨"PccRule", ["the NEF or the AF told its features for the event exposure of the SMF"], [(["nscSuppFeats"], "")]⟩]
example : contentsExist featuresOfTheAfMayBePassedOnTable = true := by decide +kernel

/-- When the NEF or the AF told which features it supports of the event exposure of the SMF, the PCF may give them in `nscSuppFeats` of the PCC rule. (`featuresOfTheAfMayBePassedOnTable`) -/
abbrev featuresOfTheAfMayBePassedOn : Rule (CommonValue "features of the af may be passed on") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn featuresOfTheAfMayBePassedOnTable x).isEmpty
  demands x := hasContents featuresOfTheAfMayBePassedOnTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"nscSuppFeats\":{\"nsmf-event-exposure\":\"1\"}}", told := [("the NEF or the AF told its features for the event exposure of the SMF", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the NEF or the AF told its features for the event exposure of the SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresOfTheAfMayBePassedOn.watch : Watch featuresOfTheAfMayBePassedOn where read := valuesInMessages policyBook "features of the af may be passed on"

/-! ## Further wishes of an AF -/

/-- What a value has, and when. -/
def wishesOfTheAfAreInTheRuleTable : List PolicyContent := [
  ⟨"PccRule", ["the AF request says that the application cannot be relocated"], [(["flowInfos"], ""), (["appId"], "")]⟩,
  ⟨"PccRule", ["the AF request says that the application cannot be relocated"], [(["appReloc"], "true")]⟩,
  ⟨"PccRule", [(feature "EASDiscovery"), "the AF request says that the EAS has to be discovered again"], [(["appId"], "")]⟩,
  ⟨"PccRule", [(feature "EASDiscovery"), "the AF request says that the EAS has to be discovered again"], [(["easRedisInd"], "true")]⟩,
  ⟨"PccRule", [(feature "URLLC"), "the AF request says that the preservation of the IP address should be considered"], [(["addrPreserInd"], "true")]⟩,
  ⟨"TrafficControlData", ["the AF request says that sessions are to be correlated by a common DNAI for the traffic"], [(["traffCorreInd"], "true")]⟩]
example : contentsExist wishesOfTheAfAreInTheRuleTable = true := by decide +kernel

/-- What an AF asks for its traffic is in the PCC rule or in its traffic control data: no relocation of the application, with the traffic in `flowInfos` or `appId` and `appReloc` true; a new discovery of the EAS, with the feature EASDiscovery, with the traffic in `appId` and `easRedisInd` true; the preservation of the IP address, with URLLC, with `addrPreserInd` true; the correlation of sessions by a common DNAI, with `traffCorreInd` true. (`wishesOfTheAfAreInTheRuleTable`) -/
abbrev wishesOfTheAfAreInTheRule : Rule (CommonValue "wishes of the af are in the rule") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn wishesOfTheAfAreInTheRuleTable x).isEmpty
  demands x := hasContents wishesOfTheAfAreInTheRuleTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"appReloc\":true}", told := [("the AF request says that the application cannot be relocated", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the AF request says that sessions are to be correlated by a common DNAI for the traffic", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wishesOfTheAfAreInTheRule.watch : Watch wishesOfTheAfAreInTheRule where read := valuesInMessages policyBook "wishes of the af are in the rule"

/-- What a value may have, and when. -/
def wishesOfTheAfMayBeInTheRuleTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "SimultConnectivity"), "the AF request says that simultaneous connectivity may be kept for a while"], [(["simConnInd"], "true")]⟩,
  ⟨"TrafficControlData", [(feature "SimultConnectivity"), "the AF request says that simultaneous connectivity may be kept for a while", "the AF request says that simultaneous connectivity may end after a time of inactivity"], [(["simConnTerm"], "")]⟩,
  ⟨"TrafficControlData", [(feature "N6DelayMeasurement"), "the AF request says that the N6 delay is to be considered"], [(["n6DelayInd"], "true")]⟩]
example : contentsExist wishesOfTheAfMayBeInTheRuleTable = true := by decide +kernel

/-- Other wishes of an AF may be in the traffic control data: connectivity to the source and the target PSA at once during an edge relocation, and how long the source may be inactive before it ends, with the feature SimultConnectivity; the consideration of the N6 delay, with N6DelayMeasurement. (`wishesOfTheAfMayBeInTheRuleTable`) -/
abbrev wishesOfTheAfMayBeInTheRule : Rule (CommonValue "wishes of the af may be in the rule") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn wishesOfTheAfMayBeInTheRuleTable x).isEmpty
  demands x := hasContents wishesOfTheAfMayBeInTheRuleTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"simConnInd\":true}", told := [(feature "SimultConnectivity", true), ("the AF request says that simultaneous connectivity may be kept for a while", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "N6DelayMeasurement", true), ("the AF request says that the N6 delay is to be considered", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wishesOfTheAfMayBeInTheRule.watch : Watch wishesOfTheAfMayBeInTheRule where read := valuesInMessages policyBook "wishes of the af may be in the rule"

/-- What a value has, and when. -/
def correlationHasItsPartsTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that sessions are to be correlated by a common DNAI for the traffic"], [(["tfcCorreInfo", "corrType"], "COMMON_DNAI")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that sessions are to be correlated by a common DNAI for the traffic"], [(["tfcCorreInfo", "tfcCorrId"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that sessions are to be correlated by a common DNAI for the traffic", "the NEF added its own information to be notified of the UEs of the traffic correlation"], [(["tfcCorreInfo", "notifUri"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that sessions are to be correlated by a common DNAI for the traffic", "the NEF added its own information to be notified of the UEs of the traffic correlation"], [(["tfcCorreInfo", "notifCorrId"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that a common EAS is to be selected"], [(["tfcCorreInfo", "corrType"], "COMMON_EAS")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that a common EAS is to be selected"], [(["tfcCorreInfo", "tfcCorrId"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that a common EAS is to be selected"], [(["tfcCorreInfo", "comEasIpv4Addr"], ""), (["tfcCorreInfo", "comEasIpv6Addr"], ""), (["tfcCorreInfo", "fqdnRange"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that a common EAS is to be selected", "the NEF added its own information to be notified of the UEs of the traffic correlation"], [(["tfcCorreInfo", "notifUri"], "")]⟩,
  ⟨"TrafficControlData", [(feature "CommonEASDNAI"), "the AF gives information on traffic correlation", "the AF request says that a common EAS is to be selected", "the NEF added its own information to be notified of the UEs of the traffic correlation"], [(["tfcCorreInfo", "notifCorrId"], "")]⟩]

/-- With the feature CommonEASDNAI, `tfcCorreInfo` has the identity of the set of UEs in `tfcCorrId`, and `corrType` COMMON_DNAI when the AF asks for a common DNAI, or COMMON_EAS when it asks for a common EAS, then with the addresses of this EAS, the range of FQDNs, or both. If the NEF added its own information to be notified, the address and the correlation of these notifications are there too. (`correlationHasItsPartsTable`) -/
abbrev correlationHasItsParts : Rule (CommonValue "correlation has its parts") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn correlationHasItsPartsTable x).isEmpty
  demands x := hasContents correlationHasItsPartsTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"traffCorreInd\":true,\"tfcCorreInfo\":{\"corrType\":\"COMMON_DNAI\",\"tfcCorrId\":\"g7\"}}", told := [(feature "CommonEASDNAI", true), ("the AF gives information on traffic correlation", true), ("the AF request says that sessions are to be correlated by a common DNAI for the traffic", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "CommonEASDNAI", true), ("the AF gives information on traffic correlation", true), ("the AF request says that a common EAS is to be selected", true), ("the NEF added its own information to be notified of the UEs of the traffic correlation", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationHasItsParts.watch : Watch correlationHasItsParts where read := valuesInMessages policyBook "correlation has its parts"

/-- What the PCF does, and when. -/
def validityIsEvaluatedTable : List CommonDuty := [
  ⟨"evaluates the temporal validity condition", [["the AF request has a temporal validity condition"]]⟩,
  ⟨"has the PCC rules of the AF request installed", [["the AF request has a temporal validity condition", "the temporal validity condition is fulfilled"]]⟩,
  ⟨"has the PCC rules of the AF request removed", [["the AF request has a temporal validity condition", "the temporal validity condition is no longer fulfilled"]]⟩,
  ⟨"considers the latest known location of the UE for the PCC rules", [["the AF request has a spatial validity condition"]]⟩,
  ⟨"asks for reports on the presence of the UE in an area of interest as 29.512 4.2.2.13 and 4.2.3.19 say", [["the AF request has a spatial validity condition"]]⟩,
  ⟨"has the PCC rules of the AF request installed", [["the AF request has a spatial validity condition", "the SMF reported that the UE entered the area of interest"]]⟩,
  ⟨"lets the policies of the PDU session go before the general ones", [["policies for the PDU session and for several PDU sessions exist"]]⟩]

/-- With a temporal validity condition, the PCF evaluates it and has the SMF install or remove the PCC rules accordingly. With a spatial one, it determines the PCC rules from the latest known location of the UE, and asks the SMF, as 4.2.2.13 and 4.2.3.19 say, to report when the UE enters or leaves an area of interest; when the UE entered this area, the PCF gives the PCC rules. Policies for the session come before general ones for several sessions. (`validityIsEvaluatedTable`) -/
abbrev validityIsEvaluated : Rule (PolicyDeed "validity is evaluated") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled validityIsEvaluatedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "evaluates the temporal validity condition", told := [("the AF request has a temporal validity condition", true)], done := true }
  broken := { nfType := "PCF", deed := "lets the policies of the PDU session go before the general ones", told := [("policies for the PDU session and for several PDU sessions exist", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityIsEvaluated.watch : Watch validityIsEvaluated where read := policyDeeds "validity is evaluated"

/-- What the PCF may do, and when. -/
def areaOfInterestMayBeSmallerTable : List CommonDuty := [
  ⟨"subscribes to the whole area of the spatial validity condition", [["the AF request has a spatial validity condition"]]⟩,
  ⟨"subscribes to a part of the area of the spatial validity condition chosen by the latest known location", [["the AF request has a spatial validity condition"]]⟩,
  ⟨"removes the PCC rules of the AF request", [["the AF request has a spatial validity condition", "the SMF reported that the UE left the area of interest"]]⟩,
  ⟨"provides updated PCC rules for the AF request", [["the AF request has a spatial validity condition", "the SMF reported that the UE left the area of interest"]]⟩]

/-- The area of interest may be that of the spatial condition or a part of it chosen by the latest known location. When the UE left the area, the PCF may remove the PCC rules or give updated ones. (`areaOfInterestMayBeSmallerTable`) -/
abbrev areaOfInterestMayBeSmaller : Rule (PolicyDeed "area of interest may be smaller") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled areaOfInterestMayBeSmallerTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "subscribes to the whole area of the spatial validity condition", told := [("the AF request has a spatial validity condition", true)], done := true }
  broken := { nfType := "PCF", deed := "provides updated PCC rules for the AF request", told := [("the AF request has a spatial validity condition", true), ("the SMF reported that the UE left the area of interest", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaOfInterestMayBeSmaller.watch : Watch areaOfInterestMayBeSmaller where read := policyDeeds "area of interest may be smaller"

/-- What the SMF does, and when. -/
def presenceInTheAreaIsReportedTable : List CommonDuty := [
  ⟨"notifies the PCF of the presence of the UE in the area of interest", [["the UE entered the area of interest"], ["the UE left the area of interest"]]⟩]

/-- When the UE enters or leaves the area of interest to which the PCF subscribed for the routing of traffic, the SMF notifies the PCF. (`presenceInTheAreaIsReportedTable`) -/
abbrev presenceInTheAreaIsReported : Rule (PolicyDeed "presence in the area is reported") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled presenceInTheAreaIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the PCF of the presence of the UE in the area of interest", told := [("the UE entered the area of interest", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the PCF of the presence of the UE in the area of interest", told := [("the UE left the area of interest", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceInTheAreaIsReported.watch : Watch presenceInTheAreaIsReported where read := policyDeeds "presence in the area is reported"

/-! ## What the SMF does with the routing of traffic -/

/-- What the SMF does, and when. -/
def routingBindsTheSmfTable : List CommonDuty := [
  ⟨"keeps the DNAI first selected for the traffic of the application", [["the PCC rule has appReloc true"]]⟩,
  ⟨"uses the one DNAI of routeToLocs as the common DNAI", [["corrType is COMMON_DNAI", "routeToLocs has only one DNAI"]]⟩,
  ⟨"configures the PSA UPF to put the source address in packets to the UE and the target address in packets to the data network", [["the SMF has the PSA UPF replace the EAS addresses"]]⟩,
  ⟨"configures the PSA UPF for one creation and one removal of outer headers in each direction", [["the SMF has the PSA UPF replace the EAS addresses"]]⟩,
  ⟨"notifies the information determined for the UEs of the traffic correlation", [["tfcCorreInfo has notifUri and notifCorrId"]]⟩]

/-- When application relocation is not possible, the SMF makes sure that no change of DNAI happens for the traffic once one is selected. For a common DNAI with the one DNAI of `routeToLocs`, it uses this DNAI. It configures the PSA UPF for the replacement of EAS addresses so that one outer header is created and one removed in each direction: packets to the UE carry the `source` address and packets to the data network the `target` address. With the NEF's address for notifications in `tfcCorreInfo`, it notifies what the 5GC determined for the UEs of the correlation. (`routingBindsTheSmfTable`) -/
abbrev routingBindsTheSmf : Rule (PolicyDeed "routing binds the smf") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled routingBindsTheSmfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the DNAI first selected for the traffic of the application", told := [("the PCC rule has appReloc true", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the information determined for the UEs of the traffic correlation", told := [("tfcCorreInfo has notifUri and notifCorrId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingBindsTheSmf.watch : Watch routingBindsTheSmf where read := policyDeeds "routing binds the smf"

/-- What the SMF does not do, and when. -/
def dnaiOfAFixedApplicationStaysTable : List CommonDuty := [
  ⟨"changes the DNAI of the traffic", [["the PCC rule has appReloc true", "a DNAI was already selected for the application"]]⟩]

/-- When application relocation is not possible, the DNAI for the traffic does not change once it was selected. (`dnaiOfAFixedApplicationStaysTable`) -/
abbrev dnaiOfAFixedApplicationStays : Rule (PolicyDeed "dnai of afixed application stays") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled dnaiOfAFixedApplicationStaysTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "changes the DNAI of the traffic", told := [("the PCC rule has appReloc true", true), ("a DNAI was already selected for the application", true)], done := false }
  broken := { nfType := "SMF", deed := "changes the DNAI of the traffic", told := [("the PCC rule has appReloc true", true), ("a DNAI was already selected for the application", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnaiOfAFixedApplicationStays.watch : Watch dnaiOfAFixedApplicationStays where read := policyDeeds "dnai of afixed application stays"

/-- What the SMF should do, and when. -/
def routingGuidesTheSmfTable : List CommonDuty := [
  ⟨"preserves the IP address of the UE", [["the PDU session is of IP type", "the PCC rule has addrPreserInd true"]]⟩,
  ⟨"selects a common DNAI of routeToLocs for the traffic", [["traffic control data of a set of PCC rules has traffCorreInd true"], ["corrType is COMMON_DNAI"]]⟩,
  ⟨"compares fqdnRange with the FQDN received from the EASDF", [["corrType is COMMON_EAS", "tfcCorreInfo has fqdnRange"]]⟩]

/-- For a session of IP type with `addrPreserInd` true, the SMF should keep the IP address of the UE. It should choose a common DNAI of `routeToLocs` for correlated traffic: with `traffCorreInd` true, and for the sessions of one `tfcCorrId` with COMMON_DNAI. With COMMON_EAS it should compare `fqdnRange` with the FQDN that the EASDF reports. (`routingGuidesTheSmfTable`) -/
abbrev routingGuidesTheSmf : Rule (PolicyDeed "routing guides the smf") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled routingGuidesTheSmfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "preserves the IP address of the UE", told := [("the PDU session is of IP type", true), ("the PCC rule has addrPreserInd true", true)], done := true }
  broken := { nfType := "SMF", deed := "compares fqdnRange with the FQDN received from the EASDF", told := [("corrType is COMMON_EAS", true), ("tfcCorreInfo has fqdnRange", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingGuidesTheSmf.watch : Watch routingGuidesTheSmf where read := policyDeeds "routing guides the smf"

/-- What the SMF should not do, and when. -/
def anchorOfThePreservedAddressStaysTable : List CommonDuty := [
  ⟨"selects another PSA UPF for the traffic of the PCC rule", [["the PDU session is of IP type", "the PCC rule has addrPreserInd true", "a PSA UPF is already selected for the traffic", "keeping the IP address needs the same PSA UPF"]]⟩]

/-- For a session of IP type with `addrPreserInd` true, the SMF should not select another PSA UPF for the traffic, once one is selected, when this is needed to keep the IP address. (`anchorOfThePreservedAddressStaysTable`) -/
abbrev anchorOfThePreservedAddressStays : Rule (PolicyDeed "anchor of the preserved address stays") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled anchorOfThePreservedAddressStaysTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "selects another PSA UPF for the traffic of the PCC rule", told := [("the PDU session is of IP type", true), ("the PCC rule has addrPreserInd true", true), ("a PSA UPF is already selected for the traffic", true), ("keeping the IP address needs the same PSA UPF", true)], done := false }
  broken := { nfType := "SMF", deed := "selects another PSA UPF for the traffic of the PCC rule", told := [("the PDU session is of IP type", true), ("the PCC rule has addrPreserInd true", true), ("a PSA UPF is already selected for the traffic", true), ("keeping the IP address needs the same PSA UPF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorOfThePreservedAddressStays.watch : Watch anchorOfThePreservedAddressStays where read := policyDeeds "anchor of the preserved address stays"

/-- What the SMF may do, and when. -/
def routingFreesTheSmfTable : List CommonDuty := [
  ⟨"selects UPFs again as the PDU session requires", [[(notSo "the PCC rule has addrPreserInd true")]]⟩,
  ⟨"activates multi-homing or an uplink classifier", [["PCC rules with routing information are installed"]]⟩,
  ⟨"informs the AF of the selected user plane path", [["PCC rules with routing information are installed"]]⟩,
  ⟨"informs the AF of the candidate DNAIs", [[(feature "CommonEASDNAI"), "candDnaiInd is true"]]⟩,
  ⟨"determines the target DNAIs for the location of the UE", [["PCC rules with routing information are installed"]]⟩,
  ⟨"keeps simultaneous connectivity for the source and the target PSA for a while", [["traffic control data of a set of PCC rules has simConnInd true"]]⟩,
  ⟨"influences a temporary N9 tunnel between the source and the target uplink classifier", [["traffic control data of a set of PCC rules has simConnInd true"]]⟩,
  ⟨"takes simConnTerm as the least time of inactivity before it removes the source PSA", [["traffic control data of a set of PCC rules has simConnInd true", "the traffic control data has simConnTerm"]]⟩,
  ⟨"decides with maxAllowedUpLat on the edge relocation and on the relocation of the PSA UPF", [["the traffic control data has maxAllowedUpLat"]]⟩,
  ⟨"has the local PSA UPF replace EAS addresses with the outer header creation and removal of 29.244", [["the traffic control data has easIpReplaceInfos"]]⟩,
  ⟨"has the UE refresh its EAS information as 24.501 6.3.2 says", [["the PCC rule has easRedisInd true"]]⟩,
  ⟨"measures the N6 delay and considers it for the steering of traffic", [["the traffic control data has n6DelayInd true"]]⟩,
  ⟨"gives the UE the common EAS addresses", [["corrType is COMMON_EAS", "the FQDN of the EASDF is in fqdnRange"]]⟩]

/-- By local policy the SMF may use the information of the PCC rules in these ways: select user plane functions anew as the session needs, without `addrPreserInd`; multi-homing or an uplink classifier; telling the AF of a selected path, or of candidate DNAIs when they were asked for with CommonEASDNAI; finding the target DNAI for the location of the UE; keeping simultaneous connectivity for a while, with a temporary tunnel between the two uplink classifiers, and with `simConnTerm` as the least time of inactivity; deciding on relocation by the maximum latency; the replacement of EAS addresses in the local PSA with outer headers of 29.244; having the UE refresh its EAS information; measuring the N6 delay; giving the UE the common EAS whose FQDN matched. (`routingFreesTheSmfTable`) -/
abbrev routingFreesTheSmf : Rule (PolicyDeed "routing frees the smf") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled routingFreesTheSmfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "selects UPFs again as the PDU session requires", told := [("the PCC rule has addrPreserInd true", false)], done := true }
  broken := { nfType := "SMF", deed := "gives the UE the common EAS addresses", told := [("corrType is COMMON_EAS", true), ("the FQDN of the EASDF is in fqdnRange", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingFreesTheSmf.watch : Watch routingFreesTheSmf where read := policyDeeds "routing frees the smf"

/-! ## Detection of applications -/

/-- What the PCF may do, and when. -/
def detectionMayBeAskedForTable : List CommonDuty := [
  ⟨"has the application detected by a PCC rule", [[(feature "ADC"), "the subscription enables application detection and control", "the PCF determines that application detection is required"], [(feature "ADC"), "the subscription enables application detection and control", "a consumer subscribed to the start or stop of the application at the PCF"]]⟩,
  ⟨"mutes the notifications on a detected application", [[(feature "ADC"), "it is a dynamic PCC rule"]]⟩]

/-- With the feature ADC, when the subscription enables the detection of applications, the PCF may have applications detected with PCC rules, because it determines that it is required or because a consumer subscribed to the start or the stop of an application. For a dynamic rule it may mute the notifications. (`detectionMayBeAskedForTable`) -/
abbrev detectionMayBeAskedFor : Rule (PolicyDeed "detection may be asked for") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled detectionMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has the application detected by a PCC rule", told := [(feature "ADC", true), ("the subscription enables application detection and control", true), ("the PCF determines that application detection is required", true)], done := true }
  broken := { nfType := "PCF", deed := "mutes the notifications on a detected application", told := [(feature "ADC", true), ("it is a dynamic PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionMayBeAskedFor.watch : Watch detectionMayBeAskedFor where read := policyDeeds "detection may be asked for"

/-- What the PCF does not do, and when. -/
def detectionHasItsConditionsTable : List CommonDuty := [
  ⟨"has the application detected by a PCC rule", [[(notSo (feature "ADC"))], [(notSo "the subscription enables application detection and control")], [(notSo "the PDU session is of IP type")]]⟩]

/-- Applications are detected only with the feature ADC, when the subscription enables it, and for PDU sessions of IP type. (`detectionHasItsConditionsTable`) -/
abbrev detectionHasItsConditions : Rule (PolicyDeed "detection has its conditions") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled detectionHasItsConditionsTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "has the application detected by a PCC rule", told := [(feature "ADC", false)], done := false }
  broken := { nfType := "PCF", deed := "has the application detected by a PCC rule", told := [("the PDU session is of IP type", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionHasItsConditions.watch : Watch detectionHasItsConditions where read := policyDeeds "detection has its conditions"

/-- What a value has, and when. -/
def detectedApplicationIsNamedTable : List PolicyContent := [
  ⟨"PccRule", ["it is a dynamic PCC rule", "it has an application detected", (notSo "the attributes were supplied before")], [(["appId"], "")]⟩,
  ⟨"PccRule", ["it is a dynamic PCC rule", "it has an application detected", "the PCF mutes the notifications on the application", (notSo "the attributes were supplied before")], [(["refTcData"], "")]⟩,
  ⟨"TrafficControlData", ["the PCF mutes the notifications on the application"], [(["muteNotif"], "true")]⟩]
example : contentsExist detectedApplicationIsNamedTable = true := by decide +kernel

/-- A dynamic PCC rule that has an application detected names it in `appId`. To mute the notifications, the rule refers to traffic control data that has `muteNotif` true. (`detectedApplicationIsNamedTable`) -/
abbrev detectedApplicationIsNamed : Rule (CommonValue "detected application is named") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn detectedApplicationIsNamedTable x).isEmpty
  demands x := hasContents detectedApplicationIsNamedTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"x\"}", told := [("it is a dynamic PCC rule", true), ("it has an application detected", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [("the PCF mutes the notifications on the application", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectedApplicationIsNamed.watch : Watch detectedApplicationIsNamed where read := valuesInMessages policyBook "detected application is named"

/-- What the PCF does, and when. -/
def detectionHasItsTriggersTable : List CommonDuty := [
  ⟨"provisions the triggers APP_STA and APP_STO", [["the PCF has the application detected by a PCC rule", "the PCF requires to be notified of the start and stop of the application"]]⟩,
  ⟨"takes back the triggers APP_STA and APP_STO as 29.512 4.2.6.4 says", [["the consumer that initiated the application detection unsubscribed", (notSo "the triggers are used for other purposes")]]⟩]

/-- If the PCF needs to know when an application starts or stops, it also provisions the triggers APP_STA and APP_STO. When the consumer for which it did so unsubscribes, it takes these triggers back as 4.2.6.4 says, unless they are used for something else. (`detectionHasItsTriggersTable`) -/
abbrev detectionHasItsTriggers : Rule (PolicyDeed "detection has its triggers") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled detectionHasItsTriggersTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the triggers APP_STA and APP_STO", told := [("the PCF has the application detected by a PCC rule", true), ("the PCF requires to be notified of the start and stop of the application", true)], done := true }
  broken := { nfType := "PCF", deed := "takes back the triggers APP_STA and APP_STO as 29.512 4.2.6.4 says", told := [("the consumer that initiated the application detection unsubscribed", true), ("the triggers are used for other purposes", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionHasItsTriggers.watch : Watch detectionHasItsTriggers where read := policyDeeds "detection has its triggers"

/-- What the SMF does, and when. -/
def predefinedDetectionNamesItsApplicationTable : List CommonDuty := [
  ⟨"has the application identity in the definition of the PCC rule", [["the PCC rule is predefined", "the PCC rule has an application detected"]]⟩]

/-- For a predefined PCC rule, the identity of the application to detect is provisioned beforehand in the SMF. (`predefinedDetectionNamesItsApplicationTable`) -/
abbrev predefinedDetectionNamesItsApplication : Rule (PolicyDeed "predefined detection names its application") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled predefinedDetectionNamesItsApplicationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "has the application identity in the definition of the PCC rule", told := [("the PCC rule is predefined", true), ("the PCC rule has an application detected", true)], done := true }
  broken := { nfType := "SMF", deed := "has the application identity in the definition of the PCC rule", told := [("the PCC rule is predefined", true), ("the PCC rule has an application detected", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedDetectionNamesItsApplication.watch : Watch predefinedDetectionNamesItsApplication where read := policyDeeds "predefined detection names its application"

/-- What the SMF does, and when. -/
def changeOfMutingIsRejectedTable : List CommonDuty := [
  ⟨"rejects the update of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", [["the request changes the mute indication of a provisioned PCC rule"]]⟩]

/-- The SMF rejects an update of the mute indication of a provisioned PCC rule, as 4.2.3.16 and 4.2.4.15 say. (`changeOfMutingIsRejectedTable`) -/
abbrev changeOfMutingIsRejected : Rule (PolicyDeed "change of muting is rejected") where
  sources := [⟨"29.512", "4.2.6.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled changeOfMutingIsRejectedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the update of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", told := [("the request changes the mute indication of a provisioned PCC rule", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the update of the PCC rule as 29.512 4.2.3.16 and 4.2.4.15 say", told := [("the request changes the mute indication of a provisioned PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeOfMutingIsRejected.watch : Watch changeOfMutingIsRejected where read := policyDeeds "change of muting is rejected"

end FiveG.SmPolicy
