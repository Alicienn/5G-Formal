import FiveG.SmPolicy.Procedures

/-! What the request of the SMF and the answer of the PCF hold for each matter when a session policy association is set up: charging, revalidation, session AMBR and default QoS, 3GPP PS Data Off, emergency sessions, ATSSS, onboarding, slices and offloading (29.512 4.2.2.3 to 4.2.2.27).
Where a clause leaves the content of a policy to 4.2.6, its rule says only that the policy comes as that clause says. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## Charging -/

/-- What a value may have, and when. -/
def chargingInformationMayBeProvidedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the operator lets the PCF define the charging function"], [(["chargingInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (feature "CHFGroupID"), "the operator lets the PCF define the CHF group"], [(["chfGroupId"], "")]⟩]
example : contentsExist chargingInformationMayBeProvidedTable = true := by decide +kernel

/-- In its answer to the creation, the PCF may give the addresses of the CHF in `chargingInfo` and, with the feature for CHF groups, the group of the CHF in `chfGroupId`. The feature is called CHFGroup in the clause and CHFGroupID in Table 5.8-1. (`chargingInformationMayBeProvidedTable`) -/
abbrev chargingInformationMayBeProvided : Rule (CommonValue "charging information may be provided") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn chargingInformationMayBeProvidedTable x).isEmpty
  demands x := hasContents chargingInformationMayBeProvidedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"chargingInfo\":{\"primaryChfAddress\":\"https://chf1.example.com\"}}", told := [(inCreationAnswer, true), ("the operator lets the PCF define the charging function", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "CHFGroupID", true), ("the operator lets the PCF define the CHF group", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingInformationMayBeProvided.watch : Watch chargingInformationMayBeProvided where read := valuesInMessages policyBook "charging information may be provided"

/-- What the PCF may do, and when. -/
def chargingInformationHasItsSourcesTable : List CommonDuty := [
  ⟨"receives the charging information from the UDR as 29.519 5.2.10 says", [["the PCF provides charging information"]]⟩,
  ⟨"takes the charging information from its local configuration", [["the PCF provides charging information"]]⟩,
  ⟨"discovers the charging information with the NRF as 32.290 6.1 says", [["the PCF provides charging information"]]⟩]
/-- The PCF may get the charging information that it gives from the policy data of the subscription in the UDR, as 29.519 5.2.10 says, from its own configuration, or from the NRF, as 32.290 6.1 says. (`chargingInformationHasItsSourcesTable`) -/
abbrev chargingInformationHasItsSources : Rule (PolicyDeed "charging information has its sources") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chargingInformationHasItsSourcesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "receives the charging information from the UDR as 29.519 5.2.10 says", told := [("the PCF provides charging information", true)], done := true }
  broken := { nfType := "PCF", deed := "discovers the charging information with the NRF as 32.290 6.1 says", told := [("the PCF provides charging information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingInformationHasItsSources.watch : Watch chargingInformationHasItsSources where read := policyDeeds "charging information has its sources"

/-- What a value has, and when. -/
def chfAddressesAreCompleteTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF provides the addresses of the CHF"], [(["chargingInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "CHFGroupID"), "the PCF provides the CHF group"], [(["chfGroupId"], "")]⟩, ⟨"ChargingInformation", [(notSo (feature "CHFsetSupport"))], [(["primaryChfAddress"], "")]⟩,
  ⟨"ChargingInformation", [(notSo (feature "CHFsetSupport"))], [(["secondaryChfAddress"], "")]⟩,
  ⟨"ChargingInformation", [(feature "CHFsetSupport"), "the PCF has a secondary CHF address"], [(["secondaryChfAddress"], "")]⟩,
  ⟨"ChargingInformation", [(feature "CHFsetSupport"), "the redundancy of the CHF rests on NF sets"], [(["primaryChfAddress"], "")]⟩,
  ⟨"ChargingInformation", [(feature "CHFsetSupport"), "the redundancy of the CHF rests on NF sets"], [(["primaryChfInstanceId"], "")]⟩,
  ⟨"ChargingInformation", [(feature "CHFsetSupport"), "the redundancy of the CHF rests on NF sets"], [(["primaryChfSetId"], "")]⟩]
example : contentsExist chfAddressesAreCompleteTable = true := by decide +kernel

/-- What the charging information of the PCF has. The decision has the addresses in `chargingInfo` and the CHF group, with its feature, in `chfGroupId`. Without CHFsetSupport, the primary and the secondary CHF address are both there. With it, the secondary address is there if the PCF has one; for a CHF whose redundancy rests on NF sets, the primary address, instance and set are there. (`chfAddressesAreCompleteTable`) -/
abbrev chfAddressesAreComplete : Rule (CommonValue "chf addresses are complete") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn chfAddressesAreCompleteTable x).isEmpty
  demands x := hasContents chfAddressesAreCompleteTable x
  respected := { type := "ChargingInformation", value := readJson "{\"primaryChfAddress\":\"https://chf1.example.com\",\"secondaryChfAddress\":\"https://chf2.example.com\"}", told := [(feature "CHFsetSupport", false)] }
  broken := { type := "ChargingInformation", value := readJson "{\"primaryChfAddress\":\"https://chf1.example.com\"}", told := [(feature "CHFsetSupport", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chfAddressesAreComplete.watch : Watch chfAddressesAreComplete where read := valuesInMessages policyBook "chf addresses are complete"

/-- What a value may have, and when. -/
def secondaryChfMayCompleteTheSetTable : List PolicyContent := [
  ⟨"ChargingInformation", [(feature "CHFsetSupport"), "the redundancy of the CHF rests on NF sets"], [(["secondaryChfAddress"], "")]⟩]
example : contentsExist secondaryChfMayCompleteTheSetTable = true := by decide +kernel

/-- With CHFsetSupport, the secondary CHF address may come beside the information on the CHF set, for the older kind of redundancy. (`secondaryChfMayCompleteTheSetTable`) -/
abbrev secondaryChfMayCompleteTheSet : Rule (CommonValue "secondary chf may complete the set") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn secondaryChfMayCompleteTheSetTable x).isEmpty
  demands x := hasContents secondaryChfMayCompleteTheSetTable x
  respected := { type := "ChargingInformation", value := readJson "{\"primaryChfAddress\":\"https://chf1.example.com\",\"secondaryChfAddress\":\"https://chf2.example.com\",\"primaryChfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b07\",\"primaryChfSetId\":\"set1.chfset.5gc.mnc001.mcc262\"}", told := [(feature "CHFsetSupport", true), ("the redundancy of the CHF rests on NF sets", true)] }
  broken := { type := "ChargingInformation", value := readJson "{\"primaryChfAddress\":\"https://chf1.example.com\"}", told := [(feature "CHFsetSupport", true), ("the redundancy of the CHF rests on NF sets", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryChfMayCompleteTheSet.watch : Watch secondaryChfMayCompleteTheSet where read := valuesInMessages policyBook "secondary chf may complete the set"

/-- What the SMF does, and when. -/
def smfUsesTheChargingInformationOfThePcfTable : List CommonDuty := [
  ⟨"uses the charging addresses of the PCF instead of the predefined ones", [["the PCF provided charging information"]]⟩]
/-- The charging addresses, instances and sets that the PCF gives replace those that are predefined at the SMF. (`smfUsesTheChargingInformationOfThePcfTable`) -/
abbrev smfUsesTheChargingInformationOfThePcf : Rule (PolicyDeed "smf uses the charging information of the pcf") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfUsesTheChargingInformationOfThePcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the charging addresses of the PCF instead of the predefined ones", told := [("the PCF provided charging information", true)], done := true }
  broken := { nfType := "SMF", deed := "uses the charging addresses of the PCF instead of the predefined ones", told := [("the PCF provided charging information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUsesTheChargingInformationOfThePcf.watch : Watch smfUsesTheChargingInformationOfThePcf where read := policyDeeds "smf uses the charging information of the pcf"

/-- What the SMF may do, and when. -/
def chfGroupMayServeTheDiscoveryTable : List CommonDuty := [
  ⟨"discovers the CHF instance at the NRF with the CHF group", [[(feature "CHFGroupID"), "the PCF provided the CHF group"]]⟩]
/-- The SMF may use the CHF group that the PCF gave to discover a CHF instance at the NRF. (`chfGroupMayServeTheDiscoveryTable`) -/
abbrev chfGroupMayServeTheDiscovery : Rule (PolicyDeed "chf group may serve the discovery") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled chfGroupMayServeTheDiscoveryTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "discovers the CHF instance at the NRF with the CHF group", told := [(feature "CHFGroupID", true), ("the PCF provided the CHF group", true)], done := true }
  broken := { nfType := "SMF", deed := "discovers the CHF instance at the NRF with the CHF group", told := [(feature "CHFGroupID", true), ("the PCF provided the CHF group", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chfGroupMayServeTheDiscovery.watch : Watch chfGroupMayServeTheDiscovery where read := policyDeeds "chf group may serve the discovery"

/-- What the SMF does, and when. -/
def chargingInformationOfTheSmfHasAnOrderTable : List CommonDuty := [
  ⟨"uses the charging characteristics of the UDM", [[(notSo "the PCF provided charging information"), "the UDM provided charging characteristics"]]⟩,
  ⟨"uses the charging information that it discovered at the NRF", [[(notSo "the PCF provided charging information"), (notSo "the UDM provided charging characteristics"), "the discovery at the NRF gives charging information"]]⟩,
  ⟨"uses its locally configured charging characteristics", [[(notSo "the PCF provided charging information"), (notSo "the UDM provided charging characteristics"), (notSo "the discovery at the NRF gives charging information")]]⟩]
/-- When the PCF gives no charging information, the SMF uses what it gets from the first of these sources that has it: the charging characteristics of the UDM, the discovery at the NRF, its local configuration. (`chargingInformationOfTheSmfHasAnOrderTable`) -/
abbrev chargingInformationOfTheSmfHasAnOrder : Rule (PolicyDeed "charging information of the smf has an order") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled chargingInformationOfTheSmfHasAnOrderTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the charging characteristics of the UDM", told := [("the PCF provided charging information", false), ("the UDM provided charging characteristics", true)], done := true }
  broken := { nfType := "SMF", deed := "uses its locally configured charging characteristics", told := [("the PCF provided charging information", false), ("the UDM provided charging characteristics", false), ("the discovery at the NRF gives charging information", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingInformationOfTheSmfHasAnOrder.watch : Watch chargingInformationOfTheSmfHasAnOrder where read := policyDeeds "charging information of the smf has an order"

/-- What the SMF does not do, and when. -/
def laterSourcesOfChargingWaitTable : List CommonDuty := [
  ⟨"uses the charging characteristics of the UDM", [["the PCF provided charging information"]]⟩,
  ⟨"uses the charging information that it discovered at the NRF", [["the PCF provided charging information"], [(notSo "the PCF provided charging information"), "the UDM provided charging characteristics"]]⟩,
  ⟨"uses its locally configured charging characteristics", [["the PCF provided charging information"], [(notSo "the PCF provided charging information"), "the UDM provided charging characteristics"], [(notSo "the PCF provided charging information"), "the discovery at the NRF gives charging information"]]⟩]
/-- The SMF does not use a later source of charging information when an earlier one has it, nor any of its own when the PCF gave charging information. (`laterSourcesOfChargingWaitTable`) -/
abbrev laterSourcesOfChargingWait : Rule (PolicyDeed "later sources of charging wait") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled laterSourcesOfChargingWaitTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses the charging characteristics of the UDM", told := [("the PCF provided charging information", true)], done := false }
  broken := { nfType := "SMF", deed := "uses its locally configured charging characteristics", told := [("the PCF provided charging information", false), ("the discovery at the NRF gives charging information", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterSourcesOfChargingWait.watch : Watch laterSourcesOfChargingWait where read := policyDeeds "later sources of charging wait"

/-- What the SMF or the PCF does not do, and when. -/
def chargingWithoutRulesIsNoErrorTable : List CommonDuty := [
  ⟨"considers charging information without PCC rules for charged service data flows as an error", [[]]⟩]
/-- Charging information without PCC rules for charged flows is no error. (`chargingWithoutRulesIsNoErrorTable`) -/
abbrev chargingWithoutRulesIsNoError : Rule (PolicyDeed "charging without rules is no error") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled chargingWithoutRulesIsNoErrorTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "considers charging information without PCC rules for charged service data flows as an error", done := false }
  broken := { nfType := "SMF", deed := "considers charging information without PCC rules for charged service data flows as an error", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingWithoutRulesIsNoError.watch : Watch chargingWithoutRulesIsNoError where read := policyDeeds "charging without rules is no error"

/-- What the PCF does not do, and when. -/
def chargingIsNotModifiedLaterTable : List CommonDuty := [
  ⟨"modifies the charging information in a later interaction", [["the PCF provided charging information in the initial interaction"]]⟩,
  ⟨"modifies the default charging method in a later interaction", [["the PCF provided the default charging method in the initial interaction"]]⟩]
/-- When the PCF gave the charging information, or the default charging method, in its first interaction with the SMF, it does not modify it in a later one. (`chargingIsNotModifiedLaterTable`) -/
abbrev chargingIsNotModifiedLater : Rule (PolicyDeed "charging is not modified later") where
  sources := [⟨"29.512", "4.2.2.3.1"⟩, ⟨"29.512", "4.2.2.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled chargingIsNotModifiedLaterTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "modifies the charging information in a later interaction", told := [("the PCF provided charging information in the initial interaction", true)], done := false }
  broken := { nfType := "PCF", deed := "modifies the default charging method in a later interaction", told := [("the PCF provided the default charging method in the initial interaction", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIsNotModifiedLater.watch : Watch chargingIsNotModifiedLater where read := policyDeeds "charging is not modified later"

/-- What the SMF does, and when. -/
def defaultChargingMethodServesTheOtherRulesTable : List CommonDuty := [
  ⟨"charges the service data flows of the PCC rule with the default charging method", [["there is a default charging method", "the charging data of the PCC rule have neither online nor offline"], ["there is a default charging method", "the charging data of the PCC rule have only one of online and offline, and it is false"]]⟩]
/-- The default charging method is used for each PCC rule that has none of its own: its charging data have neither `online` nor `offline`, or only one of them, with the value false. (`defaultChargingMethodServesTheOtherRulesTable`) -/
abbrev defaultChargingMethodServesTheOtherRules : Rule (PolicyDeed "default charging method serves the other rules") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled defaultChargingMethodServesTheOtherRulesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "charges the service data flows of the PCC rule with the default charging method", told := [("there is a default charging method", true), ("the charging data of the PCC rule have neither online nor offline", true)], done := true }
  broken := { nfType := "SMF", deed := "charges the service data flows of the PCC rule with the default charging method", told := [("there is a default charging method", true), ("the charging data of the PCC rule have only one of online and offline, and it is false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultChargingMethodServesTheOtherRules.watch : Watch defaultChargingMethodServesTheOtherRules where read := policyDeeds "default charging method serves the other rules"

/-- What the SMF may do, and when. -/
def smfMayHaveADefaultChargingMethodTable : List CommonDuty := [
  ⟨"has a pre-configured default charging method", [[]]⟩]
/-- The SMF may have a default charging method in its configuration. (`smfMayHaveADefaultChargingMethodTable`) -/
abbrev smfMayHaveADefaultChargingMethod : Rule (PolicyDeed "smf may have a default charging method") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfMayHaveADefaultChargingMethodTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "has a pre-configured default charging method", done := true }
  broken := { nfType := "SMF", deed := "has a pre-configured default charging method", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayHaveADefaultChargingMethod.watch : Watch smfMayHaveADefaultChargingMethod where read := policyDeeds "smf may have a default charging method"

/-- What a value has, and when. -/
def configuredChargingMethodIsGivenTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the default charging method configured in the SMF is offline charging"], [(["offline"], "true")]⟩,
  ⟨"SmPolicyContextData", ["the default charging method configured in the SMF is online charging"], [(["online"], "true")]⟩]
example : contentsExist configuredChargingMethodIsGivenTable = true := by decide +kernel

/-- In the request that creates the policy association, the SMF gives the default charging method of its configuration, if it has one: `offline`, `online` or both. (`configuredChargingMethodIsGivenTable`) -/
abbrev configuredChargingMethodIsGiven : Rule (CommonValue "configured charging method is given") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn configuredChargingMethodIsGivenTable x).isEmpty
  demands x := hasContents configuredChargingMethodIsGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"offline\":true}", told := [("the default charging method configured in the SMF is offline charging", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the default charging method configured in the SMF is online charging", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredChargingMethodIsGiven.watch : Watch configuredChargingMethodIsGiven where read := valuesInMessages policyBook "configured charging method is given"

/-- What a value may have, and when. -/
def defaultChargingMethodMayBeProvidedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "a default charging method applies to the PDU session", (notSo "the PDU session has offline charging only")], [(["offline"], "true"), (["online"], "true")]⟩]
example : contentsExist defaultChargingMethodMayBeProvidedTable = true := by decide +kernel

/-- The PCF may give a default charging method in its answer to the creation. (`defaultChargingMethodMayBeProvidedTable`) -/
abbrev defaultChargingMethodMayBeProvided : Rule (CommonValue "default charging method may be provided") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn defaultChargingMethodMayBeProvidedTable x).isEmpty
  demands x := hasContents defaultChargingMethodMayBeProvidedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"offline\":true}", told := [(inCreationAnswer, true), ("a default charging method applies to the PDU session", true), ("the PDU session has offline charging only", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("a default charging method applies to the PDU session", true), ("the PDU session has offline charging only", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultChargingMethodMayBeProvided.watch : Watch defaultChargingMethodMayBeProvided where read := valuesInMessages policyBook "default charging method may be provided"

/-- What a value has, and when. -/
def providedChargingMethodIsTrueTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PCF provides a default charging method", "offline charging applies to the PDU session"], [(["offline"], "true")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PCF provides a default charging method", "online charging applies to the PDU session"], [(["online"], "true")]⟩]
example : contentsExist providedChargingMethodIsTrueTable = true := by decide +kernel

/-- When the PCF gives the default charging method, it gives `offline` with true if offline charging applies, and `online` with true if online charging applies. (`providedChargingMethodIsTrueTable`) -/
abbrev providedChargingMethodIsTrue : Rule (CommonValue "provided charging method is true") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn providedChargingMethodIsTrueTable x).isEmpty
  demands x := hasContents providedChargingMethodIsTrueTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"offline\":true}", told := [(inCreationAnswer, true), ("the PCF provides a default charging method", true), ("offline charging applies to the PDU session", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"online\":false}", told := [(inCreationAnswer, true), ("the PCF provides a default charging method", true), ("online charging applies to the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providedChargingMethodIsTrue.watch : Watch providedChargingMethodIsTrue where read := valuesInMessages policyBook "provided charging method is true"

/-- What the SMF does, and when. -/
def smfTakesTheChargingMethodOfThePcfTable : List CommonDuty := [
  ⟨"uses the default charging method of the PCF instead of the predefined one", [["the PCF provided a default charging method"]]⟩,
  ⟨"takes offline charging as the default charging method", [[(feature "OfflineChOnly"), "the PCF gave offlineChOnly with the value true"]]⟩]
/-- The default charging method that the PCF gives replaces the one that is predefined at the SMF. After the indication that the session has offline charging only, the default method is offline charging. (`smfTakesTheChargingMethodOfThePcfTable`) -/
abbrev smfTakesTheChargingMethodOfThePcf : Rule (PolicyDeed "smf takes the charging method of the pcf") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩, ⟨"29.512", "4.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfTakesTheChargingMethodOfThePcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the default charging method of the PCF instead of the predefined one", told := [("the PCF provided a default charging method", true)], done := true }
  broken := { nfType := "SMF", deed := "takes offline charging as the default charging method", told := [(feature "OfflineChOnly", true), ("the PCF gave offlineChOnly with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesTheChargingMethodOfThePcf.watch : Watch smfTakesTheChargingMethodOfThePcf where read := policyDeeds "smf takes the charging method of the pcf"

/-- What a value may have, and when. -/
def offlineOnlyMayBeIndicatedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (feature "OfflineChOnly"), "the PDU session has offline charging only"], [(["offlineChOnly"], "true")]⟩]
example : contentsExist offlineOnlyMayBeIndicatedTable = true := by decide +kernel

/-- With OfflineChOnly, the PCF may tell in its answer to the creation that the session has offline charging only, with `offlineChOnly`. (`offlineOnlyMayBeIndicatedTable`) -/
abbrev offlineOnlyMayBeIndicated : Rule (CommonValue "offline only may be indicated") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩, ⟨"29.512", "4.2.2.3.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn offlineOnlyMayBeIndicatedTable x).isEmpty
  demands x := hasContents offlineOnlyMayBeIndicatedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"offlineChOnly\":true}", told := [(inCreationAnswer, true), (feature "OfflineChOnly", true), ("the PDU session has offline charging only", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "OfflineChOnly", true), ("the PDU session has offline charging only", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offlineOnlyMayBeIndicated.watch : Watch offlineOnlyMayBeIndicated where read := valuesInMessages policyBook "offline only may be indicated"

/-- What is not in a value, and when. -/
def offlineOnlyExcludesOnlineTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(notSo (feature "OfflineChOnly"))], [(["offlineChOnly"], "")]⟩, ⟨"SmPolicyDecision", [(feature "OfflineChOnly"), (saysTrue "offlineChOnly")], [(["online"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "OfflineChOnly"), (saysTrue "offlineChOnly")], [(["offline"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF indicated offline charging only for the PDU session"], [(["online"], "true")]⟩,
  ⟨"ChargingData", ["the PCF indicated offline charging only for the PDU session"], [(["online"], "true")]⟩]
example : contentsExist offlineOnlyExcludesOnlineTable = true := by decide +kernel

/-- Without OfflineChOnly there is no `offlineChOnly`. With the value true, the decision has neither `online` nor `offline`; and during the life of the session, online charging is given neither in the charging data of a PCC rule nor as the default method. (`offlineOnlyExcludesOnlineTable`) -/
abbrev offlineOnlyExcludesOnline : Rule (CommonValue "offline only excludes online") where
  sources := [⟨"29.512", "4.2.2.3.2"⟩, ⟨"29.512", "4.2.2.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn offlineOnlyExcludesOnlineTable x).isEmpty
  demands x := lacksContents offlineOnlyExcludesOnlineTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"offlineChOnly\":true}", told := [(feature "OfflineChOnly", true)] }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"online\":true}", told := [("the PCF indicated offline charging only for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offlineOnlyExcludesOnline.watch : Watch offlineOnlyExcludesOnline where read := valuesInMessages policyBook "offline only excludes online"

/-! ## Revalidation -/

/-- The decision has a revalidation time and the trigger RE_TIMEOUT. -/
def asksForRevalidation {a : String} (x : CommonValue a) : Bool := standsAt x.value (["revalidationTime"], "") && standsAt x.value (["policyCtrlReqTriggers"], "RE_TIMEOUT")

/-- To have the SMF ask again for PCC rules, the PCF may give a revalidation time in `revalidationTime` and the trigger RE_TIMEOUT in `policyCtrlReqTriggers`. -/
abbrev revalidationMayBeAskedFor : Rule (CommonValue "revalidation may be asked for") where
  sources := [⟨"29.512", "4.2.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.holds [inCreationAnswer, "the PCF wants the SMF to ask again for PCC rules"]
  demands x := asksForRevalidation x
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\",\"policyCtrlReqTriggers\":[\"RE_TIMEOUT\"]}", told := [(inCreationAnswer, true), ("the PCF wants the SMF to ask again for PCC rules", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the PCF wants the SMF to ask again for PCC rules", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationMayBeAskedFor.watch : Watch revalidationMayBeAskedFor where read := valuesInMessages policyBook "revalidation may be asked for"

/-- What a value has, and when. -/
def revalidationTimeComesWithItsTriggerTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (has "revalidationTime")], [(["policyCtrlReqTriggers"], "RE_TIMEOUT")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (lists "RE_TIMEOUT" "policyCtrlReqTriggers")], [(["revalidationTime"], "")]⟩]
example : contentsExist revalidationTimeComesWithItsTriggerTable = true := by decide +kernel

/-- In the answer to the creation, the revalidation time and the trigger RE_TIMEOUT come together. (`revalidationTimeComesWithItsTriggerTable`) -/
abbrev revalidationTimeComesWithItsTrigger : Rule (CommonValue "revalidation time comes with its trigger") where
  sources := [⟨"29.512", "4.2.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn revalidationTimeComesWithItsTriggerTable x).isEmpty
  demands x := hasContents revalidationTimeComesWithItsTriggerTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\",\"policyCtrlReqTriggers\":[\"RE_TIMEOUT\"]}", told := [(inCreationAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\"}", told := [(inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationTimeComesWithItsTrigger.watch : Watch revalidationTimeComesWithItsTrigger where read := valuesInMessages policyBook "revalidation time comes with its trigger"

/-- What the SMF does, and when. -/
def smfAsksBeforeTheRevalidationTimeTable : List CommonDuty := [
  ⟨"starts a timer based on the revalidation time", [["the PCF provided a revalidation time"]]⟩,
  ⟨"asks the PCF for PCC rules before the revalidation time", [["the PCF provided a revalidation time"]]⟩]
/-- The SMF starts a timer from the revalidation time, and asks the PCF for PCC rules before this time. (`smfAsksBeforeTheRevalidationTimeTable`) -/
abbrev smfAsksBeforeTheRevalidationTime : Rule (PolicyDeed "smf asks before the revalidation time") where
  sources := [⟨"29.512", "4.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfAsksBeforeTheRevalidationTimeTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "starts a timer based on the revalidation time", told := [("the PCF provided a revalidation time", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the PCF for PCC rules before the revalidation time", told := [("the PCF provided a revalidation time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksBeforeTheRevalidationTime.watch : Watch smfAsksBeforeTheRevalidationTime where read := policyDeeds "smf asks before the revalidation time"

/-! ## Session AMBR and default QoS -/

/-- What the sender passes on when it knows it, and where. -/
def subscribedQosIsGivenTable : List PolicyGift := [
  ⟨"SmPolicyContextData", [], "the default QoS of the subscription", [["subsDefQos"]]⟩]
example : giftsExist subscribedQosIsGivenTable = true := by decide +kernel

/-- When a PDU session is set up, the SMF gives the default QoS of the subscription in `subsDefQos` if it has it. (`subscribedQosIsGivenTable`) -/
abbrev subscribedQosIsGiven : Rule (CommonValue "subscribed qos is given") where
  sources := [⟨"29.512", "4.2.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn subscribedQosIsGivenTable x).isEmpty
  demands x := passesOn subscribedQosIsGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"subsDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}}}", known := [("the default QoS of the subscription", "{\"5qi\":9}")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", known := [("the default QoS of the subscription", "{\"5qi\":9}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscribedQosIsGiven.watch : Watch subscribedQosIsGiven where read := valuesInMessages policyBook "subscribed qos is given"

/-- What a value has, and when. -/
def limitsOfTheVplmnAreGivenTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the PDU session is home-routed", (feature "VPLMN-QoS-Control"), "the VPLMN gave limits for the session AMBR"], [(["vplmnQos"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is home-routed", (feature "VPLMN-QoS-Control"), "the VPLMN gave limits for the default QoS"], [(["vplmnQos"], "")]⟩]
example : contentsExist limitsOfTheVplmnAreGivenTable = true := by decide +kernel

/-- With home routed roaming and VPLMN-QoS-Control, the SMF gives in `vplmnQos` the limits that it received from the VPLMN for the session AMBR and for the default QoS. (`limitsOfTheVplmnAreGivenTable`) -/
abbrev limitsOfTheVplmnAreGiven : Rule (CommonValue "limits of the vplmn are given") where
  sources := [⟨"29.512", "4.2.2.5"⟩, ⟨"29.512", "4.2.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn limitsOfTheVplmnAreGivenTable x).isEmpty
  demands x := hasContents limitsOfTheVplmnAreGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"vplmnQos\":{\"sessionAmbr\":{\"uplink\":\"1 Gbps\",\"downlink\":\"1 Gbps\"}}}", told := [("the PDU session is home-routed", true), (feature "VPLMN-QoS-Control", true), ("the VPLMN gave limits for the session AMBR", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the PDU session is home-routed", true), (feature "VPLMN-QoS-Control", true), ("the VPLMN gave limits for the default QoS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitsOfTheVplmnAreGiven.watch : Watch limitsOfTheVplmnAreGiven where read := valuesInMessages policyBook "limits of the vplmn are given"

/-- What the PCF does, and when. -/
def authorizationDuties : List CommonDuty := [
  ⟨"authorizes the session AMBR based on the policies of the operator", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed session AMBR"]]⟩,
  ⟨"keeps the authorized session AMBR within that of the VPLMN", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed session AMBR", "the PDU session is home-routed", "the SMF gave the session AMBR of the VPLMN"]]⟩,
  ⟨"authorizes the session AMBR as 29.512 4.2.6.8 says", [["data rate control of the slice applies to the PDU session"]]⟩,
  ⟨"gives the authorized session AMBR in the answer as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [[(notSo "the PDU session is for an IMS emergency"), "the PCF authorized the session AMBR"]]⟩,
  ⟨"authorizes the default QoS based on the policies of the operator", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed default QoS"]]⟩,
  ⟨"authorizes a 5QI and an ARP that the VPLMN supports", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed default QoS", "the PDU session is home-routed", "the SMF gave the default QoS of the VPLMN"]]⟩,
  ⟨"authorizes an MBR and a GBR that the VPLMN supports", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed default QoS", "the PDU session is home-routed", "the SMF gave the default QoS of the VPLMN", "an MBR and a GBR apply to the default QoS"]]⟩,
  ⟨"authorizes a 5QI priority level that the VPLMN supports", [[(notSo "the PDU session is for an IMS emergency"), "the SMF gave the subscribed default QoS", "the PDU session is home-routed", "the SMF gave the default QoS of the VPLMN", (feature "VPLMN-5QIPrioLevel"), "the required 5QI priority level is not the standardized one"]]⟩,
  ⟨"gives the authorized default QoS in the answer as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [[(notSo "the PDU session is for an IMS emergency"), "the PCF authorized the default QoS"]]⟩,
  ⟨"handles the session AMBR and the default QoS as 29.512 4.2.2.9 says", [["the PDU session is for an IMS emergency"]]⟩]
/-- What the PCF does with the session AMBR and the default QoS of the subscription. It authorizes each from the policies of the operator. For a home-routed session it keeps the AMBR within the one of the VPLMN and takes only a 5QI, an ARP, bit rates where they apply, and with VPLMN-5QIPrioLevel a priority level other than the standardized one, that the VPLMN supports. For an emergency session, 4.2.2.9 applies; for the data rate control of a slice, 4.2.6.8. It gives the authorized values in its answer as 4.2.6.3.1 and 4.2.6.3.2 say. (`authorizationDuties`) -/
abbrev pcfAuthorizesAmbrAndQos : Rule (PolicyDeed "pcf authorizes ambr and qos") where
  sources := [⟨"29.512", "4.2.2.5"⟩, ⟨"29.512", "4.2.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled authorizationDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the session AMBR based on the policies of the operator", told := [("the PDU session is for an IMS emergency", false), ("the SMF gave the subscribed session AMBR", true)], done := true }
  broken := { nfType := "PCF", deed := "handles the session AMBR and the default QoS as 29.512 4.2.2.9 says", told := [("the PDU session is for an IMS emergency", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfAuthorizesAmbrAndQos.watch : Watch pcfAuthorizesAmbrAndQos where read := policyDeeds "pcf authorizes ambr and qos"

/-- What the SMF does, and when. -/
def enforcementDuties : List CommonDuty := [
  ⟨"applies the procedures to enforce the authorized session AMBR towards the access network", [["the PCF gave the authorized session AMBR"]]⟩,
  ⟨"applies the procedures to enforce the authorized session AMBR towards the UE", [["the PCF gave the authorized session AMBR"]]⟩,
  ⟨"applies the procedures to enforce the authorized session AMBR towards the UPF", [["the PCF gave the authorized session AMBR"]]⟩,
  ⟨"applies the procedures to enforce the authorized default QoS towards the access network", [["the PCF gave the authorized default QoS"]]⟩,
  ⟨"applies the procedures to enforce the authorized default QoS towards the UE", [["the PCF gave the authorized default QoS"]]⟩,
  ⟨"applies the procedures to enforce the authorized default QoS towards the UPF", [["the PCF gave the authorized default QoS"]]⟩]
/-- When the SMF receives the authorized session AMBR or the authorized default QoS, it applies the procedures that enforce it towards the access network, the UE and the UPF. (`enforcementDuties`) -/
abbrev smfEnforcesAmbrAndQos : Rule (PolicyDeed "smf enforces ambr and qos") where
  sources := [⟨"29.512", "4.2.2.5"⟩, ⟨"29.512", "4.2.2.6"⟩, ⟨"29.512", "4.2.3.5"⟩, ⟨"29.512", "4.2.3.6"⟩, ⟨"29.512", "4.2.4.4"⟩, ⟨"29.512", "4.2.4.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled enforcementDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the procedures to enforce the authorized session AMBR towards the access network", told := [("the PCF gave the authorized session AMBR", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the procedures to enforce the authorized default QoS towards the UPF", told := [("the PCF gave the authorized default QoS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfEnforcesAmbrAndQos.watch : Watch smfEnforcesAmbrAndQos where read := policyDeeds "smf enforces ambr and qos"

/-! ## Policies that the PCF may add -/

/-- What the PCF may do, and when. -/
def optionalPolicies : List CommonDuty := [
  ⟨"provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", [[(feature "ADC"), "the subscription of the user asks for application detection and control"]]⟩,
  ⟨"provisions usage monitoring control as 29.512 4.2.6.5.3 says", [[(feature "UMC")]]⟩, ⟨"provisions presence reporting areas as 29.512 4.2.6.5.6 says", [[(feature "PRA")], [(feature "ePRA")]]⟩,
  ⟨"provides PCC rules or session rules of an ATSSS policy as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", [[(feature "ATSSS")]]⟩,
  ⟨"asks the SMF to confirm the allocation of the resources of a PCC rule as 29.512 4.2.6.5.5 says", [[]]⟩,
  ⟨"applies data rate control of the group as 29.512 4.2.6.9 says", [["the PCF received the request to create a policy association"]]⟩]
/-- What the PCF may add in its answer to the creation, each as its clause of 4.2.6 says: PCC rules for application detection and control, with ADC and when the subscription asks for it; usage monitoring control, with UMC; presence reporting areas, with PRA or ePRA; an ATSSS policy, with ATSSS; the request to confirm that resources were allocated; and data rate control of a group. (`optionalPolicies`) -/
abbrev pcfMayAddPolicies : Rule (PolicyDeed "pcf may add policies") where
  sources := [⟨"29.512", "4.2.2.7"⟩, ⟨"29.512", "4.2.2.10"⟩, ⟨"29.512", "4.2.2.12"⟩, ⟨"29.512", "4.2.2.13"⟩, ⟨"29.512", "4.2.2.17"⟩, ⟨"29.512", "4.2.2.23"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled optionalPolicies
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [(feature "ADC", true), ("the subscription of the user asks for application detection and control", true)], done := true }
  broken := { nfType := "PCF", deed := "applies data rate control of the group as 29.512 4.2.6.9 says", told := [("the PCF received the request to create a policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayAddPolicies.watch : Watch pcfMayAddPolicies where read := policyDeeds "pcf may add policies"

/-- What the PCF does not do, and when. -/
def barredPolicies : List CommonDuty := [
  ⟨"provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", [[(notSo (feature "ADC"))], [(notSo "the subscription of the user asks for application detection and control")]]⟩,
  ⟨"provisions usage monitoring control as 29.512 4.2.6.5.3 says", [[(notSo (feature "UMC"))]]⟩,
  ⟨"provisions presence reporting areas as 29.512 4.2.6.5.6 says", [[(notSo (feature "PRA")), (notSo (feature "ePRA"))]]⟩,
  ⟨"provides PCC rules or session rules of an ATSSS policy as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", [[(notSo (feature "ATSSS"))]]⟩]
/-- Without what it needs, the PCF adds none of these policies in its answer to the creation: no application detection and control without ADC or when the subscription does not ask for it, no usage monitoring control without UMC, no presence reporting areas with neither PRA nor ePRA, no ATSSS policy without ATSSS. (`barredPolicies`) -/
abbrev policiesWaitForTheirFeature : Rule (PolicyDeed "policies wait for their feature") where
  sources := [⟨"29.512", "4.2.2.7"⟩, ⟨"29.512", "4.2.2.10"⟩, ⟨"29.512", "4.2.2.13"⟩, ⟨"29.512", "4.2.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled barredPolicies
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [(feature "ADC", false)], done := false }
  broken := { nfType := "PCF", deed := "provides PCC rules or session rules of an ATSSS policy as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", told := [(feature "ATSSS", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesWaitForTheirFeature.watch : Watch policiesWaitForTheirFeature where read := policyDeeds "policies wait for their feature"

/-- What the SMF does, and when. -/
def detectionRuleReachesTheUpfTable : List CommonDuty := [
  ⟨"instructs the UPF as 29.244 says to detect the traffic of the application", [["the PCF gave a PCC rule for application detection and control"]]⟩]
/-- When the SMF receives a PCC rule for application detection and control, it instructs the UPF as 29.244 says to detect the traffic of the application. (`detectionRuleReachesTheUpfTable`) -/
abbrev detectionRuleReachesTheUpf : Rule (PolicyDeed "detection rule reaches the upf") where
  sources := [⟨"29.512", "4.2.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled detectionRuleReachesTheUpfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "instructs the UPF as 29.244 says to detect the traffic of the application", told := [("the PCF gave a PCC rule for application detection and control", true)], done := true }
  broken := { nfType := "SMF", deed := "instructs the UPF as 29.244 says to detect the traffic of the application", told := [("the PCF gave a PCC rule for application detection and control", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionRuleReachesTheUpf.watch : Watch detectionRuleReachesTheUpf where read := policyDeeds "detection rule reaches the upf"

/-! ## 3GPP PS Data Off -/

/-- What a value has, and when. -/
def activeDataOffIsReportedTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [(feature "3GPP-PS-Data-Off"), "the SMF is informed that the UE activated 3GPP PS Data Off"], [(["3gppPsDataOffStatus"], "true")]⟩]
example : contentsExist activeDataOffIsReportedTable = true := by decide +kernel

/-- With 3GPP-PS-Data-Off, when the UE has activated 3GPP PS Data Off at the time the session is set up, the SMF gives `3gppPsDataOffStatus` with true. (`activeDataOffIsReportedTable`) -/
abbrev activeDataOffIsReported : Rule (CommonValue "active data off is reported") where
  sources := [⟨"29.512", "4.2.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn activeDataOffIsReportedTable x).isEmpty
  demands x := hasContents activeDataOffIsReportedTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"3gppPsDataOffStatus\":true}", told := [(feature "3GPP-PS-Data-Off", true), ("the SMF is informed that the UE activated 3GPP PS Data Off", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"3gppPsDataOffStatus\":false}", told := [(feature "3GPP-PS-Data-Off", true), ("the SMF is informed that the UE activated 3GPP PS Data Off", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activeDataOffIsReported.watch : Watch activeDataOffIsReported where read := valuesInMessages policyBook "active data off is reported"

/-- What the PCF does, and when. -/
def dataOffBlocksOtherServicesTable : List CommonDuty := [
  ⟨"configures the SMF to block downlink flows of services that are not exempt", [[(feature "3GPP-PS-Data-Off"), "the SMF gave 3gppPsDataOffStatus with the value true", "the accessType of the request is 3GPP_ACCESS"]]⟩,
  ⟨"subscribes to AC_TY_CH as 29.512 4.2.6.4 says", [[(feature "3GPP-PS-Data-Off"), "the PCF determines that the UE may come over non-3GPP access"]]⟩,
  ⟨"has the packets of exempt services forwarded over both accesses as the ATSSS policy of 29.512 4.2.6.2.17 says", [[(feature "ATSSS"), "the SMF gave maPduInd", "the SMF gave 3gppPsDataOffStatus with the value true", "accessType or addAccessInfo of the request says 3GPP_ACCESS"]]⟩]
/-- What the PCF does when 3GPP PS Data Off is active. For a session over 3GPP access, it has the SMF block the downlink flows of the services that are not exempt. It subscribes to AC_TY_CH when the UE may also come over non-3GPP access. For an MA PDU session with ATSSS, it has the packets of exempt services sent over both accesses, as the policy for ATSSS says (4.2.6.2.17). (`dataOffBlocksOtherServicesTable`) -/
abbrev dataOffBlocksOtherServices : Rule (PolicyDeed "data off blocks other services") where
  sources := [⟨"29.512", "4.2.2.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataOffBlocksOtherServicesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "configures the SMF to block downlink flows of services that are not exempt", told := [(feature "3GPP-PS-Data-Off", true), ("the SMF gave 3gppPsDataOffStatus with the value true", true), ("the accessType of the request is 3GPP_ACCESS", true)], done := true }
  broken := { nfType := "PCF", deed := "has the packets of exempt services forwarded over both accesses as the ATSSS policy of 29.512 4.2.6.2.17 says", told := [(feature "ATSSS", true), ("the SMF gave maPduInd", true), ("the SMF gave 3gppPsDataOffStatus with the value true", true), ("accessType or addAccessInfo of the request says 3GPP_ACCESS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffBlocksOtherServices.watch : Watch dataOffBlocksOtherServices where read := policyDeeds "data off blocks other services"

/-- What the PCF may do, and when. -/
def dataOffLeavesAChoiceTable : List CommonDuty := [
  ⟨"configures the SMF to block uplink flows of services that are not exempt", [[(feature "3GPP-PS-Data-Off"), "the SMF gave 3gppPsDataOffStatus with the value true", "the accessType of the request is 3GPP_ACCESS"]]⟩,
  ⟨"provides PCC rules for exempt services as 29.512 4.2.6.2.1 says", [[(feature "3GPP-PS-Data-Off"), "the SMF gave 3gppPsDataOffStatus with the value true", "the accessType of the request is 3GPP_ACCESS", "the policies of the PCF allow it"]]⟩,
  ⟨"has the downlink traffic of services that are not exempt handled only over non-3GPP access as 29.512 4.2.6.2.17 says", [[(feature "ATSSS"), "the SMF gave maPduInd", "the SMF gave 3gppPsDataOffStatus with the value true", "accessType or addAccessInfo of the request says 3GPP_ACCESS", "non-3GPP access is available"]]⟩,
  ⟨"has the uplink traffic of services that are not exempt handled only over non-3GPP access as 29.512 4.2.6.2.17 says", [[(feature "ATSSS"), "the SMF gave maPduInd", "the SMF gave 3gppPsDataOffStatus with the value true", "accessType or addAccessInfo of the request says 3GPP_ACCESS", "non-3GPP access is available"]]⟩]
/-- What the PCF may do when 3GPP PS Data Off is active: have the SMF block uplink flows of services that are not exempt too; give PCC rules for the exempt services; and for an MA PDU session with ATSSS, have the traffic of the other services handled only over non-3GPP access, if there is one, with an ATSSS policy in its PCC rule. (`dataOffLeavesAChoiceTable`) -/
abbrev dataOffLeavesAChoice : Rule (PolicyDeed "data off leaves a choice") where
  sources := [⟨"29.512", "4.2.2.8"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataOffLeavesAChoiceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "configures the SMF to block uplink flows of services that are not exempt", told := [(feature "3GPP-PS-Data-Off", true), ("the SMF gave 3gppPsDataOffStatus with the value true", true), ("the accessType of the request is 3GPP_ACCESS", true)], done := true }
  broken := { nfType := "PCF", deed := "has the uplink traffic of services that are not exempt handled only over non-3GPP access as 29.512 4.2.6.2.17 says", told := [(feature "ATSSS", true), ("the SMF gave maPduInd", true), ("the SMF gave 3gppPsDataOffStatus with the value true", true), ("accessType or addAccessInfo of the request says 3GPP_ACCESS", true), ("non-3GPP access is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffLeavesAChoice.watch : Watch dataOffLeavesAChoice where read := policyDeeds "data off leaves a choice"

/-! ## IMS emergency sessions -/

/-- What the sender passes on when it knows it, and where. -/
def emergencySessionNamesItsDnnTable : List PolicyGift := [
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency"], "the Emergency DNN", [["dnn"]]⟩]
example : giftsExist emergencySessionNamesItsDnnTable = true := by decide +kernel

/-- For an IMS emergency session, in a PLMN or an SNPN, the request to create the policy association has the Emergency DNN in `dnn`. (`emergencySessionNamesItsDnnTable`) -/
abbrev emergencySessionNamesItsDnn : Rule (CommonValue "emergency session names its dnn") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn emergencySessionNamesItsDnnTable x).isEmpty
  demands x := passesOn emergencySessionNamesItsDnnTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"sos\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the PDU session is for an IMS emergency", true)], known := [("the Emergency DNN", "\"sos\"")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the PDU session is for an IMS emergency", true)], known := [("the Emergency DNN", "\"sos\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencySessionNamesItsDnn.watch : Watch emergencySessionNamesItsDnn where read := valuesInMessages policyBook "emergency session names its dnn"

/-- What a value has, and when. -/
def emergencyWithoutSupiGivesThePeiTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency", "the SUPI is not available"], [(["pei"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency", "the SUPI is not available"], [(["invalidSupi"], "true")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency", "the SUPI is not authenticated"], [(["pei"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency", "the SUPI is not authenticated"], [(["invalidSupi"], "true")]⟩]
example : contentsExist emergencyWithoutSupiGivesThePeiTable = true := by decide +kernel

/-- When the SUPI of the UE in an emergency session is not available or not authenticated, the SMF gives the PEI in `pei`, and sets `invalidSupi` to true. (`emergencyWithoutSupiGivesThePeiTable`) -/
abbrev emergencyWithoutSupiGivesThePei : Rule (CommonValue "emergency without supi gives the pei") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn emergencyWithoutSupiGivesThePeiTable x).isEmpty
  demands x := hasContents emergencyWithoutSupiGivesThePeiTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"pei\":\"imei-123456789012345\",\"invalidSupi\":true}", told := [("the PDU session is for an IMS emergency", true), ("the SUPI is not available", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"pei\":\"imei-123456789012345\"}", told := [("the PDU session is for an IMS emergency", true), ("the SUPI is not authenticated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyWithoutSupiGivesThePei.watch : Watch emergencyWithoutSupiGivesThePei where read := valuesInMessages policyBook "emergency without supi gives the pei"

/-- What a value may have, and when. -/
def emergencySessionMayGiveMoreTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency"], [(["accessType"], ""), (["ratType"], ""), (["servingNetwork"], ""), (["userLocationInfo"], ""), (["ueTimeZone"], ""), (["ipv4Address"], ""), (["ipv6AddressPrefix"], ""), (["servNfId"], ""), (["accNetChId"], ""), (["chargEntityAddr"], ""), (["online"], ""), (["offline"], ""), (["chargingcharacteristics"], ""), (["traceReq"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency"], [(["supi"], "")]⟩,
  ⟨"SmPolicyContextData", ["the PDU session is for an IMS emergency", "the SMF has the GPSI"], [(["gpsi"], "")]⟩]
example : contentsExist emergencySessionMayGiveMoreTable = true := by decide +kernel

/-- For an emergency session, the SMF may give any other attribute of 4.2.2.2, such as the location or the access type, and the GPSI in `gpsi` if it has it; the SUPI, or a value of its own when it has none, may be in `supi`. (`emergencySessionMayGiveMoreTable`) -/
abbrev emergencySessionMayGiveMore : Rule (CommonValue "emergency session may give more") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn emergencySessionMayGiveMoreTable x).isEmpty
  demands x := hasContents emergencySessionMayGiveMoreTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"gpsi\":\"msisdn-4912345\",\"accessType\":\"3GPP_ACCESS\"}", told := [("the PDU session is for an IMS emergency", true), ("the SMF has the GPSI", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the PDU session is for an IMS emergency", true), ("the SMF has the GPSI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencySessionMayGiveMore.watch : Watch emergencySessionMayGiveMore where read := valuesInMessages policyBook "emergency session may give more"

/-- What the PCF does, and when. -/
def emergencyDuties : List CommonDuty := [
  ⟨"detects that the PDU session is restricted to IMS emergency services", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩,
  ⟨"uses its configured policies for the authorization and the policy decisions", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩,
  ⟨"provisions as 29.512 4.2.6 says PCC rules that restrict the access to emergency services", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩,
  ⟨"assigns the priorityLevel of the ARP as the local policies of the operator ask", [["the dnn of the request is one of the Emergency DNNs of the PCF", "the PCF provisions the authorized default QoS"]]⟩,
  ⟨"assigns preemptCap and preemptVuln of the ARP as the local policies of the operator ask", [["the dnn of the request is one of the Emergency DNNs of the PCF", "the PCF provisions the authorized default QoS", "the accessType of the request is 3GPP_ACCESS"]]⟩]
/-- The PCF recognizes an emergency session by its `dnn`, which is in its list of Emergency DNNs. It decides from its local policies, gives PCC rules that allow only the emergency services, as these policies ask, and assigns the priority level of the ARP, if it gives one, and over 3GPP access also the preemption attributes, as they ask. (`emergencyDuties`) -/
abbrev pcfDetectsEmergencySessions : Rule (PolicyDeed "pcf detects emergency sessions") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled emergencyDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "detects that the PDU session is restricted to IMS emergency services", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true)], done := true }
  broken := { nfType := "PCF", deed := "assigns preemptCap and preemptVuln of the ARP as the local policies of the operator ask", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true), ("the PCF provisions the authorized default QoS", true), ("the accessType of the request is 3GPP_ACCESS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfDetectsEmergencySessions.watch : Watch pcfDetectsEmergencySessions where read := policyDeeds "pcf detects emergency sessions"

/-- What the PCF does not do, and when. -/
def emergencyNeedsNoSubscriptionTable : List CommonDuty := [
  ⟨"checks the subscription at the UDR", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩,
  ⟨"obtains the authorized QoS from the UDR", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩]
/-- For an emergency session, the PCF does not check the subscription at the UDR, neither for the session nor for the authorized default QoS. (`emergencyNeedsNoSubscriptionTable`) -/
abbrev emergencyNeedsNoSubscription : Rule (PolicyDeed "emergency needs no subscription") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled emergencyNeedsNoSubscriptionTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "checks the subscription at the UDR", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true)], done := false }
  broken := { nfType := "PCF", deed := "obtains the authorized QoS from the UDR", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyNeedsNoSubscription.watch : Watch emergencyNeedsNoSubscription where read := policyDeeds "emergency needs no subscription"

/-- What the PCF may do, and when. -/
def emergencyQosMayBeProvisionedTable : List CommonDuty := [
  ⟨"provisions the authorized default QoS in authDefQos of a session rule as 29.512 4.2.3.6 says", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩,
  ⟨"provisions the authorized session AMBR as 29.512 4.2.3.5 says", [["the dnn of the request is one of the Emergency DNNs of the PCF"]]⟩]
/-- For an emergency session, the PCF may give the authorized default QoS, in `authDefQos` of a session rule as 4.2.3.6 says, and the authorized session AMBR as 4.2.3.5 says. (`emergencyQosMayBeProvisionedTable`) -/
abbrev emergencyQosMayBeProvisioned : Rule (PolicyDeed "emergency qos may be provisioned") where
  sources := [⟨"29.512", "4.2.2.9"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled emergencyQosMayBeProvisionedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the authorized default QoS in authDefQos of a session rule as 29.512 4.2.3.6 says", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the authorized session AMBR as 29.512 4.2.3.5 says", told := [("the dnn of the request is one of the Emergency DNNs of the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyQosMayBeProvisioned.watch : Watch emergencyQosMayBeProvisioned where read := policyDeeds "emergency qos may be provisioned"

/-- What the SMF does, and when. -/
def failedRulesAreHandledAsErrorsTable : List CommonDuty := [
  ⟨"performs the error handling of PCC rules", [["the provisioning of PCC rules failed", "the PDU session is for an IMS emergency"], ["the provisioning of PCC rules failed", "the PDU session is for remote provisioning over the user plane"]]⟩]
/-- When the SMF finds that PCC rules of an emergency session, or of a session for remote provisioning, could not be provisioned, it performs the error handling for PCC rules. (`failedRulesAreHandledAsErrorsTable`) -/
abbrev failedRulesAreHandledAsErrors : Rule (PolicyDeed "failed rules are handled as errors") where
  sources := [⟨"29.512", "4.2.2.9"⟩, ⟨"29.512", "4.2.2.21"⟩, ⟨"29.512", "4.2.3.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled failedRulesAreHandledAsErrorsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the error handling of PCC rules", told := [("the provisioning of PCC rules failed", true), ("the PDU session is for an IMS emergency", true)], done := true }
  broken := { nfType := "SMF", deed := "performs the error handling of PCC rules", told := [("the provisioning of PCC rules failed", true), ("the PDU session is for remote provisioning over the user plane", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRulesAreHandledAsErrors.watch : Watch failedRulesAreHandledAsErrors where read := policyDeeds "failed rules are handled as errors"

/-! ## Charging identifier of the access network -/

/-- What a value may have, and when. -/
def chargingIdentifierMayBeGivenTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the SMF has the charging identifier of the session", "the charging identifier fits into 32 bits"], [(["accNetChId"], "")]⟩,
  ⟨"SmPolicyContextData", ["the SMF has the address of the node that charges"], [(["chargEntityAddr"], "")]⟩]
example : contentsExist chargingIdentifierMayBeGivenTable = true := by decide +kernel

/-- When a PDU session is set up, the SMF may give its charging identifier in `accNetChId` if it fits into 32 bits, and the address of the node that charges in `chargEntityAddr`. (`chargingIdentifierMayBeGivenTable`) -/
abbrev chargingIdentifierMayBeGiven : Rule (CommonValue "charging identifier may be given") where
  sources := [⟨"29.512", "4.2.2.11"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn chargingIdentifierMayBeGivenTable x).isEmpty
  demands x := hasContents chargingIdentifierMayBeGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"accNetChId\":{\"accNetChaIdValue\":7,\"sessionChScope\":true}}", told := [("the SMF has the charging identifier of the session", true), ("the charging identifier fits into 32 bits", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the SMF has the address of the node that charges", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierMayBeGiven.watch : Watch chargingIdentifierMayBeGiven where read := valuesInMessages policyBook "charging identifier may be given"

/-- What a value has, and when. -/
def chargingIdentifierHasItsAttributeTable : List PolicyContent := [
  ⟨"AccNetChId", [inCreation, (notSo withEpc), "the charging identifier fits into 32 bits"], [(["accNetChaIdValue"], "")]⟩,
  ⟨"AccNetChId", [inCreation, (notSo withEpc), "the charging identifier fits into 32 bits"], [(["sessionChScope"], "true")]⟩,
  ⟨"AccNetChId", [inCreation, "the SMF supports AccNetChargId_String", (notSo "the charging identifier fits into 32 bits"), "the SMF knows that the PCF supports AccNetChargId_String"], [(["accNetChargId"], "")]⟩]
example : contentsExist chargingIdentifierHasItsAttributeTable = true := by decide +kernel

/-- The charging identifier of the session is in `accNetChaIdValue`, with `sessionChScope` true, when it fits into 32 bits; a longer one is in `accNetChargId`, with the feature AccNetChargId_String when the SMF knows that the PCF supports it. (`chargingIdentifierHasItsAttributeTable`) -/
abbrev chargingIdentifierHasItsAttribute : Rule (CommonValue "charging identifier has its attribute") where
  sources := [⟨"29.512", "4.2.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn chargingIdentifierHasItsAttributeTable x).isEmpty
  demands x := hasContents chargingIdentifierHasItsAttributeTable x
  respected := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7,\"sessionChScope\":true}", told := [(inCreation, true), (withEpc, false), ("the charging identifier fits into 32 bits", true)] }
  broken := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7,\"sessionChScope\":true}", told := [(inCreation, true), ("the SMF supports AccNetChargId_String", true), ("the charging identifier fits into 32 bits", false), ("the SMF knows that the PCF supports AccNetChargId_String", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierHasItsAttribute.watch : Watch chargingIdentifierHasItsAttribute where read := valuesInMessages policyBook "charging identifier has its attribute"

/-- What is not in a value, and when. -/
def longChargingIdentifierNeedsSupportTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the SMF supports AccNetChargId_String", (notSo "the charging identifier fits into 32 bits"), (notSo "the SMF knows that the PCF supports AccNetChargId_String")], [(["accNetChId"], "")]⟩]
example : contentsExist longChargingIdentifierNeedsSupportTable = true := by decide +kernel

/-- When the charging identifier does not fit into 32 bits and the SMF, which supports AccNetChargId_String, does not know whether the PCF does, the SMF does not give it. (`longChargingIdentifierNeedsSupportTable`) -/
abbrev longChargingIdentifierNeedsSupport : Rule (CommonValue "long charging identifier needs support") where
  sources := [⟨"29.512", "4.2.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn longChargingIdentifierNeedsSupportTable x).isEmpty
  demands x := lacksContents longChargingIdentifierNeedsSupportTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the SMF supports AccNetChargId_String", true), ("the charging identifier fits into 32 bits", false), ("the SMF knows that the PCF supports AccNetChargId_String", false)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"accNetChId\":{\"accNetChargId\":\"abcdefgh\",\"sessionChScope\":true}}", told := [("the SMF supports AccNetChargId_String", true), ("the charging identifier fits into 32 bits", false), ("the SMF knows that the PCF supports AccNetChargId_String", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longChargingIdentifierNeedsSupport.watch : Watch longChargingIdentifierNeedsSupport where read := valuesInMessages policyBook "long charging identifier needs support"

/-! ## IP index, IMS signalling and cleanup -/

/-- What a value may have, and when. -/
def ipIndexMayBeProvidedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the pduSessionType of the request is IPV4, IPV6 or IPV4V6", (notSo "the SMF gave the IPv4 address of the UE")], [(["ipv4Index"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the pduSessionType of the request is IPV4, IPV6 or IPV4V6", (notSo "the SMF gave the IPv6 prefix of the UE")], [(["ipv6Index"], "")]⟩]
example : contentsExist ipIndexMayBeProvidedTable = true := by decide +kernel

/-- For a session of type IPV4, IPV6 or IPV4V6 for which the SMF gave no address of this kind, the PCF may give what helps to choose one, from the subscription and the policies of the operator: `ipv4Index` for an IPv4 address, `ipv6Index` for an IPv6 prefix. (`ipIndexMayBeProvidedTable`) -/
abbrev ipIndexMayBeProvided : Rule (CommonValue "ip index may be provided") where
  sources := [⟨"29.512", "4.2.2.14"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn ipIndexMayBeProvidedTable x).isEmpty
  demands x := hasContents ipIndexMayBeProvidedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"ipv4Index\":1}", told := [(inCreationAnswer, true), ("the pduSessionType of the request is IPV4, IPV6 or IPV4V6", true), ("the SMF gave the IPv4 address of the UE", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the pduSessionType of the request is IPV4, IPV6 or IPV4V6", true), ("the SMF gave the IPv6 prefix of the UE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipIndexMayBeProvided.watch : Watch ipIndexMayBeProvided where read := valuesInMessages policyBook "ip index may be provided"

/-- What is not in a value, and when. -/
def ipIndexStaysInItsCaseTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the SMF gave the IPv4 address of the UE"], [(["ipv4Index"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the SMF gave the IPv6 prefix of the UE"], [(["ipv6Index"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the pduSessionType of the request is IPV4, IPV6 or IPV4V6")], [(["ipv4Index"], ""), (["ipv6Index"], "")]⟩]
example : contentsExist ipIndexStaysInItsCaseTable = true := by decide +kernel

/-- The PCF gives no `ipv4Index` when the SMF gave the IPv4 address, no `ipv6Index` when it gave the IPv6 prefix, and neither for a session that has no IP type. (`ipIndexStaysInItsCaseTable`) -/
abbrev ipIndexStaysInItsCase : Rule (CommonValue "ip index stays in its case") where
  sources := [⟨"29.512", "4.2.2.14"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ipIndexStaysInItsCaseTable x).isEmpty
  demands x := lacksContents ipIndexStaysInItsCaseTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the SMF gave the IPv4 address of the UE", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"ipv6Index\":1}", told := [(inCreationAnswer, true), ("the pduSessionType of the request is IPV4, IPV6 or IPV4V6", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipIndexStaysInItsCase.watch : Watch ipIndexStaysInItsCase where read := valuesInMessages policyBook "ip index stays in its case"

/-- What the SMF may do, and when. -/
def smfMayUseTheIpIndexTable : List CommonDuty := [
  ⟨"uses the IP index to select how the IP address is allocated", [["the PCF gave an IP index", "several methods or instances can allocate the address"]]⟩]
/-- The SMF may use the IP index of the PCF to choose how the address of the UE is allocated, when there are several methods or several instances of one. (`smfMayUseTheIpIndexTable`) -/
abbrev smfMayUseTheIpIndex : Rule (PolicyDeed "smf may use the ip index") where
  sources := [⟨"29.512", "4.2.2.14"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfMayUseTheIpIndexTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the IP index to select how the IP address is allocated", told := [("the PCF gave an IP index", true), ("several methods or instances can allocate the address", true)], done := true }
  broken := { nfType := "SMF", deed := "uses the IP index to select how the IP address is allocated", told := [("the PCF gave an IP index", true), ("several methods or instances can allocate the address", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayUseTheIpIndex.watch : Watch smfMayUseTheIpIndex where read := policyDeeds "smf may use the ip index"

/-- What a value has, and when. -/
def usageOfTheQosFlowIsAnsweredTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the SMF gave qosFlowUsage in the request"], [(["qosFlowUsage"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the SMF gave IMS_SIG in qosFlowUsage", "the PCF accepts that the default QoS flow is dedicated to IMS signalling"], [(["qosFlowUsage"], "IMS_SIG")]⟩]
example : contentsExist usageOfTheQosFlowIsAnsweredTable = true := by decide +kernel

/-- When the request says with `qosFlowUsage` what the default QoS flow is for, the answer has `qosFlowUsage` with the authorized use: IMS_SIG when the SMF asked for it and the PCF accepts that the flow is only for IMS signalling. (`usageOfTheQosFlowIsAnsweredTable`) -/
abbrev usageOfTheQosFlowIsAnswered : Rule (CommonValue "usage of the qos flow is answered") where
  sources := [⟨"29.512", "4.2.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn usageOfTheQosFlowIsAnsweredTable x).isEmpty
  demands x := hasContents usageOfTheQosFlowIsAnsweredTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosFlowUsage\":\"GENERAL\"}", told := [(inCreationAnswer, true), ("the SMF gave qosFlowUsage in the request", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"qosFlowUsage\":\"GENERAL\"}", told := [(inCreationAnswer, true), ("the SMF gave IMS_SIG in qosFlowUsage", true), ("the PCF accepts that the default QoS flow is dedicated to IMS signalling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageOfTheQosFlowIsAnswered.watch : Watch usageOfTheQosFlowIsAnswered where read := valuesInMessages policyBook "usage of the qos flow is answered"

/-- What the PCF does, and when. -/
def imsSignallingHasItsQosFlowTable : List CommonDuty := [
  ⟨"restricts the default QoS flow to IMS signalling with the 5QI for it as 23.228 says", [["the SMF gave IMS_SIG in qosFlowUsage", "the PCF accepts that the default QoS flow is dedicated to IMS signalling"]]⟩]
/-- When the PCF accepts that the default QoS flow is only for IMS signalling, it restricts the flow to this use as 23.228 says, with the 5QI for IMS signalling. (`imsSignallingHasItsQosFlowTable`) -/
abbrev imsSignallingHasItsQosFlow : Rule (PolicyDeed "ims signalling has its qos flow") where
  sources := [⟨"29.512", "4.2.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled imsSignallingHasItsQosFlowTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "restricts the default QoS flow to IMS signalling with the 5QI for it as 23.228 says", told := [("the SMF gave IMS_SIG in qosFlowUsage", true), ("the PCF accepts that the default QoS flow is dedicated to IMS signalling", true)], done := true }
  broken := { nfType := "PCF", deed := "restricts the default QoS flow to IMS signalling with the 5QI for it as 23.228 says", told := [("the SMF gave IMS_SIG in qosFlowUsage", true), ("the PCF accepts that the default QoS flow is dedicated to IMS signalling", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsSignallingHasItsQosFlow.watch : Watch imsSignallingHasItsQosFlow where read := policyDeeds "ims signalling has its qos flow"

/-- What the PCF does not do, and when. -/
def otherFlowsKeepOffTheImsQosTable : List CommonDuty := [
  ⟨"gives a PCC rule the 5QI for IMS signalling", [["the SMF gave IMS_SIG in qosFlowUsage", (notSo "the PCF gave IMS_SIG in qosFlowUsage")]]⟩]
/-- When the SMF asked for IMS_SIG and the decision does not have it, no PCC rule of the PCF has the 5QI for IMS signalling. (`otherFlowsKeepOffTheImsQosTable`) -/
abbrev otherFlowsKeepOffTheImsQos : Rule (PolicyDeed "other flows keep off the ims qos") where
  sources := [⟨"29.512", "4.2.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled otherFlowsKeepOffTheImsQosTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives a PCC rule the 5QI for IMS signalling", told := [("the SMF gave IMS_SIG in qosFlowUsage", true), ("the PCF gave IMS_SIG in qosFlowUsage", false)], done := false }
  broken := { nfType := "PCF", deed := "gives a PCC rule the 5QI for IMS signalling", told := [("the SMF gave IMS_SIG in qosFlowUsage", true), ("the PCF gave IMS_SIG in qosFlowUsage", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherFlowsKeepOffTheImsQos.watch : Watch otherFlowsKeepOffTheImsQos where read := policyDeeds "other flows keep off the ims qos"

/-- What a value may have, and when. -/
def smfMayIdentifyItselfTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [], [(["smfId"], "")]⟩, ⟨"SmPolicyContextData", ["the SMF has a recovery timestamp"], [(["recoveryTime"], "")]⟩]
example : contentsExist smfMayIdentifyItselfTable = true := by decide +kernel

/-- In the request that creates the policy association, the SMF may give its identity in `smfId` and its recovery timestamp in `recoveryTime`. (`smfMayIdentifyItselfTable`) -/
abbrev smfMayIdentifyItself : Rule (CommonValue "smf may identify itself") where
  sources := [⟨"29.512", "4.2.2.16"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn smfMayIdentifyItselfTable x).isEmpty
  demands x := hasContents smfMayIdentifyItselfTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"smfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14b02\",\"recoveryTime\":\"2024-01-01T00:00:00Z\"}", told := [("the SMF has a recovery timestamp", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayIdentifyItself.watch : Watch smfMayIdentifyItself where read := valuesInMessages policyBook "smf may identify itself"

/-- What the PCF may do, and when. -/
def pcfMayCleanUpTable : List CommonDuty := [
  ⟨"supervises the status of the SMF as 29.510 5.2 says", [["the SMF gave smfId"]]⟩,
  ⟨"cleans up when the status of the SMF changes", [["the SMF gave smfId", "the PCF supervises the status of the SMF"]]⟩,
  ⟨"uses smfId and recoveryTime in the cleanup of 23.527 6.4", [["the SMF gave smfId", "the SMF gave recoveryTime"]]⟩]
/-- The PCF may use `smfId` to watch the status of the SMF as 29.510 5.2 says and clean up when it changes, and `smfId` with `recoveryTime` in the cleanup of 23.527 6.4. (`pcfMayCleanUpTable`) -/
abbrev pcfMayCleanUp : Rule (PolicyDeed "pcf may clean up") where
  sources := [⟨"29.512", "4.2.2.16"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayCleanUpTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "supervises the status of the SMF as 29.510 5.2 says", told := [("the SMF gave smfId", true)], done := true }
  broken := { nfType := "PCF", deed := "uses smfId and recoveryTime in the cleanup of 23.527 6.4", told := [("the SMF gave smfId", true), ("the SMF gave recoveryTime", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayCleanUp.watch : Watch pcfMayCleanUp where read := policyDeeds "pcf may clean up"

/-! ## ATSSS -/

/-- What a value has, and when. -/
def atsssCapabilityComesWithTheIndicationTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (notSo (feature "EnATSSS_v3")), "the PDU session is an MA PDU session or may become one"], [(["atsssCapab"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v3"), "the PDU session is an MA PDU session or may become one"], [(["atsssCapab"], ""), (["atsssCapabs"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), "the PDU session is an MA PDU session or may become one"], [(["maPduInd"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v3"), "the PDU session is an MA PDU session or may become one"], [(["maPduInd"], "")]⟩]
example : contentsExist atsssCapabilityComesWithTheIndicationTable = true := by decide +kernel

/-- With ATSSS, the request that creates the association has the ATSSS capability in `atsssCapab` and the indication of an MA PDU session in `maPduInd`. With EnATSSS_v3, the capability may be in `atsssCapabs` instead. (`atsssCapabilityComesWithTheIndicationTable`) -/
abbrev atsssCapabilityComesWithTheIndication : Rule (CommonValue "atsss capability comes with the indication") where
  sources := [⟨"29.512", "4.2.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn atsssCapabilityComesWithTheIndicationTable x).isEmpty
  demands x := hasContents atsssCapabilityComesWithTheIndicationTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"atsssCapab\":\"ATSSS_LL\",\"maPduInd\":\"MA_PDU_REQUEST\"}", told := [(feature "ATSSS", true), (feature "EnATSSS_v3", false), ("the PDU session is an MA PDU session or may become one", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"atsssCapab\":\"ATSSS_LL\"}", told := [(feature "ATSSS", true), ("the PDU session is an MA PDU session or may become one", true), (feature "EnATSSS_v3", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssCapabilityComesWithTheIndication.watch : Watch atsssCapabilityComesWithTheIndication where read := valuesInMessages policyBook "atsss capability comes with the indication"

/-- The ATSSS capability of an MA PDU session, by what the UE supports, what the DNN allows and what the UPF can do. -/
def sessionCapabilities : List PolicyContent := [
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", (notSo "the UE supports MPQUIC-UDP with any steering mode"), "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", "the UPF supports the measurement of the RTT without the PMF protocol"], [(["atsssCapab"], "MPTCP_ATSSS_LL_WITH_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", (notSo "the UE supports MPQUIC-UDP with any steering mode"), "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", (notSo "the UPF supports the measurement of the RTT without the PMF protocol")], [(["atsssCapab"], "MPTCP_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", (notSo "the UE supports MPQUIC-UDP with any steering mode"), "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows ATSSS-LL only with Active-Standby"], [(["atsssCapab"], "MPTCP_ATSSS_LL_WITH_ASMODE_DLUL")]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", (notSo "the UE supports MPQUIC-UDP with any steering mode"), "the UE supports ATSSS-LL with any steering mode that it allows", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode"], [(["atsssCapab"], "MPTCP_ATSSS_LL")]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (has "atsssCapab"), (notSo "the UE supports MPTCP with any steering mode"), (notSo "the UE supports MPQUIC-UDP with any steering mode"), "the UE supports ATSSS-LL with any steering mode that it allows", "the configuration of the DNN allows ATSSS-LL with any steering mode"], [(["atsssCapab"], "ATSSS_LL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), (notSo "the UE supports MPTCP with any steering mode"), "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", "the UPF supports the measurement of the RTT without the PMF protocol"], [(["atsssCapab"], "MPQUIC_ATSSS_LL_WITH_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), (notSo "the UE supports MPTCP with any steering mode"), "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", (notSo "the UPF supports the measurement of the RTT without the PMF protocol")], [(["atsssCapab"], "MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), (notSo "the UE supports MPTCP with any steering mode"), "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL only with Active-Standby"], [(["atsssCapab"], "MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), (notSo "the UE supports MPTCP with any steering mode"), "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL with any steering mode that it allows", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode"], [(["atsssCapab"], "MPQUIC_ATSSS_LL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", "the UPF supports the measurement of the RTT without the PMF protocol"], [(["atsssCapab"], "MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode", "the configuration of the DNN allows to measure the RTT without the PMF protocol", (notSo "the UPF supports the measurement of the RTT without the PMF protocol")], [(["atsssCapab"], "MPTCP_MPQUIC_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL only with Active-Standby", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL only with Active-Standby"], [(["atsssCapab"], "MPTCP_MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v2"), (has "atsssCapab"), "the UE supports MPTCP with any steering mode", "the UE supports MPQUIC-UDP with any steering mode", "the UE supports ATSSS-LL with any steering mode that it allows", "the configuration of the DNN allows MPTCP with any steering mode", "the configuration of the DNN allows MPQUIC-UDP with any steering mode", "the configuration of the DNN allows ATSSS-LL with any steering mode"], [(["atsssCapab"], "MPTCP_MPQUIC_ATSSS_LL")]⟩]
example : contentsExist sessionCapabilities = true := by decide +kernel

/-- The value that the SMF gives in `atsssCapab` for the MA PDU session follows from what the UE supports, from what the configuration of the DNN allows, and from whether the UPF can measure the round trip time without the PMF protocol; those with MPQUIC need EnATSSS_v2. A capability that the SMF gives in `atsssCapabs`, with EnATSSS_v3, is left to Annex D. (`sessionCapabilities`) -/
abbrev atsssCapabilityIsThatOfTheSession : Rule (CommonValue "atsss capability is that of the session") where
  sources := [⟨"29.512", "4.2.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn sessionCapabilities x).isEmpty
  demands x := hasContents sessionCapabilities x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"maPduInd\":\"MA_PDU_REQUEST\",\"atsssCapab\":\"ATSSS_LL\"}", told := [(feature "ATSSS", true), ("the UE supports MPTCP with any steering mode", false), ("the UE supports MPQUIC-UDP with any steering mode", false), ("the UE supports ATSSS-LL with any steering mode that it allows", true), ("the configuration of the DNN allows ATSSS-LL with any steering mode", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"maPduInd\":\"MA_PDU_REQUEST\",\"atsssCapab\":\"MPTCP_ATSSS_LL\"}", told := [(feature "ATSSS", true), ("the UE supports MPTCP with any steering mode", true), ("the UE supports MPQUIC-UDP with any steering mode", false), ("the UE supports ATSSS-LL only with Active-Standby", true), ("the configuration of the DNN allows MPTCP with any steering mode", true), ("the configuration of the DNN allows ATSSS-LL with any steering mode", true), ("the configuration of the DNN allows to measure the RTT without the PMF protocol", true), ("the UPF supports the measurement of the RTT without the PMF protocol", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssCapabilityIsThatOfTheSession.watch : Watch atsssCapabilityIsThatOfTheSession where read := valuesInMessages policyBook "atsss capability is that of the session"

/-- What a value has, and when. -/
def maPduIndicationFollowsTheUeTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the UE gave the MA PDU Request Indication", "the subscription in the UDM and the policies of the operator allow the MA PDU session"], [(["maPduInd"], "MA_PDU_REQUEST")]⟩,
  ⟨"SmPolicyContextData", [(notSo "the UE gave the MA PDU Request Indication"), "the UE gave the indication that the network may upgrade to an MA PDU session", "the subscription in the UDM and the policies of the operator allow the MA PDU session"], [(["maPduInd"], "MA_PDU_NETWORK_UPGRADE_ALLOWED")]⟩]
example : contentsExist maPduIndicationFollowsTheUeTable = true := by decide +kernel

/-- When the SMF finds from the subscription and the policies of the operator that the MA PDU session is allowed, `maPduInd` has MA_PDU_REQUEST if the UE gave the MA PDU Request Indication, and otherwise MA_PDU_NETWORK_UPGRADE_ALLOWED if the UE allows the network to upgrade the session. (`maPduIndicationFollowsTheUeTable`) -/
abbrev maPduIndicationFollowsTheUe : Rule (CommonValue "ma pdu indication follows the ue") where
  sources := [⟨"29.512", "4.2.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn maPduIndicationFollowsTheUeTable x).isEmpty
  demands x := hasContents maPduIndicationFollowsTheUeTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"maPduInd\":\"MA_PDU_REQUEST\",\"atsssCapab\":\"ATSSS_LL\"}", told := [("the UE gave the MA PDU Request Indication", true), ("the subscription in the UDM and the policies of the operator allow the MA PDU session", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"maPduInd\":\"MA_PDU_REQUEST\",\"atsssCapab\":\"ATSSS_LL\"}", told := [("the UE gave the MA PDU Request Indication", false), ("the UE gave the indication that the network may upgrade to an MA PDU session", true), ("the subscription in the UDM and the policies of the operator allow the MA PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maPduIndicationFollowsTheUe.watch : Watch maPduIndicationFollowsTheUe where read := valuesInMessages policyBook "ma pdu indication follows the ue"

end FiveG.SmPolicy
