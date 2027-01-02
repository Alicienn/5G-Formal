import FiveG.SmPolicy.Procedures

/-! What the PCF provisions for AF sessions with required QoS and for time sensitive communication, and what the SMF makes of it (29.512 4.2.3.22 to 4.2.3.24). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## AF sessions with required QoS -/

/-- What the PCF does, and when. -/
def requiredQosIsDerivedTable : List CommonDuty := [
  ⟨"authorizes the service information of the AF", [["the PCF received a QoS reference or individual QoS parameters in the first service information of the AF"]]⟩,
  ⟨"derives the QoS parameters of the PCC rules from the service information and its QoS reference or individual parameters", [["the PCF received a QoS reference or individual QoS parameters in the first service information of the AF"]]⟩,
  ⟨"updates the QoS parameters of the PCC rules", [["the PCF received another QoS reference or other individual QoS parameters in a modification of the service information"]]⟩]
/-- When the service information of an AF has a QoS reference or individual QoS parameters, the PCF authorizes it and derives the QoS of its PCC rules from them; when they change, it updates this QoS. (`requiredQosIsDerivedTable`) -/
abbrev requiredQosIsDerived : Rule (PolicyDeed "required qos is derived") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled requiredQosIsDerivedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the service information of the AF", told := [("the PCF received a QoS reference or individual QoS parameters in the first service information of the AF", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the QoS parameters of the PCC rules", told := [("the PCF received another QoS reference or other individual QoS parameters in a modification of the service information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredQosIsDerived.watch : Watch requiredQosIsDerived where read := policyDeeds "required qos is derived"

/-- What the PCF does, and when. -/
def alternativeQosIsDerivedTable : List CommonDuty := [
  ⟨"derives alternative QoS parameter sets for the PCC rules", [[(feature "AuthorizationWithRequiredQoS"), "the PCF authorizes service information with Alternative Service Requirements of the AF"]]⟩,
  ⟨"updates or provides the alternative QoS parameter sets of the PCC rules", [[(feature "AuthorizationWithRequiredQoS"), "the AF changed or newly gave Alternative Service Requirements in a modification of the service information"]]⟩,
  ⟨"provisions the PCC rules with the alternative QoS parameter sets", [[(feature "AuthorizationWithRequiredQoS"), "the PCF authorizes service information with Alternative Service Requirements of the AF"]]⟩,
  ⟨"enables QoS notification control", [[(feature "AuthorizationWithRequiredQoS"), "the PCF authorizes service information with Alternative Service Requirements of the AF", (notSo "QoS notification control is enabled for the PCC rule")]]⟩]
/-- With AuthorizationWithRequiredQoS, the PCF derives alternative QoS parameter sets for the PCC rules from the Alternative Service Requirements of the AF, and updates or adds them when the AF changes these or gives them for the first time in a modification. With alternative sets, it enables QoS notification control if it is not enabled yet. (`alternativeQosIsDerivedTable`) -/
abbrev alternativeQosIsDerived : Rule (PolicyDeed "alternative qos is derived") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled alternativeQosIsDerivedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives alternative QoS parameter sets for the PCC rules", told := [(feature "AuthorizationWithRequiredQoS", true), ("the PCF authorizes service information with Alternative Service Requirements of the AF", true)], done := true }
  broken := { nfType := "PCF", deed := "enables QoS notification control", told := [(feature "AuthorizationWithRequiredQoS", true), ("the PCF authorizes service information with Alternative Service Requirements of the AF", true), ("QoS notification control is enabled for the PCC rule", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosIsDerived.watch : Watch alternativeQosIsDerived where read := policyDeeds "alternative qos is derived"

/-- What a value has, and when. -/
def alternativeQosHasItsPlacesTable : List PolicyContent := [
  ⟨"PccRule", [(feature "AuthorizationWithRequiredQoS"), "the PCF derived alternative QoS parameter sets for the rule"], [(["refAltQosParams"], "")]⟩,
  ⟨"SmPolicyDecision", [(feature "AuthorizationWithRequiredQoS"), "the PCF derived alternative QoS parameter sets that the SMF does not have"], [(["qosDecs"], "")]⟩,
  ⟨"QosData", [(feature "AuthorizationWithRequiredQoS"), "it is an alternative QoS parameter set", firstTime], [(["qosId"], "")]⟩,
  ⟨"QosData", [(feature "AuthorizationWithRequiredQoS"), "it is an alternative QoS parameter set", firstTime], [(["packetDelayBudget"], "")]⟩,
  ⟨"QosData", [(feature "AuthorizationWithRequiredQoS"), "it is an alternative QoS parameter set", firstTime], [(["packetErrorRate"], "")]⟩,
  ⟨"QosData", [(feature "AuthorizationWithRequiredQoS"), "it is an alternative QoS parameter set", firstTime], [(["gbrUl"], "")]⟩,
  ⟨"QosData", [(feature "AuthorizationWithRequiredQoS"), "it is an alternative QoS parameter set", firstTime], [(["gbrDl"], "")]⟩]
example : contentsExist alternativeQosHasItsPlacesTable = true := by decide +kernel

/-- How alternative QoS parameter sets are given: the PCC rule refers to them in `refAltQosParams`, the decision has them in `qosDecs`, and each has its identity in `qosId`, the packet delay budget, the packet error rate, and the guaranteed bit rates of uplink and downlink. (`alternativeQosHasItsPlacesTable`) -/
abbrev alternativeQosHasItsPlaces : Rule (CommonValue "alternative qos has its places") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn alternativeQosHasItsPlacesTable x).isEmpty
  demands x := hasContents alternativeQosHasItsPlacesTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"packetDelayBudget\":100,\"packetErrorRate\":\"1E-3\",\"gbrUl\":\"1 Mbps\",\"gbrDl\":\"1 Mbps\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("it is an alternative QoS parameter set", true), (firstTime, true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q2\",\"packetDelayBudget\":100,\"packetErrorRate\":\"1E-3\",\"gbrDl\":\"1 Mbps\"}", told := [(feature "AuthorizationWithRequiredQoS", true), ("it is an alternative QoS parameter set", true), (firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosHasItsPlaces.watch : Watch alternativeQosHasItsPlaces where read := valuesInMessages policyBook "alternative qos has its places"

/-- `refAltQosParams` has the alternative QoS parameter sets in the order of their priority, the first one with the highest. -/
abbrev alternativeQosIsInOrder : Rule (CommonValue "alternative qos is in order") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && x.value.has "refAltQosParams" && !(x.knows "an alternative QoS parameter set, by falling priority").isEmpty
  demands x := (valuesThrough ["refAltQosParams"] x.value).map plainText == x.knows "an alternative QoS parameter set, by falling priority"
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refAltQosParams\":[\"q2\",\"q3\"]}", known := [("an alternative QoS parameter set, by falling priority", "q2"), ("an alternative QoS parameter set, by falling priority", "q3")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refAltQosParams\":[\"q3\",\"q2\"]}", known := [("an alternative QoS parameter set, by falling priority", "q2"), ("an alternative QoS parameter set, by falling priority", "q3")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosIsInOrder.watch : Watch alternativeQosIsInOrder where read := valuesInMessages policyBook "alternative qos is in order"

/-- What a value has, and when. -/
def ueStaysUninformedWhenDecidedTable : List PolicyContent := [
  ⟨"PccRule", [(feature "DisableUENotification"), "the AF indicated that the UE need not be informed of changes of alternative QoS profiles", "the PCF decided to disable the notifications to the UE"], [(["disUeNotif"], "true")]⟩]
example : contentsExist ueStaysUninformedWhenDecidedTable = true := by decide +kernel

/-- With DisableUENotification, when the AF said that the UE need not hear of changes of the alternative QoS profiles, and the PCF decides to disable this, the PCC rule has `disUeNotif` with true. (`ueStaysUninformedWhenDecidedTable`) -/
abbrev ueStaysUninformedWhenDecided : Rule (CommonValue "ue stays uninformed when decided") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ueStaysUninformedWhenDecidedTable x).isEmpty
  demands x := hasContents ueStaysUninformedWhenDecidedTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"disUeNotif\":true}", told := [(feature "DisableUENotification", true), ("the AF indicated that the UE need not be informed of changes of alternative QoS profiles", true), ("the PCF decided to disable the notifications to the UE", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "DisableUENotification", true), ("the AF indicated that the UE need not be informed of changes of alternative QoS profiles", true), ("the PCF decided to disable the notifications to the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStaysUninformedWhenDecided.watch : Watch ueStaysUninformedWhenDecided where read := valuesInMessages policyBook "ue stays uninformed when decided"

/-- What a value may have, and when. -/
def pduSetQosMayBeGivenTable : List PolicyContent := [
  ⟨"QosData", [(feature "PDUSetHandling"), "the PCF derived PDU Set QoS parameters for the PCC rule"], [(["pduSetQosDl"], ""), (["pduSetQosUl"], "")]⟩]
example : contentsExist pduSetQosMayBeGivenTable = true := by decide +kernel

/-- With PDUSetHandling, the PCF may derive PDU Set QoS parameters for a PCC rule, from its configuration or from what the AF asks, and give them in `pduSetQosDl` and `pduSetQosUl` of its QoS decision. (`pduSetQosMayBeGivenTable`) -/
abbrev pduSetQosMayBeGiven : Rule (CommonValue "pdu set qos may be given") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn pduSetQosMayBeGivenTable x).isEmpty
  demands x := hasContents pduSetQosMayBeGivenTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}}", told := [(feature "PDUSetHandling", true), ("the PCF derived PDU Set QoS parameters for the PCC rule", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "PDUSetHandling", true), ("the PCF derived PDU Set QoS parameters for the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetQosMayBeGiven.watch : Watch pduSetQosMayBeGiven where read := valuesInMessages policyBook "pdu set qos may be given"

/-- What the SMF does, and when. -/
def smfDerivesTheQosProfilesTable : List CommonDuty := [
  ⟨"enforces the PCC rule", [["the PCC rule has alternative QoS parameter sets"]]⟩,
  ⟨"derives the alternative QoS profiles towards the access network from the alternative QoS parameter sets", [["the PCC rule has alternative QoS parameter sets"]]⟩,
  ⟨"adds the PDU Set QoS parameters to the QoS profile of the QoS flow as 29.502 says", [[(feature "PDUSetHandling"), "the PCC rule has PDU Set QoS parameters"]]⟩]
/-- The SMF enforces PCC rules with alternative QoS parameter sets, and derives alternative QoS profiles towards the access network from these. It adds the PDU Set QoS parameters of a PCC rule to the QoS profile of the QoS flow, as 29.502 says. (`smfDerivesTheQosProfilesTable`) -/
abbrev smfDerivesTheQosProfiles : Rule (PolicyDeed "smf derives the qos profiles") where
  sources := [⟨"29.512", "4.2.3.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfDerivesTheQosProfilesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "enforces the PCC rule", told := [("the PCC rule has alternative QoS parameter sets", true)], done := true }
  broken := { nfType := "SMF", deed := "adds the PDU Set QoS parameters to the QoS profile of the QoS flow as 29.502 says", told := [(feature "PDUSetHandling", true), ("the PCC rule has PDU Set QoS parameters", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfDerivesTheQosProfiles.watch : Watch smfDerivesTheQosProfiles where read := policyDeeds "smf derives the qos profiles"

/-! ## Management information of the TSC user plane node -/

/-- What the PCF does, and when. -/
def managementInformationIsForwardedTable : List CommonDuty := [
  ⟨"sends the SMF a notification with the management information", [[(feature "TimeSensitiveNetworking"), "the PCF received a UMIC from the TSN AF or the TSCTSF"], [(feature "TimeSensitiveNetworking"), "the PCF received a PMIC for the DS-TT"], [(feature "TimeSensitiveNetworking"), "the PCF received PMICs for the NW-TT"], [(feature "TimeSensitiveCommunication"), "the PCF received a UMIC from the TSN AF or the TSCTSF"], [(feature "TimeSensitiveCommunication"), "the PCF received a PMIC for the DS-TT"], [(feature "TimeSensitiveCommunication"), "the PCF received PMICs for the NW-TT"]]⟩]
/-- With TimeSensitiveNetworking or TimeSensitiveCommunication, the PCF sends the SMF a notification with the management information for the user plane node and its ports that it received from the TSN AF or the TSCTSF. (`managementInformationIsForwardedTable`) -/
abbrev managementInformationIsForwarded : Rule (PolicyDeed "management information is forwarded") where
  sources := [⟨"29.512", "4.2.3.23"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled managementInformationIsForwardedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "sends the SMF a notification with the management information", told := [(feature "TimeSensitiveNetworking", true), ("the PCF received a UMIC from the TSN AF or the TSCTSF", true)], done := true }
  broken := { nfType := "PCF", deed := "sends the SMF a notification with the management information", told := [(feature "TimeSensitiveCommunication", true), ("the PCF received PMICs for the NW-TT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementInformationIsForwarded.watch : Watch managementInformationIsForwarded where read := policyDeeds "management information is forwarded"

/-- What a value has, and when. -/
def managementInformationHasItsAttributeTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveNetworking"), "the PCF received a UMIC from the TSN AF or the TSCTSF"], [(["tsnBridgeManCont"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveCommunication"), "the PCF received a UMIC from the TSN AF or the TSCTSF"], [(["tsnBridgeManCont"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveNetworking"), "the PCF received a PMIC for the DS-TT"], [(["tsnPortManContDstt"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveCommunication"), "the PCF received a PMIC for the DS-TT"], [(["tsnPortManContDstt"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveNetworking"), "the PCF received PMICs for the NW-TT"], [(["tsnPortManContNwtts"], "")]⟩,
  ⟨"SmPolicyDecision", [inNotice, (feature "TimeSensitiveCommunication"), "the PCF received PMICs for the NW-TT"], [(["tsnPortManContNwtts"], "")]⟩,
  ⟨"PortManagementContainer", [], [(["portManCont"], "")]⟩, ⟨"PortManagementContainer", [], [(["portNum"], "")]⟩, ⟨"BridgeManagementContainer", [], [(["bridgeManCont"], "")]⟩]
example : contentsExist managementInformationHasItsAttributeTable = true := by decide +kernel

/-- Where the management information stands: the one of the user plane node in `tsnBridgeManCont`, that of the DS-TT port in `tsnPortManContDstt`, and that of NW-TT ports in `tsnPortManContNwtts`. A container for a port has the information in `portManCont` and the number of the port in `portNum`; the one for the node has it in `bridgeManCont`. (`managementInformationHasItsAttributeTable`) -/
abbrev managementInformationHasItsAttribute : Rule (CommonValue "management information has its attribute") where
  sources := [⟨"29.512", "4.2.3.23"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn managementInformationHasItsAttributeTable x).isEmpty
  demands x := hasContents managementInformationHasItsAttributeTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"tsnBridgeManCont\":{\"bridgeManCont\":\"AAA=\"}}", told := [(inNotice, true), (feature "TimeSensitiveNetworking", true), ("the PCF received a UMIC from the TSN AF or the TSCTSF", true)] }
  broken := { type := "PortManagementContainer", value := readJson "{\"portManCont\":\"AAA=\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementInformationHasItsAttribute.watch : Watch managementInformationHasItsAttribute where read := valuesInMessages policyBook "management information has its attribute"

/-- What the sender passes on when it knows it, and where. -/
def directTscNotificationHasItsTargetTable : List PolicyGift := [
  ⟨"SmPolicyDecision", [(feature "ExposureToTSC"), "the TSCTSF or the TSN AF asked for direct notifications of the UPF"], "the notification URI of the TSCTSF or the TSN AF", [["tscNotifUri"]]⟩,
  ⟨"SmPolicyDecision", [(feature "ExposureToTSC"), "the TSCTSF or the TSN AF asked for direct notifications of the UPF"], "the notification correlation identity of the TSCTSF or the TSN AF", [["tscNotifCorreId"]]⟩]
example : giftsExist directTscNotificationHasItsTargetTable = true := by decide +kernel

/-- With ExposureToTSC, when the TSCTSF or the TSN AF asked for direct notifications of the UPF, the PCF gives their URI in `tscNotifUri` and their correlation identity in `tscNotifCorreId`, as it received them. (`directTscNotificationHasItsTargetTable`) -/
abbrev directTscNotificationHasItsTarget : Rule (CommonValue "direct tsc notification has its target") where
  sources := [⟨"29.512", "4.2.3.23"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(giftsIn directTscNotificationHasItsTargetTable x).isEmpty
  demands x := passesOn directTscNotificationHasItsTargetTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"tscNotifUri\":\"https://tsctsf.example.com/n/1\",\"tscNotifCorreId\":\"c1\"}", told := [(feature "ExposureToTSC", true), ("the TSCTSF or the TSN AF asked for direct notifications of the UPF", true)], known := [("the notification URI of the TSCTSF or the TSN AF", "\"https://tsctsf.example.com/n/1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"tscNotifUri\":\"https://tsctsf.example.com/n/1\"}", told := [(feature "ExposureToTSC", true), ("the TSCTSF or the TSN AF asked for direct notifications of the UPF", true)], known := [("the notification correlation identity of the TSCTSF or the TSN AF", "\"c1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directTscNotificationHasItsTarget.watch : Watch directTscNotificationHasItsTarget where read := valuesInMessages policyBook "direct tsc notification has its target"

/-- What the SMF does, and when. -/
def smfForwardsTheManagementInformationTable : List CommonDuty := [
  ⟨"forwards the PMIC to the DS-TT port", [["the SMF received a PMIC for a port of the DS-TT"]]⟩, ⟨"forwards the PMIC to the NW-TT port", [["the SMF received a PMIC for a port of the NW-TT"]]⟩,
  ⟨"forwards the UMIC to the TSC user plane node functionality of the UPF/NW-TT", [["the SMF received a UMIC"]]⟩,
  ⟨"forwards the information on direct notifications to the UPF", [[(feature "ExposureToTSC"), "the SMF received tscNotifUri and tscNotifCorreId"]]⟩]
/-- The SMF forwards the management information: for a port of the DS-TT to this port, for a port of the NW-TT to this port, for the user plane node to the UPF/NW-TT. It forwards to the UPF what it received on direct notifications. (`smfForwardsTheManagementInformationTable`) -/
abbrev smfForwardsTheManagementInformation : Rule (PolicyDeed "smf forwards the management information") where
  sources := [⟨"29.512", "4.2.3.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfForwardsTheManagementInformationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "forwards the PMIC to the DS-TT port", told := [("the SMF received a PMIC for a port of the DS-TT", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards the information on direct notifications to the UPF", told := [(feature "ExposureToTSC", true), ("the SMF received tscNotifUri and tscNotifCorreId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfForwardsTheManagementInformation.watch : Watch smfForwardsTheManagementInformation where read := policyDeeds "smf forwards the management information"

/-! ## QoS and TSCAI for time sensitive communication -/

/-- What a value has, and when. -/
def tscRuleContents : List PolicyContent := [
  ⟨"PccRule", [(feature "TimeSensitiveNetworking"), "the PCC rule is for time sensitive traffic", firstTime], [(["refQosData"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveNetworking"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave TSCAI input information for uplink"], [(["tscaiInputUl"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveNetworking"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave TSCAI input information for downlink"], [(["tscaiInputDl"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", firstTime], [(["refQosData"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave TSCAI input information for uplink"], [(["tscaiInputUl"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave TSCAI input information for downlink"], [(["tscaiInputDl"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a PTP domain"], [(["tscaiTimeDom"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the capability for the adaptation of the burst arrival time"], [(["capBatAdaptation"], "true")]⟩]
example : contentsExist tscRuleContents = true := by decide +kernel

/-- What a PCC rule for time sensitive traffic has, with TimeSensitiveNetworking or TimeSensitiveCommunication: its QoS decision in `refQosData`, and the TSCAI input that the TSN AF or the TSCTSF gave in `tscaiInputUl` and `tscaiInputDl`; with TimeSensitiveCommunication, the PTP domain of the AF in `tscaiTimeDom`; with EnTSCAC, the capability for the adaptation of the burst arrival time in `capBatAdaptation`. (`tscRuleContents`) -/
abbrev tscRuleHasItsInformation : Rule (CommonValue "tsc rule has its information") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn tscRuleContents x).isEmpty
  demands x := hasContents tscRuleContents x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}", told := [(feature "TimeSensitiveNetworking", true), ("the PCC rule is for time sensitive traffic", true), (firstTime, true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}", told := [(feature "TimeSensitiveCommunication", true), ("the PCC rule is for time sensitive traffic", true), ("the TSN AF or the TSCTSF gave TSCAI input information for uplink", true), (firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscRuleHasItsInformation.watch : Watch tscRuleHasItsInformation where read := valuesInMessages policyBook "tsc rule has its information"

/-- What a value has, and when. -/
def tscaiContents : List PolicyContent := [
  ⟨"PccRule", ["the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the periodicity for uplink"], [(["tscaiInputUl", "periodicity"], "")]⟩,
  ⟨"PccRule", ["the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the burst arrival time for uplink"], [(["tscaiInputUl", "burstArrivalTime"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the survival time for uplink"], [(["tscaiInputUl", "surTimeInNumMsg"], ""), (["tscaiInputUl", "surTimeInTime"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the window of the burst arrival time for uplink"], [(["tscaiInputUl", "burstArrivalTimeWnd"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a range of acceptable periodicities for uplink"], [(["tscaiInputUl", "periodicityRange", "lowerBound"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a range of acceptable periodicities for uplink"], [(["tscaiInputUl", "periodicityRange", "upperBound"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a list of acceptable periodicities for uplink"], [(["tscaiInputUl", "periodicityRange", "periodicVals"], ""), (["tscaiInputUl", "periodicityRange", "addPeriodicVals"], "")]⟩,
  ⟨"PccRule", ["the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the periodicity for downlink"], [(["tscaiInputDl", "periodicity"], "")]⟩,
  ⟨"PccRule", ["the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the burst arrival time for downlink"], [(["tscaiInputDl", "burstArrivalTime"], "")]⟩,
  ⟨"PccRule", [(feature "TimeSensitiveCommunication"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the survival time for downlink"], [(["tscaiInputDl", "surTimeInNumMsg"], ""), (["tscaiInputDl", "surTimeInTime"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave the window of the burst arrival time for downlink"], [(["tscaiInputDl", "burstArrivalTimeWnd"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a range of acceptable periodicities for downlink"], [(["tscaiInputDl", "periodicityRange", "lowerBound"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a range of acceptable periodicities for downlink"], [(["tscaiInputDl", "periodicityRange", "upperBound"], "")]⟩,
  ⟨"PccRule", [(feature "EnTSCAC"), "the PCC rule is for time sensitive traffic", "the TSN AF or the TSCTSF gave a list of acceptable periodicities for downlink"], [(["tscaiInputDl", "periodicityRange", "periodicVals"], ""), (["tscaiInputDl", "periodicityRange", "addPeriodicVals"], "")]⟩]
/-- What `tscaiInputUl` and `tscaiInputDl` have of what the TSN AF or the TSCTSF gave for the direction: the periodicity and the burst arrival time; with TimeSensitiveCommunication, the survival time; with EnTSCAC, the window of the burst arrival time, and the acceptable periodicities, as a range with its two bounds or as a list. These inner attributes are those of 29.514. (`tscaiContents`) -/
abbrev tscaiInputIsPassedOn : Rule (CommonValue "tscai input is passed on") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn tscaiContents x).isEmpty
  demands x := hasContents tscaiContents x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"tscaiInputUl\":{\"periodicity\":1000}}", told := [("the PCC rule is for time sensitive traffic", true), ("the TSN AF or the TSCTSF gave the periodicity for uplink", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"tscaiInputUl\":{\"periodicityRange\":{\"lowerBound\":1000}}}", told := [(feature "EnTSCAC", true), ("the PCC rule is for time sensitive traffic", true), ("the TSN AF or the TSCTSF gave a range of acceptable periodicities for uplink", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscaiInputIsPassedOn.watch : Watch tscaiInputIsPassedOn where read := valuesInMessages policyBook "tscai input is passed on"

/-- What the PCF does, and when. -/
def tscQosDuties : List CommonDuty := [
  ⟨"derives the QoS parameters of a 5QI for delay critical GBR from the TSC QoS information of the TSN AF or the TSCTSF", [["the PCF derives the QoS of a PCC rule for time sensitive traffic"]]⟩,
  ⟨"chooses the MDBV and the PDB as 23.501 5.27.3 says", [["the PCF derives the QoS of a PCC rule for time sensitive traffic"]]⟩,
  ⟨"assigns the ARP that is preconfigured for TSC services", [["the PCF derives the QoS of a PCC rule for time sensitive traffic"]]⟩,
  ⟨"derives the GBR from the maximum bit rate of the TSN AF", [["the PCF derives the QoS of a PCC rule for time sensitive traffic", "the external network is an IEEE TSN network"]]⟩,
  ⟨"derives the MBR from the maximum bit rate of the TSN AF", [["the PCF derives the QoS of a PCC rule for time sensitive traffic", "the external network is an IEEE TSN network", "an MBR applies"]]⟩,
  ⟨"derives the QoS parameters from those predefined for the QoS reference", [["the PCF derives the QoS of a PCC rule for time sensitive traffic", "the TSCTSF gave a QoS reference"]]⟩,
  ⟨"derives the QoS parameters from the individual parameters with the mapping of 29.513 7.3.3", [["the PCF derives the QoS of a PCC rule for time sensitive traffic", "the TSCTSF gave individual QoS parameters"]]⟩,
  ⟨"derives the alternative QoS parameter sets from those predefined for the QoS references", [["the TSCTSF gave Alternative Service Requirements with QoS references"]]⟩,
  ⟨"sets the alternative QoS parameter sets to the requested ones", [["the TSCTSF gave Alternative Service Requirements with Requested Alternative QoS Parameter Sets"]]⟩,
  ⟨"provisions the TSCAI input and the TSC QoS per PCC rule as 29.512 4.2.6.2.1 says", [["the PCF provisions PCC rules for time sensitive traffic"]]⟩]
/-- How the PCF derives the QoS of a PCC rule for time sensitive traffic. The 5G QoS parameters are those of a 5QI for delay critical GBR; the MDBV and the PDB follow 23.501 5.27.3, and the ARP is the one preconfigured for TSC. For IEEE TSN, the GBR and the MBR, if it applies, come from the maximum bit rate of the TSN AF. For a QoS reference, it takes the predefined parameters; for individual parameters, these, with the mapping of 29.513 7.3.3. The same goes for alternative sets. The PCC rules are provisioned as 4.2.6.2.1 says. (`tscQosDuties`) -/
abbrev tscQosIsDerived : Rule (PolicyDeed "tsc qos is derived") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled tscQosDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the QoS parameters of a 5QI for delay critical GBR from the TSC QoS information of the TSN AF or the TSCTSF", told := [("the PCF derives the QoS of a PCC rule for time sensitive traffic", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the TSCAI input and the TSC QoS per PCC rule as 29.512 4.2.6.2.1 says", told := [("the PCF provisions PCC rules for time sensitive traffic", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscQosIsDerived.watch : Watch tscQosIsDerived where read := policyDeeds "tsc qos is derived"

/-- What the PCF may do, and when. -/
def otherNetworksMayGiveTheGbrTable : List CommonDuty := [
  ⟨"derives the GBR from the input of the TSCTSF with the mapping of 29.513 7.3.3", [["the PCF derives the QoS of a PCC rule for time sensitive traffic", (notSo "the external network is an IEEE TSN network")]]⟩]
/-- For time sensitive communication other than IEEE TSN, the PCF may derive the GBR from what the TSCTSF gave, such as the minimum bit rate, with the mapping of 29.513 7.3.3. (`otherNetworksMayGiveTheGbrTable`) -/
abbrev otherNetworksMayGiveTheGbr : Rule (PolicyDeed "other networks may give the gbr") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled otherNetworksMayGiveTheGbrTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the GBR from the input of the TSCTSF with the mapping of 29.513 7.3.3", told := [("the PCF derives the QoS of a PCC rule for time sensitive traffic", true), ("the external network is an IEEE TSN network", false)], done := true }
  broken := { nfType := "PCF", deed := "derives the GBR from the input of the TSCTSF with the mapping of 29.513 7.3.3", told := [("the PCF derives the QoS of a PCC rule for time sensitive traffic", true), ("the external network is an IEEE TSN network", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNetworksMayGiveTheGbr.watch : Watch otherNetworksMayGiveTheGbr where read := policyDeeds "other networks may give the gbr"

/-- What a value has, and when. -/
def batOffsetIsAskedForTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [(feature "EnTSCAC"), "the PCF received the subscription to the offset of the burst arrival time", (notSo (provisioned "BAT_OFFSET_INFO"))], [(["policyCtrlReqTriggers"], "BAT_OFFSET_INFO")]⟩]
example : contentsExist batOffsetIsAskedForTable = true := by decide +kernel

/-- With EnTSCAC, when the PCF receives the subscription of an AF, a NEF or a TSCTSF to the offset of the burst arrival time that the network provides, its decision has the trigger BAT_OFFSET_INFO, unless it is provisioned already. (`batOffsetIsAskedForTable`) -/
abbrev batOffsetIsAskedFor : Rule (CommonValue "bat offset is asked for") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn batOffsetIsAskedForTable x).isEmpty
  demands x := hasContents batOffsetIsAskedForTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"BAT_OFFSET_INFO\"]}", told := [(feature "EnTSCAC", true), ("the PCF received the subscription to the offset of the burst arrival time", true), (provisioned "BAT_OFFSET_INFO", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(feature "EnTSCAC", true), ("the PCF received the subscription to the offset of the burst arrival time", true), (provisioned "BAT_OFFSET_INFO", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def batOffsetIsAskedFor.watch : Watch batOffsetIsAskedFor where read := valuesInMessages policyBook "bat offset is asked for"

/-! ## What the SMF makes of the TSCAI input -/

/-- What the SMF does, and when. -/
def clockConversion : List CommonDuty := [
  ⟨"forwards the derived TSCAI parameters to the access network per QoS flow", [["the SMF received TSCAI input information"]]⟩,
  ⟨"corrects the burst arrival time for downlink by the latest time offset of the UPF", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", "tscaiInputDl has burstArrivalTime"]]⟩,
  ⟨"sets the TSCAI burst arrival time for downlink to the corrected value plus the static value of the CN PDB", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", "tscaiInputDl has burstArrivalTime"]]⟩,
  ⟨"corrects the window of the burst arrival time for downlink as the burst arrival time", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", (feature "EnTSCAC"), "tscaiInputDl has burstArrivalTimeWnd"]]⟩,
  ⟨"sets the TSCAI periodicity for downlink to the value corrected by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF received a measurement of the cumulative rateRatio from the UPF", "tscaiInputDl has periodicity"]]⟩,
  ⟨"sets the TSCAI survival time for downlink to the number of messages multiplied by the corrected TSCAI periodicity", [["the TSCAI input has to be adjusted to the 5G clock", (feature "TimeSensitiveCommunication"), "tscaiInputDl has surTimeInNumMsg"]]⟩,
  ⟨"sets the TSCAI survival time for downlink to the value corrected by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", (feature "TimeSensitiveCommunication"), "the SMF received a measurement of the cumulative rateRatio from the UPF", "tscaiInputDl has surTimeInTime"]]⟩,
  ⟨"corrects the values of periodicityRange for downlink by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF received a measurement of the cumulative rateRatio from the UPF", (feature "EnTSCAC"), "tscaiInputDl has burstArrivalTimeWnd", "tscaiInputDl has periodicityRange"]]⟩,
  ⟨"corrects the burst arrival time for uplink by the latest time offset of the UPF", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", "tscaiInputUl has burstArrivalTime"]]⟩,
  ⟨"sets the TSCAI burst arrival time for uplink to the corrected value plus the residence time between the UE and the DS-TT", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", "tscaiInputUl has burstArrivalTime", "the UE gave the residence time"]]⟩,
  ⟨"corrects the window of the burst arrival time for uplink as the burst arrival time", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF has a measurement of the time offset from the UPF", (feature "EnTSCAC"), "tscaiInputUl has burstArrivalTimeWnd"]]⟩,
  ⟨"sets the TSCAI periodicity for uplink to the value corrected by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF received a measurement of the cumulative rateRatio from the UPF", "tscaiInputUl has periodicity"]]⟩,
  ⟨"sets the TSCAI survival time for uplink to the number of messages multiplied by the corrected TSCAI periodicity", [["the TSCAI input has to be adjusted to the 5G clock", (feature "TimeSensitiveCommunication"), "tscaiInputUl has surTimeInNumMsg"]]⟩,
  ⟨"sets the TSCAI survival time for uplink to the value corrected by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", (feature "TimeSensitiveCommunication"), "the SMF received a measurement of the cumulative rateRatio from the UPF", "tscaiInputUl has surTimeInTime"]]⟩,
  ⟨"corrects the values of periodicityRange for uplink by the cumulative rateRatio", [["the TSCAI input has to be adjusted to the 5G clock", "the SMF received a measurement of the cumulative rateRatio from the UPF", (feature "EnTSCAC"), "tscaiInputUl has burstArrivalTimeWnd", "tscaiInputUl has periodicityRange"]]⟩]
/-- How the SMF turns the TSCAI input of a PCC rule from the external clock into the 5G clock, for each direction, before it gives it to the access network per QoS flow. The burst arrival time, and with EnTSCAC its window, is corrected by the latest time offset of the UPF; then the static CN PDB is added in downlink, and the residence time between the UE and the DS-TT in uplink, when the UE gave it. The periodicity, a survival time in time units and, with a window, the acceptable periodicities are corrected by the cumulative rateRatio if it was received. A survival time in messages is multiplied by the corrected periodicity. (`clockConversion`) -/
abbrev tscaiIsConvertedToThe5gClock : Rule (PolicyDeed "tscai is converted to the 5 g clock") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled clockConversion
  demands x := x.done
  respected := { nfType := "SMF", deed := "forwards the derived TSCAI parameters to the access network per QoS flow", told := [("the SMF received TSCAI input information", true)], done := true }
  broken := { nfType := "SMF", deed := "corrects the values of periodicityRange for uplink by the cumulative rateRatio", told := [("the TSCAI input has to be adjusted to the 5G clock", true), ("the SMF received a measurement of the cumulative rateRatio from the UPF", true), (feature "EnTSCAC", true), ("tscaiInputUl has burstArrivalTimeWnd", true), ("tscaiInputUl has periodicityRange", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscaiIsConvertedToThe5gClock.watch : Watch tscaiIsConvertedToThe5gClock where read := policyDeeds "tscai is converted to the 5 g clock"

/-- What the SMF does, and when. -/
def uncorrectedTscaiStaysAsItIsTable : List CommonDuty := [
  ⟨"takes the periodicity for downlink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputDl has periodicity"]]⟩,
  ⟨"takes the survival time for downlink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputDl has surTimeInTime", (feature "TimeSensitiveCommunication")]]⟩,
  ⟨"takes the acceptable periodicities for downlink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputDl has periodicityRange", (feature "EnTSCAC"), "tscaiInputDl has burstArrivalTimeWnd"]]⟩,
  ⟨"takes the periodicity for uplink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputUl has periodicity"]]⟩,
  ⟨"takes the survival time for uplink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputUl has surTimeInTime", (feature "TimeSensitiveCommunication")]]⟩,
  ⟨"takes the acceptable periodicities for uplink without correction", [[(notSo "the SMF received a measurement of the cumulative rateRatio from the UPF"), "tscaiInputUl has periodicityRange", (feature "EnTSCAC"), "tscaiInputUl has burstArrivalTimeWnd"]]⟩]
/-- Without a measurement of the cumulative rateRatio, the SMF takes the periodicity, a survival time in time units and, with EnTSCAC and a window of the burst arrival time, the acceptable periodicities without correction. (`uncorrectedTscaiStaysAsItIsTable`) -/
abbrev uncorrectedTscaiStaysAsItIs : Rule (PolicyDeed "uncorrected tscai stays as it is") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled uncorrectedTscaiStaysAsItIsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the periodicity for downlink without correction", told := [("the SMF received a measurement of the cumulative rateRatio from the UPF", false), ("tscaiInputDl has periodicity", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the acceptable periodicities for uplink without correction", told := [("the SMF received a measurement of the cumulative rateRatio from the UPF", false), ("tscaiInputUl has periodicityRange", true), (feature "EnTSCAC", true), ("tscaiInputUl has burstArrivalTimeWnd", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uncorrectedTscaiStaysAsItIs.watch : Watch uncorrectedTscaiStaysAsItIs where read := policyDeeds "uncorrected tscai stays as it is"

/-- What the SMF does, and when. -/
def batAdaptationReachesTheNetworkTable : List CommonDuty := [
  ⟨"sets the capability for the adaptation of the burst arrival time in the TSCAI to the value of capBatAdaptation", [[(feature "EnTSCAC"), "the PCC rule has capBatAdaptation", "the PCC rule has a burst arrival time"]]⟩,
  ⟨"enables notification control for the QoS flow", [[(feature "EnTSCAC"), "the PCC rule has capBatAdaptation", (notSo "the PCC rule has a burst arrival time"), (notSo "notification control is enabled for the QoS flow")]]⟩]
/-- With EnTSCAC, when the PCC rule has the capability for the adaptation of the burst arrival time: with a burst arrival time, the SMF gives the capability in the TSCAI; without one, it enables notification control for the QoS flow, if it is not enabled yet, to receive the offset from the NG-RAN. (`batAdaptationReachesTheNetworkTable`) -/
abbrev batAdaptationReachesTheNetwork : Rule (PolicyDeed "bat adaptation reaches the network") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled batAdaptationReachesTheNetworkTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the capability for the adaptation of the burst arrival time in the TSCAI to the value of capBatAdaptation", told := [(feature "EnTSCAC", true), ("the PCC rule has capBatAdaptation", true), ("the PCC rule has a burst arrival time", true)], done := true }
  broken := { nfType := "SMF", deed := "enables notification control for the QoS flow", told := [(feature "EnTSCAC", true), ("the PCC rule has capBatAdaptation", true), ("the PCC rule has a burst arrival time", false), ("notification control is enabled for the QoS flow", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def batAdaptationReachesTheNetwork.watch : Watch batAdaptationReachesTheNetwork where read := policyDeeds "bat adaptation reaches the network"

/-- What the SMF may do, and when. -/
def clockDriftMayBeWatchedTable : List CommonDuty := [
  ⟨"provisions the UPF/NW-TT to report the clock drift for the PTP domain configured in the NW-TT", [[(feature "TimeSensitiveCommunication"), (notSo "the PCC rule has tscaiTimeDom")]]⟩,
  ⟨"provisions the UPF/NW-TT to report the clock drift for the domain in tscaiTimeDom", [[(feature "TimeSensitiveCommunication"), "the PCC rule has tscaiTimeDom", (notSo "tscaiTimeDom says the time domain of the 5G system")]]⟩,
  ⟨"determines the time offset and the cumulative rateRatio and adjusts the TSCAI information", [[(feature "TimeSensitiveCommunication"), "the SMF received the clock drift from the UPF", "the time domain of the clock drift is that of tscaiTimeDom", (notSo "tscaiTimeDom says the time domain of the 5G system")], [(feature "TimeSensitiveCommunication"), "the SMF received the clock drift from the UPF", (notSo "the PCC rule has tscaiTimeDom")]]⟩]
/-- With TimeSensitiveCommunication, the SMF may have the UPF/NW-TT report the drift between the 5G clock and an external clock: that of the PTP domain configured in the NW-TT when the PCC rule has no `tscaiTimeDom`, that of the domain in `tscaiTimeDom` when it names another one than the 5G system. When it receives the drift for this domain, or the rule names none, it may determine the time offset and the rateRatio, and adjust the TSCAI. (`clockDriftMayBeWatchedTable`) -/
abbrev clockDriftMayBeWatched : Rule (PolicyDeed "clock drift may be watched") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled clockDriftMayBeWatchedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provisions the UPF/NW-TT to report the clock drift for the PTP domain configured in the NW-TT", told := [(feature "TimeSensitiveCommunication", true), ("the PCC rule has tscaiTimeDom", false)], done := true }
  broken := { nfType := "SMF", deed := "determines the time offset and the cumulative rateRatio and adjusts the TSCAI information", told := [(feature "TimeSensitiveCommunication", true), ("the SMF received the clock drift from the UPF", true), ("the PCC rule has tscaiTimeDom", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockDriftMayBeWatched.watch : Watch clockDriftMayBeWatched where read := policyDeeds "clock drift may be watched"

/-- What the SMF does, and when. -/
def clockDriftUsesN4Table : List CommonDuty := [
  ⟨"uses the N4 Association Setup or Update procedure of 29.244 to provision the report of the clock drift", [["the SMF provisions the UPF to report the clock drift"]]⟩]
/-- To have the UPF report the clock drift, the SMF uses the N4 Association Setup or Update procedures of 29.244. (`clockDriftUsesN4Table`) -/
abbrev clockDriftUsesN4 : Rule (PolicyDeed "clock drift uses n 4") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled clockDriftUsesN4Table
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the N4 Association Setup or Update procedure of 29.244 to provision the report of the clock drift", told := [("the SMF provisions the UPF to report the clock drift", true)], done := true }
  broken := { nfType := "SMF", deed := "uses the N4 Association Setup or Update procedure of 29.244 to provision the report of the clock drift", told := [("the SMF provisions the UPF to report the clock drift", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockDriftUsesN4.watch : Watch clockDriftUsesN4 where read := policyDeeds "clock drift uses n 4"

/-- What the SMF does not do, and when. -/
def tscaiOfAnotherClockStaysTable : List CommonDuty := [
  ⟨"adjusts the TSCAI information", [["the SMF received the clock drift from the UPF", "the PCC rule has tscaiTimeDom", (notSo "the time domain of the clock drift is that of tscaiTimeDom")], ["the PCC rule has tscaiTimeDom", "tscaiTimeDom says the time domain of the 5G system"]]⟩]
/-- The SMF does not adjust the TSCAI when the clock drift of the UPF is for another time domain than the one in `tscaiTimeDom`, or when `tscaiTimeDom` names the time domain of the 5G system. (`tscaiOfAnotherClockStaysTable`) -/
abbrev tscaiOfAnotherClockStays : Rule (PolicyDeed "tscai of another clock stays") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled tscaiOfAnotherClockStaysTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "adjusts the TSCAI information", told := [("the SMF received the clock drift from the UPF", true), ("the PCC rule has tscaiTimeDom", true), ("the time domain of the clock drift is that of tscaiTimeDom", false)], done := false }
  broken := { nfType := "SMF", deed := "adjusts the TSCAI information", told := [("the PCC rule has tscaiTimeDom", true), ("tscaiTimeDom says the time domain of the 5G system", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscaiOfAnotherClockStays.watch : Watch tscaiOfAnotherClockStays where read := policyDeeds "tscai of another clock stays"

end FiveG.SmPolicy
