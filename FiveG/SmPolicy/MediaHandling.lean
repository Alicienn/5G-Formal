import FiveG.SmPolicy.EnforcementWords

/-! PCC rules for multi-modal services, PDU Sets, data bursts, multiplexed media and the other helps for interactive media (29.512 4.2.6.10). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Multi-modal services and PDU Sets -/

/-- What the PCF does, and when. -/
def mediaRulesAreProvisionedAsUsualTable : List CommonDuty := [
  ⟨"provisions the PCC rules as 29.512 4.2.6.2.1 says", [["the PCF serves a multi-modal service"], ["the PCF enables the marking of the end of data bursts for a PCC rule"], ["the PCF provides the identification of multiplexed media for a PCC rule"], ["the PCF enables the data burst size for a PCC rule"], ["the PCF enables expedited transfer with reflective QoS for a PCC rule"], ["the PCF provides on-path N6 signalling information for a PCC rule"], ["the PCF enables the time to the next burst for a PCC rule"], ["the PCF provides the indication of the recommended uplink bit rate for a PCC rule"]]⟩]

/-- The PCC rules for multi-modal services, the end and the size of data bursts, multiplexed media, expedited transfer, on-path N6 signalling, the time to the next burst and the recommended uplink bit rate are provisioned as 4.2.6.2.1 says. (`mediaRulesAreProvisionedAsUsualTable`) -/
abbrev mediaRulesAreProvisionedAsUsual : Rule (PolicyDeed "media rules are provisioned as usual") where
  sources := [⟨"29.512", "4.2.6.10.1"⟩, ⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.5"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.7"⟩, ⟨"29.512", "4.2.6.10.8"⟩, ⟨"29.512", "4.2.6.10.9"⟩,
    ⟨"29.512", "4.2.6.10.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled mediaRulesAreProvisionedAsUsualTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the PCC rules as 29.512 4.2.6.2.1 says", told := [("the PCF serves a multi-modal service", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the PCC rules as 29.512 4.2.6.2.1 says", told := [("the PCF provides the indication of the recommended uplink bit rate for a PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaRulesAreProvisionedAsUsual.watch : Watch mediaRulesAreProvisionedAsUsual where read := policyDeeds "media rules are provisioned as usual"

/-- What the PCF does, and when. -/
def multiModalFlowsHaveQosAndMonitoringTable : List CommonDuty := [
  ⟨"derives the PCC rules and applies the required QoS as 29.512 4.2.3.22 says", [["the PCF serves a multi-modal service"]]⟩,
  ⟨"generates the authorized QoS monitoring policy of each flow as 29.512 4.2.3.25 says", [["the PCF serves a multi-modal service", "the AF gave QoS monitoring requirements for the flows"]]⟩]

/-- For a multi-modal service, the PCF derives the PCC rules and applies the required QoS as 4.2.3.22 says, and generates the authorized QoS monitoring policy of each flow as 4.2.3.25 says, on the monitoring requirements that the AF gave, itself or by the NEF. (`multiModalFlowsHaveQosAndMonitoringTable`) -/
abbrev multiModalFlowsHaveQosAndMonitoring : Rule (PolicyDeed "multi modal flows have qos and monitoring") where
  sources := [⟨"29.512", "4.2.6.10.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multiModalFlowsHaveQosAndMonitoringTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the PCC rules and applies the required QoS as 29.512 4.2.3.22 says", told := [("the PCF serves a multi-modal service", true)], done := true }
  broken := { nfType := "PCF", deed := "generates the authorized QoS monitoring policy of each flow as 29.512 4.2.3.25 says", told := [("the PCF serves a multi-modal service", true), ("the AF gave QoS monitoring requirements for the flows", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiModalFlowsHaveQosAndMonitoring.watch : Watch multiModalFlowsHaveQosAndMonitoring where read := policyDeeds "multi modal flows have qos and monitoring"

/-- What the PCF may do, and when. -/
def multiModalIdentityMayHelpTable : List CommonDuty := [
  ⟨"uses the multi-modal service identity to derive the PCC rules and to apply QoS policies", [["the PCF serves a multi-modal service", "the AF gave a multi-modal service identity"]]⟩]

/-- The PCF may use the multi-modal service identity of the AF to derive the PCC rules and to apply QoS policies. (`multiModalIdentityMayHelpTable`) -/
abbrev multiModalIdentityMayHelp : Rule (PolicyDeed "multi modal identity may help") where
  sources := [⟨"29.512", "4.2.6.10.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multiModalIdentityMayHelpTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "uses the multi-modal service identity to derive the PCC rules and to apply QoS policies", told := [("the PCF serves a multi-modal service", true), ("the AF gave a multi-modal service identity", true)], done := true }
  broken := { nfType := "PCF", deed := "uses the multi-modal service identity to derive the PCC rules and to apply QoS policies", told := [("the PCF serves a multi-modal service", true), ("the AF gave a multi-modal service identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiModalIdentityMayHelp.watch : Watch multiModalIdentityMayHelp where read := policyDeeds "multi modal identity may help"

/-- What a value may have, and when. -/
def multiModalIdentityMayBeInTheRuleTable : List PolicyContent := [
  ⟨"PccRule", [(feature "MultiModaIId"), "it is for a multi-modal service"], [(["multiModalId"], "")]⟩]
example : contentsExist multiModalIdentityMayBeInTheRuleTable = true := by decide +kernel

/-- With the feature MultiModaIId, the PCC rules of a multi-modal service may have the identity of the service in `multiModalId`. (`multiModalIdentityMayBeInTheRuleTable`) -/
abbrev multiModalIdentityMayBeInTheRule : Rule (CommonValue "multi modal identity may be in the rule") where
  sources := [⟨"29.512", "4.2.6.10.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn multiModalIdentityMayBeInTheRuleTable x).isEmpty
  demands x := hasContents multiModalIdentityMayBeInTheRuleTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"multiModalId\":\"x\"}", told := [(feature "MultiModaIId", true), ("it is for a multi-modal service", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "MultiModaIId", true), ("it is for a multi-modal service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiModalIdentityMayBeInTheRule.watch : Watch multiModalIdentityMayBeInTheRule where read := valuesInMessages policyBook "multi modal identity may be in the rule"

/-- What the PCF may do, and when. -/
def pduSetQosMayComeWithRulesTable : List CommonDuty := [
  ⟨"provides QoS parameters for PDU Sets as 29.512 4.2.6.6.2 says", [[(feature "PDUSetHandling")]]⟩,
  ⟨"activates a predefined PCC rule with QoS parameters for PDU Sets", [[(feature "PDUSetHandling")]]⟩]

/-- With the feature PDUSetHandling, the PCF may, by its configuration or by what the AF gave, provide the QoS parameters of PDU Sets for the uplink, the downlink or both, as 4.2.6.6.2 says, or activate a PCC rule configured beforehand that has them. (`pduSetQosMayComeWithRulesTable`) -/
abbrev pduSetQosMayComeWithRules : Rule (PolicyDeed "pdu set qos may come with rules") where
  sources := [⟨"29.512", "4.2.6.10.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pduSetQosMayComeWithRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides QoS parameters for PDU Sets as 29.512 4.2.6.6.2 says", told := [(feature "PDUSetHandling", true)], done := true }
  broken := { nfType := "PCF", deed := "activates a predefined PCC rule with QoS parameters for PDU Sets", told := [(feature "PDUSetHandling", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetQosMayComeWithRules.watch : Watch pduSetQosMayComeWithRules where read := policyDeeds "pdu set qos may come with rules"

/-- What a value may have, and when. -/
def mediaProtocolMayBeDescribedTable : List PolicyContent := [
  ⟨"PccRule", [(feature "PDUSetHandling"), "the AF gave a protocol description for the downlink"], [(["protoDescDl"], "")]⟩,
  ⟨"PccRule", [(feature "PDUSetHandling"), "the AF gave a protocol description for the uplink"], [(["protoDescUl"], "")]⟩]
example : contentsExist mediaProtocolMayBeDescribedTable = true := by decide +kernel

/-- The PCC rule may have the protocol description that the AF gave, in `protoDescDl` for the downlink and in `protoDescUl` for the uplink. (`mediaProtocolMayBeDescribedTable`) -/
abbrev mediaProtocolMayBeDescribed : Rule (CommonValue "media protocol may be described") where
  sources := [⟨"29.512", "4.2.6.10.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn mediaProtocolMayBeDescribedTable x).isEmpty
  demands x := hasContents mediaProtocolMayBeDescribedTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"protoDescDl\":{\"transportProto\":\"RTP\"}}", told := [(feature "PDUSetHandling", true), ("the AF gave a protocol description for the downlink", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "PDUSetHandling", true), ("the AF gave a protocol description for the uplink", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaProtocolMayBeDescribed.watch : Watch mediaProtocolMayBeDescribed where read := valuesInMessages policyBook "media protocol may be described"

/-- What the SMF does, and when. -/
def pduSetsReachTheirHandlersTable : List CommonDuty := [
  ⟨"provides the QoS parameters of PDU Sets to the access network as 29.502 says", [["a provided or activated PCC rule has QoS parameters for PDU Sets"]]⟩,
  ⟨"provides the downlink protocol description to the UPF as 29.244 says", [[(feature "PDUSetHandling"), "the PCC rule has protoDescDl"]]⟩,
  ⟨"provides the uplink protocol description to the UE as 24.501 says", [[(feature "PDUSetHandling"), "the PCC rule has protoDescUl"]]⟩]

/-- The SMF gives the QoS parameters of PDU Sets that the PCC rule provides or activates to the access network, as 29.502 says, the protocol description of the downlink to the UPF, as 29.244 says, and that of the uplink to the UE, as 24.501 says. (`pduSetsReachTheirHandlersTable`) -/
abbrev pduSetsReachTheirHandlers : Rule (PolicyDeed "pdu sets reach their handlers") where
  sources := [⟨"29.512", "4.2.6.10.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled pduSetsReachTheirHandlersTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provides the QoS parameters of PDU Sets to the access network as 29.502 says", told := [("a provided or activated PCC rule has QoS parameters for PDU Sets", true)], done := true }
  broken := { nfType := "SMF", deed := "provides the uplink protocol description to the UE as 24.501 says", told := [(feature "PDUSetHandling", true), ("the PCC rule has protoDescUl", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetsReachTheirHandlers.watch : Watch pduSetsReachTheirHandlers where read := policyDeeds "pdu sets reach their handlers"

/-! ## Help for the scheduling of the access network -/

/-- What the PCF may do, and when. -/
def mediaPoliciesMayBeMadeTable : List CommonDuty := [
  ⟨"generates policies to measure the N6 traffic parameters and to give assistance information to the access network as 29.512 4.2.3.29 says", [[(feature "PowerSaving")]]⟩,
  ⟨"generates policies for the indication of the last packet of a data burst", [[(feature "PowerSaving")]]⟩,
  ⟨"generates policies for each RTP media flow in the multiplexed data flow", [[(feature "MpxMedia")]]⟩,
  ⟨"generates policies for the data burst size", [[(feature "TrafficCharChange")]]⟩,
  ⟨"generates policies for expedited transfer with reflective QoS for a service data flow without guaranteed bit rate", [[(feature "TrafficCharChange")]]⟩,
  ⟨"generates policies for on-path N6 signalling information", [[(feature "OnPathN6MediaInfo")]]⟩,
  ⟨"generates policies for the time to the next burst", [[(feature "TrafficCharChange")]]⟩,
  ⟨"generates policies for the uplink bit rate recommended by the access network", [[(feature "ExtQoSR19")]]⟩]

/-- The PCF may generate these policies, each with its feature: with PowerSaving, those to measure the N6 traffic parameters and to give assistance information to the access network, as 4.2.3.29 says, and those for the last packet of a data burst; with MpxMedia, those for each RTP media flow in a multiplexed flow, for the UPF and, when the UE supports it, for the UE; with TrafficCharChange, those for the size of data bursts, for expedited transfer with reflective QoS of flows without guaranteed bit rate, and for the time to the next burst; with OnPathN6MediaInfo, those for on-path N6 signalling; with ExtQoSR19, those for the uplink bit rate that the access network recommends. (`mediaPoliciesMayBeMadeTable`) -/
abbrev mediaPoliciesMayBeMade : Rule (PolicyDeed "media policies may be made") where
  sources := [⟨"29.512", "4.2.6.10.2"⟩, ⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.5"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.7"⟩, ⟨"29.512", "4.2.6.10.8"⟩, ⟨"29.512", "4.2.6.10.9"⟩,
    ⟨"29.512", "4.2.6.10.10"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled mediaPoliciesMayBeMadeTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "generates policies to measure the N6 traffic parameters and to give assistance information to the access network as 29.512 4.2.3.29 says", told := [(feature "PowerSaving", true)], done := true }
  broken := { nfType := "PCF", deed := "generates policies for the uplink bit rate recommended by the access network", told := [(feature "ExtQoSR19", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaPoliciesMayBeMade.watch : Watch mediaPoliciesMayBeMade where read := policyDeeds "media policies may be made"

/-- What a value has, and when. -/
def trafficHelpsHaveTheirPlaceTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "PowerSaving"), "the PCF decides to enable the marking of the end of data bursts"], [(["datEndMarkInd"], "true")]⟩,
  ⟨"TrafficControlData", [(feature "TrafficCharChange"), "the PCF decides to enable the data burst size"], [(["datBurstSizeInd"], "true")]⟩,
  ⟨"TrafficControlData", [(feature "TrafficCharChange"), "the PCF decides to enable the time to the next burst"], [(["timetoNextBurstInd"], "true")]⟩,
  ⟨"TrafficControlData", [(feature "OnPathN6MediaInfo"), "the PCF decides to enable on-path N6 signalling"], [(["onPathN6SigInfo"], "")]⟩]
example : contentsExist trafficHelpsHaveTheirPlaceTable = true := by decide +kernel

/-- The traffic control data of the PCC rule has the helps that the PCF decides: `datEndMarkInd` true for the marking of the last packet of a burst, `datBurstSizeInd` true for the size of the bursts, `timetoNextBurstInd` true for the time to the next burst, and `onPathN6SigInfo` with the on-path N6 signalling information. (`trafficHelpsHaveTheirPlaceTable`) -/
abbrev trafficHelpsHaveTheirPlace : Rule (CommonValue "traffic helps have their place") where
  sources := [⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.8"⟩, ⟨"29.512", "4.2.6.10.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn trafficHelpsHaveTheirPlaceTable x).isEmpty
  demands x := hasContents trafficHelpsHaveTheirPlaceTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"datEndMarkInd\":true}", told := [(feature "PowerSaving", true), ("the PCF decides to enable the marking of the end of data bursts", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "OnPathN6MediaInfo", true), ("the PCF decides to enable on-path N6 signalling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficHelpsHaveTheirPlace.watch : Watch trafficHelpsHaveTheirPlace where read := valuesInMessages policyBook "traffic helps have their place"

/-- What a value has, and when. -/
def helpedRulesDescribeTheirProtocolTable : List PolicyContent := [
  ⟨"PccRule", [(feature "PowerSaving"), "the PCF decides to enable the marking of the end of data bursts for it"], [(["protoDescDl"], "")]⟩,
  ⟨"PccRule", [(feature "TrafficCharChange"), "the PCF decides to enable the data burst size for it"], [(["protoDescDl"], "")]⟩,
  ⟨"PccRule", [(feature "TrafficCharChange"), "the PCF decides to enable expedited transfer with reflective QoS for it"], [(["protoDescDl"], "")]⟩,
  ⟨"PccRule", [(feature "OnPathN6MediaInfo"), "the PCF decides to enable on-path N6 signalling for it"], [(["protoDescDl"], "")]⟩,
  ⟨"PccRule", [(feature "TrafficCharChange"), "the PCF decides to enable the time to the next burst for it"], [(["protoDescDl"], "")]⟩]
example : contentsExist helpedRulesDescribeTheirProtocolTable = true := by decide +kernel

/-- A PCC rule for one of these helps, or for expedited transfer with reflective QoS, has the protocol description of the downlink in `protoDescDl`; for the end of bursts, this has the information on the marking. (`helpedRulesDescribeTheirProtocolTable`) -/
abbrev helpedRulesDescribeTheirProtocol : Rule (CommonValue "helped rules describe their protocol") where
  sources := [⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.7"⟩, ⟨"29.512", "4.2.6.10.8"⟩, ⟨"29.512", "4.2.6.10.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn helpedRulesDescribeTheirProtocolTable x).isEmpty
  demands x := hasContents helpedRulesDescribeTheirProtocolTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"protoDescDl\":{\"transportProto\":\"RTP\"}}", told := [(feature "PowerSaving", true), ("the PCF decides to enable the marking of the end of data bursts for it", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "TrafficCharChange", true), ("the PCF decides to enable the time to the next burst for it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def helpedRulesDescribeTheirProtocol.watch : Watch helpedRulesDescribeTheirProtocol where read := valuesInMessages policyBook "helped rules describe their protocol"

/-- What the PCF may do, and when. -/
def helpsMayBeDecidedTable : List CommonDuty := [
  ⟨"enables the marking of the end of data bursts for a PCC rule", [[(feature "PowerSaving")]]⟩,
  ⟨"enables the data burst size for a PCC rule", [[(feature "TrafficCharChange"), "the AF gave a downlink protocol description", "the AF gave the data burst size indication"]]⟩,
  ⟨"provides on-path N6 signalling information for a PCC rule", [[(feature "OnPathN6MediaInfo"), "the AF gave a downlink protocol description", "the AF gave on-path N6 signalling information"]]⟩,
  ⟨"enables the time to the next burst for a PCC rule", [[(feature "TrafficCharChange"), "the AF gave a downlink protocol description", "the AF gave the indication of the time to the next burst"]]⟩]

/-- The PCF may decide for these helps: for the end of bursts by the downlink protocol description of the AF, its configuration or both; for the size of bursts, the time to the next one and the on-path N6 signalling by this description, the indication or the information of the AF, and the policy of the operator. (`helpsMayBeDecidedTable`) -/
abbrev helpsMayBeDecided : Rule (PolicyDeed "helps may be decided") where
  sources := [⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.8"⟩, ⟨"29.512", "4.2.6.10.9"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled helpsMayBeDecidedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "enables the marking of the end of data bursts for a PCC rule", told := [(feature "PowerSaving", true)], done := true }
  broken := { nfType := "PCF", deed := "enables the time to the next burst for a PCC rule", told := [(feature "TrafficCharChange", true), ("the AF gave a downlink protocol description", true), ("the AF gave the indication of the time to the next burst", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def helpsMayBeDecided.watch : Watch helpsMayBeDecided where read := policyDeeds "helps may be decided"

/-- What the SMF does, and when. -/
def upfHelpsWithTheBurstsTable : List CommonDuty := [
  ⟨"asks the UPF to detect the last PDU of a data burst and to mark its end as 29.244 says", [["the traffic control data of the PCC rule has datEndMarkInd true"]]⟩,
  ⟨"asks the UPF to detect the data burst size and to send it to the NG-RAN as 29.244 says", [["the traffic control data of the PCC rule has datBurstSizeInd true"]]⟩,
  ⟨"asks the UPF to detect the expedited transfer indication as 29.244 says", [["the PCC rule has expTranInd true"]]⟩,
  ⟨"asks the UPF to detect the time to the next burst and to send it to the NG-RAN as 29.244 says", [["the traffic control data of the PCC rule has timetoNextBurstInd true"]]⟩,
  ⟨"forwards the indication of the recommended uplink bit rate to the NG-RAN as 29.502 says", [["the PCC rule has ulBrRecInd true"]]⟩]

/-- The SMF asks the UPF, as 29.244 says, to detect the last PDU of a burst and to mark the end, with the handling information that it received; to detect the size of the bursts, or the time to the next one, and to send it to the NG-RAN; and to detect the indication of expedited transfer. It forwards the indication of the recommended uplink bit rate to the NG-RAN, as 29.502 says. (`upfHelpsWithTheBurstsTable`) -/
abbrev upfHelpsWithTheBursts : Rule (PolicyDeed "upf helps with the bursts") where
  sources := [⟨"29.512", "4.2.6.10.4"⟩, ⟨"29.512", "4.2.6.10.6"⟩, ⟨"29.512", "4.2.6.10.7"⟩, ⟨"29.512", "4.2.6.10.9"⟩, ⟨"29.512", "4.2.6.10.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled upfHelpsWithTheBurstsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the UPF to detect the last PDU of a data burst and to mark its end as 29.244 says", told := [("the traffic control data of the PCC rule has datEndMarkInd true", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards the indication of the recommended uplink bit rate to the NG-RAN as 29.502 says", told := [("the PCC rule has ulBrRecInd true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfHelpsWithTheBursts.watch : Watch upfHelpsWithTheBursts where read := policyDeeds "upf helps with the bursts"

/-! ## Multiplexed media, expedited transfer and uplink rates -/

/-- What the PCF may do, and when. -/
def multiplexedMediaMayBeIdentifiedTable : List CommonDuty := [
  ⟨"provides the identification of multiplexed media for a PCC rule", [[(feature "MpxMedia"), "the AF gave the identification of multiplexed media", "the UE supports the identification of multiplexed media"]]⟩]

/-- With the feature MpxMedia, the PCF may give the identification of the multiplexed media of the AF to the SMF with the PCC rules, when the UE supports it. (`multiplexedMediaMayBeIdentifiedTable`) -/
abbrev multiplexedMediaMayBeIdentified : Rule (PolicyDeed "multiplexed media may be identified") where
  sources := [⟨"29.512", "4.2.6.10.5"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multiplexedMediaMayBeIdentifiedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the identification of multiplexed media for a PCC rule", told := [(feature "MpxMedia", true), ("the AF gave the identification of multiplexed media", true), ("the UE supports the identification of multiplexed media", true)], done := true }
  broken := { nfType := "PCF", deed := "provides the identification of multiplexed media for a PCC rule", told := [(feature "MpxMedia", true), ("the AF gave the identification of multiplexed media", true), ("the UE supports the identification of multiplexed media", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexedMediaMayBeIdentified.watch : Watch multiplexedMediaMayBeIdentified where read := policyDeeds "multiplexed media may be identified"

/-- What a value has, and when. -/
def multiplexedMediaHaveTheirPlaceTable : List PolicyContent := [
  ⟨"FlowInformation", [(feature "MpxMedia"), "the PCF identifies the multiplexed media of the uplink"], [(["mpxMediaUlInfos"], "")]⟩,
  ⟨"FlowInformation", [(feature "MpxMedia"), "the PCF identifies the multiplexed media of the downlink"], [(["mpxMediaDlInfos"], "")]⟩]
example : contentsExist multiplexedMediaHaveTheirPlaceTable = true := by decide +kernel

/-- The identification of multiplexed media is in `mpxMediaUlInfos` for the uplink and in `mpxMediaDlInfos` for the downlink. (`multiplexedMediaHaveTheirPlaceTable`) -/
abbrev multiplexedMediaHaveTheirPlace : Rule (CommonValue "multiplexed media have their place") where
  sources := [⟨"29.512", "4.2.6.10.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn multiplexedMediaHaveTheirPlaceTable x).isEmpty
  demands x := hasContents multiplexedMediaHaveTheirPlaceTable x
  respected := { type := "FlowInformation", value := readJson "{\"mpxMediaUlInfos\":\"x\"}", told := [(feature "MpxMedia", true), ("the PCF identifies the multiplexed media of the uplink", true)] }
  broken := { type := "FlowInformation", value := readJson "{}", told := [(feature "MpxMedia", true), ("the PCF identifies the multiplexed media of the downlink", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexedMediaHaveTheirPlace.watch : Watch multiplexedMediaHaveTheirPlace where read := valuesInMessages policyBook "multiplexed media have their place"

/-- What the PCF may do, and when. -/
def expeditedTransferMayBeEnabledTable : List CommonDuty := [
  ⟨"enables expedited transfer with reflective QoS for a PCC rule", [[(feature "TrafficCharChange"), "the PCF received refQosIndication true", "the AF gave the expedited transfer indication true"]]⟩]

/-- With the feature TrafficCharChange, when the UE supports reflective QoS and the AF gave the indication of expedited transfer as true, the PCF may say that a PCC rule is for expedited transfer with reflective QoS. (`expeditedTransferMayBeEnabledTable`) -/
abbrev expeditedTransferMayBeEnabled : Rule (PolicyDeed "expedited transfer may be enabled") where
  sources := [⟨"29.512", "4.2.6.10.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled expeditedTransferMayBeEnabledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "enables expedited transfer with reflective QoS for a PCC rule", told := [(feature "TrafficCharChange", true), ("the PCF received refQosIndication true", true), ("the AF gave the expedited transfer indication true", true)], done := true }
  broken := { nfType := "PCF", deed := "enables expedited transfer with reflective QoS for a PCC rule", told := [(feature "TrafficCharChange", true), ("the PCF received refQosIndication true", true), ("the AF gave the expedited transfer indication true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expeditedTransferMayBeEnabled.watch : Watch expeditedTransferMayBeEnabled where read := policyDeeds "expedited transfer may be enabled"

/-- What a value has, and when. -/
def expeditedTransferHasItsPartsTable : List PolicyContent := [
  ⟨"PccRule", [(feature "TrafficCharChange"), "the PCF decides to enable expedited transfer with reflective QoS for it"], [(["expTranInd"], "true")]⟩,
  ⟨"QosData", [(feature "TrafficCharChange"), "it is for a PCC rule with expedited transfer and reflective QoS"], [(["reflectiveQos"], "true")]⟩]
example : contentsExist expeditedTransferHasItsPartsTable = true := by decide +kernel

/-- A PCC rule for expedited transfer with reflective QoS has `expTranInd` true, and the QoS data for it has `reflectiveQos` true. (`expeditedTransferHasItsPartsTable`) -/
abbrev expeditedTransferHasItsParts : Rule (CommonValue "expedited transfer has its parts") where
  sources := [⟨"29.512", "4.2.6.10.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn expeditedTransferHasItsPartsTable x).isEmpty
  demands x := hasContents expeditedTransferHasItsPartsTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"expTranInd\":true}", told := [(feature "TrafficCharChange", true), ("the PCF decides to enable expedited transfer with reflective QoS for it", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "TrafficCharChange", true), ("it is for a PCC rule with expedited transfer and reflective QoS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expeditedTransferHasItsParts.watch : Watch expeditedTransferHasItsParts where read := valuesInMessages policyBook "expedited transfer has its parts"

/-- What the PCF does, and when. -/
def endedExpeditedTransferIsSettledTable : List CommonDuty := [
  ⟨"determines by its configuration whether to enable reflective QoS for the PCC rule", [[(feature "TrafficCharChange"), "the PCF received refQosIndication true", "the AF gave a downlink protocol description", "the AF gave the expedited transfer indication false"]]⟩]

/-- When the UE supports reflective QoS and the AF gave a downlink protocol description and the indication of expedited transfer as false, the PCF determines by its configuration whether the PCC rule has reflective QoS or not. (`endedExpeditedTransferIsSettledTable`) -/
abbrev endedExpeditedTransferIsSettled : Rule (PolicyDeed "ended expedited transfer is settled") where
  sources := [⟨"29.512", "4.2.6.10.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled endedExpeditedTransferIsSettledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines by its configuration whether to enable reflective QoS for the PCC rule", told := [(feature "TrafficCharChange", true), ("the PCF received refQosIndication true", true), ("the AF gave a downlink protocol description", true), ("the AF gave the expedited transfer indication false", true)], done := true }
  broken := { nfType := "PCF", deed := "determines by its configuration whether to enable reflective QoS for the PCC rule", told := [(feature "TrafficCharChange", true), ("the PCF received refQosIndication true", true), ("the AF gave a downlink protocol description", true), ("the AF gave the expedited transfer indication false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedExpeditedTransferIsSettled.watch : Watch endedExpeditedTransferIsSettled where read := policyDeeds "ended expedited transfer is settled"

/-- What a value has, and when. -/
def endedExpeditedTransferIsSaidTable : List PolicyContent := [
  ⟨"QosData", [(feature "TrafficCharChange"), "the PCF determined whether to enable reflective QoS after the end of expedited transfer: yes"], [(["reflectiveQos"], "true")]⟩,
  ⟨"QosData", [(feature "TrafficCharChange"), "the PCF determined whether to enable reflective QoS after the end of expedited transfer: no"], [(["reflectiveQos"], "false")]⟩]
example : contentsExist endedExpeditedTransferIsSaidTable = true := by decide +kernel

/-- The result is in `reflectiveQos` of the QoS data of the PCC rule, true or false. (`endedExpeditedTransferIsSaidTable`) -/
abbrev endedExpeditedTransferIsSaid : Rule (CommonValue "ended expedited transfer is said") where
  sources := [⟨"29.512", "4.2.6.10.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn endedExpeditedTransferIsSaidTable x).isEmpty
  demands x := hasContents endedExpeditedTransferIsSaidTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"reflectiveQos\":true}", told := [(feature "TrafficCharChange", true), ("the PCF determined whether to enable reflective QoS after the end of expedited transfer: yes", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "TrafficCharChange", true), ("the PCF determined whether to enable reflective QoS after the end of expedited transfer: no", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedExpeditedTransferIsSaid.watch : Watch endedExpeditedTransferIsSaid where read := valuesInMessages policyBook "ended expedited transfer is said"

/-- What the PCF may do, and when. -/
def uplinkRatesMayBeRecommendedTable : List CommonDuty := [
  ⟨"provides the indication of the recommended uplink bit rate for a PCC rule", [[(feature "ExtQoSR19")]]⟩]

/-- With the feature ExtQoSR19, the PCF may give the indication that the access network recommends uplink bit rates with the PCC rule, by what the AF gave and the policies of the operator. (`uplinkRatesMayBeRecommendedTable`) -/
abbrev uplinkRatesMayBeRecommended : Rule (PolicyDeed "uplink rates may be recommended") where
  sources := [⟨"29.512", "4.2.6.10.10"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled uplinkRatesMayBeRecommendedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the indication of the recommended uplink bit rate for a PCC rule", told := [(feature "ExtQoSR19", true)], done := true }
  broken := { nfType := "PCF", deed := "provides the indication of the recommended uplink bit rate for a PCC rule", told := [(feature "ExtQoSR19", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkRatesMayBeRecommended.watch : Watch uplinkRatesMayBeRecommended where read := policyDeeds "uplink rates may be recommended"

/-- What a value has, and when. -/
def recommendedRatesAreMarkedTable : List PolicyContent := [
  ⟨"PccRule", [(feature "ExtQoSR19"), "the PCF provides the indication of the recommended uplink bit rate in it"], [(["ulBrRecInd"], "true")]⟩]
example : contentsExist recommendedRatesAreMarkedTable = true := by decide +kernel

/-- This indication is `ulBrRecInd` true in the PCC rule. (`recommendedRatesAreMarkedTable`) -/
abbrev recommendedRatesAreMarked : Rule (CommonValue "recommended rates are marked") where
  sources := [⟨"29.512", "4.2.6.10.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn recommendedRatesAreMarkedTable x).isEmpty
  demands x := hasContents recommendedRatesAreMarkedTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"ulBrRecInd\":true}", told := [(feature "ExtQoSR19", true), ("the PCF provides the indication of the recommended uplink bit rate in it", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "ExtQoSR19", true), ("the PCF provides the indication of the recommended uplink bit rate in it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedRatesAreMarked.watch : Watch recommendedRatesAreMarked where read := valuesInMessages policyBook "recommended rates are marked"

end FiveG.SmPolicy
