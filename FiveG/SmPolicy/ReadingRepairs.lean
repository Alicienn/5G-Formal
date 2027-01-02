import FiveG.SmPolicy.Procedures
import FiveG.SmPolicy.Triggers

/-! What the last readings of 29.512 of January 2027 found missing, with the words of `Procedures.lean`: one rule for each demand, mostly for its clause alone, beside those of the other files. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-! ## What needs a feature -/

/-- The attributes and the trigger that are not given, and without which features. -/
def provisionsNeedTheirFeatureTable : List PolicyContent := [
  ⟨"PccRule", [(notSo (feature "PowerSaving"))], [(["traffParaData"], "")]⟩,
  ⟨"UpPathChgEvent", [(notSo (feature "URLLC")), (notSo (feature "UeSatUeComm"))], [(["afAckInd"], "")]⟩,
  ⟨"SessionRule", [(notSo (feature "ATSSS"))], [(["refUmN3gData"], "")]⟩,
  ⟨"AuthorizedDefaultQos", [(notSo (feature "EMDBV"))], [(["extMaxDataBurstVol"], "")]⟩,
  ⟨"SmPolicyDecision", [(notSo (feature "PRA")), (notSo (feature "ePRA"))], [(["praInfos"], ""), (["policyCtrlReqTriggers"], "PRA_CH")]⟩,
  ⟨"QosData", [(notSo (feature "PDUSetHandling"))], [(["pduSetQosDl"], ""), (["pduSetQosUl"], "")]⟩,
  ⟨"PccRule", [(notSo (feature "MultiModaIId"))], [(["multiModalId"], "")]⟩]
example : contentsExist provisionsNeedTheirFeatureTable = true := by decide +kernel

/-- In what the PCF provisions, each of these attributes and triggers is absent when its feature is not in use, or none of its features where there are two: the traffic parameters to measure need PowerSaving; the acknowledgement of the AF for a change of the user plane path URLLC or UeSatUeComm; the usage monitoring apart for non-3GPP access ATSSS; the extended burst volume of the default QoS EMDBV; the presence reporting areas and their trigger PRA or ePRA; the QoS of PDU sets PDUSetHandling; the identity of a multi-modal service MultiModaIId, as 5.8 writes it. (`provisionsNeedTheirFeatureTable`) -/
abbrev provisionsNeedTheirFeature : Rule (CommonValue "provisions need their feature") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩, ⟨"29.512", "4.2.6.2.6.2"⟩, ⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.3"⟩, ⟨"29.512", "4.2.6.5.6"⟩, ⟨"29.512", "4.2.6.6.2"⟩, ⟨"29.512", "4.2.6.10.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn provisionsNeedTheirFeatureTable x).isEmpty
  demands x := lacksContents provisionsNeedTheirFeatureTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [((feature "PRA"), false), ((feature "ePRA"), false)] }
  broken := { type := "UpPathChgEvent", value := readJson "{\"notificationUri\":\"http://smf1.example.com/n\",\"notifCorreId\":\"7\",\"dnaiChgType\":\"EARLY\",\"afAckInd\":true}", told := [((feature "URLLC"), false), ((feature "UeSatUeComm"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisionsNeedTheirFeature.watch : Watch provisionsNeedTheirFeature where read := valuesInMessages policyBook "provisions need their feature"

/-- What a value does not have, and when. -/
def routesAreRemovedOnlyWithTheFeatureTable : List PolicyContent := [
  ⟨"TrafficControlData", [(notSo (feature "RoutingInfoRemoval"))], [(["routeToLocs"], "null")]⟩]

/-- The PCF takes `routeToLocs` away from traffic control data, with null, only when the feature RoutingInfoRemoval is in use. (`routesAreRemovedOnlyWithTheFeatureTable`) -/
abbrev routesAreRemovedOnlyWithTheFeature : Rule (CommonValue "routes are removed only with the feature") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn routesAreRemovedOnlyWithTheFeatureTable x).isEmpty
  demands x := lacksContents routesAreRemovedOnlyWithTheFeatureTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [((feature "RoutingInfoRemoval"), false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"routeToLocs\":null}", told := [((feature "RoutingInfoRemoval"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routesAreRemovedOnlyWithTheFeature.watch : Watch routesAreRemovedOnlyWithTheFeature where read := valuesInMessages policyBook "routes are removed only with the feature"

/-- What is not done, and when. -/
def commonSelectionNeedsItsFeatureTable : List CommonDuty := [
  ⟨"requests the selection of a common EAS or a common DNAI for the UEs of a traffic correlation", [[(notSo (feature "CommonEASDNAI"))]]⟩,
  ⟨"gives the endpoint at which the NEF is notified about the UEs of a traffic correlation", [[(notSo (feature "CommonEASDNAI"))]]⟩]
/-- Only with the feature CommonEASDNAI does the PCF have a common application server or a common DNAI selected for the UEs of a traffic correlation, or give the endpoint where the NEF is told about these UEs. (`commonSelectionNeedsItsFeatureTable`) -/
abbrev commonSelectionNeedsItsFeature : Rule (PolicyDeed "common selection needs its feature") where
  sources := [⟨"29.512", "4.2.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled commonSelectionNeedsItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "requests the selection of a common EAS or a common DNAI for the UEs of a traffic correlation", told := [(feature "CommonEASDNAI", false)], done := false }
  broken := { nfType := "PCF", deed := "gives the endpoint at which the NEF is notified about the UEs of a traffic correlation", told := [(feature "CommonEASDNAI", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonSelectionNeedsItsFeature.watch : Watch commonSelectionNeedsItsFeature where read := policyDeeds "common selection needs its feature"

/-- What is not done, and when. -/
def headersGoWithChainingInHomeRoutingTable : List CommonDuty := [
  ⟨"has payload headers handled at the same time as this steering of the traffic", [[(feature "HeaderHandling"), "the PDU session is home routed", "the steering is not the service function chaining that the AF influences"]]⟩]
/-- In home-routed roaming, the handling of payload headers may go together with the service function chaining that an AF influences. The PCF combines it there with no other steering of the traffic. (`headersGoWithChainingInHomeRoutingTable`) -/
abbrev headersGoWithChainingInHomeRouting : Rule (PolicyDeed "headers go with chaining in home routing") where
  sources := [⟨"29.512", "4.2.6.2.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled headersGoWithChainingInHomeRoutingTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "has payload headers handled at the same time as this steering of the traffic", told := [(feature "HeaderHandling", true), ("the PDU session is home routed", true), ("the steering is not the service function chaining that the AF influences", true)], done := false }
  broken := { nfType := "PCF", deed := "has payload headers handled at the same time as this steering of the traffic", told := [(feature "HeaderHandling", true), ("the PDU session is home routed", true), ("the steering is not the service function chaining that the AF influences", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersGoWithChainingInHomeRouting.watch : Watch headersGoWithChainingInHomeRouting where read := policyDeeds "headers go with chaining in home routing"

/-- What is not done, and when. -/
def transferPolicyEndsNothingWithoutItsFeatureTable : List CommonDuty := [
  ⟨"refuses the policy association with VALIDATION_CONDITION_NOT_MET", [[(notSo (feature "EnhancedBackgroundDataTransfer"))]]⟩,
  ⟨"asks for the end of the policy association with VALIDATION_CONDITION_NOT_MET", [[(notSo (feature "EnhancedBackgroundDataTransfer"))]]⟩,
  ⟨"refuses the policy association with INVALID_BDT_POLICY", [[(notSo (feature "BDTPolicyRenegotiation"))]]⟩]
/-- That a validation condition of the background data transfer policy is not met is a reason to refuse or to end the policy association only with the feature EnhancedBackgroundDataTransfer. That the policy is invalid is a reason to refuse it only with BDTPolicyRenegotiation. (`transferPolicyEndsNothingWithoutItsFeatureTable`) -/
abbrev transferPolicyEndsNothingWithoutItsFeature : Rule (PolicyDeed "transfer policy ends nothing without its feature") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled transferPolicyEndsNothingWithoutItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "refuses the policy association with VALIDATION_CONDITION_NOT_MET", told := [(feature "EnhancedBackgroundDataTransfer", false)], done := false }
  broken := { nfType := "PCF", deed := "refuses the policy association with INVALID_BDT_POLICY", told := [(feature "BDTPolicyRenegotiation", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferPolicyEndsNothingWithoutItsFeature.watch : Watch transferPolicyEndsNothingWithoutItsFeature where read := policyDeeds "transfer policy ends nothing without its feature"

/-- What is done and when. -/
def usageIsMeasuredByItsMethodTable : List CommonDuty := [
  ⟨"has the volume of the traffic of the PCC rule measured", [["online or offline charging applies to the PCC rule", "the measurement method of the PCC rule is volume"]]⟩,
  ⟨"has the duration of the traffic of the PCC rule measured", [["online or offline charging applies to the PCC rule", "the measurement method of the PCC rule is duration"]]⟩,
  ⟨"has the volume and the duration together of the traffic of the PCC rule measured", [["online or offline charging applies to the PCC rule", "the measurement method of the PCC rule is volume and duration together"]]⟩,
  ⟨"has the events of the traffic of the PCC rule measured", [["online or offline charging applies to the PCC rule", "the measurement method of the PCC rule is event"]]⟩]
/-- For online and offline charging, the SMF has the traffic of a PCC rule measured by what the rule names as its measurement method: volume, duration, both together, or events. (`usageIsMeasuredByItsMethodTable`) -/
abbrev usageIsMeasuredByItsMethod : Rule (PolicyDeed "usage is measured by its method") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled usageIsMeasuredByItsMethodTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "has the volume of the traffic of the PCC rule measured", told := [("online or offline charging applies to the PCC rule", true), ("the measurement method of the PCC rule is volume", true)], done := true }
  broken := { nfType := "SMF", deed := "has the events of the traffic of the PCC rule measured", told := [("online or offline charging applies to the PCC rule", true), ("the measurement method of the PCC rule is event", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsMeasuredByItsMethod.watch : Watch usageIsMeasuredByItsMethod where read := policyDeeds "usage is measured by its method"

/-- What is done and when. -/
def ratesAreTakenOverTheWindowTable : List CommonDuty := [
  ⟨"calculates the guaranteed bit rate over the averaging window of the PCC rule", [["the PCC rule has an averaging window"]]⟩,
  ⟨"calculates the maximum bit rate over the averaging window of the PCC rule", [["the PCC rule has an averaging window"]]⟩]
/-- When a PCC rule has an averaging window, the guaranteed and the maximum bit rate of its traffic are calculated over this time, by those that enforce or measure them. (`ratesAreTakenOverTheWindowTable`) -/
abbrev ratesAreTakenOverTheWindow : Rule (PolicyDeed "rates are taken over the window") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["NG-RAN", "UPF", "UE"]
  applies x := x.isNf ["NG-RAN", "UPF", "UE"] && x.isCalled ratesAreTakenOverTheWindowTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "calculates the guaranteed bit rate over the averaging window of the PCC rule", told := [("the PCC rule has an averaging window", true)], done := true }
  broken := { nfType := "UPF", deed := "calculates the maximum bit rate over the averaging window of the PCC rule", told := [("the PCC rule has an averaging window", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratesAreTakenOverTheWindow.watch : Watch ratesAreTakenOverTheWindow where read := policyDeeds "rates are taken over the window"

/-- What is not done, and when. -/
def flowWaitsForItsCreditTable : List CommonDuty := [
  ⟨"lets the service data flow start", [["online charging applies to the PCC rule", "the SMF waits for the answer to the credit request", (notSo "the PCC rule allows the flow to start during this wait")]]⟩]
/-- With online charging, a service data flow does not start while the SMF waits for the answer to the credit request, unless the PCC rule allows it. (`flowWaitsForItsCreditTable`) -/
abbrev flowWaitsForItsCredit : Rule (PolicyDeed "flow waits for its credit") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled flowWaitsForItsCreditTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "lets the service data flow start", told := [("online charging applies to the PCC rule", true), ("the SMF waits for the answer to the credit request", true), ("the PCC rule allows the flow to start during this wait", false)], done := false }
  broken := { nfType := "SMF", deed := "lets the service data flow start", told := [("online charging applies to the PCC rule", true), ("the SMF waits for the answer to the credit request", true), ("the PCC rule allows the flow to start during this wait", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowWaitsForItsCredit.watch : Watch flowWaitsForItsCredit where read := policyDeeds "flow waits for its credit"

/-! ## What the PCF and the SMF decide -/

/-- What is not done, and when. -/
def assistanceFollowsItsOwnClockTable : List CommonDuty := [
  ⟨"adjusts the TSCAI information by this clock drift", [["the PCC rule has tscaiTimeDom", "the UPF reported the drift for another time domain"], ["the PCC rule has tscaiTimeDom", "the time domain of tscaiTimeDom is the one of the 5GS"]]⟩]
/-- The SMF does not adjust the assistance information for time sensitive communication by a clock drift when the UPF reports this drift for another time domain than `tscaiTimeDom` of the PCC rule, or when `tscaiTimeDom` stands for the clock of the 5GS. (`assistanceFollowsItsOwnClockTable`) -/
abbrev assistanceFollowsItsOwnClock : Rule (PolicyDeed "assistance follows its own clock") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled assistanceFollowsItsOwnClockTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "adjusts the TSCAI information by this clock drift", told := [("the PCC rule has tscaiTimeDom", true), ("the UPF reported the drift for another time domain", true)], done := false }
  broken := { nfType := "SMF", deed := "adjusts the TSCAI information by this clock drift", told := [("the PCC rule has tscaiTimeDom", true), ("the UPF reported the drift for another time domain", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistanceFollowsItsOwnClock.watch : Watch assistanceFollowsItsOwnClock where read := policyDeeds "assistance follows its own clock"

/-- What is done and when. -/
def timeSensitiveInputMayComeFromOutsideTable : List CommonDuty := [
  ⟨"takes the TSCAI input information from the TSN AF or the TSCTSF", [["the TSN AF or the TSCTSF provides it"]]⟩,
  ⟨"takes the information on the QoS of TSC traffic from the TSN AF or the TSCTSF", [["the TSN AF or the TSCTSF provides it"]]⟩]
/-- The PCF may receive from the TSN AF or from the TSCTSF the input for the assistance information, in the TSC assistance container, and the information on the QoS of the TSC traffic. (`timeSensitiveInputMayComeFromOutsideTable`) -/
abbrev timeSensitiveInputMayComeFromOutside : Rule (PolicyDeed "time sensitive input may come from outside") where
  sources := [⟨"29.512", "4.2.3.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled timeSensitiveInputMayComeFromOutsideTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the TSCAI input information from the TSN AF or the TSCTSF", told := [("the TSN AF or the TSCTSF provides it", true)], done := true }
  broken := { nfType := "PCF", deed := "takes the information on the QoS of TSC traffic from the TSN AF or the TSCTSF", told := [("the TSN AF or the TSCTSF provides it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeSensitiveInputMayComeFromOutside.watch : Watch timeSensitiveInputMayComeFromOutside where read := policyDeeds "time sensitive input may come from outside"

/-- What is done and when. -/
def mediaPoliciesMayBeProvisionedTable : List CommonDuty := [
  ⟨"provisions policies for extended reality and interactive media services", [["the PDU session has traffic of such services"]]⟩]
/-- The policy decisions of the PCF may be about extended reality and interactive media services. (`mediaPoliciesMayBeProvisionedTable`) -/
abbrev mediaPoliciesMayBeProvisioned : Rule (PolicyDeed "media policies may be provisioned") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled mediaPoliciesMayBeProvisionedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions policies for extended reality and interactive media services", told := [("the PDU session has traffic of such services", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions policies for extended reality and interactive media services", told := [("the PDU session has traffic of such services", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaPoliciesMayBeProvisioned.watch : Watch mediaPoliciesMayBeProvisioned where read := policyDeeds "media policies may be provisioned"

/-- What is not done, and when. -/
def knownRedirectionIsNotMissedTable : List CommonDuty := [
  ⟨"reports the PCC rule with the failure code MISS_REDI_SER_ADDR", [["the PCC rule has redirectServerAddress"], ["the address of the redirection is preconfigured for the PCC rule"]]⟩]
/-- The SMF reports `MISS_REDI_SER_ADDR` for a PCC rule only when the address of the redirection is neither in the rule nor preconfigured in the SMF or the UPF. (`knownRedirectionIsNotMissedTable`) -/
abbrev knownRedirectionIsNotMissed : Rule (PolicyDeed "known redirection is not missed") where
  sources := [⟨"29.512", "4.2.6.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled knownRedirectionIsNotMissedTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the PCC rule with the failure code MISS_REDI_SER_ADDR", told := [("the PCC rule has redirectServerAddress", true)], done := false }
  broken := { nfType := "SMF", deed := "reports the PCC rule with the failure code MISS_REDI_SER_ADDR", told := [("the PCC rule has redirectServerAddress", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownRedirectionIsNotMissed.watch : Watch knownRedirectionIsNotMissed where read := policyDeeds "known redirection is not missed"

/-- What is not done, and when. -/
def metadataComeFromTheAfTable : List CommonDuty := [
  ⟨"gives metadata in the traffic control data", [[(notSo "the AF provided metadata")]]⟩]
/-- Traffic control data for service function chaining have metadata only when the AF provided them. (`metadataComeFromTheAfTable`) -/
abbrev metadataComeFromTheAf : Rule (PolicyDeed "metadata come from the af") where
  sources := [⟨"29.512", "4.2.6.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled metadataComeFromTheAfTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives metadata in the traffic control data", told := [("the AF provided metadata", false)], done := false }
  broken := { nfType := "PCF", deed := "gives metadata in the traffic control data", told := [("the AF provided metadata", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metadataComeFromTheAf.watch : Watch metadataComeFromTheAf where read := policyDeeds "metadata come from the af"

/-- What is not done, and when. -/
def validityComesBeforeTheRulesTable : List CommonDuty := [
  ⟨"has the PCC rules for the request of the AF installed", [["the request of the AF has a temporal validity condition", (notSo "the temporal validity condition is fulfilled")]]⟩]
/-- When a request of an AF has a condition on the time of its validity, the PCF has the PCC rules for it installed only while this condition is fulfilled. (`validityComesBeforeTheRulesTable`) -/
abbrev validityComesBeforeTheRules : Rule (PolicyDeed "validity comes before the rules") where
  sources := [⟨"29.512", "4.2.6.2.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled validityComesBeforeTheRulesTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "has the PCC rules for the request of the AF installed", told := [("the request of the AF has a temporal validity condition", true), ("the temporal validity condition is fulfilled", false)], done := false }
  broken := { nfType := "PCF", deed := "has the PCC rules for the request of the AF installed", told := [("the request of the AF has a temporal validity condition", true), ("the temporal validity condition is fulfilled", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityComesBeforeTheRules.watch : Watch validityComesBeforeTheRules where read := policyDeeds "validity comes before the rules"

/-- What is done and when. -/
def sharedRatesAreTakenByDirectionTable : List CommonDuty := [
  ⟨"takes the highest uplink GBR among the PCC rules, whatever their downlink GBR is", [[(feature "ResShare"), "the PCC rules are bound to the same QoS flow", "the PCC rules have the same sharing key for the uplink"]]⟩,
  ⟨"takes the highest downlink GBR among the PCC rules, whatever their uplink GBR is", [[(feature "ResShare"), "the PCC rules are bound to the same QoS flow", "the PCC rules have the same sharing key for the downlink"]]⟩]
/-- For PCC rules that share resources, the SMF takes the highest guaranteed bit rate of each direction by itself: that of the uplink and that of the downlink may come from different rules. (`sharedRatesAreTakenByDirectionTable`) -/
abbrev sharedRatesAreTakenByDirection : Rule (PolicyDeed "shared rates are taken by direction") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled sharedRatesAreTakenByDirectionTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the highest uplink GBR among the PCC rules, whatever their downlink GBR is", told := [(feature "ResShare", true), ("the PCC rules are bound to the same QoS flow", true), ("the PCC rules have the same sharing key for the uplink", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the highest downlink GBR among the PCC rules, whatever their uplink GBR is", told := [(feature "ResShare", true), ("the PCC rules are bound to the same QoS flow", true), ("the PCC rules have the same sharing key for the downlink", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedRatesAreTakenByDirection.watch : Watch sharedRatesAreTakenByDirection where read := policyDeeds "shared rates are taken by direction"

/-- What is done and when. -/
def sharedPriorityIsDerivedAgainTable : List CommonDuty := [
  ⟨"derives again the shared ARP of the PCC rules concerned", [["the 5QI of a PCC rule that shares priority changed"], ["the ARP of a PCC rule that shares priority changed"]]⟩]
/-- When the 5QI or the ARP of a PCC rule that shares its priority changes, the PCF derives the shared ARP of the rules concerned again, in the same way as before. (`sharedPriorityIsDerivedAgainTable`) -/
abbrev sharedPriorityIsDerivedAgain : Rule (PolicyDeed "shared priority is derived again") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sharedPriorityIsDerivedAgainTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives again the shared ARP of the PCC rules concerned", told := [("the 5QI of a PCC rule that shares priority changed", true)], done := true }
  broken := { nfType := "PCF", deed := "derives again the shared ARP of the PCC rules concerned", told := [("the 5QI of a PCC rule that shares priority changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedPriorityIsDerivedAgain.watch : Watch sharedPriorityIsDerivedAgain where read := policyDeeds "shared priority is derived again"

/-- What is done and when. -/
def otherAmbrChangesReachTheUdrTable : List CommonDuty := [
  ⟨"calculates the new utilized data rate", [["the PCF controls the data rate of the slice", (notSo "the change belongs to the establishment of the session or to a modification that the SMF starts"), "the authorized Session-AMBR changes"], ["the PCF controls the data rate of the slice", (notSo "the change belongs to the establishment of the session or to a modification that the SMF starts"), "PCC rules of flows with a guaranteed bit rate are installed, removed or modified"]]⟩,
  ⟨"updates the Remaining Maximum Slice Data Rate of the S-NSSAI in the UDR", [["the PCF controls the data rate of the slice", (notSo "the change belongs to the establishment of the session or to a modification that the SMF starts"), "the authorized Session-AMBR changes"], ["the PCF controls the data rate of the slice", (notSo "the change belongs to the establishment of the session or to a modification that the SMF starts"), "PCC rules of flows with a guaranteed bit rate are installed, removed or modified"]]⟩]
/-- When the authorized Session-AMBR changes, or PCC rules of flows with a guaranteed bit rate are installed, removed or modified, outside the establishment of the session and the modifications that the SMF starts, the PCF calculates the used data rate anew, and updates with it what remains for the slice in the UDR. (`otherAmbrChangesReachTheUdrTable`) -/
abbrev otherAmbrChangesReachTheUdr : Rule (PolicyDeed "other ambr changes reach the udr") where
  sources := [⟨"29.512", "4.2.6.8.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled otherAmbrChangesReachTheUdrTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "calculates the new utilized data rate", told := [("the PCF controls the data rate of the slice", true), ("the change belongs to the establishment of the session or to a modification that the SMF starts", false), ("the authorized Session-AMBR changes", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the Remaining Maximum Slice Data Rate of the S-NSSAI in the UDR", told := [("the PCF controls the data rate of the slice", true), ("the change belongs to the establishment of the session or to a modification that the SMF starts", false), ("the authorized Session-AMBR changes", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAmbrChangesReachTheUdr.watch : Watch otherAmbrChangesReachTheUdr where read := policyDeeds "other ambr changes reach the udr"

/-- What a value does not have, and when. -/
def steeringFitsTheTypeOfTheSessionTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "EnATSSS_v3"), (notSo "the MA PDU session is of the type Ethernet")], [(["steerFun"], "MPQUIC_E")]⟩,
  ⟨"TrafficControlData", [(feature "EnATSSS_v3"), "the MA PDU session is of the type Ethernet"], [(["steerFun"], "MPQUIC"), (["steerFun"], "MPQUIC_IP"), (["steerFun"], "MPTCP")]⟩,
  ⟨"TrafficControlData", [(notSo "the ATSSS capability of the MA PDU session has MPQUIC-IP")], [(["steerFun"], "MPQUIC_IP")]⟩,
  ⟨"TrafficControlData", [(notSo "the ATSSS capability of the MA PDU session has MPQUIC-E")], [(["steerFun"], "MPQUIC_E")]⟩]
example : contentsExist steeringFitsTheTypeOfTheSessionTable = true := by decide +kernel

/-- MPQUIC-E steers only in a multi-access session of the type Ethernet, and the functionalities for IP, which are MPQUIC for UDP, MPQUIC-IP and MPTCP, only in one of an IP type. MPQUIC-IP and MPQUIC-E are given only when the ATSSS capability of the session has them. (`steeringFitsTheTypeOfTheSessionTable`) -/
abbrev steeringFitsTheTypeOfTheSession : Rule (CommonValue "steering fits the type of the session") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn steeringFitsTheTypeOfTheSessionTable x).isEmpty
  demands x := lacksContents steeringFitsTheTypeOfTheSessionTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPQUIC_E\"}", told := [((feature "EnATSSS_v3"), true), ("the MA PDU session is of the type Ethernet", true)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPQUIC_IP\"}", told := [("the ATSSS capability of the MA PDU session has MPQUIC-IP", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringFitsTheTypeOfTheSession.watch : Watch steeringFitsTheTypeOfTheSession where read := valuesInMessages policyBook "steering fits the type of the session"

/-- What a value does not have, and when. -/
def descriptorNeedsItsApplicationTable : List PolicyContent := [
  ⟨"PccRule", [(notSo (has "appId")), (notSo (suppliedBefore "appId"))], [(["appDescriptor"], "")]⟩]
example : contentsExist descriptorNeedsItsApplicationTable = true := by decide +kernel

/-- A PCC rule has `appDescriptor` only when its template has an application identifier in `appId`, which this message or an earlier one gives. (`descriptorNeedsItsApplicationTable`) -/
abbrev descriptorNeedsItsApplication : Rule (CommonValue "descriptor needs its application") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn descriptorNeedsItsApplicationTable x).isEmpty
  demands x := lacksContents descriptorNeedsItsApplicationTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [((suppliedBefore "appId"), false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appDescriptor\":\"AAEC\"}", told := [((suppliedBefore "appId"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def descriptorNeedsItsApplication.watch : Watch descriptorNeedsItsApplication where read := valuesInMessages policyBook "descriptor needs its application"

/-- What a value does not have, and when. -/
def markingIsReportedOnlyWhenAskedTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(notSo (provisioned "L4S_SUPP"))], [(["repPolicyCtrlReqTriggers"], "L4S_SUPP")]⟩]
example : contentsExist markingIsReportedOnlyWhenAskedTable = true := by decide +kernel

/-- The SMF reports the trigger `L4S_SUPP` only when the PCF provisioned it. (`markingIsReportedOnlyWhenAskedTable`) -/
abbrev markingIsReportedOnlyWhenAsked : Rule (CommonValue "marking is reported only when asked") where
  sources := [⟨"29.512", "4.2.6.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn markingIsReportedOnlyWhenAskedTable x).isEmpty
  demands x := lacksContents markingIsReportedOnlyWhenAskedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [((provisioned "L4S_SUPP"), false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"L4S_SUPP\"]}", told := [((provisioned "L4S_SUPP"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingIsReportedOnlyWhenAsked.watch : Watch markingIsReportedOnlyWhenAsked where read := valuesInMessages policyBook "marking is reported only when asked"

/-- What a value does not have, and when. -/
def reflectionNeedsTheWordOfTheUeTable : List PolicyContent := [
  ⟨"QosData", [(notSo "the PCF received refQosIndication with the value true")], [(["reflectiveQos"], "true")]⟩,
  ⟨"QosData", [(notSo "the PCF determined that reflective QoS control is enabled for the PDU session")], [(["reflectiveQos"], "true")]⟩]
example : contentsExist reflectionNeedsTheWordOfTheUeTable = true := by decide +kernel

/-- QoS data have `reflectiveQos` true only when the PCF received `refQosIndication` with true and determined that reflective QoS control is enabled for the session. (`reflectionNeedsTheWordOfTheUeTable`) -/
abbrev reflectionNeedsTheWordOfTheUe : Rule (CommonValue "reflection needs the word of the ue") where
  sources := [⟨"29.512", "4.2.6.5.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn reflectionNeedsTheWordOfTheUeTable x).isEmpty
  demands x := lacksContents reflectionNeedsTheWordOfTheUeTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"reflectiveQos\":false}", told := [("the PCF received refQosIndication with the value true", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"reflectiveQos\":true}", told := [("the PCF received refQosIndication with the value true", true), ("the PCF determined that reflective QoS control is enabled for the PDU session", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectionNeedsTheWordOfTheUe.watch : Watch reflectionNeedsTheWordOfTheUe where read := valuesInMessages policyBook "reflection needs the word of the ue"

/-- What a value does not have, and when. -/
def noticeIsForGuaranteedRatesTable : List PolicyContent := [
  ⟨"QosData", [(notSo "the 5QI is of the type GBR or delay-critical GBR")], [(["qnc"], "true")]⟩]
example : contentsExist noticeIsForGuaranteedRatesTable = true := by decide +kernel

/-- `qnc` is true only in QoS data whose 5QI is of the type GBR or delay-critical GBR. (`noticeIsForGuaranteedRatesTable`) -/
abbrev noticeIsForGuaranteedRates : Rule (CommonValue "notice is for guaranteed rates") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn noticeIsForGuaranteedRatesTable x).isEmpty
  demands x := lacksContents noticeIsForGuaranteedRatesTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"5qi\":9,\"qnc\":false}", told := [("the 5QI is of the type GBR or delay-critical GBR", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"5qi\":9,\"qnc\":true}", told := [("the 5QI is of the type GBR or delay-critical GBR", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeIsForGuaranteedRates.watch : Watch noticeIsForGuaranteedRates where read := valuesInMessages policyBook "notice is for guaranteed rates"

/-- What a value does not have, and when. -/
def mediaIdentitiesNeedTheUeTable : List PolicyContent := [
  ⟨"PccRule", [(notSo "the UE indicated that it supports the (S)RTP multiplexed media identification")], [(["flowInfos", "mpxMediaUlInfos"], ""), (["flowInfos", "mpxMediaDlInfos"], "")]⟩]
example : contentsExist mediaIdentitiesNeedTheUeTable = true := by decide +kernel

/-- A PCC rule has the identities of media flows that are multiplexed, in `mpxMediaUlInfos` and `mpxMediaDlInfos` of its flow information, only when the UE indicated that it supports them. (`mediaIdentitiesNeedTheUeTable`) -/
abbrev mediaIdentitiesNeedTheUe : Rule (CommonValue "media identities need the ue") where
  sources := [⟨"29.512", "4.2.6.10.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn mediaIdentitiesNeedTheUeTable x).isEmpty
  demands x := lacksContents mediaIdentitiesNeedTheUeTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [("the UE indicated that it supports the (S)RTP multiplexed media identification", false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"mpxMediaDlInfos\":[{}]}]}", told := [("the UE indicated that it supports the (S)RTP multiplexed media identification", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaIdentitiesNeedTheUe.watch : Watch mediaIdentitiesNeedTheUe where read := valuesInMessages policyBook "media identities need the ue"

/-! ## Interworking with EPS -/

/-- What a value does not have, and when. -/
def resourceRequestsAreNoTriggerInEpcTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PDN connection is through EPC and E-UTRAN"], [(["policyCtrlReqTriggers"], "RES_MO_RE")]⟩]
example : contentsExist resourceRequestsAreNoTriggerInEpcTable = true := by decide +kernel

/-- For a PDN connection through EPC and E-UTRAN the trigger `RES_MO_RE` is not supported, so the PCF does not provision it. What the SMF reports when the UE asks there for bearer resources is in B.3.4.10. (`resourceRequestsAreNoTriggerInEpcTable`) -/
abbrev resourceRequestsAreNoTriggerInEpc : Rule (CommonValue "resource requests are no trigger in epc") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn resourceRequestsAreNoTriggerInEpcTable x).isEmpty
  demands x := lacksContents resourceRequestsAreNoTriggerInEpcTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [("the PDN connection is through EPC and E-UTRAN", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"RES_MO_RE\"]}", told := [("the PDN connection is through EPC and E-UTRAN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceRequestsAreNoTriggerInEpc.watch : Watch resourceRequestsAreNoTriggerInEpc where read := valuesInMessages policyBook "resource requests are no trigger in epc"

/-- What a value does not have, and when. -/
def filterOrderNeedsARestrictionTable : List PolicyContent := [
  ⟨"PccRule", [(notSo (feature "PackFiltAllocPrecedence"))], [(["packFiltAllPrec"], "")]⟩,
  ⟨"PccRule", [(notSo "the number of packet filters for the TFT can be restricted")], [(["packFiltAllPrec"], "")]⟩,
  ⟨"PccRule", [(notSo "interworking with EPS through N26 is supported")], [(["packFiltAllPrec"], "")]⟩]
example : contentsExist filterOrderNeedsARestrictionTable = true := by decide +kernel

/-- A PCC rule has `packFiltAllPrec` only with the feature PackFiltAllocPrecedence, when the packet filters for the TFT can run into a limit of their number and the interworking with EPS uses N26. (`filterOrderNeedsARestrictionTable`) -/
abbrev filterOrderNeedsARestriction : Rule (CommonValue "filter order needs a restriction") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn filterOrderNeedsARestrictionTable x).isEmpty
  demands x := lacksContents filterOrderNeedsARestrictionTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [((feature "PackFiltAllocPrecedence"), false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"packFiltAllPrec\":1}", told := [((feature "PackFiltAllocPrecedence"), true), ("the number of packet filters for the TFT can be restricted", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterOrderNeedsARestriction.watch : Watch filterOrderNeedsARestriction where read := valuesInMessages policyBook "filter order needs a restriction"

/-- What is not done, and when. -/
def removalFailsNotByTheSuspensionTable : List CommonDuty := [
  ⟨"reports the failure UE_STA_SUSP for the policy decision", [[(feature "PolicyUpdateWhenUESuspends"), "the policy decision only removes PCC rules, session rules or both"]]⟩]
/-- While the UE is suspended, the SMF does not report the failure `UE_STA_SUSP` for a policy decision that only removes PCC rules or session rules. (`removalFailsNotByTheSuspensionTable`) -/
abbrev removalFailsNotByTheSuspension : Rule (PolicyDeed "removal fails not by the suspension") where
  sources := [⟨"29.512", "B.3.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled removalFailsNotByTheSuspensionTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports the failure UE_STA_SUSP for the policy decision", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the policy decision only removes PCC rules, session rules or both", true)], done := false }
  broken := { nfType := "SMF", deed := "reports the failure UE_STA_SUSP for the policy decision", told := [(feature "PolicyUpdateWhenUESuspends", true), ("the policy decision only removes PCC rules, session rules or both", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalFailsNotByTheSuspension.watch : Watch removalFailsNotByTheSuspension where read := policyDeeds "removal fails not by the suspension"

/-- What a value does not have, and when. -/
def fallbackIsReportedOnlyWhenAskedTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(notSo (provisioned "EPS_FALLBACK"))], [(["repPolicyCtrlReqTriggers"], "EPS_FALLBACK")]⟩,
  ⟨"SmPolicyUpdateContextData", [(notSo "a PCC rule in lastReqRuleData has the report of EPS fallback in its reqData")], [(["repPolicyCtrlReqTriggers"], "EPS_FALLBACK")]⟩]
example : contentsExist fallbackIsReportedOnlyWhenAskedTable = true := by decide +kernel

/-- The SMF reports `EPS_FALLBACK` only when the PCF provisioned this trigger and asked in `lastReqRuleData` for the report for a PCC rule. (`fallbackIsReportedOnlyWhenAskedTable`) -/
abbrev fallbackIsReportedOnlyWhenAsked : Rule (CommonValue "fallback is reported only when asked") where
  sources := [⟨"29.512", "B.3.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn fallbackIsReportedOnlyWhenAskedTable x).isEmpty
  demands x := lacksContents fallbackIsReportedOnlyWhenAskedTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [((provisioned "EPS_FALLBACK"), false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"EPS_FALLBACK\"]}", told := [((provisioned "EPS_FALLBACK"), true), ("a PCC rule in lastReqRuleData has the report of EPS fallback in its reqData", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackIsReportedOnlyWhenAsked.watch : Watch fallbackIsReportedOnlyWhenAsked where read := valuesInMessages policyBook "fallback is reported only when asked"

/-- What a value does not have, and when. -/
def gatewayStatusNeedsARestorationTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(notSo "an S-GW restoration that the MME or the S4-SGSN triggered is in progress")], [(["anGwStatus"], "true")]⟩]
example : contentsExist gatewayStatusNeedsARestorationTable = true := by decide +kernel

/-- `anGwStatus` is true only while a restoration of the S-GW is in progress that the MME or the S4-SGSN triggered. (`gatewayStatusNeedsARestorationTable`) -/
abbrev gatewayStatusNeedsARestoration : Rule (CommonValue "gateway status needs a restoration") where
  sources := [⟨"29.512", "B.3.4.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn gatewayStatusNeedsARestorationTable x).isEmpty
  demands x := lacksContents gatewayStatusNeedsARestorationTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [("an S-GW restoration that the MME or the S4-SGSN triggered is in progress", false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"anGwStatus\":true}", told := [("an S-GW restoration that the MME or the S4-SGSN triggered is in progress", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewayStatusNeedsARestoration.watch : Watch gatewayStatusNeedsARestoration where read := valuesInMessages policyBook "gateway status needs a restoration"

/-- What is done and when. -/
def decisionIsAcceptedDuringARestorationTable : List CommonDuty := [
  ⟨"accepts the policy decision as usual", [[(feature "SGWRest"), "the PDN connection is maintained during a failure of the S-GW", "the SMF triggers the S-GW restoration"]]⟩]
/-- For a PDN connection that is kept during a failure of the S-GW, when it is the SMF that triggers the restoration, the SMF accepts a policy decision as at other times. (`decisionIsAcceptedDuringARestorationTable`) -/
abbrev decisionIsAcceptedDuringARestoration : Rule (PolicyDeed "decision is accepted during a restoration") where
  sources := [⟨"29.512", "B.3.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled decisionIsAcceptedDuringARestorationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts the policy decision as usual", told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the SMF triggers the S-GW restoration", true)], done := true }
  broken := { nfType := "SMF", deed := "accepts the policy decision as usual", told := [(feature "SGWRest", true), ("the PDN connection is maintained during a failure of the S-GW", true), ("the SMF triggers the S-GW restoration", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionIsAcceptedDuringARestoration.watch : Watch decisionIsAcceptedDuringARestoration where read := policyDeeds "decision is accepted during a restoration"

/-- What a value has, and when. -/
def deletionTellsTheAgeOfTheLocationTable : List PolicyContent := [
  ⟨"SmPolicyDeleteData", [inDeletion, "the UE deletes the PDN connection through EPC", "the Delete Session Request has a time stamp of the user location information"], [(["userLocationInfoTime"], "")]⟩]
example : contentsExist deletionTellsTheAgeOfTheLocationTable = true := by decide +kernel

/-- When the UE deletes a PDN connection through EPC and the Delete Session Request says when the location information was obtained, the request that ends the policy association has this time in `userLocationInfoTime`. (`deletionTellsTheAgeOfTheLocationTable`) -/
abbrev deletionTellsTheAgeOfTheLocation : Rule (CommonValue "deletion tells the age of the location") where
  sources := [⟨"29.512", "B.3.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn deletionTellsTheAgeOfTheLocationTable x).isEmpty
  demands x := hasContents deletionTellsTheAgeOfTheLocationTable x
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfoTime\":\"2027-01-02T00:00:00Z\"}", told := [(inDeletion, true), ("the UE deletes the PDN connection through EPC", true), ("the Delete Session Request has a time stamp of the user location information", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{}", told := [(inDeletion, true), ("the UE deletes the PDN connection through EPC", true), ("the Delete Session Request has a time stamp of the user location information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionTellsTheAgeOfTheLocation.watch : Watch deletionTellsTheAgeOfTheLocation where read := valuesInMessages policyBook "deletion tells the age of the location"

/-! ## Subjects -/

def readingRepairSubject1 : Subject where
  title := "5G session policies: what the last readings found missing: features, measurement and credit (29.512)"
  members := [⟨provisionsNeedTheirFeature.watch⟩, ⟨routesAreRemovedOnlyWithTheFeature.watch⟩, ⟨commonSelectionNeedsItsFeature.watch⟩, ⟨headersGoWithChainingInHomeRouting.watch⟩, ⟨transferPolicyEndsNothingWithoutItsFeature.watch⟩, ⟨usageIsMeasuredByItsMethod.watch⟩, ⟨ratesAreTakenOverTheWindow.watch⟩, ⟨flowWaitsForItsCredit.watch⟩]
  scenario := courseOfPolicyValue 1 provisionsNeedTheirFeature.respected ++
    courseOfPolicyValue 2 routesAreRemovedOnlyWithTheFeature.respected ++
    courseOfPolicyDeed 3 commonSelectionNeedsItsFeature.respected ++
    courseOfPolicyDeed 4 headersGoWithChainingInHomeRouting.respected ++
    courseOfPolicyDeed 5 transferPolicyEndsNothingWithoutItsFeature.respected ++
    courseOfPolicyDeed 6 usageIsMeasuredByItsMethod.respected ++
    courseOfPolicyDeed 7 ratesAreTakenOverTheWindow.respected ++
    courseOfPolicyDeed 8 flowWaitsForItsCredit.respected
  together := Or.inr (by decide +kernel)

def readingRepairSubject2 : Subject where
  title := "5G session policies: what the last readings found missing: the content of decisions, part 1 (29.512)"
  members := [⟨assistanceFollowsItsOwnClock.watch⟩, ⟨timeSensitiveInputMayComeFromOutside.watch⟩, ⟨mediaPoliciesMayBeProvisioned.watch⟩, ⟨knownRedirectionIsNotMissed.watch⟩, ⟨metadataComeFromTheAf.watch⟩, ⟨validityComesBeforeTheRules.watch⟩, ⟨sharedRatesAreTakenByDirection.watch⟩, ⟨sharedPriorityIsDerivedAgain.watch⟩, ⟨otherAmbrChangesReachTheUdr.watch⟩]
  scenario := courseOfPolicyDeed 1 assistanceFollowsItsOwnClock.respected ++
    courseOfPolicyDeed 2 timeSensitiveInputMayComeFromOutside.respected ++
    courseOfPolicyDeed 3 mediaPoliciesMayBeProvisioned.respected ++
    courseOfPolicyDeed 4 knownRedirectionIsNotMissed.respected ++
    courseOfPolicyDeed 5 metadataComeFromTheAf.respected ++
    courseOfPolicyDeed 6 validityComesBeforeTheRules.respected ++
    courseOfPolicyDeed 7 sharedRatesAreTakenByDirection.respected ++
    courseOfPolicyDeed 8 sharedPriorityIsDerivedAgain.respected ++
    courseOfPolicyDeed 9 otherAmbrChangesReachTheUdr.respected
  together := Or.inr (by decide +kernel)

def readingRepairSubject3 : Subject where
  title := "5G session policies: what the last readings found missing: the content of decisions, part 2 (29.512)"
  members := [⟨steeringFitsTheTypeOfTheSession.watch⟩, ⟨descriptorNeedsItsApplication.watch⟩, ⟨markingIsReportedOnlyWhenAsked.watch⟩, ⟨reflectionNeedsTheWordOfTheUe.watch⟩, ⟨noticeIsForGuaranteedRates.watch⟩, ⟨mediaIdentitiesNeedTheUe.watch⟩]
  scenario := courseOfPolicyValue 1 steeringFitsTheTypeOfTheSession.respected ++
    courseOfPolicyValue 2 descriptorNeedsItsApplication.respected ++
    courseOfPolicyValue 3 markingIsReportedOnlyWhenAsked.respected ++
    courseOfPolicyValue 4 reflectionNeedsTheWordOfTheUe.respected ++
    courseOfPolicyValue 5 noticeIsForGuaranteedRates.respected ++
    courseOfPolicyValue 6 mediaIdentitiesNeedTheUe.respected
  together := Or.inr (by decide +kernel)

def readingRepairSubject4 : Subject where
  title := "5G session policies: what the last readings found missing: interworking with EPS (29.512)"
  members := [⟨resourceRequestsAreNoTriggerInEpc.watch⟩, ⟨filterOrderNeedsARestriction.watch⟩, ⟨removalFailsNotByTheSuspension.watch⟩, ⟨fallbackIsReportedOnlyWhenAsked.watch⟩, ⟨gatewayStatusNeedsARestoration.watch⟩, ⟨decisionIsAcceptedDuringARestoration.watch⟩, ⟨deletionTellsTheAgeOfTheLocation.watch⟩]
  scenario := courseOfPolicyValue 1 resourceRequestsAreNoTriggerInEpc.respected ++
    courseOfPolicyValue 2 filterOrderNeedsARestriction.respected ++
    courseOfPolicyDeed 3 removalFailsNotByTheSuspension.respected ++
    courseOfPolicyValue 4 fallbackIsReportedOnlyWhenAsked.respected ++
    courseOfPolicyValue 5 gatewayStatusNeedsARestoration.respected ++
    courseOfPolicyDeed 6 decisionIsAcceptedDuringARestoration.respected ++
    courseOfPolicyValue 7 deletionTellsTheAgeOfTheLocation.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
