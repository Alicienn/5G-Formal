import FiveG.SmPolicy.RulesUnderConditions

/-! The authorized QoS of service data flows and its characteristics, how the SMF enforces it, and the control of data rates per slice, per UE in a slice and per group (29.512 4.2.6.6 to 4.2.6.9). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## The authorized QoS in general -/

/-- What the PCF does, and when. -/
def authorizedQosIsProvisionedTable : List CommonDuty := [
  ⟨"provisions the authorized QoS", [[]]⟩,
  ⟨"provisions the authorized QoS of the PCC rule as 29.512 4.2.6.6.2 says", [["the authorized QoS applies to a PCC rule"]]⟩,
  ⟨"provisions the authorized QoS with a session rule as 29.512 4.2.6.3.1 says", [["the authorized QoS applies to the PDU session"], ["the authorized QoS applies to the default QoS flow"]]⟩,
  ⟨"provisions the signalled QoS characteristics as 29.512 4.2.6.6.3 says", [["the authorized QoS applies to explicitly signalled QoS characteristics"]]⟩,
  ⟨"provisions reflective QoS as 29.512 4.2.6.5.7 says", [["the authorized QoS applies to reflective QoS"]]⟩]

/-- The PCF provisions the authorized QoS, each kind as its clause says: for a PCC rule as 4.2.6.6.2, for the PDU session and for the default QoS flow as 4.2.6.3.1, for QoS characteristics that are signalled as 4.2.6.6.3, for reflective QoS as 4.2.6.5.7. (`authorizedQosIsProvisionedTable`) -/
abbrev authorizedQosIsProvisioned : Rule (PolicyDeed "authorized qos is provisioned") where
  sources := [⟨"29.512", "4.2.6.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled authorizedQosIsProvisionedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the authorized QoS", told := [], done := true }
  broken := { nfType := "PCF", deed := "provisions reflective QoS as 29.512 4.2.6.5.7 says", told := [("the authorized QoS applies to reflective QoS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedQosIsProvisioned.watch : Watch authorizedQosIsProvisioned where read := policyDeeds "authorized qos is provisioned"

/-- What the PCF may do, and when. -/
def qosMayBeSharedOrRefusedTable : List CommonDuty := [
  ⟨"provisions the allowed sharing of resources as 29.512 4.2.6.2.8 says", [["the PCC rule has a guaranteed bit rate and is a candidate for resource sharing"]]⟩,
  ⟨"changes a parameter of the authorized QoS", [[]]⟩,
  ⟨"rejects the request of the SMF as 29.512 5.7 says", [["the PCF is unable to make a decision for the request of the SMF"]]⟩]

/-- For a PCC rule with a guaranteed bit rate that is a candidate for resource sharing, the PCF may also say what may be shared, as 4.2.6.2.8 says. It may change every parameter of the authorized QoS. When it cannot decide for the answer to a request of the SMF, it may reject the request as 5.7 says. (`qosMayBeSharedOrRefusedTable`) -/
abbrev qosMayBeSharedOrRefused : Rule (PolicyDeed "qos may be shared or refused") where
  sources := [⟨"29.512", "4.2.6.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled qosMayBeSharedOrRefusedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the allowed sharing of resources as 29.512 4.2.6.2.8 says", told := [("the PCC rule has a guaranteed bit rate and is a candidate for resource sharing", true)], done := true }
  broken := { nfType := "PCF", deed := "rejects the request of the SMF as 29.512 5.7 says", told := [("the PCF is unable to make a decision for the request of the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosMayBeSharedOrRefused.watch : Watch qosMayBeSharedOrRefused where read := policyDeeds "qos may be shared or refused"

/-- What the SMF does, and when. -/
def qosIsEnforcedEverywhereTable : List CommonDuty := [
  ⟨"interacts with the access network to enforce the authorized policy", [["the PCF authorized the QoS"]]⟩,
  ⟨"interacts with the UPF to enforce the authorized policy", [["the PCF authorized the QoS"]]⟩,
  ⟨"interacts with the UE to enforce the authorized policy", [["the PCF authorized the QoS"]]⟩,
  ⟨"informs the PCF as 29.512 4.2.3.16 and 4.2.4.15 say", [["the SMF cannot allocate resources as authorized by the PCF"]]⟩]

/-- The SMF works with the access network, the UPF and the UE to enforce what the PCF authorized. When it cannot allocate the resources as authorized, it informs the PCF and acts as 4.2.3.16 and 4.2.4.15 say. (`qosIsEnforcedEverywhereTable`) -/
abbrev qosIsEnforcedEverywhere : Rule (PolicyDeed "qos is enforced everywhere") where
  sources := [⟨"29.512", "4.2.6.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qosIsEnforcedEverywhereTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "interacts with the access network to enforce the authorized policy", told := [("the PCF authorized the QoS", true)], done := true }
  broken := { nfType := "SMF", deed := "informs the PCF as 29.512 4.2.3.16 and 4.2.4.15 say", told := [("the SMF cannot allocate resources as authorized by the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosIsEnforcedEverywhere.watch : Watch qosIsEnforcedEverywhere where read := policyDeeds "qos is enforced everywhere"

/-! ## The QoS data of a service data flow -/

/-- What a value has, and when. -/
def qosOfAFlowHasItsPartsTable : List PolicyContent := [
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of the type GBR or delay-critical GBR", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["5qi"], "")]⟩,
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of the type GBR or delay-critical GBR", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["arp"], "")]⟩,
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of a type without guaranteed bit rate", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["5qi"], "")]⟩,
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of a type without guaranteed bit rate", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["arp"], "")]⟩,
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of the type GBR or delay-critical GBR", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["maxbrUl"], ""), (["maxbrDl"], "")]⟩,
  ⟨"QosData", ["it is the QoS data of a service data flow that the PCF authorizes", "its 5QI is of the type GBR or delay-critical GBR", (notSo (saysTrue "defQosFlowIndication")), (notSo "the attributes were supplied before")], [(["gbrUl"], ""), (["gbrDl"], "")]⟩]
example : contentsExist qosOfAFlowHasItsPartsTable = true := by decide +kernel

/-- The authorized QoS of a service data flow is in a QosData with the 5QI and the ARP. With a 5QI of the type GBR or delay-critical GBR, it also has a maximum bit rate, for the uplink, the downlink or both, and a guaranteed bit rate, for the uplink, the downlink or both. QoS data that only binds the PCC rule to the default QoS flow is apart. (`qosOfAFlowHasItsPartsTable`) -/
abbrev qosOfAFlowHasItsParts : Rule (CommonValue "qos of aflow has its parts") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn qosOfAFlowHasItsPartsTable x).isEmpty
  demands x := hasContents qosOfAFlowHasItsPartsTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"5qi\":7,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"},\"maxbrUl\":\"10 Mbps\",\"gbrUl\":\"10 Mbps\"}", told := [("it is the QoS data of a service data flow that the PCF authorizes", true), ("its 5QI is of the type GBR or delay-critical GBR", true), ("the attributes were supplied before", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("it is the QoS data of a service data flow that the PCF authorizes", true), ("its 5QI is of the type GBR or delay-critical GBR", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosOfAFlowHasItsParts.watch : Watch qosOfAFlowHasItsParts where read := valuesInMessages policyBook "qos of aflow has its parts"

/-- What a value has, and when. -/
def flowsReferToTheirQosTable : List PolicyContent := [
  ⟨"PccRule", ["the PCF authorizes QoS for the service data flow", (notSo "the reference was supplied before")], [(["refQosData"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF authorizes new QoS for a service data flow"], [(["qosDecs", "*", "qosId"], "")]⟩]
example : contentsExist flowsReferToTheirQosTable = true := by decide +kernel

/-- The PCC rule refers in `refQosData` to the QoS data of its flow, and the decision has this data in `qosDecs`, unless the PCF provisioned it before. (`flowsReferToTheirQosTable`) -/
abbrev flowsReferToTheirQos : Rule (CommonValue "flows refer to their qos") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn flowsReferToTheirQosTable x).isEmpty
  demands x := hasContents flowsReferToTheirQosTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}", told := [("the PCF authorizes QoS for the service data flow", true), ("the reference was supplied before", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF authorizes new QoS for a service data flow", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsReferToTheirQos.watch : Watch flowsReferToTheirQos where read := valuesInMessages policyBook "flows refer to their qos"

/-- What a value may have, and when. -/
def qosOfAFlowMayHaveMoreTable : List PolicyContent := [
  ⟨"QosData", ["its 5QI is of the type GBR or delay-critical GBR", "the PCF determines that the application traffic can adapt to a change of QoS"], [(["qnc"], "true")]⟩,
  ⟨"QosData", ["its 5QI is of a type without guaranteed bit rate", "the PCF authorizes a maximum bit rate"], [(["maxbrUl"], ""), (["maxbrDl"], "")]⟩,
  ⟨"QosData", [(feature "PDUSetHandling"), "the PCF authorizes QoS for PDU Sets"], [(["pduSetQosDl"], ""), (["pduSetQosUl"], "")]⟩]
example : contentsExist qosOfAFlowMayHaveMoreTable = true := by decide +kernel

/-- The QoS data may have: with a 5QI of the type GBR or delay-critical GBR, `qnc` true, when the PCF determines that the traffic can adapt, to learn when the bit rate cannot be guaranteed and when it can again; with another 5QI, a maximum bit rate; with the feature PDUSetHandling, the QoS parameters of PDU Sets for the downlink, the uplink or both. (`qosOfAFlowMayHaveMoreTable`) -/
abbrev qosOfAFlowMayHaveMore : Rule (CommonValue "qos of aflow may have more") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn qosOfAFlowMayHaveMoreTable x).isEmpty
  demands x := hasContents qosOfAFlowMayHaveMoreTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"qnc\":true}", told := [("its 5QI is of the type GBR or delay-critical GBR", true), ("the PCF determines that the application traffic can adapt to a change of QoS", true)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "PDUSetHandling", true), ("the PCF authorizes QoS for PDU Sets", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosOfAFlowMayHaveMore.watch : Watch qosOfAFlowMayHaveMore where read := valuesInMessages policyBook "qos of aflow may have more"

/-- What a value has, and when. -/
def otherThanStandardIsSaidTable : List PolicyContent := [
  ⟨"QosData", ["a priority level other than the standardized one of the 5QI is required", (notSo "the attributes were supplied before")], [(["priorityLevel"], "")]⟩,
  ⟨"QosData", ["a averaging window other than the standardized one of the 5QI is required", (notSo "the attributes were supplied before")], [(["averWindow"], "")]⟩,
  ⟨"QosData", ["a maximum data burst volume other than the standardized one of the 5QI is required", (notSo "the attributes were supplied before")], [(["maxDataBurstVol"], ""), (["extMaxDataBurstVol"], "")]⟩]
example : contentsExist otherThanStandardIsSaidTable = true := by decide +kernel

/-- When a standardized 5QI is authorized with a priority level, an averaging window or a maximum data burst volume that differ from the standardized ones, the QoS data has them: `priorityLevel`, `averWindow`, and `maxDataBurstVol` or `extMaxDataBurstVol`. (`otherThanStandardIsSaidTable`) -/
abbrev otherThanStandardIsSaid : Rule (CommonValue "other than standard is said") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn otherThanStandardIsSaidTable x).isEmpty
  demands x := hasContents otherThanStandardIsSaidTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"priorityLevel\":30}", told := [("a priority level other than the standardized one of the 5QI is required", true), ("the attributes were supplied before", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("a maximum data burst volume other than the standardized one of the 5QI is required", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherThanStandardIsSaid.watch : Watch otherThanStandardIsSaid where read := valuesInMessages policyBook "other than standard is said"

/-- What a value has, and when. -/
def voiceHasItsPacketLossTable : List PolicyContent := [
  ⟨"QosData", [(feature "RAN-Support-Info"), "the configured policy allows maximum packet loss rates", "the QoS mapping of the service information of the AF gives the 5QI 1", (notSo "the attributes were supplied before")], [(["maxPacketLossRateUl"], ""), (["maxPacketLossRateDl"], "")]⟩]
example : contentsExist voiceHasItsPacketLossTable = true := by decide +kernel

/-- With the feature RAN-Support-Info, when the configured policy allows it and the mapping of 29.513 7.3.2 gives the 5QI 1 for the flows of the AF, the PCF determines the maximum packet loss rates, and the QoS data has the one for the uplink, the one for the downlink, or both. (`voiceHasItsPacketLossTable`) -/
abbrev voiceHasItsPacketLoss : Rule (CommonValue "voice has its packet loss") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn voiceHasItsPacketLossTable x).isEmpty
  demands x := hasContents voiceHasItsPacketLossTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxPacketLossRateUl\":10}", told := [(feature "RAN-Support-Info", true), ("the configured policy allows maximum packet loss rates", true), ("the QoS mapping of the service information of the AF gives the 5QI 1", true), ("the attributes were supplied before", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "RAN-Support-Info", true), ("the configured policy allows maximum packet loss rates", true), ("the QoS mapping of the service information of the AF gives the 5QI 1", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceHasItsPacketLoss.watch : Watch voiceHasItsPacketLoss where read := valuesInMessages policyBook "voice has its packet loss"

/-- What the PCF does, and when. -/
def dataRatesShapeTheQosTable : List CommonDuty := [
  ⟨"derives the authorized QoS as 29.512 4.2.6.8 says", [["network slice data rate policy control applies", "the 5QI of the service data flow is of the type GBR"]]⟩,
  ⟨"derives the authorized QoS as 29.512 4.2.6.9 says", [["group data rate policy control applies for a 5G VN group", "the 5QI of the service data flow is of the type GBR"]]⟩,
  ⟨"provisions the QoS of the PCC rule as 29.512 4.2.6.2.10 says", [["the PCF wants the PCC rule to be always bound to the default QoS flow"]]⟩]

/-- For a flow with a 5QI of the type GBR, the PCF derives the authorized QoS as 4.2.6.8 says when the data rate of the slice is controlled, and as 4.2.6.9 says when that of a 5G VN group is. To keep a PCC rule on the default QoS flow, it provisions the QoS as 4.2.6.2.10 says. (`dataRatesShapeTheQosTable`) -/
abbrev dataRatesShapeTheQos : Rule (PolicyDeed "data rates shape the qos") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataRatesShapeTheQosTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the authorized QoS as 29.512 4.2.6.8 says", told := [("network slice data rate policy control applies", true), ("the 5QI of the service data flow is of the type GBR", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the QoS of the PCC rule as 29.512 4.2.6.2.10 says", told := [("the PCF wants the PCC rule to be always bound to the default QoS flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataRatesShapeTheQos.watch : Watch dataRatesShapeTheQos where read := policyDeeds "data rates shape the qos"

/-- The QoS parameters for PDU Sets make the handling by PDU Sets possible: they have the handling information, or both the delay budget and the error rate. -/
def enablesPduSets (q : Json) : Bool := q.has "pduSetHandlingInfo" || (q.has "pduSetDelayBudget" && q.has "pduSetErrRate")
/-- The QoS data has the delay budget and the error rate of PDU Sets for this direction: both, or one of them at least. -/
def hasSetQos (q : Json) (direction : String) : Bool := (q.values direction).any fun p => p.has "pduSetDelayBudget" && p.has "pduSetErrRate"
def hasSomeSetQos (q : Json) (direction : String) : Bool := (q.values direction).any fun p => p.has "pduSetDelayBudget" || p.has "pduSetErrRate"
/-- The PCC rules of a decision, each with the QoS data and the alternative QoS data to which it refers, as far as the decision has them. -/
def qosPairs (j : Json) : List (Json × List Json) := ((j.values "pccRules").flatMap entriesOf).flatMap fun (_, r) =>
  let data (n : String) : List Json := (valuesThrough [n] r).filterMap fun k => entryOf j "qosDecs" (plainText k)
  (data "refQosData").map (·, data "refAltQosParams")

/-- Each of `pduSetQosDl` and `pduSetQosUl` that is given to enable the handling by PDU Sets has the handling information, or both the delay budget and the error rate, or all of them. -/
abbrev pduSetQosIsUsable : Rule (CommonValue "pdu set qos is usable") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "QosData" && !holdsIn x ["the attributes were supplied before"] && ["pduSetQosDl", "pduSetQosUl"].any fun n => standsAt x.value ([n], "")
  demands x := ["pduSetQosDl", "pduSetQosUl"].all fun n => (x.value.values n).all fun q => q matches .null || enablesPduSets q
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}}", told := [] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100}}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetQosIsUsable.watch : Watch pduSetQosIsUsable where read := valuesInMessages policyBook "pdu set qos is usable"

/-- With the feature ExtQoSR19, when the QoS data of a PCC rule has the delay budget and the error rate of PDU Sets for a direction, each alternative QoS parameter set of the rule has both for this direction; otherwise none of its alternatives has either of them for this direction. -/
abbrev alternativesFollowThePduSetQos : Rule (CommonValue "alternatives follow the pdu set qos") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [feature "ExtQoSR19"] && (qosPairs x.value).any fun (_, l) => !l.isEmpty
  demands x := (qosPairs x.value).all fun (q, l) => ["pduSetQosDl", "pduSetQosUl"].all fun d => if hasSetQos q d then l.all (hasSetQos · d) else l.all fun a => !hasSomeSetQos a d
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refAltQosParams\":[\"q2\"]}},\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}},\"q2\":{\"qosId\":\"q2\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}}}}", told := [(feature "ExtQoSR19", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refAltQosParams\":[\"q2\"]}},\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}},\"q2\":{\"qosId\":\"q2\",\"pduSetQosDl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"},\"pduSetQosUl\":{\"pduSetDelayBudget\":100,\"pduSetErrRate\":\"1E-3\"}}}}", told := [(feature "ExtQoSR19", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativesFollowThePduSetQos.watch : Watch alternativesFollowThePduSetQos where read := valuesInMessages policyBook "alternatives follow the pdu set qos"

/-- What a value may have, and when. -/
def alternativesMayHaveMoreTable : List PolicyContent := [
  ⟨"QosData", [(feature "ExtQoSR19"), "it is an alternative QoS parameter set", "the PCF sets an averaging window in it"], [(["averWindow"], "")]⟩,
  ⟨"QosData", [(feature "ExtQoSR19"), "it is an alternative QoS parameter set", "the PCF sets a maximum data burst volume in it"], [(["maxDataBurstVol"], ""), (["extMaxDataBurstVol"], "")]⟩,
  ⟨"PccRule", [(feature "ExtQoSR19"), "the PCF lets the access network recommend uplink bit rates"], [(["ulBrRecInd"], "")]⟩]
example : contentsExist alternativesMayHaveMoreTable = true := by decide +kernel

/-- With the feature ExtQoSR19, the QoS data of an alternative QoS parameter set may have an averaging window and a maximum data burst volume, and the PCC rule may have `ulBrRecInd`, the indication that the access network recommends uplink bit rates. (`alternativesMayHaveMoreTable`) -/
abbrev alternativesMayHaveMore : Rule (CommonValue "alternatives may have more") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn alternativesMayHaveMoreTable x).isEmpty
  demands x := hasContents alternativesMayHaveMoreTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"averWindow\":2000}", told := [(feature "ExtQoSR19", true), ("it is an alternative QoS parameter set", true), ("the PCF sets an averaging window in it", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "ExtQoSR19", true), ("the PCF lets the access network recommend uplink bit rates", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativesMayHaveMore.watch : Watch alternativesMayHaveMore where read := valuesInMessages policyBook "alternatives may have more"

/-! ## How the SMF enforces the QoS of a flow -/

/-- What the SMF does, and when. -/
def qosOfAFlowIsEnforcedTable : List CommonDuty := [
  ⟨"performs the QoS flow binding of 29.513 6.4 for the PCC rule", [["the SMF installed or activated the PCC rule"]]⟩,
  ⟨"reserves the resources for the guaranteed bit rate of the PCC rule", [["the SMF installed or activated the PCC rule", "the PCC rule has a guaranteed bit rate"]]⟩,
  ⟨"assigns a QFI", [["the SMF installed or activated the PCC rule", "a new QoS flow has to be established"]]⟩,
  ⟨"derives the QoS profile for the access network", [["the SMF installed or activated the PCC rule", "a new QoS flow has to be established", "a QoS profile applies"]]⟩,
  ⟨"derives the QoS rule for the UE", [["the SMF installed or activated the PCC rule", "a new QoS flow has to be established", "a QoS rule applies"]]⟩,
  ⟨"derives the QoS information with the packet detection rules for the UPF", [["the SMF installed or activated the PCC rule", "a new QoS flow has to be established"]]⟩,
  ⟨"adds the QoS parameters of PDU Sets to the QoS profile of the QoS flow as 29.502 says", [["the SMF installed or activated the PCC rule", "the PCC rule has QoS parameters for PDU Sets"]]⟩,
  ⟨"frees the resources reserved for the PCC rule", [["the PCC rule was deactivated or removed"]]⟩,
  ⟨"starts the procedures with the access network, the UE and the UPF to remove the resources", [["the PCC rule was deactivated or removed"]]⟩]

/-- After the installation or activation of PCC rules, the SMF binds them to QoS flows by their QoS data, as 29.513 6.4 says, and reserves the resources for their guaranteed bit rate. For a new QoS flow it assigns a QFI and derives the QoS profile for the access network and the QoS rule for the UE, where they apply, and the QoS information with the packet detection rules for the UPF. It adds the QoS parameters of PDU Sets to the QoS profile. When a PCC rule is deactivated or removed, it frees its resources and starts the procedures with the access network, the UE and the UPF. (`qosOfAFlowIsEnforcedTable`) -/
abbrev qosOfAFlowIsEnforced : Rule (PolicyDeed "qos of aflow is enforced") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qosOfAFlowIsEnforcedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the QoS flow binding of 29.513 6.4 for the PCC rule", told := [("the SMF installed or activated the PCC rule", true)], done := true }
  broken := { nfType := "SMF", deed := "starts the procedures with the access network, the UE and the UPF to remove the resources", told := [("the PCC rule was deactivated or removed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosOfAFlowIsEnforced.watch : Watch qosOfAFlowIsEnforced where read := policyDeeds "qos of aflow is enforced"

/-- What the SMF should do, and when. -/
def commonChangesMoveTheFlowTable : List CommonDuty := [
  ⟨"modifies the attribute of the QoS flow", [["an attribute of the QoS changed to the same value for all the PCC rules bound to the QoS flow"]]⟩]

/-- When the 5QI, the ARP, the notification control, the priority level, the averaging window or the maximum data burst volume is changed to the same new value for all the PCC rules bound to a QoS flow, the SMF should modify this attribute of the flow. (`commonChangesMoveTheFlowTable`) -/
abbrev commonChangesMoveTheFlow : Rule (PolicyDeed "common changes move the flow") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled commonChangesMoveTheFlowTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "modifies the attribute of the QoS flow", told := [("an attribute of the QoS changed to the same value for all the PCC rules bound to the QoS flow", true)], done := true }
  broken := { nfType := "SMF", deed := "modifies the attribute of the QoS flow", told := [("an attribute of the QoS changed to the same value for all the PCC rules bound to the QoS flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonChangesMoveTheFlow.watch : Watch commonChangesMoveTheFlow where read := policyDeeds "common changes move the flow"

/-- For a QoS flow with a guaranteed bit rate, the SMF should set the guaranteed bit rate to the sum of those of all the PCC rules that are active and bound to the flow, and the maximum bit rate to the sum of their maximum bit rates. Rules that share resources by 4.2.6.2.8 are apart. `about`: uplink or downlink; the rates are for this direction, in one unit. -/
abbrev flowRatesAreTheSums : Rule (PolicyDeed "flow rates are the sums") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.done && x.deed == "sets the bit rates of the GBR QoS flow" && !x.holds ["PCC rules bound to the QoS flow share resources"] && (!(x.knows "guaranteed bit rate of a PCC rule").isEmpty || !(x.knows "maximum bit rate of a PCC rule").isEmpty)
  demands x := ["guaranteed bit rate", "maximum bit rate"].all fun n => (numbersOf x (n ++ " of a PCC rule")).isEmpty || numbersOf x (n ++ " of the QoS flow") == [(numbersOf x (n ++ " of a PCC rule")).sum]
  respected := { nfType := "SMF", deed := "sets the bit rates of the GBR QoS flow", about := "uplink", told := [], known := [("guaranteed bit rate of a PCC rule", "100"), ("guaranteed bit rate of a PCC rule", "50"), ("guaranteed bit rate of the QoS flow", "150")], done := true }
  broken := { nfType := "SMF", deed := "sets the bit rates of the GBR QoS flow", about := "downlink", told := [], known := [("maximum bit rate of a PCC rule", "100"), ("maximum bit rate of a PCC rule", "50"), ("maximum bit rate of the QoS flow", "100")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowRatesAreTheSums.watch : Watch flowRatesAreTheSums where read := policyDeeds "flow rates are the sums"

/-- When several PCC rules with maximum packet loss rates are bound to the same QoS flow, the QoS profile that the SMF gives to the access network has the lowest of their values for each direction. `about`: uplink or downlink; the rates are for this direction. -/
abbrev lowestPacketLossCounts : Rule (PolicyDeed "lowest packet loss counts") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.done && x.deed == "puts the maximum packet loss rate of the QoS flow in the QoS profile" && 2 ≤ (numbersOf x "maximum packet loss rate of a PCC rule").length
  demands x := let l := numbersOf x "maximum packet loss rate of a PCC rule"; numbersOf x "maximum packet loss rate of the QoS flow" == [l.foldl min (greatest l)]
  respected := { nfType := "SMF", deed := "puts the maximum packet loss rate of the QoS flow in the QoS profile", about := "uplink", told := [], known := [("maximum packet loss rate of a PCC rule", "20"), ("maximum packet loss rate of a PCC rule", "10"), ("maximum packet loss rate of the QoS flow", "10")], done := true }
  broken := { nfType := "SMF", deed := "puts the maximum packet loss rate of the QoS flow in the QoS profile", about := "downlink", told := [], known := [("maximum packet loss rate of a PCC rule", "20"), ("maximum packet loss rate of a PCC rule", "10"), ("maximum packet loss rate of the QoS flow", "20")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowestPacketLossCounts.watch : Watch lowestPacketLossCounts where read := policyDeeds "lowest packet loss counts"

/-- What the SMF may do, and when. -/
def pinDelayMayCountTable : List CommonDuty := [
  ⟨"determines the core network packet delay budget in the QoS profile of the GBR flow", [["the PDU session serves a personal IoT network", "the UE requested a non-3GPP delay budget in a UE-initiated resource modification"]]⟩]

/-- For a personal IoT network, the SMF may determine the core network delay budget in the QoS profile of a flow with a guaranteed bit rate for the slice and the DNN of the session, when the UE asked for a non-3GPP delay budget in a modification of resources, by the policy of the operator. (`pinDelayMayCountTable`) -/
abbrev pinDelayMayCount : Rule (PolicyDeed "pin delay may count") where
  sources := [⟨"29.512", "4.2.6.6.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled pinDelayMayCountTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "determines the core network packet delay budget in the QoS profile of the GBR flow", told := [("the PDU session serves a personal IoT network", true), ("the UE requested a non-3GPP delay budget in a UE-initiated resource modification", true)], done := true }
  broken := { nfType := "SMF", deed := "determines the core network packet delay budget in the QoS profile of the GBR flow", told := [("the PDU session serves a personal IoT network", true), ("the UE requested a non-3GPP delay budget in a UE-initiated resource modification", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pinDelayMayCount.watch : Watch pinDelayMayCount where read := policyDeeds "pin delay may count"

/-! ## Signalled QoS characteristics -/

/-- What the PCF may do, and when. -/
def ownCharacteristicsMayBeSignalledTable : List CommonDuty := [
  ⟨"provisions a dynamically assigned 5QI with its QoS characteristics", [[]]⟩]

/-- The PCF may provision a 5QI that it assigns, of the values neither standardized nor configured beforehand, with its QoS characteristics. (`ownCharacteristicsMayBeSignalledTable`) -/
abbrev ownCharacteristicsMayBeSignalled : Rule (PolicyDeed "own characteristics may be signalled") where
  sources := [⟨"29.512", "4.2.6.6.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ownCharacteristicsMayBeSignalledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions a dynamically assigned 5QI with its QoS characteristics", told := [], done := true }
  broken := { nfType := "PCF", deed := "provisions a dynamically assigned 5QI with its QoS characteristics", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownCharacteristicsMayBeSignalled.watch : Watch ownCharacteristicsMayBeSignalled where read := policyDeeds "own characteristics may be signalled"

/-- What a value has, and when. -/
def ownCharacteristicsAreCompleteTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF provisions a dynamically assigned 5QI with its QoS characteristics"], [(["qosChars", "*", "5qi"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics"], [(["5qi"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics"], [(["resourceType"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics"], [(["priorityLevel"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics"], [(["packetDelayBudget"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics"], [(["packetErrorRate"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics", "an averaging window applies to the 5QI"], [(["averagingWindow"], "")]⟩,
  ⟨"QosCharacteristics", ["it is a new authorized instance of QoS characteristics", "a maximum data burst volume applies to the 5QI"], [(["maxDataBurstVol"], ""), (["extMaxDataBurstVol"], "")]⟩]
example : contentsExist ownCharacteristicsAreCompleteTable = true := by decide +kernel

/-- A 5QI that the PCF assigns comes with its characteristics in `qosChars` of the decision: the 5QI, the resource type, the priority level, the packet delay budget and the packet error rate, and where they apply the averaging window and the maximum data burst volume. (`ownCharacteristicsAreCompleteTable`) -/
abbrev ownCharacteristicsAreComplete : Rule (CommonValue "own characteristics are complete") where
  sources := [⟨"29.512", "4.2.6.6.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ownCharacteristicsAreCompleteTable x).isEmpty
  demands x := hasContents ownCharacteristicsAreCompleteTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosChars\":{\"82\":{\"5qi\":82,\"resourceType\":\"NON_GBR\",\"priorityLevel\":30,\"packetDelayBudget\":100,\"packetErrorRate\":\"1E-3\"}}}", told := [("the PCF provisions a dynamically assigned 5QI with its QoS characteristics", true)] }
  broken := { type := "QosCharacteristics", value := readJson "{\"5qi\":82,\"resourceType\":\"NON_CRITICAL_GBR\",\"priorityLevel\":30,\"packetDelayBudget\":100,\"packetErrorRate\":\"1E-3\"}", told := [("it is a new authorized instance of QoS characteristics", true), ("a maximum data burst volume applies to the 5QI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownCharacteristicsAreComplete.watch : Watch ownCharacteristicsAreComplete where read := valuesInMessages policyBook "own characteristics are complete"

/-- While the policy association lasts, the PCF neither changes nor removes QoS characteristics that it provisioned. `QoS characteristics provisioned before`: the key and the value. -/
abbrev ownCharacteristicsStay : Rule (CommonValue "own characteristics stay") where
  sources := [⟨"29.512", "4.2.6.6.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (x.knows "QoS characteristics provisioned before").any fun s => (x.value.has "qosChars")
  demands x := (x.value.values "qosChars").all (fun v => !(v matches .null)) && (x.knows "QoS characteristics provisioned before").all fun s => let (_, k, v) := changeParts s; (entryOf x.value "qosChars" k).all fun e => coversChange 24 v e
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosChars\":{\"83\":{\"5qi\":83}}}", told := [(inNotice, true)], known := [("QoS characteristics provisioned before", "{\"map\":\"qosChars\",\"key\":\"82\",\"value\":{\"5qi\":82,\"packetDelayBudget\":100}}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"qosChars\":{\"82\":{\"5qi\":82,\"packetDelayBudget\":50}}}", told := [(inNotice, true)], known := [("QoS characteristics provisioned before", "{\"map\":\"qosChars\",\"key\":\"82\",\"value\":{\"5qi\":82,\"packetDelayBudget\":100}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownCharacteristicsStay.watch : Watch ownCharacteristicsStay where read := valuesInMessages policyBook "own characteristics stay"

/-- What the SMF does, and when. -/
def ownCharacteristicsReachTheAccessTable : List CommonDuty := [
  ⟨"derives the QoS profile from the signalled QoS characteristics and provides it to the access network", [["the SMF received signalled QoS characteristics"]]⟩]

/-- On signalled QoS characteristics, the SMF derives the QoS profile for the access network and gives it to the access network with the procedure for this. (`ownCharacteristicsReachTheAccessTable`) -/
abbrev ownCharacteristicsReachTheAccess : Rule (PolicyDeed "own characteristics reach the access") where
  sources := [⟨"29.512", "4.2.6.6.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled ownCharacteristicsReachTheAccessTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the QoS profile from the signalled QoS characteristics and provides it to the access network", told := [("the SMF received signalled QoS characteristics", true)], done := true }
  broken := { nfType := "SMF", deed := "derives the QoS profile from the signalled QoS characteristics and provides it to the access network", told := [("the SMF received signalled QoS characteristics", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownCharacteristicsReachTheAccess.watch : Watch ownCharacteristicsReachTheAccess where read := policyDeeds "own characteristics reach the access"

/-! ## Which data rates are controlled -/

/-- What the PCF does, and when. -/
def sliceRatesAreControlledTable : List CommonDuty := [
  ⟨"is able to control and manage the data rate", [["the PCF controls the data rate of the slice"], ["the PCF controls the data rate of the 5G VN group"]]⟩,
  ⟨"determines by its configuration whether the slice data rate is controlled by QoS parameters or with the NWDAF", [["the PCF controls the data rate of the slice"]]⟩,
  ⟨"monitors the data rate", [["the PCF controls the data rate of the slice"], ["the PCF controls the data rate of the 5G VN group"]]⟩,
  ⟨"takes measures so that the maximum data rate is not exceeded", [["the PCF controls the data rate of the slice", "the maximum data rate would be exceeded"], ["the PCF controls the data rate of the 5G VN group", "the maximum data rate would be exceeded"]]⟩]

/-- A PCF that controls the data rate of a slice can control and manage it; it determines by its configuration whether it does this with QoS parameters or with the NWDAF; it follows the rate and makes sure that the maximum rate of the slice is not exceeded. A PCF that controls the rate of a 5G VN group does the same for the sessions of its UEs, with QoS parameters only. (`sliceRatesAreControlledTable`) -/
abbrev sliceRatesAreControlled : Rule (PolicyDeed "slice rates are controlled") where
  sources := [⟨"29.512", "4.2.6.8.1"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sliceRatesAreControlledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "is able to control and manage the data rate", told := [("the PCF controls the data rate of the slice", true)], done := true }
  broken := { nfType := "PCF", deed := "takes measures so that the maximum data rate is not exceeded", told := [("the PCF controls the data rate of the 5G VN group", true), ("the maximum data rate would be exceeded", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceRatesAreControlled.watch : Watch sliceRatesAreControlled where read := policyDeeds "slice rates are controlled"

/-- What the PCF does not do, and when. -/
def groupRatesDoWithoutTheNwdafTable : List CommonDuty := [
  ⟨"controls the data rate with the analytics of the NWDAF", [["the PCF controls the data rate of the 5G VN group"]]⟩]

/-- The data rate of a 5G VN group is not controlled with the analytics of the NWDAF. (`groupRatesDoWithoutTheNwdafTable`) -/
abbrev groupRatesDoWithoutTheNwdaf : Rule (PolicyDeed "group rates do without the nwdaf") where
  sources := [⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled groupRatesDoWithoutTheNwdafTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "controls the data rate with the analytics of the NWDAF", told := [("the PCF controls the data rate of the 5G VN group", true)], done := false }
  broken := { nfType := "PCF", deed := "controls the data rate with the analytics of the NWDAF", told := [("the PCF controls the data rate of the 5G VN group", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupRatesDoWithoutTheNwdaf.watch : Watch groupRatesDoWithoutTheNwdaf where read := policyDeeds "group rates do without the nwdaf"

/-- What the PCF may do, and when. -/
def rateLimitsMayBeKeptTable : List CommonDuty := [
  ⟨"is configured with a maximum data rate of the slice", [[]]⟩,
  ⟨"monitors the data rate of a UE in the slice", [[]]⟩,
  ⟨"retrieves the subscribed UE-Slice-MBR from the UDR as 29.519 5.4.2.14 says", [["the PCF controls the data rate of the UE in the slice", "a PDU session is being established"]]⟩]

/-- The operator may have a maximum data rate configured for a slice, and the PCF can follow the data rate per slice for a UE: during the establishment of a session it may take the subscribed rate of the UE in the slice from the UDR. (`rateLimitsMayBeKeptTable`) -/
abbrev rateLimitsMayBeKept : Rule (PolicyDeed "rate limits may be kept") where
  sources := [⟨"29.512", "4.2.6.7"⟩, ⟨"29.512", "4.2.6.8.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled rateLimitsMayBeKeptTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "is configured with a maximum data rate of the slice", told := [], done := true }
  broken := { nfType := "PCF", deed := "retrieves the subscribed UE-Slice-MBR from the UDR as 29.519 5.4.2.14 says", told := [("the PCF controls the data rate of the UE in the slice", true), ("a PDU session is being established", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateLimitsMayBeKept.watch : Watch rateLimitsMayBeKept where read := policyDeeds "rate limits may be kept"

/-! ## How a data rate is calculated -/

/-- A whole number, which may be below zero. -/
def wholeOf (s : String) : Option Int := match s.toList with | '-' :: r => (decimalNumber r).map fun n => -(n : Int) | l => (decimalNumber l).map (fun n => (n : Int))
/-- A change of an authorized rate: the rate after it less the rate before it. A rate that was not authorized, or is not any more, counts as 0. -/
def rateChange (s : String) : Int := let j := readJson s; ((numberOf (textIn j "after")).getD 0 : Int) - ((numberOf (textIn j "before")).getD 0 : Int)
/-- The utilized data rate: the sum of the changes that the PCF knows. -/
def utilizedRate {a : String} (x : PolicyDeed a) : Int := ((x.knows "change of an authorized rate").map rateChange).sum
example : (["{\"before\":100,\"after\":150}", "{\"before\":30,\"after\":20}", "{\"before\":50}", "{\"after\":75}"].map rateChange).sum = 65 := by decide +kernel

/-- When the PCF provides a session AMBR, or installs, updates or deletes PCC rules of flows with a guaranteed bit rate, the utilized data rate that it calculates is the sum of the differences between each new authorized session AMBR or maximum bit rate and the one before; it may be below zero. This holds for a slice, for a UE in a slice and for a 5G VN group, each over its own sessions. -/
abbrev utilizedRateIsTheSumOfChanges : Rule (PolicyDeed "utilized rate is the sum of changes") where
  sources := [⟨"29.512", "4.2.6.7"⟩, ⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "calculates the utilized data rate" && !(x.knows "change of an authorized rate").isEmpty
  demands x := x.done && (x.knows "utilized data rate").map wholeOf == [some (utilizedRate x)]
  respected := { nfType := "PCF", deed := "calculates the utilized data rate", told := [], known := [("change of an authorized rate", "{\"before\":100,\"after\":150}"), ("change of an authorized rate", "{\"before\":30,\"after\":20}"), ("change of an authorized rate", "{\"before\":50}"), ("change of an authorized rate", "{\"after\":75}"), ("utilized data rate", "65")], done := true }
  broken := { nfType := "PCF", deed := "calculates the utilized data rate", told := [], known := [("change of an authorized rate", "{\"before\":1000,\"after\":500}"), ("utilized data rate", "500")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def utilizedRateIsTheSumOfChanges.watch : Watch utilizedRateIsTheSumOfChanges where read := policyDeeds "utilized rate is the sum of changes"

/-- When the PCF updates the remaining maximum data rate of a slice or a 5G VN group in the UDR, the new value is the former one less the utilized data rate; so the rates of a session that ends are added again. -/
abbrev remainingRateFollowsTheChanges : Rule (PolicyDeed "remaining rate follows the changes") where
  sources := [⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.done && x.deed == "updates the remaining maximum data rate in the UDR" && !(x.knows "change of an authorized rate").isEmpty && !(x.knows "remaining data rate before").isEmpty
  demands x := (x.knows "remaining data rate after").map wholeOf == (x.knows "remaining data rate before").map fun r => (wholeOf r).map (· - utilizedRate x)
  respected := { nfType := "PCF", deed := "updates the remaining maximum data rate in the UDR", told := [], known := [("change of an authorized rate", "{\"after\":200}"), ("remaining data rate before", "1000"), ("remaining data rate after", "800")], done := true }
  broken := { nfType := "PCF", deed := "updates the remaining maximum data rate in the UDR", told := [], known := [("change of an authorized rate", "{\"before\":200}"), ("remaining data rate before", "1000"), ("remaining data rate after", "800")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingRateFollowsTheChanges.watch : Watch remainingRateFollowsTheChanges where read := policyDeeds "remaining rate follows the changes"

/-- What the PCF does, and when. -/
def ratesAreCheckedAndUpdatedTable : List CommonDuty := [
  ⟨"obtains the remaining maximum data rate from the UDR as 29.519 says", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes"]]⟩,
  ⟨"calculates the utilized data rate", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes"]]⟩,
  ⟨"checks whether the remaining maximum data rate is higher than the utilized data rate", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PDU session is being established"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PDU session is being established"], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the SMF started a modification of the PDU session"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the SMF started a modification of the PDU session"]]⟩,
  ⟨"updates the remaining maximum data rate in the UDR", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PDU session is being established", "the remaining maximum data rate is higher than the utilized data rate"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PDU session is being established", "the remaining maximum data rate is higher than the utilized data rate"], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the SMF started a modification of the PDU session", "the remaining maximum data rate is higher than the utilized data rate"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the SMF started a modification of the PDU session", "the remaining maximum data rate is higher than the utilized data rate"], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the SMF reported that resources cannot be allocated"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the SMF reported that resources cannot be allocated"], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the PDU session ends"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the PDU session ends"]]⟩,
  ⟨"derives the authorized QoS of the service data flow", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"]]⟩,
  ⟨"calculates the authorized QoS of the service data flow again", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the SMF reported that resources cannot be allocated"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the SMF reported that resources cannot be allocated"]]⟩]

/-- With QoS parameters, for a slice or a 5G VN group: the PCF takes the remaining maximum data rate from the UDR when it needs to calculate, and calculates the utilized data rate at every change of a session AMBR or of a PCC rule with a guaranteed bit rate. At the establishment of a session and at a modification by the SMF, it checks that the remaining rate is higher than the utilized one, and if so deducts it in the UDR. At every installation, change, removal, activation or deactivation of such a PCC rule it derives the authorized QoS of the flow and updates the remaining rate; it does so again when the SMF reports that resources could not be allocated. When the session ends, it updates the remaining rate with what the session used. (`ratesAreCheckedAndUpdatedTable`) -/
abbrev ratesAreCheckedAndUpdated : Rule (PolicyDeed "rates are checked and updated") where
  sources := [⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ratesAreCheckedAndUpdatedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "obtains the remaining maximum data rate from the UDR as 29.519 says", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled by QoS parameters in the PCF", true), ("the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes", true)], done := true }
  broken := { nfType := "PCF", deed := "calculates the authorized QoS of the service data flow again", told := [("the PCF controls the data rate of the 5G VN group", true), ("the group has a maximum data rate", true), ("the SMF reported that resources cannot be allocated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratesAreCheckedAndUpdated.watch : Watch ratesAreCheckedAndUpdated where read := policyDeeds "rates are checked and updated"

/-- What the PCF may do, and when. -/
def ratesMayBringStricterPoliciesTable : List CommonDuty := [
  ⟨"asks the SMF to confirm the allocation or the release of the resources of the PCC rule as 29.512 4.2.6.5.5, 4.2.3.13 and 4.2.4.12 say", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated"]]⟩,
  ⟨"strengthens the traffic restrictions", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the remaining maximum data rate reached the threshold of the operator close to zero"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the remaining maximum data rate reached the threshold of the operator close to zero"]]⟩,
  ⟨"recovers the values first derived for the PDU sessions", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the remaining maximum data rate left the threshold of the operator again"], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the remaining maximum data rate left the threshold of the operator again"]]⟩,
  ⟨"rejects the creation or the modification of the policy association", [["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "a PDU session is being established", (notSo "the remaining maximum data rate is higher than the utilized data rate")], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "a PDU session is being established", (notSo "the remaining maximum data rate is higher than the utilized data rate")], ["the PCF controls the data rate of the slice", "the data rate is controlled by QoS parameters in the PCF", "the SMF started a modification of the PDU session", (notSo "the remaining maximum data rate is higher than the utilized data rate")], ["the PCF controls the data rate of the 5G VN group", "the group has a maximum data rate", "the SMF started a modification of the PDU session", (notSo "the remaining maximum data rate is higher than the utilized data rate")]]⟩]

/-- For such a PCC rule, the PCF may ask the SMF to confirm the allocation of its resources, as 4.2.6.5.5 says, or their release, as 4.2.3.13 and 4.2.4.12 say. When the remaining rate reaches the threshold of the operator, close to zero or zero, it may restrict the traffic of the sessions more, and when the remaining rate is back on the other side of the threshold, it may go back to the former values. When it is not enough, it may reject the creation or the update of the association. (`ratesMayBringStricterPoliciesTable`) -/
abbrev ratesMayBringStricterPolicies : Rule (PolicyDeed "rates may bring stricter policies") where
  sources := [⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled ratesMayBringStricterPoliciesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks the SMF to confirm the allocation or the release of the resources of the PCC rule as 29.512 4.2.6.5.5, 4.2.3.13 and 4.2.4.12 say", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled by QoS parameters in the PCF", true), ("a PCC rule of a flow with a guaranteed bit rate is installed, modified, removed, activated or deactivated", true)], done := true }
  broken := { nfType := "PCF", deed := "rejects the creation or the modification of the policy association", told := [("the PCF controls the data rate of the 5G VN group", true), ("the group has a maximum data rate", true), ("the SMF started a modification of the PDU session", true), ("the remaining maximum data rate is higher than the utilized data rate", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratesMayBringStricterPolicies.watch : Watch ratesMayBringStricterPolicies where read := policyDeeds "rates may bring stricter policies"

/-- A PCF that rejects the creation or the update of a policy association because of a data rate answers 403 with the `cause` of the rate that is at its limit: EXCEEDED_SLICE_DATA_RATE for the slice, whether the rate comes from QoS parameters or from the NWDAF, EXCEEDED_UE_SLICE_DATA_RATE for the UE in the slice, EXCEEDED_GROUP_DATA_RATE for the 5G VN group. -/
abbrev rateRefusalsNameTheirLimit : Rule (PolicySent "rate refusals name their limit") where
  sources := [⟨"29.512", "4.2.6.7"⟩, ⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.8.3"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create, .update] && x.byPcf && failsOnlyFor x ["EXCEEDED_SLICE_DATA_RATE", "EXCEEDED_UE_SLICE_DATA_RATE", "EXCEEDED_GROUP_DATA_RATE"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 403 "{\"cause\":\"EXCEEDED_SLICE_DATA_RATE\"}", told := [("the data rate of the slice would be exceeded", true)] }
  broken := { sent := policyAnswer .update 403 "{\"cause\":\"EXCEEDED_SLICE_DATA_RATE\"}", told := [("the data rate of the group would be exceeded", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateRefusalsNameTheirLimit.watch : Watch rateRefusalsNameTheirLimit where read := policyMessages "rate refusals name their limit"

/-! ## The data rate of a UE in a slice -/

/-- What the PCF does, and when. -/
def rateOfAUeIsFollowedTable : List CommonDuty := [
  ⟨"derives the utilized data rate of the UE from the authorized session AMBR and QoS of all its PDU sessions in the slice", [["the PCF controls the data rate of the UE in the slice"]]⟩,
  ⟨"checks the utilized data rate against the UE-Slice-MBR", [["the PCF controls the data rate of the UE in the slice"]]⟩,
  ⟨"calculates the utilized data rate", [["the PCF controls the data rate of the UE in the slice", "the authorized session AMBR or a PCC rule of a flow with a guaranteed bit rate changes"]]⟩,
  ⟨"adjusts the utilized data rate of the UE for the released session AMBR and PCC rules", [["the PCF controls the data rate of the UE in the slice", "the PDU session ends"]]⟩]

/-- A PCF that follows the data rate of a UE in a slice derives the utilized rate from the authorized session AMBR, the authorized QoS of the flows, or both, in all the sessions of the UE in the slice, and checks it against the UE-Slice-MBR that it sets by the subscribed value of the UDR and the policies of the operator. It calculates the utilized rate, as 4.2.6.8.2 says, when it provides a session AMBR or installs, updates or deletes PCC rules with a guaranteed bit rate, and adjusts it when a session ends. (`rateOfAUeIsFollowedTable`) -/
abbrev rateOfAUeIsFollowed : Rule (PolicyDeed "rate of aue is followed") where
  sources := [⟨"29.512", "4.2.6.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled rateOfAUeIsFollowedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the utilized data rate of the UE from the authorized session AMBR and QoS of all its PDU sessions in the slice", told := [("the PCF controls the data rate of the UE in the slice", true)], done := true }
  broken := { nfType := "PCF", deed := "adjusts the utilized data rate of the UE for the released session AMBR and PCC rules", told := [("the PCF controls the data rate of the UE in the slice", true), ("the PDU session ends", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateOfAUeIsFollowed.watch : Watch rateOfAUeIsFollowed where read := policyDeeds "rate of aue is followed"

/-- What the SMF does, and when. -/
def samePcfServesTheSliceTable : List CommonDuty := [
  ⟨"selects the same PCF instance for all the PDU sessions of the UE in the slice as 29.513 8.3 says", [["the data rate of the UE in the slice is monitored"]]⟩]

/-- To make this possible, the SMF selects the same PCF instance for all the PDU sessions of the UE in the slice, as 29.513 8.3 says. (`samePcfServesTheSliceTable`) -/
abbrev samePcfServesTheSlice : Rule (PolicyDeed "same pcf serves the slice") where
  sources := [⟨"29.512", "4.2.6.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled samePcfServesTheSliceTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "selects the same PCF instance for all the PDU sessions of the UE in the slice as 29.513 8.3 says", told := [("the data rate of the UE in the slice is monitored", true)], done := true }
  broken := { nfType := "SMF", deed := "selects the same PCF instance for all the PDU sessions of the UE in the slice as 29.513 8.3 says", told := [("the data rate of the UE in the slice is monitored", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def samePcfServesTheSlice.watch : Watch samePcfServesTheSlice where read := policyDeeds "same pcf serves the slice"

/-- What the PCF may do, and when. -/
def rateOfAUeMayRestrictItTable : List CommonDuty := [
  ⟨"strengthens the traffic restrictions", [["the PCF controls the data rate of the UE in the slice", "the utilized data rate reached the percentage of the subscribed UE-Slice-MBR"]]⟩,
  ⟨"rejects the creation or the modification of the policy association", [["the PCF controls the data rate of the UE in the slice", "the utilized data rate reached the percentage of the subscribed UE-Slice-MBR"]]⟩,
  ⟨"relaxes the traffic restrictions", [["the PCF controls the data rate of the UE in the slice", "the utilized data rate fell below the percentage of the subscribed UE-Slice-MBR"]]⟩]

/-- When the utilized rate reaches a certain percentage of the subscribed UE-Slice-MBR, the PCF may restrict the traffic of sessions or PCC rules of the UE in the slice more, and may for this reject the creation of a policy association or an update that the SMF started. When the rate falls below this percentage, it may relax the restrictions. (`rateOfAUeMayRestrictItTable`) -/
abbrev rateOfAUeMayRestrictIt : Rule (PolicyDeed "rate of aue may restrict it") where
  sources := [⟨"29.512", "4.2.6.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled rateOfAUeMayRestrictItTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "strengthens the traffic restrictions", told := [("the PCF controls the data rate of the UE in the slice", true), ("the utilized data rate reached the percentage of the subscribed UE-Slice-MBR", true)], done := true }
  broken := { nfType := "PCF", deed := "relaxes the traffic restrictions", told := [("the PCF controls the data rate of the UE in the slice", true), ("the utilized data rate fell below the percentage of the subscribed UE-Slice-MBR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateOfAUeMayRestrictIt.watch : Watch rateOfAUeMayRestrictIt where read := policyDeeds "rate of aue may restrict it"

/-! ## The NWDAF and the groups -/

/-- What the PCF does, and when. -/
def nwdafHelpsWithTheSliceTable : List CommonDuty := [
  ⟨"subscribes at the NWDAF to periodic data volume dispersion statistics of all the UEs of the slice as 29.520 says", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the first PDU session of the slice is being established"]]⟩,
  ⟨"cancels its subscription at the NWDAF for the slice", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the last PDU session of the slice ends"]]⟩,
  ⟨"calculates the utilized data rate of the slice from the statistics of the NWDAF", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the NWDAF reported data volume dispersion statistics"]]⟩,
  ⟨"subscribes at the NWDAF on its own, apart from the other PCFs", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "several PCFs serve the slice"]]⟩]

/-- With the NWDAF, the PCF subscribes, as 29.520 says, to periodic reports of the data volume dispersion statistics of all the UEs of the slice when the first session of the slice is established, and ends this subscription with the last one. It calculates the utilized rate of the slice from these statistics. Each of several PCFs subscribes for itself. (`nwdafHelpsWithTheSliceTable`) -/
abbrev nwdafHelpsWithTheSlice : Rule (PolicyDeed "nwdaf helps with the slice") where
  sources := [⟨"29.512", "4.2.6.8.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled nwdafHelpsWithTheSliceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "subscribes at the NWDAF to periodic data volume dispersion statistics of all the UEs of the slice as 29.520 says", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled with the analytics of the NWDAF", true), ("the first PDU session of the slice is being established", true)], done := true }
  broken := { nfType := "PCF", deed := "subscribes at the NWDAF on its own, apart from the other PCFs", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled with the analytics of the NWDAF", true), ("several PCFs serve the slice", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafHelpsWithTheSlice.watch : Watch nwdafHelpsWithTheSlice where read := policyDeeds "nwdaf helps with the slice"

/-- What the PCF may do, and when. -/
def nwdafMayRestrictTheSliceTable : List CommonDuty := [
  ⟨"strengthens the traffic restrictions", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the utilized data rate of the slice is close to or above its maximum in the same direction"]]⟩,
  ⟨"rejects the creation or the modification of the policy association", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the utilized data rate of the slice is close to or above its maximum in the same direction", "the request needs a higher utilized data rate"]]⟩,
  ⟨"refrains from sending PCC rules that need a higher utilized data rate", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the utilized data rate of the slice is close to or above its maximum in the same direction"]]⟩,
  ⟨"relaxes the traffic restrictions", [["the PCF controls the data rate of the slice", "the data rate is controlled with the analytics of the NWDAF", "the utilized data rate of the slice is below its maximum in the same direction"]]⟩]

/-- When the utilized rate of the slice comes close to `mbrUl` or `mbrDl` of the slice policy data in its direction, or exceeds it, the PCF may by the policy of the operator restrict the traffic more: reject the creation or the update of policy associations that need a higher rate, or send no new or updated PCC rules that need one. When the rate falls below the limit, it may relax the restrictions. (`nwdafMayRestrictTheSliceTable`) -/
abbrev nwdafMayRestrictTheSlice : Rule (PolicyDeed "nwdaf may restrict the slice") where
  sources := [⟨"29.512", "4.2.6.8.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled nwdafMayRestrictTheSliceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "strengthens the traffic restrictions", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled with the analytics of the NWDAF", true), ("the utilized data rate of the slice is close to or above its maximum in the same direction", true)], done := true }
  broken := { nfType := "PCF", deed := "relaxes the traffic restrictions", told := [("the PCF controls the data rate of the slice", true), ("the data rate is controlled with the analytics of the NWDAF", true), ("the utilized data rate of the slice is below its maximum in the same direction", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwdafMayRestrictTheSlice.watch : Watch nwdafMayRestrictTheSlice where read := policyDeeds "nwdaf may restrict the slice"

/-- What the UDR does, and when. -/
def sliceRemainderIsInTheUdrTable : List CommonDuty := [
  ⟨"maintains the remaining maximum data rate of the slice", [["the data rate of the slice is controlled by QoS parameters in the PCF"]]⟩,
  ⟨"maintains the remaining maximum data rate of the 5G VN group", [["the data rate of the 5G VN group is controlled by QoS parameters in the PCF"]]⟩]

/-- When the NWDAF is not used and the PCF controls the data rate of the slice by QoS parameters, the UDR keeps the remaining maximum data rate of each slice, and for 5G VN groups that of each group, as 29.519 says. (`sliceRemainderIsInTheUdrTable`) -/
abbrev sliceRemainderIsInTheUdr : Rule (PolicyDeed "slice remainder is in the udr") where
  sources := [⟨"29.512", "4.2.6.8.2"⟩, ⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["UDR"]
  applies x := x.isNf ["UDR"] && x.isCalled sliceRemainderIsInTheUdrTable
  demands x := x.done
  respected := { nfType := "UDR", deed := "maintains the remaining maximum data rate of the slice", told := [("the data rate of the slice is controlled by QoS parameters in the PCF", true)], done := true }
  broken := { nfType := "UDR", deed := "maintains the remaining maximum data rate of the 5G VN group", told := [("the data rate of the 5G VN group is controlled by QoS parameters in the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceRemainderIsInTheUdr.watch : Watch sliceRemainderIsInTheUdr where read := policyDeeds "slice remainder is in the udr"

/-- What the PCF does, and when. -/
def groupRatesHaveTheirSourceTable : List CommonDuty := [
  ⟨"receives the maximum data rate of the group from the subscription data of the UDR", [["the PCF controls the data rate of the 5G VN group", "the AF provisioned the maximum data rate of the group"]]⟩,
  ⟨"updates the maximum data rate of the group in the policy data of the UDR as 29.519 says", [["the PCF controls the data rate of the 5G VN group", "the maximum data rates in the subscription data and in the policy data of the group differ"]]⟩,
  ⟨"adjusts the remaining maximum data rate of the group in the UDR", [["the PCF controls the data rate of the 5G VN group", "the maximum data rates in the subscription data and in the policy data of the group differ"]]⟩,
  ⟨"calculates the utilized data rate over the PDU sessions of the group", [["the PCF controls the data rate of the 5G VN group"]]⟩]

/-- The maximum data rate of a 5G VN group comes from the subscription data of the group, which an AF provided, from the policy data of the operator, or from both. When an AF provided it, the PCF takes it from the subscription data in the UDR, or learns it from a notification of the UDR to which it subscribed. When the values of the two differ, the PCF updates the policy data in the UDR, and adjusts the remaining rate of the group. It calculates the utilized rate over the sessions of the group. (`groupRatesHaveTheirSourceTable`) -/
abbrev groupRatesHaveTheirSource : Rule (PolicyDeed "group rates have their source") where
  sources := [⟨"29.512", "4.2.6.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled groupRatesHaveTheirSourceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "receives the maximum data rate of the group from the subscription data of the UDR", told := [("the PCF controls the data rate of the 5G VN group", true), ("the AF provisioned the maximum data rate of the group", true)], done := true }
  broken := { nfType := "PCF", deed := "calculates the utilized data rate over the PDU sessions of the group", told := [("the PCF controls the data rate of the 5G VN group", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupRatesHaveTheirSource.watch : Watch groupRatesHaveTheirSource where read := policyDeeds "group rates have their source"

/-- What the PCF may do, and when. -/
def groupRatesMayComeInTwoWaysTable : List CommonDuty := [
  ⟨"retrieves the maximum data rate of the group from the subscription data of the UDR", [["the PCF controls the data rate of the 5G VN group", "the AF provisioned the maximum data rate of the group"]]⟩,
  ⟨"learns the maximum data rate of the group from a notification of the UDR", [["the PCF controls the data rate of the 5G VN group", "the AF provisioned the maximum data rate of the group"]]⟩]

/-- The PCF may take the maximum data rate of the group from the subscription data of the UDR by a retrieval, or from a notification of a change to which it subscribed. (`groupRatesMayComeInTwoWaysTable`) -/
abbrev groupRatesMayComeInTwoWays : Rule (PolicyDeed "group rates may come in two ways") where
  sources := [⟨"29.512", "4.2.6.9.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled groupRatesMayComeInTwoWaysTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "retrieves the maximum data rate of the group from the subscription data of the UDR", told := [("the PCF controls the data rate of the 5G VN group", true), ("the AF provisioned the maximum data rate of the group", true)], done := true }
  broken := { nfType := "PCF", deed := "learns the maximum data rate of the group from a notification of the UDR", told := [("the PCF controls the data rate of the 5G VN group", true), ("the AF provisioned the maximum data rate of the group", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupRatesMayComeInTwoWays.watch : Watch groupRatesMayComeInTwoWays where read := policyDeeds "group rates may come in two ways"

end FiveG.SmPolicy
