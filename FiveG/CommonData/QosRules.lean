import FiveG.CommonData.Readings

/-! The structured types about QoS (29.571 5.5.4), operator determined barring, charging, time synchronization and ambient IoT (5.7, 5.8, 5.10, 5.12). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the types about QoS is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`qosTypes`). An object may have more attributes than these. -/
abbrev qosObjectsHaveTheirAttributes : Rule (CommonValue "qos objects have their attributes") where
  sources := [⟨"29.571", "5.5.4.1"⟩, ⟨"29.571", "5.5.4.2"⟩, ⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.4"⟩, ⟨"29.571", "5.5.4.9"⟩, ⟨"29.571", "5.5.4.11"⟩, ⟨"29.571", "5.5.4.12"⟩, ⟨"29.571", "5.5.4.13"⟩,
    ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.15"⟩, ⟨"29.571", "5.5.4.16"⟩, ⟨"29.571", "5.5.4.17"⟩, ⟨"29.571", "5.5.4.18"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes
  demands x := fitsType x.type x.value
  respected := { type := "Arp", value := readJson "{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}" }
  broken := { type := "Arp", value := readJson "{\"priorityLevel\":8}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosObjectsHaveTheirAttributes.watch : Watch qosObjectsHaveTheirAttributes where read := commonValues "qos objects have their attributes"

/-- Every object of the types about barring, charging, time and ambient IoT is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`serviceTypes`). An object may have more attributes than these. -/
abbrev chargingAndClockObjectsHaveTheirAttributes : Rule (CommonValue "charging and clock objects have their attributes") where
  sources := [⟨"29.571", "5.7.4.1"⟩, ⟨"29.571", "5.8.4.1"⟩, ⟨"29.571", "5.8.4.2"⟩, ⟨"29.571", "5.8.4.3"⟩, ⟨"29.571", "5.8.4.4"⟩, ⟨"29.571", "5.10.4.1"⟩, ⟨"29.571", "5.10.4.1A"⟩, ⟨"29.571", "5.10.4.2"⟩,
    ⟨"29.571", "5.10.4.2A"⟩, ⟨"29.571", "5.12.4.1"⟩, ⟨"29.571", "5.12.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf serviceTypes
  demands x := fitsType x.type x.value
  respected := { type := "ClockQuality", value := readJson "{\"clockAccuracyIndex\":\"2F\",\"clockAccuracyValue\":40}" }
  broken := { type := "ClockQuality", value := readJson "{\"clockAccuracyValue\":0}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingAndClockObjectsHaveTheirAttributes.watch : Watch chargingAndClockObjectsHaveTheirAttributes where read := commonValues "charging and clock objects have their attributes"

/-- In the types about QoS, a conditional attribute is there in each case where its row calls for it (`needed` in `qosTypes`). -/
abbrev usableHeaderExtensionIsDescribed : Rule (CommonValue "usable header extension is described") where
  sources := [⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.14"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "ProtocolDescription", value := readJson "{\"transportProto\":\"RTP\",\"rtpHeaderExtInfo\":{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}}", told := [("RTP or SRTP is used", true), ("the packets with the payload have an RTP header extension that serves to mark PDU Sets or data bursts, or to ask for expedited transfer", true)] }
  broken := { type := "ProtocolDescription", value := readJson "{\"transportProto\":\"RTP\"}", told := [("RTP or SRTP is used", true), ("the packets with the payload have an RTP header extension that serves to mark PDU Sets or data bursts, or to ask for expedited transfer", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usableHeaderExtensionIsDescribed.watch : Watch usableHeaderExtensionIsDescribed where read := commonValues "usable header extension is described"

/-- In the types about QoS, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `qosTypes`). -/
abbrev qosAttributesStayInTheirCase : Rule (CommonValue "qos attributes stay in their case") where
  sources := [⟨"29.571", "5.5.4.4"⟩, ⟨"29.571", "5.5.4.12"⟩, ⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.13A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "NonDynamic5Qi", value := readJson "{\"priorityLevel\":9}", told := [("the QoS flow is GBR and not delay critical", false), ("the QoS flow is delay critical GBR", false)] }
  broken := { type := "NonDynamic5Qi", value := readJson "{\"averWindow\":1000}", told := [("the QoS flow is GBR and not delay critical", false), ("the QoS flow is delay critical GBR", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosAttributesStayInTheirCase.watch : Watch qosAttributesStayInTheirCase where read := commonValues "qos attributes stay in their case"

/-- In the types about QoS, an attribute with a case of its own may be given in this case (`offered` in `qosTypes`). -/
abbrev qosAttributesMayBeGivenInTheirCase : Rule (CommonValue "qos attributes may be given in their case") where
  sources := [⟨"29.571", "5.5.4.4"⟩, ⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.13A"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "NonDynamic5Qi", value := readJson "{\"averWindow\":1000}", told := [("the QoS flow is GBR and not delay critical", true), ("the QoS flow is delay critical GBR", false)] }
  broken := { type := "NonDynamic5Qi", value := readJson "{\"priorityLevel\":9}", told := [("the QoS flow is GBR and not delay critical", true), ("the QoS flow is delay critical GBR", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosAttributesMayBeGivenInTheirCase.watch : Watch qosAttributesMayBeGivenInTheirCase where read := commonValues "qos attributes may be given in their case"

/-- In the types about QoS, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalQosAttributesMayBeGiven : Rule (CommonValue "optional qos attributes may be given") where
  sources := [⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.4"⟩, ⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.15"⟩, ⟨"29.571", "5.5.4.16"⟩,
    ⟨"29.571", "5.5.4.17"⟩, ⟨"29.571", "5.5.4.18"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "NonDynamic5Qi", value := readJson "{\"priorityLevel\":9}" }
  broken := { type := "NonDynamic5Qi", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalQosAttributesMayBeGiven.watch : Watch optionalQosAttributesMayBeGiven where read := commonValues "optional qos attributes may be given"

/-- In the types about barring, charging, time and ambient IoT, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalChargingAndClockAttributesMayBeGiven : Rule (CommonValue "optional charging and clock attributes may be given") where
  sources := [⟨"29.571", "5.7.4.1"⟩, ⟨"29.571", "5.8.4.3"⟩, ⟨"29.571", "5.10.4.1"⟩, ⟨"29.571", "5.10.4.1A"⟩, ⟨"29.571", "5.10.4.2"⟩, ⟨"29.571", "5.10.4.2A"⟩, ⟨"29.571", "5.12.4.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf serviceTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "OdbData", value := readJson "{\"roamingOdb\":\"OUTSIDE_HOME_PLMN\"}" }
  broken := { type := "OdbData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalChargingAndClockAttributesMayBeGiven.watch : Watch optionalChargingAndClockAttributesMayBeGiven where read := commonValues "optional charging and clock attributes may be given"

/-- In the types about QoS, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, one with another, or one according to the value of another (the bonds of `qosTypes`). -/
abbrev qosAttributesAgree : Rule (CommonValue "qos attributes agree") where
  sources := [⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.11"⟩, ⟨"29.571", "5.5.4.12"⟩, ⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.15"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "Dynamic5Qi", value := readJson "{\"resourceType\":\"NON_CRITICAL_GBR\",\"priorityLevel\":20,\"packetDelayBudget\":100,\"packetErrRate\":\"1E-2\",\"averWindow\":2000}" }
  broken := { type := "Dynamic5Qi", value := readJson "{\"resourceType\":\"CRITICAL_GBR\",\"priorityLevel\":20,\"packetDelayBudget\":100,\"packetErrRate\":\"1E-2\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosAttributesAgree.watch : Watch qosAttributesAgree where read := commonValues "qos attributes agree"

/-- In the types about QoS, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `qosTypes`). -/
abbrev qosAttributesSayWhatIsKnown : Rule (CommonValue "qos attributes say what is known") where
  sources := [⟨"29.571", "5.5.4.1"⟩, ⟨"29.571", "5.5.4.2"⟩, ⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.4"⟩, ⟨"29.571", "5.5.4.9"⟩, ⟨"29.571", "5.5.4.11"⟩, ⟨"29.571", "5.5.4.12"⟩, ⟨"29.571", "5.5.4.13"⟩,
    ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.15"⟩, ⟨"29.571", "5.5.4.16"⟩, ⟨"29.571", "5.5.4.17"⟩, ⟨"29.571", "5.5.4.18"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf qosTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}", known := [("identifier of the extension", "3")] }
  broken := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":4}", known := [("identifier of the extension", "3")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosAttributesSayWhatIsKnown.watch : Watch qosAttributesSayWhatIsKnown where read := commonValues "qos attributes say what is known"

/-- In the types about barring, charging, time and ambient IoT, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `serviceTypes`). -/
abbrev chargingAndClockAttributesSayWhatIsKnown : Rule (CommonValue "charging and clock attributes say what is known") where
  sources := [⟨"29.571", "5.7.4.1"⟩, ⟨"29.571", "5.8.4.1"⟩, ⟨"29.571", "5.8.4.2"⟩, ⟨"29.571", "5.8.4.3"⟩, ⟨"29.571", "5.8.4.4"⟩, ⟨"29.571", "5.10.4.1"⟩, ⟨"29.571", "5.10.4.1A"⟩, ⟨"29.571", "5.10.4.2"⟩,
    ⟨"29.571", "5.10.4.2A"⟩, ⟨"29.571", "5.12.4.1"⟩, ⟨"29.571", "5.12.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf serviceTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "VolumeTimedReport", value := readJson "{\"startTimeStamp\":\"2027-01-01T10:00:00Z\",\"endTimeStamp\":\"2027-01-01T11:00:00Z\",\"downlinkVolume\":5000,\"uplinkVolume\":70}", known := [("octets downlink", "5000")] }
  broken := { type := "VolumeTimedReport", value := readJson "{\"startTimeStamp\":\"2027-01-01T10:00:00Z\",\"endTimeStamp\":\"2027-01-01T11:00:00Z\",\"downlinkVolume\":5,\"uplinkVolume\":70}", known := [("octets downlink", "5000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingAndClockAttributesSayWhatIsKnown.watch : Watch chargingAndClockAttributesSayWhatIsKnown where read := commonValues "charging and clock attributes say what is known"

/-- Of two priority levels, the lower number is the higher priority: 1 is the highest, 15 the lowest for an ARP and 127 for a 5QI. `field`: the priority beside the other level, given in `beside`; `result`: higher, lower or the same. -/
abbrev lowerLevelIsAHigherPriority : Rule (CommonConclusion "lower level is a higher priority") where
  sources := [⟨"29.571", "5.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["ArpPriorityLevel", "5QiPriorityLevel"].contains x.type && x.field == "priority beside the other level" && !(givenFor x.beside "other level").isEmpty
  demands x := (givenFor x.beside "other level").all fun o => let a := numberOf (textIn x.value ""); let b := numberOf o; x.result = if a < b then "higher" else if b < a then "lower" else "the same"
  respected := { type := "ArpPriorityLevel", value := readJson "2", field := "priority beside the other level", beside := [("other level", "14")], result := "higher" }
  broken := { type := "ArpPriorityLevel", value := readJson "2", field := "priority beside the other level", beside := [("other level", "14")], result := "lower" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLevelIsAHigherPriority.watch : Watch lowerLevelIsAHigherPriority where read := commonConclusions "lower level is a higher priority"

/-- Unless the API says otherwise, a maximum data burst volume up to 4095 bytes stands in `maxDataBurstVol`, and `extMaxDataBurstVol` is left out. Above it, `maxDataBurstVol` is 4095, and `extMaxDataBurstVol` has the volume if the sender supports its type. `known`: the volume to send. -/
abbrev burstVolumeGoesInTwoAttributes : Rule (CommonValue "burst volume goes in two attributes") where
  sources := [⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["Dynamic5Qi", "NonDynamic5Qi"].contains x.type && x.told.contains ("the API says otherwise", false) && !(x.knows "burst volume to send, in bytes").isEmpty
  demands x := (x.knows "burst volume to send, in bytes").all fun v => if numberOf v ≤ 4095 then x.text "maxDataBurstVol" == v && !x.value.has "extMaxDataBurstVol" else x.text "maxDataBurstVol" == "4095" && (!x.holds ["the sender supports ExtMaxDataBurstVol"] || x.text "extMaxDataBurstVol" == v)
  respected := { type := "NonDynamic5Qi", value := readJson "{\"maxDataBurstVol\":4095,\"extMaxDataBurstVol\":9000}", told := [("the API says otherwise", false), ("the sender supports ExtMaxDataBurstVol", true)], known := [("burst volume to send, in bytes", "9000")] }
  broken := { type := "NonDynamic5Qi", value := readJson "{\"extMaxDataBurstVol\":9000}", told := [("the API says otherwise", false), ("the sender supports ExtMaxDataBurstVol", true)], known := [("burst volume to send, in bytes", "9000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstVolumeGoesInTwoAttributes.watch : Watch burstVolumeGoesInTwoAttributes where read := commonValues "burst volume goes in two attributes"

/-- A quantity that two attributes of an object give: the one for every receiver, the one for those that support its type, and the types that have both. -/
def twiceGiven : List (String × String × String × List String) := [("burst volume", "maxDataBurstVol", "extMaxDataBurstVol", ["Dynamic5Qi", "NonDynamic5Qi"]), ("delay budget", "packetDelayBudget", "extPacketDelBudget", ["Dynamic5Qi"])]

/-- Unless the API says otherwise, a receiver of both attributes for the burst volume, or of both for the delay budget, uses the extended one if it supports its type, and the other one if it does not (`twiceGiven`). `field`: the quantity; `beside`: whether the receiver supports the extended type, and whether the API says otherwise; `result`: the attribute whose value it uses. -/
abbrev extendedValueIsUsedByWhoSupportsIt : Rule (CommonConclusion "extended value is used by who supports it") where
  sources := [⟨"29.571", "5.5.4.3"⟩, ⟨"29.571", "5.5.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := twiceGiven.any fun (q, a, b, l) => q == x.field && l.contains x.type && x.value.has a && x.value.has b && x.beside.contains ("the API says otherwise", "false") && !(givenFor x.beside "extended type supported").isEmpty
  demands x := twiceGiven.all fun (q, a, b, _) => q != x.field || (givenFor x.beside "extended type supported").all fun s => x.result = if s = "true" then b else a
  respected := { type := "NonDynamic5Qi", value := readJson "{\"maxDataBurstVol\":4095,\"extMaxDataBurstVol\":9000}", field := "burst volume", beside := [("the API says otherwise", "false"), ("extended type supported", "false")], result := "maxDataBurstVol" }
  broken := { type := "NonDynamic5Qi", value := readJson "{\"maxDataBurstVol\":4095,\"extMaxDataBurstVol\":9000}", field := "burst volume", beside := [("the API says otherwise", "false"), ("extended type supported", "true")], result := "maxDataBurstVol" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedValueIsUsedByWhoSupportsIt.watch : Watch extendedValueIsUsedByWhoSupportsIt where read := commonConclusions "extended value is used by who supports it"

/-- A priority level, an averaging window or a burst volume given with a standardized or preconfigured 5QI takes the place of the value that this 5QI has otherwise. When both burst volumes are there, the choice between them is another rule. `field`: the attribute; `beside`: the usual value; `result`: the value that the receiver uses. -/
abbrev givenValueReplacesTheUsualOne : Rule (CommonConclusion "given value replaces the usual one") where
  sources := [⟨"29.571", "5.5.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NonDynamic5Qi" && ["priorityLevel", "averWindow", "maxDataBurstVol", "extMaxDataBurstVol"].contains x.field && x.value.has x.field && !(givenFor x.beside "usual value").isEmpty && !(["maxDataBurstVol", "extMaxDataBurstVol"].contains x.field && x.value.has "maxDataBurstVol" && x.value.has "extMaxDataBurstVol")
  demands x := x.result = textIn x.value x.field
  respected := { type := "NonDynamic5Qi", value := readJson "{\"priorityLevel\":9}", field := "priorityLevel", beside := [("usual value", "20")], result := "9" }
  broken := { type := "NonDynamic5Qi", value := readJson "{\"priorityLevel\":9}", field := "priorityLevel", beside := [("usual value", "20")], result := "20" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givenValueReplacesTheUsualOne.watch : Watch givenValueReplacesTheUsualOne where read := commonConclusions "given value replaces the usual one"

/-- When the description of a dynamic 5QI for a GBR flow, delay critical or not, leaves the averaging window out, the receiver takes 2000 milliseconds. -/
abbrev averagingWindowIsTwoSecondsByDefault : Rule (CommonConclusion "averaging window is two seconds by default") where
  sources := [⟨"29.571", "5.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "Dynamic5Qi" && x.field == "averWindow" && ["NON_CRITICAL_GBR", "CRITICAL_GBR"].contains (textIn x.value "resourceType") && !x.value.has "averWindow"
  demands x := x.result = "2000"
  respected := { type := "Dynamic5Qi", value := readJson "{\"resourceType\":\"NON_CRITICAL_GBR\",\"priorityLevel\":20,\"packetDelayBudget\":100,\"packetErrRate\":\"1E-2\"}", field := "averWindow", result := "2000" }
  broken := { type := "Dynamic5Qi", value := readJson "{\"resourceType\":\"NON_CRITICAL_GBR\",\"priorityLevel\":20,\"packetDelayBudget\":100,\"packetErrRate\":\"1E-2\"}", field := "averWindow", result := "4095" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowIsTwoSecondsByDefault.watch : Watch averagingWindowIsTwoSecondsByDefault where read := commonConclusions "averaging window is two seconds by default"

def takesResources : String := "takes the resources of another QoS flow for a request"
def passesMetadata : String := "passes the metadata to the UPF without reading or changing them"
def readsOnlyListedPayloads : String := "parses, among the RTP packets of the media flow, only those with a payload type of the list"
def readsEveryPacket : String := "parses every RTP packet of the media flow to find the PDU Sets"
def noPayloadType : String := "rtpPayloadInfoList is absent, or has no payload type"
/-- What a node does not do, by what an ARP says. -/
def preemptionLimits : List CommonDuty := [⟨takesResources, [["the request has NOT_PREEMPT"], ["the other flow has NOT_PREEMPTABLE"]]⟩]
def preemptionOptions : List CommonDuty := [⟨takesResources, [["the request has MAY_PREEMPT", "the other flow has PREEMPTABLE", "the other flow has a lower priority"]]⟩]
def metadataDuties : List CommonDuty := [⟨passesMetadata, [["the node has metadata for the service functions of N6"]]⟩, ⟨"gives the metadata to the service functions of N6", [["the node is the UPF", "it received metadata"]]⟩]
/-- How the UPF finds the PDU Sets when no payload type is given. -/
def payloadDuties : List CommonDuty := [⟨readsEveryPacket, [[noPayloadType]]⟩, ⟨"takes the PDU Set information of a packet from its RTP header extension", [[noPayloadType, "the packet has the RTP header extension"]]⟩,
  ⟨"takes the PDU Set information of a packet from its payload format", [[noPayloadType, "the packet has no RTP header extension"]]⟩]

/-- A request with NOT_PREEMPT takes no resources of another QoS flow, and a flow with NOT_PREEMPTABLE does not lose its own to another request (`preemptionLimits`). -/
abbrev arpProtectsOtherFlows : Rule (DataDeed "arp protects other flows") where
  sources := [⟨"29.571", "5.5.3.1"⟩, ⟨"29.571", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "UPF", "NG-RAN node"]
  applies x := isCalledFor preemptionLimits x
  demands x := x.done = false
  respected := { deed := "takes the resources of another QoS flow for a request", told := [("the request has NOT_PREEMPT", true)], done := false }
  broken := { deed := "takes the resources of another QoS flow for a request", told := [("the request has NOT_PREEMPT", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arpProtectsOtherFlows.watch : Watch arpProtectsOtherFlows where read := commonDeeds "arp protects other flows"

/-- A request with MAY_PREEMPT may take the resources of a flow of lower priority that has PREEMPTABLE (`preemptionOptions`). -/
abbrev preemptionMayTakePlace : Rule (DataDeed "preemption may take place") where
  sources := [⟨"29.571", "5.5.3.1"⟩, ⟨"29.571", "5.5.3.2"⟩, ⟨"29.571", "5.5.4.1"⟩]
  strength := .may
  actors := ["SMF", "UPF", "NG-RAN node"]
  applies x := isCalledFor preemptionOptions x
  demands x := x.done = true
  respected := { deed := "takes the resources of another QoS flow for a request", told := [("the request has MAY_PREEMPT", true), ("the other flow has PREEMPTABLE", true), ("the other flow has a lower priority", true)], done := true }
  broken := { deed := "takes the resources of another QoS flow for a request", told := [("the request has MAY_PREEMPT", true), ("the other flow has PREEMPTABLE", true), ("the other flow has a lower priority", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preemptionMayTakePlace.watch : Watch preemptionMayTakePlace where read := commonDeeds "preemption may take place"

/-- Metadata go to the UPF as they are, and the UPF gives them to the service functions in the LAN of N6 (`metadataDuties`). -/
abbrev metadataReachTheServiceFunctions : Rule (DataDeed "metadata reach the service functions") where
  sources := [⟨"29.571", "5.5.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := isCalledFor metadataDuties x
  demands x := x.done = true
  respected := { deed := "gives the metadata to the service functions of N6", told := [("the node is the UPF", true), ("it received metadata", true)], done := true }
  broken := { deed := "gives the metadata to the service functions of N6", told := [("the node is the UPF", true), ("it received metadata", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metadataReachTheServiceFunctions.watch : Watch metadataReachTheServiceFunctions where read := commonDeeds "metadata reach the service functions"

/-- When the nullable PDU Set QoS parameters give these parameters for the first time, they have the handling information, or both the delay budget and the error rate, or all of them. -/
abbrev firstPduSetParametersAreComplete : Rule (CommonValue "first pdu set parameters are complete") where
  sources := [⟨"29.571", "5.5.4.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PduSetQosParaRm non-null" && x.holds ["the parameters are provisioned for the first time"]
  demands x := let given := fun n => x.value.has n && x.text n != "null"; given "pduSetHandlingInfo" || (given "pduSetDelayBudget" && given "pduSetErrRate")
  respected := { type := "PduSetQosParaRm non-null", value := readJson "{\"pduSetDelayBudget\":1000,\"pduSetErrRate\":\"1E-4\"}", told := [("the parameters are provisioned for the first time", true)] }
  broken := { type := "PduSetQosParaRm non-null", value := readJson "{\"pduSetErrRate\":\"1E-4\"}", told := [("the parameters are provisioned for the first time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstPduSetParametersAreComplete.watch : Watch firstPduSetParametersAreComplete where read := commonValues "first pdu set parameters are complete"

/-- Whether an RTP header extension has the long format and whether it gives the size and the number of PDUs of a PDU Set: the sender gives the value that means what it wants to say, or leaves the attribute out where its absence means it (`extensionMeanings`). -/
abbrev headerExtensionFlagsSayWhatIsMeant : Rule (CommonValue "header extension flags say what is meant") where
  sources := [⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (extensionMeanings) x).isEmpty
  demands x := saysWhatIsMeant (extensionMeanings) x
  respected := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3,\"longFormat\":true}", known := [("meaning of longFormat", "two-byte format")] }
  broken := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}", known := [("meaning of longFormat", "two-byte format")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerExtensionFlagsSayWhatIsMeant.watch : Watch headerExtensionFlagsSayWhatIsMeant where read := commonValues "header extension flags say what is meant"

/-- Whether an RTP header extension has the long format and whether it gives the size and the number of PDUs of a PDU Set: the receiver takes the value, or the absence of the attribute, for what it means (`extensionMeanings`). -/
abbrev headerExtensionFlagsAreUnderstood : Rule (CommonConclusion "header extension flags are understood") where
  sources := [⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (extensionMeanings) x).isEmpty
  demands x := (readRows (extensionMeanings) x).all fun m => m.says = x.result
  respected := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}", field := "longFormat", result := "not known" }
  broken := { type := "RtpHeaderExtInfo", value := readJson "{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}", field := "longFormat", result := "one-byte format" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerExtensionFlagsAreUnderstood.watch : Watch headerExtensionFlagsAreUnderstood where read := commonConclusions "header extension flags are understood"

/-- When the description of a media flow lists payload types, the UPF may leave the RTP packets with another payload type unparsed. -/
abbrev upfMayReadOnlyTheListedPayloads : Rule (DataDeed "upf may read only the listed payloads") where
  sources := [⟨"29.571", "5.5.4.13"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.deed = readsOnlyListedPayloads ∧ allHold x.told ["rtpPayloadInfoList has a payload type"] = true
  demands x := x.done = true
  respected := { deed := "parses, among the RTP packets of the media flow, only those with a payload type of the list", told := [("rtpPayloadInfoList has a payload type", true)], done := true }
  broken := { deed := "parses, among the RTP packets of the media flow, only those with a payload type of the list", told := [("rtpPayloadInfoList has a payload type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayReadOnlyTheListedPayloads.watch : Watch upfMayReadOnlyTheListedPayloads where read := commonDeeds "upf may read only the listed payloads"

/-- When the description of a media flow gives no payload type, the UPF should parse all its RTP packets, and take the PDU Set information from the header extension of a packet that has one, and from the payload format otherwise (`payloadDuties`). -/
abbrev upfShouldReadEveryPacketWithoutAList : Rule (DataDeed "upf should read every packet without a list") where
  sources := [⟨"29.571", "5.5.4.13"⟩]
  strength := .should
  actors := ["UPF"]
  applies x := isCalledFor payloadDuties x
  demands x := x.done = true
  respected := { deed := "parses every RTP packet of the media flow to find the PDU Sets", told := [("rtpPayloadInfoList is absent, or has no payload type", true)], done := true }
  broken := { deed := "parses every RTP packet of the media flow to find the PDU Sets", told := [("rtpPayloadInfoList is absent, or has no payload type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfShouldReadEveryPacketWithoutAList.watch : Watch upfShouldReadEveryPacketWithoutAList where read := commonDeeds "upf should read every packet without a list"

/-- In this release the list of payloads of a protocol description has one element. -/
abbrev oneDescriptionOfPayloads : Rule (CommonValue "one description of payloads") where
  sources := [⟨"29.571", "5.5.4.13"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ProtocolDescription" ∧ x.value.has "rtpPayloadInfoList" = true
  demands x := (x.value.values "rtpPayloadInfoList").all fun l => l.items.length == 1
  respected := { type := "ProtocolDescription", value := readJson "{\"rtpPayloadInfoList\":[{\"rtpPayloadFormat\":\"H265\",\"rtpPayloadTypeList\":[96,97]}]}" }
  broken := { type := "ProtocolDescription", value := readJson "{\"rtpPayloadInfoList\":[{\"rtpPayloadTypeList\":[96]},{\"rtpPayloadTypeList\":[97]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneDescriptionOfPayloads.watch : Watch oneDescriptionOfPayloads where read := commonValues "one description of payloads"

/-- A protocol description, or the description of an RTP header extension, may have attributes of a vendor or of an operator, with the names that 29.500 gives to them. -/
abbrev vendorsMayAddToProtocolDescriptions : Rule (CommonValue "vendors may add to protocol descriptions") where
  sources := [⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.14"⟩, ⟨"29.571", "5.5.4.14A"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["ProtocolDescription", "RtpHeaderExtInfo", "RtpHeaderExtInfoRm non-null"].contains x.type
  demands x := (membersOf x.value).any fun n => (after "vendorSpecific-" n).any (charsIn Char.isDigit 6 6)
  respected := { type := "ProtocolDescription", value := readJson "{\"transportProto\":\"RTP\",\"vendorSpecific-010415\":{\"a\":1}}" }
  broken := { type := "ProtocolDescription", value := readJson "{\"transportProto\":\"RTP\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorsMayAddToProtocolDescriptions.watch : Watch vendorsMayAddToProtocolDescriptions where read := commonValues "vendors may add to protocol descriptions"

/-- When a protocol description has several RTP header extensions and one of them marks PDU Sets or the end of data bursts, this one should be in `rtpHeaderExtInfo` and not only among the additional ones, which an older receiver may not know. -/
abbrev pduSetMarkingShouldComeFirst : Rule (CommonValue "pdu set marking should come first") where
  sources := [⟨"29.571", "5.5.4.13"⟩, ⟨"29.571", "5.5.4.13A"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["ProtocolDescription", "ProtocolDescriptionRm non-null"].contains x.type && x.value.has "rtpHeaderExtInfo" && (placesIn ["addRtpHeaderExtInfo", "*", "rtpHeaderExtType"] x.value ++ placesIn ["rtpHeaderExtInfo", "rtpHeaderExtType"] x.value).any fun t => plainText t == "PDU_SET_MARKING" && !(placesIn ["addRtpHeaderExtInfo", "*"] x.value).isEmpty
  demands x := textBehind ["rtpHeaderExtInfo", "rtpHeaderExtType"] x.value = "PDU_SET_MARKING"
  respected := { type := "ProtocolDescription", value := readJson "{\"rtpHeaderExtInfo\":{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3},\"addRtpHeaderExtInfo\":[{\"rtpHeaderExtType\":\"DYN_CHANGING_TRAFFIC_CHAR\",\"rtpHeaderExtId\":9}]}" }
  broken := { type := "ProtocolDescription", value := readJson "{\"rtpHeaderExtInfo\":{\"rtpHeaderExtType\":\"DYN_CHANGING_TRAFFIC_CHAR\",\"rtpHeaderExtId\":9},\"addRtpHeaderExtInfo\":[{\"rtpHeaderExtType\":\"PDU_SET_MARKING\",\"rtpHeaderExtId\":3}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetMarkingShouldComeFirst.watch : Watch pduSetMarkingShouldComeFirst where read := commonValues "pdu set marking should come first"

/-- When a payload format is given, the payload types listed with it are payload types of this format in the media flow. `known`: these payload types, as a JSON array. -/
abbrev payloadTypesAreThoseOfTheFormat : Rule (CommonValue "payload types are those of the format") where
  sources := [⟨"29.571", "5.5.4.15"⟩, ⟨"29.571", "5.5.4.16"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["RtpPayloadInfo", "RtpPayloadInfoRm non-null"].contains x.type && x.value.has "rtpPayloadFormat" && x.text "rtpPayloadFormat" != "null" && !(x.knows ("payload types of " ++ x.text "rtpPayloadFormat")).isEmpty
  demands x := (x.knows ("payload types of " ++ x.text "rtpPayloadFormat")).all fun k => (x.value.values "rtpPayloadTypeList").all fun l => (textsIn l).all (textsIn (readJson k)).contains
  respected := { type := "RtpPayloadInfo", value := readJson "{\"rtpPayloadFormat\":\"H265\",\"rtpPayloadTypeList\":[96,97]}", known := [("payload types of H265", "[96,97,98]")] }
  broken := { type := "RtpPayloadInfo", value := readJson "{\"rtpPayloadFormat\":\"H265\",\"rtpPayloadTypeList\":[96,100]}", known := [("payload types of H265", "[96,97,98]")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def payloadTypesAreThoseOfTheFormat.watch : Watch payloadTypesAreThoseOfTheFormat where read := commonValues "payload types are those of the format"

/-- Whether a clock follows GNSS, and whether it follows UTC: the sender gives the value that means what it wants to say, or leaves the attribute out where its absence means it (`clockMeanings`). -/
abbrev traceabilityFlagsSayWhatIsMeant : Rule (CommonValue "traceability flags say what is meant") where
  sources := [⟨"29.571", "5.10.4.2"⟩, ⟨"29.571", "5.10.4.2A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (clockMeanings) x).isEmpty
  demands x := saysWhatIsMeant (clockMeanings) x
  respected := { type := "ClockQuality", value := readJson "{\"traceabilityToUtc\":true}", known := [("meaning of traceabilityToUtc", "the clock follows UTC")] }
  broken := { type := "ClockQuality", value := readJson "{\"traceabilityToUtc\":false}", known := [("meaning of traceabilityToUtc", "the clock follows UTC")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceabilityFlagsSayWhatIsMeant.watch : Watch traceabilityFlagsSayWhatIsMeant where read := commonValues "traceability flags say what is meant"

/-- Whether a clock follows GNSS, and whether it follows UTC: the receiver takes the value, or the absence of the attribute, for what it means (`clockMeanings`). -/
abbrev traceabilityFlagsAreUnderstood : Rule (CommonConclusion "traceability flags are understood") where
  sources := [⟨"29.571", "5.10.4.2"⟩, ⟨"29.571", "5.10.4.2A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (clockMeanings) x).isEmpty
  demands x := (readRows (clockMeanings) x).all fun m => m.says = x.result
  respected := { type := "ClockQuality", value := readJson "{\"traceabilityToUtc\":true}", field := "traceabilityToUtc", result := "the clock follows UTC" }
  broken := { type := "ClockQuality", value := readJson "{\"traceabilityToUtc\":true}", field := "traceabilityToUtc", result := "the clock does not follow UTC" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceabilityFlagsAreUnderstood.watch : Watch traceabilityFlagsAreUnderstood where read := commonConclusions "traceability flags are understood"

end FiveG.CommonData
