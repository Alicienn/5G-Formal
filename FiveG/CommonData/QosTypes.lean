import FiveG.CommonData.Enumerations

/-! The common data types about quality of service (29.571 5.5): simple types, enumerations, structured types, what their values mean, and the units of their numbers. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-! ## Numbers with a unit -/

/-- The number that decimal digits write, with a point and more digits or without: an integer, and the power of ten that divides it. -/
def decimalParts (s : String) : Option (Nat × Nat) := match cut '.' s with
  | [a] => if digitsIn 1 1000 a then (decimalNumber a.toList).map fun n => (n, 1) else none
  | [a, b] => if digitsIn 1 1000 a && digitsIn 1 1000 b then (decimalNumber (a.toList ++ b.toList)).map fun n => (n, 10 ^ b.toList.length) else none
  | _ => none
/-- A number, a space and one of these units, each worth a thousand times the one before: how many of the first unit that is, as a fraction. -/
def amountWith (units : List String) (s : String) : Option (Nat × Nat) := match cut ' ' s with
  | [n, u] => (units.zipIdx.find? (·.1 == u)).bind fun (_, i) => (decimalParts n).map fun (a, b) => (a * 1000 ^ i, b)
  | _ => none
def bitRateUnits : List String := ["bps", "Kbps", "Mbps", "Gbps", "Tbps"]
def packetRateUnits : List String := ["pps", "kpps", "Mpps", "Gpps", "Tpps"]
def volumeUnits : List String := ["B", "kB", "MB", "GB", "TB"]
/-- One digit, `E-`, and one digit that says by which power of ten the first is divided: the fraction. -/
def smallRate (s : String) : Option (Nat × Nat) := match s.toList with
  | [a, 'E', '-', k] => if a.isDigit && k.isDigit then (decimalNumber [a]).bind fun n => (decimalNumber [k]).map fun m => (n, 10 ^ m) else none
  | _ => none

/-- Null, or a value of this form: an attribute that the text lets be null though its type has no nullable twin. -/
def orNull (form : CommonForm) : CommonForm := .either .onlyNull form

/-! ## The tables -/

/-- 5.5.2, without the nullable ones. -/
def qosSimpleTypes : List (String × CommonForm) := [
  ("Qfi", .whole (some 0) (some 63)), ("5Qi", .whole (some 0) (some 255)), ("BitRate", .such fun s => (amountWith bitRateUnits s).isSome), ("PacketRate", .such fun s => (amountWith packetRateUnits s).isSome),
  ("TrafficVolume", .such fun s => (amountWith volumeUnits s).isSome), ("ArpPriorityLevel", .whole (some 1) (some 15)), ("5QiPriorityLevel", .whole (some 1) (some 127)), ("PacketDelBudget", .whole (some 1) none),
  ("PacketErrRate", .such fun s => (smallRate s).isSome), ("PacketLossRate", .whole (some 0) (some 1000)), ("AverWindow", .whole (some 1) (some 4095)), ("MaxDataBurstVol", .whole (some 1) (some 4095)),
  ("SamplingRatio", .whole (some 1) (some 100)), ("RgWirelineCharacteristics", one "Bytes"), ("ExtMaxDataBurstVol", .whole (some 4096) (some 2000000)), ("ExtPacketDelBudget", .whole (some 1) none), ("Metadata", one "Bytes")]
/-- The nullable types of 5.5.2. The table writes `SamplingRatioRM`; its OpenAPI description `SamplingRatioRm`. -/
def nullableQosTypes : List (String × String) := [
  ("QfiRm", "Qfi"), ("5QiRm", "5Qi"), ("BitRateRm", "BitRate"), ("PacketRateRm", "PacketRate"), ("TrafficVolumeRm", "TrafficVolume"), ("ArpPriorityLevelRm", "ArpPriorityLevel"), ("5QiPriorityLevelRm", "5QiPriorityLevel"),
  ("PacketDelBudgetRm", "PacketDelBudget"), ("PacketErrRateRm", "PacketErrRate"), ("PacketLossRateRm", "PacketLossRate"), ("AverWindowRm", "AverWindow"), ("MaxDataBurstVolRm", "MaxDataBurstVol"),
  ("SamplingRatioRM", "SamplingRatio"), ("SamplingRatioRm", "SamplingRatio"), ("RgWirelineCharacteristicsRm", "RgWirelineCharacteristics"), ("ExtMaxDataBurstVolRm", "ExtMaxDataBurstVol"), ("ExtPacketDelBudgetRm", "ExtPacketDelBudget")]

def qosEnumerations : List CommonEnumeration := [
  ⟨"PreemptionCapability", "5.5.3.1", [("NOT_PREEMPT", "the request takes no resources of other flows"), ("MAY_PREEMPT", "the request may take the resources of other flows")]⟩,
  ⟨"PreemptionVulnerability", "5.5.3.2", [("NOT_PREEMPTABLE", "the resources of the flow may not be taken"), ("PREEMPTABLE", "the resources of the flow may be taken")]⟩,
  ⟨"ReflectiveQosAttribute", "5.5.3.3", [("RQOS", "some traffic of the flow may be under reflective QoS"), ("NO_RQOS", "no traffic of the flow is under reflective QoS")]⟩,
  ⟨"NotificationControl", "5.5.3.5", [("REQUESTED", "the RAN is asked to notify"), ("NOT_REQUESTED", "the RAN is not asked to notify")]⟩,
  ⟨"QosResourceType", "5.5.3.6", [("NON_GBR", "non-GBR"), ("NON_CRITICAL_GBR", "GBR, not delay critical"), ("CRITICAL_GBR", "delay critical GBR")]⟩,
  ⟨"AdditionalQosFlowInfo", "5.5.3.12", [("MORE_LIKELY", "traffic comes more often on this flow than on the others of the session")]⟩,
  ⟨"PartitioningCriteria", "5.5.3.13", [("TAC", "type allocation code"), ("SUBPLMN", "PLMN of the subscriber"), ("GEOAREA", "geographical area"), ("SNSSAI", "slice"), ("DNN", "data network")]⟩,
  ⟨"PduSetHandlingInfo", "5.5.3.15", [("ALL_PDUS_NEEDED", "the application needs every PDU of the set"), ("ALL_PDUS_NOT_NEEDED", "the application does not need every PDU of the set")]⟩,
  ⟨"MediaTransportProto", "5.5.3.16", [("RTP", "RTP"), ("SRTP", "SRTP"), ("MOQT", "Media over QUIC")]⟩,
  ⟨"RtpHeaderExtType", "5.5.3.17", [("PDU_SET_MARKING", "extension for PDU Set marking"), ("DYN_CHANGING_TRAFFIC_CHAR", "extension for traffic whose characteristics change"), ("EXPEDITED_TRANSFER_IND", "extension for expedited transfer")]⟩,
  ⟨"RtpPayloadFormat", "5.5.3.18", [("H264", "H.264/AVC"), ("H265", "H.265/HEVC")]⟩,
  ⟨"MriTransferMethod", "5.5.3.23", [("UDP_OPTION", "the UDP option method")]⟩]
def nullableQosEnumerations : List (String × String) := [
  ("PreemptionCapabilityRm", "PreemptionCapability"), ("PreemptionVulnerabilityRm", "PreemptionVulnerability"), ("ReflectiveQosAttributeRm", "ReflectiveQosAttribute"), ("NotificationControlRm", "NotificationControl"),
  ("QosResourceTypeRm", "QosResourceType"), ("PartitioningCriteriaRm", "PartitioningCriteria"), ("MediaTransportProtoRm", "MediaTransportProto"), ("RtpHeaderExtTypeRm", "RtpHeaderExtType"),
  ("RtpPayloadFormatRm", "RtpPayloadFormat"), ("PduSetHandlingInfoRm", "PduSetHandlingInfo"), ("MriTransferMethodRm", "MriTransferMethod")]

def gbrFlow : String := "the QoS flow is GBR and not delay critical"
def criticalFlow : String := "the QoS flow is delay critical GBR"
def rtpIsUsed : String := "RTP or SRTP is used"
def extensionIsUsable : String := "the packets with the payload have an RTP header extension that serves to mark PDU Sets or data bursts, or to ask for expedited transfer"
def encryptedEndToEnd : String := "the traffic is encrypted end to end"
/-- The sender modifies what an earlier message provisioned, and this attribute stays as it is. -/
def staysInModification (name : String) : List (String × Bool) := [("what was provisioned is modified, and " ++ name ++ " stays as it is", true)]

/-- The rows that both descriptions of a 5QI have: the burst volume in two attributes, and the delay in the core network. -/
def coreDelayRows : List CommonAttribute := [free "cnPacketDelayBudgetDl" (one "ExtPacketDelBudget") "delay budget of the core network, downlink", free "cnPacketDelayBudgetUl" (one "ExtPacketDelBudget") "delay budget of the core network, uplink"]
/-- The rows of an RTP header extension; `form` is that of a flag, which may be null or not. -/
def extensionFlags (form : CommonForm) : List CommonAttribute := [free "longFormat" form "whether the extension has the long format", free "pduSetSizeActive" form "whether the extension gives the size of the PDU Set"]
def markingCount (form : CommonForm) : CommonAttribute := free "pduSetPduCountActive" form "whether the extension gives the number of PDUs of the PDU Set"
/-- In a description of payloads, the list of types may be there without the format. -/
def payloadTypes : CommonForm := .listFrom 1 none (.whole (some 0) (some 127))

def qosTypes : List CommonType := [
  ⟨"Arp", "5.5.4.1", [need "priorityLevel" (one "ArpPriorityLevel") "importance of the request for resources", need "preemptCap" (one "PreemptionCapability") "whether it may take resources of a flow of lower priority",
    need "preemptVuln" (one "PreemptionVulnerability") "whether a flow of higher priority may take its resources"], []⟩,
  ⟨"Ambr", "5.5.4.2", [need "uplink" (one "BitRate") "uplink rate", need "downlink" (one "BitRate") "downlink rate"], []⟩,
  ⟨"Dynamic5Qi", "5.5.4.3", [need "resourceType" (one "QosResourceType") "resource type", need "priorityLevel" (one "5QiPriorityLevel") "priority level", need "packetDelayBudget" (one "PacketDelBudget") "delay budget in milliseconds",
    need "packetErrRate" (one "PacketErrRate") "packet error rate", loose "averWindow" (one "AverWindow") "averaging window", loose "maxDataBurstVol" (one "MaxDataBurstVol") "burst volume, 4095 when it is higher",
    loose "extMaxDataBurstVol" (one "ExtMaxDataBurstVol") "burst volume above 4095 bytes", free "extPacketDelBudget" (one "ExtPacketDelBudget") "delay budget in hundredths of a millisecond"] ++ coreDelayRows,
    [.shuts "resourceType" ["NON_GBR"] ["averWindow"], .calls "resourceType" ["CRITICAL_GBR"] ["maxDataBurstVol"]]⟩,
  ⟨"NonDynamic5Qi", "5.5.4.4", [free "priorityLevel" (one "5QiPriorityLevel") "priority level in place of the usual one", offer "averWindow" (one "AverWindow") "averaging window in place of the usual one" [[gbrFlow], [criticalFlow]],
    offer "maxDataBurstVol" (one "MaxDataBurstVol") "burst volume in place of the usual one, 4095 when it is higher" [[criticalFlow]],
    offer "extMaxDataBurstVol" (one "ExtMaxDataBurstVol") "burst volume above 4095 bytes in place of the usual one" [[criticalFlow]]] ++ coreDelayRows, []⟩,
  ⟨"SliceMbr", "5.5.4.9", [need "uplink" (one "BitRate") "uplink rate", need "downlink" (one "BitRate") "downlink rate"], []⟩,
  ⟨"PduSetQosPara", "5.5.4.11", [loose "pduSetDelayBudget" (one "ExtPacketDelBudget") "PDU Set delay budget", loose "pduSetErrRate" (one "PacketErrRate") "PDU Set error rate",
    loose "pduSetHandlingInfo" (one "PduSetHandlingInfo") "whether the application needs every PDU of a set"],
    [.someOf ["pduSetHandlingInfo", "pduSetDelayBudget"], .someOf ["pduSetHandlingInfo", "pduSetErrRate"]]⟩,
  ⟨"PduSetQosParaRm non-null", "5.5.4.12", [{ name := "pduSetDelayBudget", form := one "ExtPacketDelBudgetRm", says := "PDU Set delay budget", barred := staysInModification "pduSetDelayBudget" },
    { name := "pduSetErrRate", form := one "PacketErrRateRm", says := "PDU Set error rate", barred := staysInModification "pduSetErrRate" },
    { name := "pduSetHandlingInfo", form := one "PduSetHandlingInfoRm", says := "whether the application needs every PDU of a set", barred := staysInModification "pduSetHandlingInfo" }],
    [.settles "pduSetDelayBudget" "null" "pduSetErrRate" "null", .settles "pduSetErrRate" "null" "pduSetDelayBudget" "null"]⟩,
  ⟨"ProtocolDescription", "5.5.4.13", [free "transportProto" (one "MediaTransportProto") "transport protocol of the media flow", cond "rtpHeaderExtInfo" (one "RtpHeaderExtInfo") "RTP header extension" [[rtpIsUsed, extensionIsUsable]],
    free "addRtpHeaderExtInfo" (many "RtpHeaderExtInfo") "other RTP header extensions", free "rtpPayloadInfoList" (many "RtpPayloadInfo") "payloads of the RTP stream",
    offer "mriTransferInfo" (one "MriTransferInfo") "how information about the media is transferred" [[encryptedEndToEnd]]], [.onlyWith "addRtpHeaderExtInfo" ["rtpHeaderExtInfo"]]⟩,
  ⟨"ProtocolDescriptionRm non-null", "5.5.4.13A", [free "transportProto" (one "MediaTransportProtoRm") "transport protocol of the media flow", free "rtpHeaderExtInfo" (one "RtpHeaderExtInfoRm") "RTP header extension",
    free "addRtpHeaderExtInfo" (many "RtpHeaderExtInfo") "other RTP header extensions", free "rtpPayloadInfoList" (orNull (many "RtpPayloadInfo")) "payloads of the RTP stream",
    offer "mriTransferInfo" (one "MriTransferInfoRm") "how information about the media is transferred" [[encryptedEndToEnd]]], [.onlyWith "addRtpHeaderExtInfo" ["rtpHeaderExtInfo"]]⟩,
  ⟨"RtpHeaderExtInfo", "5.5.4.14", [cond "rtpHeaderExtType" (one "RtpHeaderExtType") "type of the extension" [[rtpIsUsed, extensionIsUsable]], loose "rtpHeaderExtId" (.whole (some 1) (some 255)) "identifier of the extension"] ++
    extensionFlags .flagValue ++ [markingCount .flagValue],
    [.onlyWith "rtpHeaderExtType" ["rtpHeaderExtId"], .onlyWith "longFormat" ["rtpHeaderExtType"], .shuts "rtpHeaderExtType" ["", "DYN_CHANGING_TRAFFIC_CHAR", "EXPEDITED_TRANSFER_IND"] ["pduSetSizeActive", "pduSetPduCountActive"]]⟩,
  ⟨"RtpHeaderExtInfoRm non-null", "5.5.4.14A", [free "rtpHeaderExtType" (one "RtpHeaderExtTypeRm") "type of the extension", loose "rtpHeaderExtId" (orNull (.whole (some 1) (some 255))) "identifier of the extension"] ++
    extensionFlags (orNull .flagValue) ++ [markingCount .flagValue],
    [.onlyWith "rtpHeaderExtType" ["rtpHeaderExtId"], .shuts "rtpHeaderExtType" ["DYN_CHANGING_TRAFFIC_CHAR", "EXPEDITED_TRANSFER_IND"] ["pduSetSizeActive", "pduSetPduCountActive"]]⟩,
  ⟨"RtpPayloadInfo", "5.5.4.15", [free "rtpPayloadTypeList" payloadTypes "payload types that the UPF may read", free "rtpPayloadFormat" (one "RtpPayloadFormat") "payload format"], [.onlyWith "rtpPayloadFormat" ["rtpPayloadTypeList"]]⟩,
  ⟨"RtpPayloadInfoRm non-null", "5.5.4.16", [free "rtpPayloadTypeList" (orNull payloadTypes) "payload types that the UPF may read", free "rtpPayloadFormat" (one "RtpPayloadFormatRm") "payload format"], []⟩,
  ⟨"MriTransferInfo", "5.5.4.17", [free "transferMethod" (one "MriTransferMethod") "method of the transfer"], []⟩,
  ⟨"MriTransferInfoRm non-null", "5.5.4.18", [free "transferMethod" (one "MriTransferMethodRm") "method of the transfer"], []⟩]
/-- The nullable objects of 5.5.4. Those that have a table of their own are under the name of the type with `non-null` behind it. -/
def nullableQosObjects : List (String × String) := [("ArpRm", "Arp"), ("AmbrRm", "Ambr"), ("SliceMbrRm", "SliceMbr")] ++
  ["PduSetQosParaRm", "ProtocolDescriptionRm", "RtpHeaderExtInfoRm", "RtpPayloadInfoRm", "MriTransferInfoRm"].map fun t => (t, t ++ " non-null")
/-- The attributes that the text lets a sender remove from an object of 5.5 with null. -/
def removableQosAttributes : List (String × List String) := [
  ("PduSetQosParaRm non-null", ["pduSetDelayBudget", "pduSetErrRate", "pduSetHandlingInfo"]), ("ProtocolDescriptionRm non-null", ["transportProto", "rtpHeaderExtInfo", "mriTransferInfo", "rtpPayloadInfoList"]),
  ("RtpHeaderExtInfoRm non-null", ["rtpHeaderExtType", "rtpHeaderExtId", "longFormat", "pduSetSizeActive"]), ("RtpPayloadInfoRm non-null", ["rtpPayloadFormat", "rtpPayloadTypeList"]), ("MriTransferInfoRm non-null", ["transferMethod"])]

/-- What the flags of an RTP header extension say. In the type that modifies one, only the absence of the last has a meaning of its own. -/
def extensionMeanings : List CommonMeaning :=
  (["RtpHeaderExtInfo", "RtpHeaderExtInfoRm non-null"].flatMap fun t => [⟨t, "longFormat", "true", "two-byte format"⟩, ⟨t, "longFormat", "false", "one-byte format"⟩,
    ⟨t, "pduSetSizeActive", "true", "every packet gives the size of the PDU Set"⟩, ⟨t, "pduSetSizeActive", "false", "the size of the PDU Set is not given"⟩,
    ⟨t, "pduSetPduCountActive", "true", "every packet gives the number of PDUs of the PDU Set"⟩, ⟨t, "pduSetPduCountActive", "false", "the number of PDUs of the PDU Set is not given"⟩,
    ⟨t, "pduSetPduCountActive", "", "not known"⟩]) ++ [⟨"RtpHeaderExtInfo", "longFormat", "", "not known"⟩, ⟨"RtpHeaderExtInfo", "pduSetSizeActive", "", "not known"⟩]

/-- A number that a value writes in some unit. `quantity`: what it measures, with a unit in which every value is an integer or a decimal number. `reads`: how much that is, as a fraction.
From: 29.571 5.5.2, 29.571 5.6.3, 29.571 5.10.4.2 -/
structure CommonMeasure where
  type : String
  field : String := ""
  quantity : String
  reads : String → Option (Nat × Nat)
/-- The value is an integer that counts so many units. -/
def timesUnit (unit : Nat) (s : String) : Option (Nat × Nat) := (decimalParts s).map fun (a, b) => (a * unit, b)
def qosMeasures : List CommonMeasure := [
  ⟨"BitRate", "", "bits per second", amountWith bitRateUnits⟩, ⟨"PacketRate", "", "packets per second", amountWith packetRateUnits⟩, ⟨"TrafficVolume", "", "bytes", amountWith volumeUnits⟩,
  ⟨"PacketErrRate", "", "packets lost or wrong, of a thousand million", fun s => (smallRate s).map fun (a, b) => (a * 1000000000, b)⟩, ⟨"PacketDelBudget", "", "delay budget in microseconds", timesUnit 1000⟩,
  ⟨"ExtPacketDelBudget", "", "delay budget in microseconds", timesUnit 10⟩, ⟨"PacketLossRate", "", "packets lost, of a thousand", timesUnit 1⟩, ⟨"AverWindow", "", "averaging window in milliseconds", timesUnit 1⟩,
  ⟨"MaxDataBurstVol", "", "burst volume in bytes", timesUnit 1⟩, ⟨"ExtMaxDataBurstVol", "", "burst volume in bytes", timesUnit 1⟩, ⟨"SamplingRatio", "", "percent", timesUnit 1⟩]
/-- The two fractions are equal, and both are there. -/
def sameAmount : Option (Nat × Nat) → Option (Nat × Nat) → Bool
  | some (a, b), some (c, d) => a * d == c * b
  | _, _ => false

end FiveG.CommonData
