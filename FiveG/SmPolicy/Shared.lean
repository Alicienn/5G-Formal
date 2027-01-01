import FiveG.Nrf.BootstrapApi
import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.CommonData.Readings

/-! What several data types of 29.512 5.6.2 share: the keys of maps, encodings of other specifications, the two attributes for a data burst, layouts of fields, and the values and types kept to some case. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Nrf (entriesOf)

/-- The values at the end of this path of attributes, through the elements of each array on the way. -/
def valuesAlong : List String → Json → List Json
  | [], j => [j]
  | n :: rest, j => (j.values n).flatMap fun v => match v with | .array l => l.flatMap (valuesAlong rest) | v => valuesAlong rest v
def hasAlong (path : List String) (j : Json) : Bool := !(valuesAlong path j).isEmpty
example : (valuesAlong ["a", "b"] (readJson "{\"a\":[{\"b\":1},{\"b\":2},{}]}")).map plainText = ["1", "2"] := by decide +kernel

/-- The maps, each with the attribute of its entries that is the key. -/
def policyMaps : List (String × String × String) := [
  ("SmPolicyDecision", "sessRules", "sessRuleId"), ("SmPolicyDecision", "pccRules", "pccRuleId"), ("SmPolicyDecision", "qosDecs", "qosId"), ("SmPolicyDecision", "chgDecs", "chgId"),
  ("SmPolicyDecision", "traffContDecs", "tcId"), ("SmPolicyDecision", "umDecs", "umId"), ("SmPolicyDecision", "qosChars", "5qi"), ("SmPolicyDecision", "qosMonDecs", "qmId"),
  ("SmPolicyDecision", "conds", "condId"), ("SmPolicyDecision", "praInfos", "praId"), ("SmPolicyUpdateContextData", "repPraInfos", "praId"), ("SmPolicyUpdateContextData", "qosMonCapRepos", "capType"),
  ("SmPolicyUpdateContextData", "n3gDevInfos", "n3gDevId")]
/-- The maps of this value. -/
def mapsIn {a : String} (x : CommonValue a) : List (String × Json) := policyMaps.filterMap fun (t, f, k) => if t == x.type then (x.value.values f).head?.map (k, ·) else none
/-- The entry has the key as the value of this attribute. An entry that is null takes one away. -/
def keyedBy (field : String) (entry : String × Json) : Bool := entry.2 matches .null || textIn entry.2 field == entry.1

/-- Each entry of a map has as its key the identity that the entry itself gives (`policyMaps`): of a session rule, a PCC rule, a decision on QoS, charging, traffic control, usage or QoS monitoring, a condition, a presence reporting area, a QoS monitoring capability or a device; for the characteristics of a 5QI, the 5QI. -/
abbrev mapsAreKeyedByIdentity : Rule (CommonValue "maps are keyed by identity") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.19"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(mapsIn x).isEmpty
  demands x := (mapsIn x).all fun (k, m) => (entriesOf m).all (keyedBy k)
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\"},\"r2\":null}}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsAreKeyedByIdentity.watch : Watch mapsAreKeyedByIdentity where read := valuesInMessages policyBook "maps are keyed by identity"

/-- The attributes, and with an empty name the simple types, whose content another text lays down, with this text. -/
def policyEncodings : List (String × String × String) := [
  ("SmPolicyContextData", "chargingcharacteristics", "29.503, the charging characteristics"), ("SmPolicyContextData", "atsssCapabs", "23.501 5.32 and 29.512 Annex D, the allowed combinations"),
  ("SmPolicyUpdateContextData", "atsssCapabs", "23.501 5.32 and 29.512 Annex D, the allowed combinations"), ("AccNetChId", "accNetChargId", "32.255 5.1.9.1"),
  ("TsnBridgeInfo", "dsttResidTime", "24.501 9.11.4.26, octets 3 to 10"), ("PortManagementContainer", "portManCont", "24.501 9.11.4.27, from octet 4"),
  ("BridgeManagementContainer", "bridgeManCont", "24.539 8.7"), ("CallInfo", "callingPartyAddrs", "32.299 7.2.33"), ("CalleeInfo", "calledPartyAddr", "32.299 7.2.32"),
  ("CalleeInfo", "requestPartyAddrs", "32.299 7.2.176"), ("CalleeInfo", "calledAssertIds", "32.299 7.2.31"), ("5GSmCause", "", "24.501 9.11.4.2"),
  ("EpsRanNasRelCause", "", "29.274 8.103, from octet 5"), ("FlowDescription", "", "29.212 5.4.2"), ("PacketFilterContent", "", "29.212 5.3.54"),
  ("ApplicationDescriptor", "", "24.193 table 6.1.3.2-1, the OS Id if there is one and the OS App Id"), ("UePolicyContainer", "", "24.501 D.5"), ("UrspEnforcementInfo", "", "24.501 9.11.4")]
/-- The encoding of `Type` or of `Type.attribute`. -/
def encodingOf (name : String) : List String := (policyEncodings.filter fun (t, f, _) => name == (if f == "" then t else t ++ "." ++ f)).map (·.2.2)

/-- A node that writes one of these attributes or simple types uses the encoding of the text named in its row (`policyEncodings`). `about`: the simple type, or the type and the attribute with a dot between them. -/
abbrev encodingsFollowTheirSource : Rule (PolicyDeed "encodings follow their source") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.45"⟩, ⟨"29.512", "5.6.2.47"⟩, ⟨"29.512", "5.6.2.54"⟩, ⟨"29.512", "5.6.2.55"⟩,
    ⟨"29.512", "5.6.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "writes it in the encoding" && !(encodingOf x.about).isEmpty
  demands x := x.done && x.knows "the encoding" == encodingOf x.about
  respected := { nfType := "SMF", deed := "writes it in the encoding", about := "FlowDescription", known := [("the encoding", "29.212 5.4.2")], done := true }
  broken := { nfType := "SMF", deed := "writes it in the encoding", about := "PacketFilterContent", known := [("the encoding", "29.212 5.4.2")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encodingsFollowTheirSource.watch : Watch encodingsFollowTheirSource where read := policyDeeds "encodings follow their source"

/-- The types with the two attributes for the largest data burst. -/
def burstTypes : List String := ["QosData", "QosCharacteristics", "AuthorizedDefaultQos"]
/-- The sender knows the burst volume, in bytes, that it has to give. -/
def burstToGive {a : String} (x : CommonValue a) : Option Nat := (x.knows "the burst volume to give").head?.bind fun s => decimalNumber s.toList
/-- `maxDataBurstVol` up to 4095 bytes; above, `extMaxDataBurstVol` when EMDBV is in use. -/
def burstAttribute (volume : Nat) : String := if volume ≤ 4095 then "maxDataBurstVol" else "extMaxDataBurstVol"

/-- A largest data burst of up to 4095 bytes is given in `maxDataBurstVol`; one above 4095 bytes, when both sides support EMDBV, in `extMaxDataBurstVol`. So it is for a QoS decision, for the characteristics of a 5QI and for the authorized default QoS. -/
abbrev burstVolumeHasItsAttribute : Rule (CommonValue "burst volume has its attribute") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.34"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := burstTypes.contains x.type && (burstToGive x).any fun n => n ≤ 4095 || x.holds [feature "EMDBV"]
  demands x := (burstToGive x).any fun n => x.text (burstAttribute n) == toString n
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":4000}", known := [("the burst volume to give", "4000")] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":5000}", told := [(feature "EMDBV", true)], known := [("the burst volume to give", "5000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstVolumeHasItsAttribute.watch : Watch burstVolumeHasItsAttribute where read := valuesInMessages policyBook "burst volume has its attribute"

/-- `maxDataBurstVol` is at most 4095, and `extMaxDataBurstVol` is above 4095. -/
abbrev burstAttributesKeepToTheirRange : Rule (CommonValue "burst attributes keep to their range") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.34"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := burstTypes.contains x.type && ((decimalNumber (x.text "maxDataBurstVol").toList).isSome || (decimalNumber (x.text "extMaxDataBurstVol").toList).isSome)
  demands x := !(decimalNumber (x.text "maxDataBurstVol").toList).any (4095 < ·) && !(decimalNumber (x.text "extMaxDataBurstVol").toList).any (· ≤ 4095)
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"extMaxDataBurstVol\":5000}" }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":5000}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstAttributesKeepToTheirRange.watch : Watch burstAttributesKeepToTheirRange where read := valuesInMessages policyBook "burst attributes keep to their range"

/-- The first octet of `tosTrafficClass` is the type of service of IPv4 or the traffic class of IPv6, and the second one is the mask of this field, each in two hexadecimal digits. -/
abbrev tosTrafficClassHasItsLayout : Rule (CommonValue "tos traffic class has its layout") where
  sources := [⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.30"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := ["FlowInformation", "PacketFilterInfo"].contains x.type && x.value.has "tosTrafficClass" && !(x.knows "the octet of the field").isEmpty && !(x.knows "the octet of the mask").isEmpty
  demands x := (x.knows "the octet of the field").any fun f => (x.knows "the octet of the mask").any fun m => x.text "tosTrafficClass" == f ++ m
  respected := { type := "FlowInformation", value := readJson "{\"tosTrafficClass\":\"B8FC\"}", known := [("the octet of the field", "B8"), ("the octet of the mask", "FC")] }
  broken := { type := "FlowInformation", value := readJson "{\"tosTrafficClass\":\"FCB8\"}", known := [("the octet of the field", "B8"), ("the octet of the mask", "FC")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tosTrafficClassHasItsLayout.watch : Watch tosTrafficClassHasItsLayout where read := valuesInMessages policyBook "tos traffic class has its layout"

/-- When an object gives both `online` and `offline`, they do not have the same value: not both true, and not both false. -/
abbrev onlineAndOfflineDiffer : Rule (CommonValue "online and offline differ") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := ["SmPolicyDecision", "ChargingData"].contains x.type && x.value.has "online" && x.value.has "offline"
  demands x := x.text "online" != x.text "offline"
  respected := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"online\":true,\"offline\":false}" }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"online\":false,\"offline\":false}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlineAndOfflineDiffer.watch : Watch onlineAndOfflineDiffer where read := valuesInMessages policyBook "online and offline differ"

/-- The values that are only for the interworking with EPS of Annex B. -/
def interworkingValues : List (String × List String) := [("FailureCode", ["UE_STA_SUSP"]), ("SessionRuleFailureCode", ["UE_STA_SUSP"]), ("PolicyControlRequestTrigger", ["NUM_OF_PACKET_FILTER", "UE_STATUS_RESUME", "EPS_FALLBACK", "MA_PDU", "UE_POL_CONT_IND"])]

/-- Some failure codes and policy control request triggers are used only in the interworking with EPS of Annex B (`interworkingValues`). -/
abbrev interworkingValuesStayThere : Rule (CommonValue "interworking values stay there") where
  sources := [⟨"29.512", "5.6.3.6"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.17"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.told.contains (withEpc, false) && interworkingValues.any (·.1 == x.type)
  demands x := interworkingValues.all fun (t, l) => t != x.type || !l.contains (x.text)
  respected := { type := "FailureCode", value := readJson "\"NF_MAL\"", told := [(withEpc, false)] }
  broken := { type := "FailureCode", value := readJson "\"UE_STA_SUSP\"", told := [(withEpc, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interworkingValuesStayThere.watch : Watch interworkingValuesStayThere where read := valuesInMessages policyBook "interworking values stay there"

/-- An SMF and a PCF support each simple data type of Table 5.6.3.2-1 (`policySimpleTypes`). `about`: the type. -/
abbrev policySimpleTypesAreSupported : Rule (PolicyDeed "policy simple types are supported") where
  sources := [⟨"29.512", "5.6.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports a simple data type" && policySimpleTypes.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports a simple data type", about := "5GSmCause", done := true }
  broken := { nfType := "SMF", deed := "supports a simple data type", about := "UePolicyContainer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policySimpleTypesAreSupported.watch : Watch policySimpleTypesAreSupported where read := policyDeeds "policy simple types are supported"

/-- What the PCF refrains from after such a report, in an attribute or a failure code. -/
def gatewayRestraint : List CommonDuty := [
  ⟨"sends policy decisions to the SMF", [["the SMF reported that the access network gateway failed", "the SMF has not reported that the gateway is back"]]⟩]

/-- After the SMF reported that the access network gateway failed, with `anGwStatus` true or with the failure code AN_GW_FAILE of a PCC rule or AN_GW_FAILED of a session rule, the PCF sends it no policy decisions until it is informed that the gateway is back. -/
abbrev pcfWaitsForTheGateway : Rule (PolicyDeed "pcf waits for the gateway") where
  sources := [⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.17"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue gatewayRestraint
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "sends policy decisions to the SMF", told := [("the SMF reported that the access network gateway failed", true), ("the SMF has not reported that the gateway is back", true)], done := false }
  broken := { nfType := "PCF", deed := "sends policy decisions to the SMF", told := [("the SMF reported that the access network gateway failed", true), ("the SMF has not reported that the gateway is back", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfWaitsForTheGateway.watch : Watch pcfWaitsForTheGateway where read := policyDeeds "pcf waits for the gateway"

end FiveG.SmPolicy
