import FiveG.Amf.ExposureServices

/-! The data types of the service of the AMF for mobile terminated signalling and data: what their objects have, what their flags and values mean, and what the AMF does with them (29.518 6.3.6). The methods, the errors, the features and the security are with those of the other services, in the files whose names start with `Exposure`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)

/-- Every object of the types for the reachability of a UE or of a group is as its table says (`reachObjects`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfReachabilityHaveTheirAttributes : Rule (CommonValue "objects of reachability have their attributes") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩, ⟨"29.518", "6.3.6.2.3"⟩, ⟨"29.518", "6.3.6.2.4"⟩, ⟨"29.518", "6.3.6.2.5"⟩, ⟨"29.518", "6.3.6.2.6"⟩, ⟨"29.518", "6.3.6.2.7"⟩, ⟨"29.518", "6.3.6.2.8"⟩,
    ⟨"29.518", "6.3.6.2.9"⟩, ⟨"29.518", "6.3.6.2.10"⟩, ⟨"29.518", "6.3.6.2.11"⟩, ⟨"29.518", "6.3.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects
  demands x := reachBook.fitsType x.type x.value
  respected := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\",\"pduSessionId\":5}" }
  broken := { type := "EnableUeReachabilityReqData", value := readJson "{\"pduSessionId\":5}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfReachabilityHaveTheirAttributes.watch : Watch objectsOfReachabilityHaveTheirAttributes where read := reachValues "objects of reachability have their attributes"

/-- In the types for the reachability of a UE or of a group, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `reachObjects`). -/
abbrev neededAttributesOfReachabilityAreGiven : Rule (CommonValue "needed attributes of reachability are given") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩, ⟨"29.518", "6.3.6.2.3"⟩, ⟨"29.518", "6.3.6.2.4"⟩, ⟨"29.518", "6.3.6.2.5"⟩, ⟨"29.518", "6.3.6.2.6"⟩, ⟨"29.518", "6.3.6.2.7"⟩, ⟨"29.518", "6.3.6.2.8"⟩,
    ⟨"29.518", "6.3.6.2.10"⟩, ⟨"29.518", "6.3.6.2.11"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects && !(neededIn reachObjects x).isEmpty
  demands x := (neededIn reachObjects x).all fun r => x.value.has r.name
  respected := { type := "UeContextInfo", value := readJson "{\"supportVoPS\":true,\"lastActTime\":\"2027-01-02T00:00:00Z\",\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"NR\"}", told := [((asksInfoClass "TADS"), true)] }
  broken := { type := "UeContextInfo", value := readJson "{\"supportVoPS\":true,\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"NR\"}", told := [((asksInfoClass "TADS"), true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfReachabilityAreGiven.watch : Watch neededAttributesOfReachabilityAreGiven where read := reachValues "needed attributes of reachability are given"

/-- In the types for the reachability of a UE or of a group, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `reachObjects`). -/
abbrev attributesOfReachabilityStayInTheirCase : Rule (CommonValue "attributes of reachability stay in their case") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects && !(shutOutIn reachObjects x).isEmpty
  demands x := (shutOutIn reachObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\"}", told := [(resumeWithCnHandling, false)] }
  broken := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\",\"pduSessionId\":5}", told := [(resumeWithCnHandling, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReachabilityStayInTheirCase.watch : Watch attributesOfReachabilityStayInTheirCase where read := reachValues "attributes of reachability stay in their case"

/-- In the types for the reachability of a UE or of a group, an attribute with a case of its own may be given in this case (`offered` in `reachObjects`). -/
abbrev attributesOfReachabilityMayBeGivenInTheirCase : Rule (CommonValue "attributes of reachability may be given in their case") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects && !(offeredIn reachObjects x).isEmpty
  demands x := (offeredIn reachObjects x).any fun r => x.value.has r.name
  respected := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\",\"pduSessionId\":5}", told := [(resumeWithCnHandling, true)] }
  broken := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\"}", told := [(resumeWithCnHandling, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReachabilityMayBeGivenInTheirCase.watch : Watch attributesOfReachabilityMayBeGivenInTheirCase where read := reachValues "attributes of reachability may be given in their case"

/-- In the types for the reachability of a UE or of a group, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfReachabilityMayBeGiven : Rule (CommonValue "optional attributes of reachability may be given") where
  sources := [⟨"29.518", "6.3.6.2.7"⟩, ⟨"29.518", "6.3.6.2.9"⟩, ⟨"29.518", "6.3.6.2.12"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects && !(openIn reachObjects x).isEmpty
  demands x := (openIn reachObjects x).any fun r => x.value.has r.name
  respected := { type := "UeInfo", value := readJson "{\"ueList\":[\"imsi-123450000000001\"],\"pduSessionId\":5}" }
  broken := { type := "UeInfo", value := readJson "{\"ueList\":[\"imsi-123450000000001\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfReachabilityMayBeGiven.watch : Watch optionalAttributesOfReachabilityMayBeGiven where read := reachValues "optional attributes of reachability may be given"

/-- In the types for the reachability of a UE or of a group, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `reachObjects`). -/
abbrev attributesOfReachabilitySayWhatIsKnown : Rule (CommonValue "attributes of reachability say what is known") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩, ⟨"29.518", "6.3.6.2.3"⟩, ⟨"29.518", "6.3.6.2.4"⟩, ⟨"29.518", "6.3.6.2.5"⟩, ⟨"29.518", "6.3.6.2.6"⟩, ⟨"29.518", "6.3.6.2.7"⟩, ⟨"29.518", "6.3.6.2.8"⟩,
    ⟨"29.518", "6.3.6.2.9"⟩, ⟨"29.518", "6.3.6.2.10"⟩, ⟨"29.518", "6.3.6.2.11"⟩, ⟨"29.518", "6.3.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf reachObjects && !(knownIn reachObjects x).isEmpty
  demands x := (knownIn reachObjects x).all (givesWhatIsKnown x)
  respected := { type := "EnableUeReachabilityRspData", value := readJson "{\"reachability\":\"UNREACHABLE\"}", known := [("the current reachability of the UE", "\"UNREACHABLE\"")] }
  broken := { type := "EnableUeReachabilityRspData", value := readJson "{\"reachability\":\"REACHABLE\"}", known := [("the current reachability of the UE", "\"UNREACHABLE\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReachabilitySayWhatIsKnown.watch : Watch attributesOfReachabilitySayWhatIsKnown where read := reachValues "attributes of reachability say what is known"

/-- The sender who wants to say something with a value of an enumeration on the reachability of a UE and the information about it writes the value that means it (`meaningsIn reachEnumerations`). -/
abbrev valuesOfReachabilityAreWrittenWithTheirMeaning : Rule (CommonValue "values of reachability are written with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.3.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn reachEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn reachEnumerations) x
  respected := { type := "UeContextInfoClass", value := readJson "\"TADS\"", known := [("meaning", "the information with which the domain of a terminating IMS voice call is selected")] }
  broken := { type := "UeContextInfoClass", value := readJson "\"SMS\"", known := [("meaning", "the information with which the domain of a terminating IMS voice call is selected")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfReachabilityAreWrittenWithTheirMeaning.watch : Watch valuesOfReachabilityAreWrittenWithTheirMeaning where read := reachValues "values of reachability are written with their meaning"

/-- The receiver takes from a value of an enumeration on the reachability of a UE and the information about it what the table says (`meaningsIn reachEnumerations`). -/
abbrev valuesOfReachabilityAreReadWithTheirMeaning : Rule (CommonConclusion "values of reachability are read with their meaning") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.3.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn reachEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn reachEnumerations) x).any fun m => x.result == m.says
  respected := { type := "UeReachability", value := readJson "\"UNREACHABLE\"", field := "", result := "the UE is not reachable" }
  broken := { type := "UeReachability", value := readJson "\"UNREACHABLE\"", field := "", result := "the UE is reachable for services and downlink traffic" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfReachabilityAreReadWithTheirMeaning.watch : Watch valuesOfReachabilityAreReadWithTheirMeaning where read := commonConclusions "values of reachability are read with their meaning"

/-- A value of an enumeration on the reachability of a UE and the information about it is one of those in its table (`reachEnumerations`). -/
abbrev valuesOfReachabilityAreInTheirTable : Rule (CommonValue "values of reachability are in their table") where
  sources := [⟨"29.518", "6.2.6.3.7"⟩, ⟨"29.518", "6.3.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := reachEnumerations.any fun e => e.name == x.type
  demands x := reachBook.fitsType x.type x.value
  respected := { type := "UeReachability", value := readJson "\"REACHABLE\"" }
  broken := { type := "UeReachability", value := readJson "\"ASLEEP\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfReachabilityAreInTheirTable.watch : Watch valuesOfReachabilityAreInTheirTable where read := reachValues "values of reachability are in their table"

/-- The flags on the reachability of a UE. Only that for extended buffering has a meaning when it is absent.
From: 29.518 6.3.6.2.2, 29.518 6.3.6.2.4 -/
def reachFlags : List AmfFlag := [⟨"EnableUeReachabilityReqData", "extBufSupport", "extended buffering is supported", "extended buffering is not supported", true⟩,
  ⟨"UeContextInfo", "supportVoPS", "IMS voice over PS is supported in the registration areas of the UE over 3GPP access", "IMS voice over PS is not supported in the registration areas of the UE over 3GPP access", false⟩,
  ⟨"UeContextInfo", "supportVoPSn3gpp", "IMS voice over PS is supported in the WLAN of the UE", "IMS voice over PS is not supported in the WLAN of the UE", false⟩]

/-- The sender who wants to say something with a flag on the reachability of a UE writes the value that means it, or leaves the attribute out where this means it (`(flagMeanings reachFlags)`). -/
abbrev flagsOfReachabilityAreWrittenWithTheirMeaning : Rule (CommonValue "flags of reachability are written with their meaning") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩, ⟨"29.518", "6.3.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (flagMeanings reachFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings reachFlags) x
  respected := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\",\"extBufSupport\":true}", known := [("meaning of extBufSupport", "extended buffering is supported")] }
  broken := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\"}", known := [("meaning of extBufSupport", "extended buffering is supported")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfReachabilityAreWrittenWithTheirMeaning.watch : Watch flagsOfReachabilityAreWrittenWithTheirMeaning where read := reachValues "flags of reachability are written with their meaning"

/-- The receiver takes from a flag on the reachability of a UE what the table says, from its absence too where the table gives it a meaning (`(flagMeanings reachFlags)`). -/
abbrev flagsOfReachabilityAreReadWithTheirMeaning : Rule (CommonConclusion "flags of reachability are read with their meaning") where
  sources := [⟨"29.518", "6.3.6.2.2"⟩, ⟨"29.518", "6.3.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (flagMeanings reachFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings reachFlags) x).any fun m => x.result == m.says
  respected := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\"}", field := "extBufSupport", result := "extended buffering is not supported" }
  broken := { type := "EnableUeReachabilityReqData", value := readJson "{\"reachability\":\"REACHABLE\"}", field := "extBufSupport", result := "extended buffering is supported" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfReachabilityAreReadWithTheirMeaning.watch : Watch flagsOfReachabilityAreReadWithTheirMeaning where read := commonConclusions "flags of reachability are read with their meaning"

/-- When an entry of the UEs to make reachable has a `pduSessionId`, its `ueList` has one UE only. -/
abbrev ueWithAPduSessionIsAlone : Rule (CommonValue "ue with a pdu session is alone") where
  sources := [⟨"29.518", "6.3.6.2.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "UeInfo" && x.value.has "pduSessionId"
  demands x := (elementsIn x.value "ueList").length == 1
  respected := { type := "UeInfo", value := readJson "{\"ueList\":[\"imsi-123450000000001\"],\"pduSessionId\":5}" }
  broken := { type := "UeInfo", value := readJson "{\"ueList\":[\"imsi-123450000000001\",\"imsi-123450000000002\"],\"pduSessionId\":5}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueWithAPduSessionIsAlone.watch : Watch ueWithAPduSessionIsAlone where read := reachValues "ue with a pdu session is alone"

/-- What an AMF may take from a request for the reachability of a group.
From: 29.518 6.3.6.2.7 -/
def pagingOptions : List CommonDuty := [
  ⟨"uses arp to differentiate the paging", [["the request for the reachability of a group has arp"]]⟩,
  ⟨"uses 5qi to differentiate the paging", [["the request for the reachability of a group has 5qi"]]⟩]

/-- An AMF may use the `arp` and the `5qi` of a request for the reachability of a group to page its UEs in different ways. -/
abbrev pagingMayFollowTheMbsFlows : Rule (AmfDeed "paging may follow the mbs flows") where
  sources := [⟨"29.518", "6.3.6.2.7"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue pagingOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses arp to differentiate the paging", told := [("the request for the reachability of a group has arp", true)], done := true }
  broken := { nfType := "AMF", deed := "uses arp to differentiate the paging", told := [("the request for the reachability of a group has arp", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingMayFollowTheMbsFlows.watch : Watch pagingMayFollowTheMbsFlows where read := amfDeeds "paging may follow the mbs flows"

/-- What an AMF takes from the QoS flows of a request for the reachability of a UE.
From: 29.518 6.3.6.2.12 -/
def dataSizesToSignal : List CommonDuty := [
  ⟨"signals the size of the downlink data to the NG-RAN", [["a QoS flow of the request has dlDataSize"]]⟩]

/-- An AMF signals to the NG-RAN the size of the downlink data that `dlDataSize` gives for a QoS flow. -/
abbrev sizeOfDownlinkDataGoesToTheRan : Rule (AmfDeed "size of downlink data goes to the ran") where
  sources := [⟨"29.518", "6.3.6.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue dataSizesToSignal
  demands x := x.done
  respected := { nfType := "AMF", deed := "signals the size of the downlink data to the NG-RAN", told := [("a QoS flow of the request has dlDataSize", true)], done := true }
  broken := { nfType := "AMF", deed := "signals the size of the downlink data to the NG-RAN", told := [("a QoS flow of the request has dlDataSize", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sizeOfDownlinkDataGoesToTheRan.watch : Watch sizeOfDownlinkDataGoesToTheRan where read := amfDeeds "size of downlink data goes to the ran"

end FiveG.Amf
