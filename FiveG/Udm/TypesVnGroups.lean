import FiveG.Udm.Service

/-! The structured data types for 5G VN groups and their applications (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for 5G VN groups and their applications: the attributes of each, with their presence and the circumstances that the text gives. -/
def vnGroupsTypes : List CommonType := [
  ⟨"VnGroupData", "6.1.6.2.39", [
    free "pduSessionTypes" (one "PduSessionTypes") "the PDU session types that the group may use", free "dnn" (one "Dnn") "the DNN of the group, without its operator",
    free "singleNssai" (one "Snssai") "the slice of the group", free "appDescriptors" (many "AppDescriptor") "the applications of the group",
    free "secondaryAuth" .flagValue "whether a secondary authentication is needed",
    free "dnAaaIpAddressAllocation" .flagValue "whether the SMF has to ask the DN-AAA server for the IP address of the UE",
    free "dnAaaAddress" (one "IpAddress") "the IP address of the DN-AAA server", free "additionalDnAaaAddresses" (many "IpAddress") "more IP addresses of the DN-AAA server",
    free "dnAaaFqdn" (one "Fqdn") "the domain name of the DN-AAA server", free "5gVnGroupCommunicationInd" .flagValue "whether the group has 5G VN group communication",
    { name := "5gVnGroupCommunicationType", form := (one "5GVnGroupCommunicationType"), says := "whether the group communication goes over N6", optional := true, needed := [[saysTrue "5gVnGroupCommunicationInd"]] },
    free "maxGroupDataRate" (one "MaxGroupDataRate") "the bit rates that all sessions of the group may reach together"], []⟩,
  ⟨"AppDescriptor", "6.1.6.2.40", [
    free "osId" (one "OsId") "the operating system, without its version", free "appId" words "the application, without its version"], []⟩,
  ⟨"AppPortId", "6.1.6.2.41", [
    free "destinationPort" (one "Uint16") "the port of the application that receives", free "originatorPort" (one "Uint16") "the port of the application that sends"], []⟩]

/-- What the values of attributes in the types for 5G VN groups and their applications mean, those of an absent attribute included, with an empty text. -/
def vnGroupsMeanings : List PolicyMeaning := [
  ⟨"VnGroupData", "secondaryAuth", "true", "a secondary authentication is needed", false⟩, ⟨"VnGroupData", "secondaryAuth", "false", "a secondary authentication is not needed", false⟩,
  ⟨"VnGroupData", "secondaryAuth", "", "the NEF does not require a secondary authentication, and the policies of the SMF may still do", false⟩,
  ⟨"VnGroupData", "dnAaaIpAddressAllocation", "true", "the SMF has to ask the DN-AAA server for the IP address", false⟩,
  ⟨"VnGroupData", "dnAaaIpAddressAllocation", "false", "the SMF need not ask the DN-AAA server for the IP address", false⟩,
  ⟨"VnGroupData", "dnAaaIpAddressAllocation", "", "the request to the DN-AAA server is not required, and the policies of the SMF may still do", false⟩,
  ⟨"VnGroupData", "5gVnGroupCommunicationInd", "true", "the group has 5G VN group communication", false⟩,
  ⟨"VnGroupData", "5gVnGroupCommunicationInd", "false", "the group has no 5G VN group communication", false⟩]

/-! ## The rules -/

/-- Every object of the types for 5G VN groups and their applications is as its table says (`vnGroupsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfVnGroupsHaveTheirAttributes : Rule (CommonValue "types of vn groups have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩, ⟨"29.503", "6.1.6.2.40"⟩, ⟨"29.503", "6.1.6.2.41"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf vnGroupsTypes
  demands x := hasItsAttributes vnGroupsTypes x
  respected := { type := "VnGroupData", value := readJson "{}" }
  broken := { type := "VnGroupData", value := readJson "{\"pduSessionTypes\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfVnGroupsHaveTheirAttributes.watch : Watch typesOfVnGroupsHaveTheirAttributes where read := sdmValues "types of vn groups have their attributes"

/-- In the types for 5G VN groups and their applications, an attribute is there in each case for which its row calls for it (`needed` in `vnGroupsTypes`). -/
abbrev neededAttributesOfVnGroupsAreGiven : Rule (CommonValue "needed attributes of vn groups are given") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf vnGroupsTypes && !(neededIn vnGroupsTypes x).isEmpty
  demands x := (neededIn vnGroupsTypes x).all fun r => x.value.has r.name
  respected := { type := "VnGroupData", value := readJson "{\"5gVnGroupCommunicationInd\":true,\"5gVnGroupCommunicationType\":\"WITH_N6_COMMUNICATION\"}" }
  broken := { type := "VnGroupData", value := readJson "{\"5gVnGroupCommunicationInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfVnGroupsAreGiven.watch : Watch neededAttributesOfVnGroupsAreGiven where read := sdmValues "needed attributes of vn groups are given"

/-- In the types for 5G VN groups and their applications, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfVnGroupsMayBeGiven : Rule (CommonValue "optional attributes of vn groups may be given") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩, ⟨"29.503", "6.1.6.2.40"⟩, ⟨"29.503", "6.1.6.2.41"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf vnGroupsTypes && !(openIn vnGroupsTypes x).isEmpty
  demands x := (openIn vnGroupsTypes x).any fun r => x.value.has r.name
  respected := { type := "VnGroupData", value := readJson "{\"pduSessionTypes\":{}}" }
  broken := { type := "VnGroupData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfVnGroupsMayBeGiven.watch : Watch optionalAttributesOfVnGroupsMayBeGiven where read := sdmValues "optional attributes of vn groups may be given"

/-- In the types for 5G VN groups and their applications, an attribute that is there gives what its row names, as the sender knows it (`says` in `vnGroupsTypes`). -/
abbrev attributesOfVnGroupsSayWhatIsKnown : Rule (CommonValue "attributes of vn groups say what is known") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩, ⟨"29.503", "6.1.6.2.40"⟩, ⟨"29.503", "6.1.6.2.41"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf vnGroupsTypes && !(knownIn vnGroupsTypes x).isEmpty
  demands x := (knownIn vnGroupsTypes x).all (givesWhatIsKnown x)
  respected := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":true}", known := [("whether a secondary authentication is needed", "true")] }
  broken := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":true}", known := [("whether a secondary authentication is needed", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfVnGroupsSayWhatIsKnown.watch : Watch attributesOfVnGroupsSayWhatIsKnown where read := sdmValues "attributes of vn groups say what is known"

/-- The sender who wants to say something with an attribute of the types for 5G VN groups and their applications writes the value that means it, or leaves the attribute out where its absence means it (`vnGroupsMeanings`). -/
abbrev valuesOfVnGroupsAreWrittenWithTheirMeaning : Rule (CommonValue "values of vn groups are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn vnGroupsMeanings x).isEmpty
  demands x := saysWhatIsWanted vnGroupsMeanings x
  respected := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":true}", known := [("meaning of secondaryAuth", "a secondary authentication is needed")] }
  broken := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":false}", known := [("meaning of secondaryAuth", "a secondary authentication is needed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfVnGroupsAreWrittenWithTheirMeaning.watch : Watch valuesOfVnGroupsAreWrittenWithTheirMeaning where read := sdmValues "values of vn groups are written with their meaning"

/-- The receiver takes from an attribute of the types for 5G VN groups and their applications, or from its absence, what the table says (`vnGroupsMeanings`). -/
abbrev valuesOfVnGroupsAreReadWithTheirMeaning : Rule (CommonConclusion "values of vn groups are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead vnGroupsMeanings x).isEmpty
  demands x := (meaningsRead vnGroupsMeanings x).any fun m => x.result == m.says
  respected := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":true}", field := "secondaryAuth", result := "a secondary authentication is needed" }
  broken := { type := "VnGroupData", value := readJson "{\"secondaryAuth\":true}", field := "secondaryAuth", result := "a secondary authentication is not needed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfVnGroupsAreReadWithTheirMeaning.watch : Watch valuesOfVnGroupsAreReadWithTheirMeaning where read := commonConclusions "values of vn groups are read with their meaning"

/-! ## The subject -/

def vnGroupsSubject : Subject where
  title := "5G UDM subscriber data: 5G VN groups and their applications"
  members := [⟨typesOfVnGroupsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfVnGroupsAreGiven.watch⟩, ⟨optionalAttributesOfVnGroupsMayBeGiven.watch⟩, ⟨attributesOfVnGroupsSayWhatIsKnown.watch⟩,
    ⟨valuesOfVnGroupsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfVnGroupsAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfVnGroupsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfVnGroupsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 optionalAttributesOfVnGroupsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfVnGroupsSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 5 valuesOfVnGroupsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 6 valuesOfVnGroupsAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
