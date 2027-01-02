import FiveG.Udm.Service

/-! The structured data types for the functions of the UPF and the VLAN tags (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the functions of the UPF and the VLAN tags: the attributes of each, with their presence and the circumstances that the text gives. -/
def userPlaneFunctionsTypes : List CommonType := [
  ⟨"UpfFunctionalityData", "6.1.6.2.125", [
    loose "packetInsfunc" (one "UpfPacketInspectionFunctionality") "how the UPF inspects packets",
    loose "opConfupfCapa" (one "OpConfiguredCapability") "the capability of the UPF that the operator configures"], []⟩,
  ⟨"UpfFunctionalityDataWithPriority", "6.1.6.2.126", [
    need "upfFunctionality" (one "UpfFunctionalityData") "the function of the UPF", free "priority" (.whole none none) "the priority of the function, from 0 for the highest to 255 for the lowest"], []⟩,
  ⟨"VlanTagValue", "6.1.6.2.127", [
    need "vlanTagValue" (.such (hexIn 4 4)) "the VLAN tag as four hexadecimal digits for priority, drop eligibility and identifier",
    offer "vid" (.such (hexIn 3 3)) "the identifier of the VLAN as three hexadecimal digits" [[feature "PCPDEIVID"]],
    offer "pcp" (.such isOctalDigit) "the three bits of the priority" [[feature "PCPDEIVID"]], offer "dei" (.such (bitsIn 1)) "the bit of the drop eligibility" [[feature "PCPDEIVID"]]], []⟩,
  ⟨"VlanTagHandling", "6.1.6.2.128", [
    need "vlanTag" (one "VlanTagValue") "the VLAN tag to handle", free "vlanTagType" (one "VlanTagType") "the type of the VLAN tag"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the functions of the UPF and the VLAN tags. -/
def userPlaneFunctionsBonds : List PolicyBond := [
  ⟨"UpfFunctionalityData", [], .oneOnly ["packetInsfunc", "opConfupfCapa"]⟩]

/-- What the network functions do with the functions of the UPF and the VLAN tags. -/
def userPlaneFunctionsDuties : List UdmDuty := [
  ⟨["SMF"], "ignores vlanTagValue", [["vid, pcp or dei is there"]]⟩]

/-- What the network functions do not do with the functions of the UPF and the VLAN tags. -/
def userPlaneFunctionsProhibitions : List UdmDuty := [
  ⟨["SMF"], "uses the capability that the operator configures", [["the PDU session is a local breakout one"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the functions of the UPF and the VLAN tags is as its table says (`userPlaneFunctionsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfUserPlaneFunctionsHaveTheirAttributes : Rule (CommonValue "types of user plane functions have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.125"⟩, ⟨"29.503", "6.1.6.2.126"⟩, ⟨"29.503", "6.1.6.2.127"⟩, ⟨"29.503", "6.1.6.2.128"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf userPlaneFunctionsTypes
  demands x := hasItsAttributes userPlaneFunctionsTypes x
  respected := { type := "UpfFunctionalityDataWithPriority", value := readJson "{\"upfFunctionality\":{\"packetInsfunc\":\"DEEP_PACKET_INSPECTION\"}}" }
  broken := { type := "UpfFunctionalityDataWithPriority", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfUserPlaneFunctionsHaveTheirAttributes.watch : Watch typesOfUserPlaneFunctionsHaveTheirAttributes where read := sdmValues "types of user plane functions have their attributes"

/-- In the types for the functions of the UPF and the VLAN tags, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `userPlaneFunctionsTypes`). -/
abbrev attributesOfUserPlaneFunctionsStayInTheirCase : Rule (CommonValue "attributes of user plane functions stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.127"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf userPlaneFunctionsTypes && !(shutOutIn userPlaneFunctionsTypes x).isEmpty
  demands x := (shutOutIn userPlaneFunctionsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "VlanTagValue", value := readJson "{\"vlanTagValue\":\"0a1b\"}", told := [(feature "PCPDEIVID", false)] }
  broken := { type := "VlanTagValue", value := readJson "{\"vlanTagValue\":\"0a1b\",\"vid\":\"0a1\"}", told := [(feature "PCPDEIVID", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUserPlaneFunctionsStayInTheirCase.watch : Watch attributesOfUserPlaneFunctionsStayInTheirCase where read := sdmValues "attributes of user plane functions stay in their case"

/-- In the types for the functions of the UPF and the VLAN tags, an attribute with a case of its own may be given in this case (`offered` in `userPlaneFunctionsTypes`). -/
abbrev attributesOfUserPlaneFunctionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of user plane functions may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.127"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf userPlaneFunctionsTypes && !(offeredIn userPlaneFunctionsTypes x).isEmpty
  demands x := (offeredIn userPlaneFunctionsTypes x).any fun r => x.value.has r.name
  respected := { type := "VlanTagValue", value := readJson "{\"vlanTagValue\":\"0a1b\",\"vid\":\"0a1\"}", told := [(feature "PCPDEIVID", true)] }
  broken := { type := "VlanTagValue", value := readJson "{\"vlanTagValue\":\"0a1b\"}", told := [(feature "PCPDEIVID", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUserPlaneFunctionsMayBeGivenInTheirCase.watch : Watch attributesOfUserPlaneFunctionsMayBeGivenInTheirCase where read := sdmValues "attributes of user plane functions may be given in their case"

/-- In the types for the functions of the UPF and the VLAN tags, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfUserPlaneFunctionsMayBeGiven : Rule (CommonValue "optional attributes of user plane functions may be given") where
  sources := [⟨"29.503", "6.1.6.2.126"⟩, ⟨"29.503", "6.1.6.2.128"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf userPlaneFunctionsTypes && !(openIn userPlaneFunctionsTypes x).isEmpty
  demands x := (openIn userPlaneFunctionsTypes x).any fun r => x.value.has r.name
  respected := { type := "UpfFunctionalityDataWithPriority", value := readJson "{\"upfFunctionality\":{\"packetInsfunc\":\"DEEP_PACKET_INSPECTION\"},\"priority\":3}" }
  broken := { type := "UpfFunctionalityDataWithPriority", value := readJson "{\"upfFunctionality\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfUserPlaneFunctionsMayBeGiven.watch : Watch optionalAttributesOfUserPlaneFunctionsMayBeGiven where read := sdmValues "optional attributes of user plane functions may be given"

/-- In the types for the functions of the UPF and the VLAN tags, an attribute that is there gives what its row names, as the sender knows it (`says` in `userPlaneFunctionsTypes`). -/
abbrev attributesOfUserPlaneFunctionsSayWhatIsKnown : Rule (CommonValue "attributes of user plane functions say what is known") where
  sources := [⟨"29.503", "6.1.6.2.125"⟩, ⟨"29.503", "6.1.6.2.126"⟩, ⟨"29.503", "6.1.6.2.127"⟩, ⟨"29.503", "6.1.6.2.128"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf userPlaneFunctionsTypes && !(knownIn userPlaneFunctionsTypes x).isEmpty
  demands x := (knownIn userPlaneFunctionsTypes x).all (givesWhatIsKnown x)
  respected := { type := "UpfFunctionalityData", value := readJson "{\"packetInsfunc\":\"DEEP_PACKET_INSPECTION\"}", known := [("how the UPF inspects packets", "\"DEEP_PACKET_INSPECTION\"")] }
  broken := { type := "UpfFunctionalityData", value := readJson "{\"packetInsfunc\":\"DEEP_PACKET_INSPECTION\"}", known := [("how the UPF inspects packets", "\"other\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUserPlaneFunctionsSayWhatIsKnown.watch : Watch attributesOfUserPlaneFunctionsSayWhatIsKnown where read := sdmValues "attributes of user plane functions say what is known"

/-- In the types for the functions of the UPF and the VLAN tags, the attributes of an object keep to what the text asks of them together (`userPlaneFunctionsBonds`). -/
abbrev attributesOfUserPlaneFunctionsKeepTheirBonds : Rule (CommonValue "attributes of user plane functions keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.125"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(bondsFor userPlaneFunctionsBonds x).isEmpty
  demands x := (bondsFor userPlaneFunctionsBonds x).all (bondHolds x)
  respected := { type := "UpfFunctionalityData", value := readJson "{\"packetInsfunc\":\"DEEP_PACKET_INSPECTION\"}" }
  broken := { type := "UpfFunctionalityData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUserPlaneFunctionsKeepTheirBonds.watch : Watch attributesOfUserPlaneFunctionsKeepTheirBonds where read := sdmValues "attributes of user plane functions keep their bonds"

/-- Each deed of `userPlaneFunctionsDuties` is done in its case: SMF ignores vlanTagValue. -/
abbrev dutiesOnUserPlaneFunctionsAreDone : Rule (AmfDeed "duties on user plane functions are done") where
  sources := [⟨"29.503", "6.1.6.2.127"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := dueIn userPlaneFunctionsDuties x
  demands x := x.done
  respected := { nfType := "SMF", deed := "ignores vlanTagValue", told := [("vid, pcp or dei is there", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores vlanTagValue", told := [("vid, pcp or dei is there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnUserPlaneFunctionsAreDone.watch : Watch dutiesOnUserPlaneFunctionsAreDone where read := amfDeeds "duties on user plane functions are done"

/-- Each deed of `userPlaneFunctionsProhibitions` is not done in its case: SMF uses the capability that the operator configures. -/
abbrev prohibitionsOnUserPlaneFunctionsAreKept : Rule (AmfDeed "prohibitions on user plane functions are kept") where
  sources := [⟨"29.503", "6.1.6.2.125"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := dueIn userPlaneFunctionsProhibitions x
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses the capability that the operator configures", told := [("the PDU session is a local breakout one", true)], done := false }
  broken := { nfType := "SMF", deed := "uses the capability that the operator configures", told := [("the PDU session is a local breakout one", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnUserPlaneFunctionsAreKept.watch : Watch prohibitionsOnUserPlaneFunctionsAreKept where read := amfDeeds "prohibitions on user plane functions are kept"

/-! ## The subject -/

def userPlaneFunctionsSubject : Subject where
  title := "5G UDM subscriber data: the functions of the UPF and the VLAN tags"
  members := [⟨typesOfUserPlaneFunctionsHaveTheirAttributes.watch⟩, ⟨attributesOfUserPlaneFunctionsStayInTheirCase.watch⟩, ⟨attributesOfUserPlaneFunctionsMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfUserPlaneFunctionsMayBeGiven.watch⟩, ⟨attributesOfUserPlaneFunctionsSayWhatIsKnown.watch⟩, ⟨attributesOfUserPlaneFunctionsKeepTheirBonds.watch⟩,
    ⟨dutiesOnUserPlaneFunctionsAreDone.watch⟩, ⟨prohibitionsOnUserPlaneFunctionsAreKept.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfUserPlaneFunctionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 attributesOfUserPlaneFunctionsStayInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfUserPlaneFunctionsMayBeGivenInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfUserPlaneFunctionsMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfUserPlaneFunctionsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfUserPlaneFunctionsKeepTheirBonds.respected ++
    courseOfAmfDeed 7 dutiesOnUserPlaneFunctionsAreDone.respected ++ courseOfAmfDeed 8 prohibitionsOnUserPlaneFunctionsAreKept.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
