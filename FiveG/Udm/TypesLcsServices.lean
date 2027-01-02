import FiveG.Udm.Service

/-! The structured data types for the other location services (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the other location services: the attributes of each, with their presence and the circumstances that the text gives. -/
def lcsServicesTypes : List CommonType := [
  ⟨"LcsMoData", "6.1.6.2.47", [
    need "allowedServiceClasses" (many "LcsMoServiceClass") "the services of location requests by the UE that are allowed",
    free "moAssistanceDataTypes" (one "LcsBroadcastAssistanceTypesData") "the assistance data that the UE may get in its own location request"], []⟩,
  ⟨"LcsBroadcastAssistanceTypesData", "6.1.6.2.72", [
    need "locationAssistanceType" (one "Bytes") "the types of broadcast assistance data whose ciphering keys the UE may get, one bit for each"], []⟩,
  ⟨"LcsSubscriptionData", "6.1.6.2.93", [
    free "configuredLmfId" (one "LMFIdentification") "the LMF that is configured for the UE", free "pruInd" (one "PruInd") "whether the UE may be a positioning reference unit, and of which type",
    free "lpHapType" (one "LpHapType") "that positioning with low power and high accuracy is wanted",
    free "userPlanePosIndLmf" .flagValue "whether the UE may use positioning over the user plane with the LMF"], []⟩]

/-- What the values of attributes in the types for the other location services mean, those of an absent attribute included, with an empty text. -/
def lcsServicesMeanings : List PolicyMeaning := [
  ⟨"LcsSubscriptionData", "userPlanePosIndLmf", "true", "the UE may use positioning over the user plane with the LMF", false⟩,
  ⟨"LcsSubscriptionData", "userPlanePosIndLmf", "false", "the UE must not use positioning over the user plane with the LMF", false⟩,
  ⟨"LcsSubscriptionData", "userPlanePosIndLmf", "", "the UE must not use positioning over the user plane with the LMF", false⟩,
  ⟨"LcsSubscriptionData", "lpHapType", "LOW_POW_HIGH_ACCU_POS", "positioning with low power and high accuracy is asked for the UE", false⟩]

/-! ## The rules -/

/-- Every object of the types for the other location services is as its table says (`lcsServicesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfLcsServicesHaveTheirAttributes : Rule (CommonValue "types of lcs services have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.47"⟩, ⟨"29.503", "6.1.6.2.72"⟩, ⟨"29.503", "6.1.6.2.93"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsServicesTypes
  demands x := hasItsAttributes lcsServicesTypes x
  respected := { type := "LcsMoData", value := readJson "{\"allowedServiceClasses\":[\"BASIC_SELF_LOCATION\"]}" }
  broken := { type := "LcsMoData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfLcsServicesHaveTheirAttributes.watch : Watch typesOfLcsServicesHaveTheirAttributes where read := sdmValues "types of lcs services have their attributes"

/-- In the types for the other location services, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfLcsServicesMayBeGiven : Rule (CommonValue "optional attributes of lcs services may be given") where
  sources := [⟨"29.503", "6.1.6.2.47"⟩, ⟨"29.503", "6.1.6.2.93"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf lcsServicesTypes && !(openIn lcsServicesTypes x).isEmpty
  demands x := (openIn lcsServicesTypes x).any fun r => x.value.has r.name
  respected := { type := "LcsMoData", value := readJson "{\"allowedServiceClasses\":[\"BASIC_SELF_LOCATION\"],\"moAssistanceDataTypes\":{\"locationAssistanceType\":\"AAAA\"}}" }
  broken := { type := "LcsMoData", value := readJson "{\"allowedServiceClasses\":[\"BASIC_SELF_LOCATION\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfLcsServicesMayBeGiven.watch : Watch optionalAttributesOfLcsServicesMayBeGiven where read := sdmValues "optional attributes of lcs services may be given"

/-- In the types for the other location services, an attribute that is there gives what its row names, as the sender knows it (`says` in `lcsServicesTypes`). -/
abbrev attributesOfLcsServicesSayWhatIsKnown : Rule (CommonValue "attributes of lcs services say what is known") where
  sources := [⟨"29.503", "6.1.6.2.47"⟩, ⟨"29.503", "6.1.6.2.72"⟩, ⟨"29.503", "6.1.6.2.93"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsServicesTypes && !(knownIn lcsServicesTypes x).isEmpty
  demands x := (knownIn lcsServicesTypes x).all (givesWhatIsKnown x)
  respected := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":true}", known := [("whether the UE may use positioning over the user plane with the LMF", "true")] }
  broken := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":true}", known := [("whether the UE may use positioning over the user plane with the LMF", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLcsServicesSayWhatIsKnown.watch : Watch attributesOfLcsServicesSayWhatIsKnown where read := sdmValues "attributes of lcs services say what is known"

/-- The sender who wants to say something with an attribute of the types for the other location services writes the value that means it, or leaves the attribute out where its absence means it (`lcsServicesMeanings`). -/
abbrev valuesOfLcsServicesAreWrittenWithTheirMeaning : Rule (CommonValue "values of lcs services are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.93"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn lcsServicesMeanings x).isEmpty
  demands x := saysWhatIsWanted lcsServicesMeanings x
  respected := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":true}", known := [("meaning of userPlanePosIndLmf", "the UE may use positioning over the user plane with the LMF")] }
  broken := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":false}", known := [("meaning of userPlanePosIndLmf", "the UE may use positioning over the user plane with the LMF")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLcsServicesAreWrittenWithTheirMeaning.watch : Watch valuesOfLcsServicesAreWrittenWithTheirMeaning where read := sdmValues "values of lcs services are written with their meaning"

/-- The receiver takes from an attribute of the types for the other location services, or from its absence, what the table says (`lcsServicesMeanings`). -/
abbrev valuesOfLcsServicesAreReadWithTheirMeaning : Rule (CommonConclusion "values of lcs services are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.93"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead lcsServicesMeanings x).isEmpty
  demands x := (meaningsRead lcsServicesMeanings x).any fun m => x.result == m.says
  respected := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":true}", field := "userPlanePosIndLmf", result := "the UE may use positioning over the user plane with the LMF" }
  broken := { type := "LcsSubscriptionData", value := readJson "{\"userPlanePosIndLmf\":true}", field := "userPlanePosIndLmf", result := "the UE must not use positioning over the user plane with the LMF" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLcsServicesAreReadWithTheirMeaning.watch : Watch valuesOfLcsServicesAreReadWithTheirMeaning where read := commonConclusions "values of lcs services are read with their meaning"

/-! ## The subject -/

def lcsServicesSubject : Subject where
  title := "5G UDM subscriber data: the other location services"
  members := [⟨typesOfLcsServicesHaveTheirAttributes.watch⟩, ⟨optionalAttributesOfLcsServicesMayBeGiven.watch⟩, ⟨attributesOfLcsServicesSayWhatIsKnown.watch⟩,
    ⟨valuesOfLcsServicesAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfLcsServicesAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfLcsServicesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 optionalAttributesOfLcsServicesMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfLcsServicesSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 4 valuesOfLcsServicesAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 valuesOfLcsServicesAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
