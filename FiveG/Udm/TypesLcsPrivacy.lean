import FiveG.Udm.Service

/-! The structured data types for the privacy of the location (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the privacy of the location: the attributes of each, with their presence and the circumstances that the text gives. -/
def lcsPrivacyTypes : List CommonType := [
  ⟨"LcsPrivacyData", "6.1.6.2.42", [
    free "lpi" (one "Lpi") "the indication on the privacy of the location", free "unrelatedClass" (one "UnrelatedClass") "the classes that do not depend on a call or session",
    free "plmnOperatorClasses" (many "PlmnOperatorClass") "the operator classes", free "evtRptExpectedArea" (one "GeographicArea") "the area expected for event reports",
    offer "areaUsageInd" (one "AreaUsageInd") "whether the UE reports inside or outside the area" [[has "evtRptExpectedArea"]],
    free "upLocRepIndAf" (one "UpLocRepIndAf") "whether the UE may report location events over the user plane to a client or an AF"], []⟩,
  ⟨"Lpi", "6.1.6.2.43", [
    need "locationPrivacyInd" (one "LocationPrivacyInd") "whether the location is allowed", free "validTimePeriod" (one "ValidTimePeriod") "when the privacy indication is valid"], []⟩,
  ⟨"UnrelatedClass", "6.1.6.2.44", [
    need "defaultUnrelatedClass" (one "DefaultUnrelatedClass") "what applies to clients and AFs that are not identified",
    free "externalUnrelatedClass" (one "ExternalUnrelatedClass") "what applies to identified clients, AFs and groups of clients",
    free "serviceTypeUnrelatedClasses" (many "ServiceTypeUnrelatedClass") "what applies to identified service types"], []⟩,
  ⟨"PlmnOperatorClass", "6.1.6.2.45", [
    need "lcsClientClass" (one "LcsClientClass") "the class of clients that may locate the UE", need "lcsClientIds" (many "LcsClientId") "the clients of the class"], []⟩,
  ⟨"ValidTimePeriod", "6.1.6.2.46", [
    free "startTime" (one "DateTime") "when the period starts", free "endTime" (one "DateTime") "when the period ends"], []⟩,
  ⟨"ExternalUnrelatedClass", "6.1.6.2.62", [
    free "lcsClientExternals" (many "LcsClientExternal") "the clients of the list", free "afExternals" (many "AfExternal") "the AFs of the list",
    free "lcsClientGroupExternals" (many "LcsClientGroupExternal") "the groups of clients of the list"], []⟩,
  ⟨"AfExternal", "6.1.6.2.63", [
    free "afId" (one "AfId") "the AF", free "allowedGeographicArea" (many "GeographicArea") "the areas in which the positioning is allowed",
    free "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "what follows from the privacy check", free "validTimePeriod" (one "ValidTimePeriod") "when the positioning is allowed"], []⟩,
  ⟨"LcsClientExternal", "6.1.6.2.64", [
    free "allowedGeographicArea" (many "GeographicArea") "the areas in which the positioning is allowed",
    free "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "what follows from the privacy check", free "validTimePeriod" (one "ValidTimePeriod") "when the positioning is allowed"], []⟩,
  ⟨"LcsClientGroupExternal", "6.1.6.2.65", [
    free "lcsClientGroupId" (one "ExtGroupId") "the group of clients", free "allowedGeographicArea" (many "GeographicArea") "the areas in which the positioning is allowed",
    free "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "what follows from the privacy check", free "validTimePeriod" (one "ValidTimePeriod") "when the positioning is allowed"], []⟩,
  ⟨"ServiceTypeUnrelatedClass", "6.1.6.2.66", [
    need "serviceType" (one "LcsServiceType") "the service type", free "allowedGeographicArea" (many "GeographicArea") "the areas in which the positioning is allowed",
    free "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "what follows from the privacy check", free "codeWordInd" (one "CodeWordInd") "where a code word is checked",
    free "validTimePeriod" (one "ValidTimePeriod") "when the positioning is allowed",
    cond "codeWordList" (many "CodeWord") "the code words that the GMLC checks" [[gives "CODEWORD_CHECK_IN_GMLC" "codeWordInd"]]], []⟩,
  ⟨"DefaultUnrelatedClass", "6.1.6.2.68", [
    free "allowedGeographicArea" (many "GeographicArea") "the areas in which the positioning is allowed",
    free "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "what follows from the privacy check", free "codeWordInd" (one "CodeWordInd") "where a code word is checked",
    free "validTimePeriod" (one "ValidTimePeriod") "when the positioning is allowed",
    cond "codeWordList" (many "CodeWord") "the code words that the GMLC checks" [[gives "CODEWORD_CHECK_IN_GMLC" "codeWordInd"]]], []⟩]

/-- The values that an attribute cannot take in the types for the privacy of the location, in the case of the row. -/
def lcsPrivacyExcluded : List CommonCase := [
  ⟨"AfExternal", "privacyCheckRelatedAction", [], ["LOCATION_NOT_ALLOWED"]⟩, ⟨"LcsClientExternal", "privacyCheckRelatedAction", [], ["LOCATION_NOT_ALLOWED"]⟩,
  ⟨"LcsClientGroupExternal", "privacyCheckRelatedAction", [], ["LOCATION_NOT_ALLOWED"]⟩, ⟨"ServiceTypeUnrelatedClass", "privacyCheckRelatedAction", [], ["LOCATION_NOT_ALLOWED"]⟩,
  ⟨"DefaultUnrelatedClass", "privacyCheckRelatedAction", [], ["LOCATION_ALLOWED_WITH_NOTIFICATION"]⟩]

/-- What the values of attributes in the types for the privacy of the location mean, those of an absent attribute included, with an empty text. -/
def lcsPrivacyMeanings : List PolicyMeaning := [
  ⟨"LcsPrivacyData", "lpi", "", "the location of the UE is allowed", false⟩, ⟨"LcsPrivacyData", "areaUsageInd", "", "the UE reports inside the area", false⟩,
  ⟨"LcsPrivacyData", "upLocRepIndAf", "", "the UE must not report location events over the user plane to a client or an AF", false⟩,
  ⟨"Lpi", "validTimePeriod", "", "the privacy indication has no limit in time", false⟩, ⟨"ValidTimePeriod", "startTime", "", "the period starts at once", false⟩,
  ⟨"ValidTimePeriod", "endTime", "", "the period has no end", false⟩, ⟨"AfExternal", "privacyCheckRelatedAction", "", "the location is allowed without notification", false⟩,
  ⟨"LcsClientExternal", "privacyCheckRelatedAction", "", "the location is allowed without notification", false⟩,
  ⟨"LcsClientGroupExternal", "privacyCheckRelatedAction", "", "the location is allowed without notification", false⟩,
  ⟨"ServiceTypeUnrelatedClass", "privacyCheckRelatedAction", "", "the location is allowed without notification", false⟩,
  ⟨"DefaultUnrelatedClass", "privacyCheckRelatedAction", "", "the location is not allowed", false⟩]

/-! ## The rules -/

/-- Every object of the types for the privacy of the location is as its table says (`lcsPrivacyTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfLcsPrivacyHaveTheirAttributes : Rule (CommonValue "types of lcs privacy have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩, ⟨"29.503", "6.1.6.2.43"⟩, ⟨"29.503", "6.1.6.2.44"⟩, ⟨"29.503", "6.1.6.2.45"⟩, ⟨"29.503", "6.1.6.2.46"⟩, ⟨"29.503", "6.1.6.2.62"⟩, ⟨"29.503", "6.1.6.2.63"⟩,
    ⟨"29.503", "6.1.6.2.64"⟩, ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩, ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes
  demands x := hasItsAttributes lcsPrivacyTypes x
  respected := { type := "Lpi", value := readJson "{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}" }
  broken := { type := "Lpi", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfLcsPrivacyHaveTheirAttributes.watch : Watch typesOfLcsPrivacyHaveTheirAttributes where read := sdmValues "types of lcs privacy have their attributes"

/-- In the types for the privacy of the location, an attribute is there in each case for which its row calls for it (`needed` in `lcsPrivacyTypes`). -/
abbrev neededAttributesOfLcsPrivacyAreGiven : Rule (CommonValue "needed attributes of lcs privacy are given") where
  sources := [⟨"29.503", "6.1.6.2.66"⟩, ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes && !(neededIn lcsPrivacyTypes x).isEmpty
  demands x := (neededIn lcsPrivacyTypes x).all fun r => x.value.has r.name
  respected := { type := "ServiceTypeUnrelatedClass", value := readJson "{\"serviceType\":1,\"codeWordInd\":\"CODEWORD_CHECK_IN_GMLC\",\"codeWordList\":[\"abc\"]}" }
  broken := { type := "ServiceTypeUnrelatedClass", value := readJson "{\"serviceType\":1,\"codeWordInd\":\"CODEWORD_CHECK_IN_GMLC\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfLcsPrivacyAreGiven.watch : Watch neededAttributesOfLcsPrivacyAreGiven where read := sdmValues "needed attributes of lcs privacy are given"

/-- In the types for the privacy of the location, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `lcsPrivacyTypes`). -/
abbrev attributesOfLcsPrivacyStayInTheirCase : Rule (CommonValue "attributes of lcs privacy stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes && !(shutOutIn lcsPrivacyTypes x).isEmpty
  demands x := (shutOutIn lcsPrivacyTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "LcsPrivacyData", value := readJson "{}" }
  broken := { type := "LcsPrivacyData", value := readJson "{\"areaUsageInd\":\"INSIDE_REPORTING\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLcsPrivacyStayInTheirCase.watch : Watch attributesOfLcsPrivacyStayInTheirCase where read := sdmValues "attributes of lcs privacy stay in their case"

/-- In the types for the privacy of the location, an attribute with a case of its own may be given in this case (`offered` in `lcsPrivacyTypes`). -/
abbrev attributesOfLcsPrivacyMayBeGivenInTheirCase : Rule (CommonValue "attributes of lcs privacy may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes && !(offeredIn lcsPrivacyTypes x).isEmpty
  demands x := (offeredIn lcsPrivacyTypes x).any fun r => x.value.has r.name
  respected := { type := "LcsPrivacyData", value := readJson "{\"evtRptExpectedArea\":{\"shape\":\"POINT\",\"point\":{\"lon\":2.3,\"lat\":48.8}},\"areaUsageInd\":\"INSIDE_REPORTING\"}" }
  broken := { type := "LcsPrivacyData", value := readJson "{\"evtRptExpectedArea\":{\"shape\":\"POINT\",\"point\":{\"lon\":2.3,\"lat\":48.8}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLcsPrivacyMayBeGivenInTheirCase.watch : Watch attributesOfLcsPrivacyMayBeGivenInTheirCase where read := sdmValues "attributes of lcs privacy may be given in their case"

/-- In the types for the privacy of the location, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfLcsPrivacyMayBeGiven : Rule (CommonValue "optional attributes of lcs privacy may be given") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩, ⟨"29.503", "6.1.6.2.43"⟩, ⟨"29.503", "6.1.6.2.44"⟩, ⟨"29.503", "6.1.6.2.46"⟩, ⟨"29.503", "6.1.6.2.62"⟩, ⟨"29.503", "6.1.6.2.63"⟩, ⟨"29.503", "6.1.6.2.64"⟩,
    ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩, ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes && !(openIn lcsPrivacyTypes x).isEmpty
  demands x := (openIn lcsPrivacyTypes x).any fun r => x.value.has r.name
  respected := { type := "LcsPrivacyData", value := readJson "{\"lpi\":{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}}" }
  broken := { type := "LcsPrivacyData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfLcsPrivacyMayBeGiven.watch : Watch optionalAttributesOfLcsPrivacyMayBeGiven where read := sdmValues "optional attributes of lcs privacy may be given"

/-- In the types for the privacy of the location, an attribute that is there gives what its row names, as the sender knows it (`says` in `lcsPrivacyTypes`). -/
abbrev attributesOfLcsPrivacySayWhatIsKnown : Rule (CommonValue "attributes of lcs privacy say what is known") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩, ⟨"29.503", "6.1.6.2.43"⟩, ⟨"29.503", "6.1.6.2.44"⟩, ⟨"29.503", "6.1.6.2.45"⟩, ⟨"29.503", "6.1.6.2.46"⟩, ⟨"29.503", "6.1.6.2.62"⟩, ⟨"29.503", "6.1.6.2.63"⟩,
    ⟨"29.503", "6.1.6.2.64"⟩, ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩, ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf lcsPrivacyTypes && !(knownIn lcsPrivacyTypes x).isEmpty
  demands x := (knownIn lcsPrivacyTypes x).all (givesWhatIsKnown x)
  respected := { type := "LcsPrivacyData", value := readJson "{\"lpi\":{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}}", known := [("the indication on the privacy of the location", "{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}")] }
  broken := { type := "LcsPrivacyData", value := readJson "{\"lpi\":{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}}", known := [("the indication on the privacy of the location", "{\"other\":1}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLcsPrivacySayWhatIsKnown.watch : Watch attributesOfLcsPrivacySayWhatIsKnown where read := sdmValues "attributes of lcs privacy say what is known"

/-- In the types for the privacy of the location, an attribute that is there has none of the values that `lcsPrivacyExcluded` excludes in its case. -/
abbrev valuesOfLcsPrivacyAvoidWhatIsExcluded : Rule (CommonValue "values of lcs privacy avoid what is excluded") where
  sources := [⟨"29.503", "6.1.6.2.63"⟩, ⟨"29.503", "6.1.6.2.64"⟩, ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩, ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(casesIn lcsPrivacyExcluded x).isEmpty
  demands x := (casesIn lcsPrivacyExcluded x).all fun c => !c.values.contains (x.text c.field)
  respected := { type := "AfExternal", value := readJson "{\"privacyCheckRelatedAction\":\"LOCATION_ALLOWED_WITH_NOTIFICATION\"}" }
  broken := { type := "AfExternal", value := readJson "{\"privacyCheckRelatedAction\":\"LOCATION_NOT_ALLOWED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLcsPrivacyAvoidWhatIsExcluded.watch : Watch valuesOfLcsPrivacyAvoidWhatIsExcluded where read := sdmValues "values of lcs privacy avoid what is excluded"

/-- The sender who wants to say something with an attribute of the types for the privacy of the location writes the value that means it, or leaves the attribute out where its absence means it (`lcsPrivacyMeanings`). -/
abbrev valuesOfLcsPrivacyAreWrittenWithTheirMeaning : Rule (CommonValue "values of lcs privacy are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩, ⟨"29.503", "6.1.6.2.43"⟩, ⟨"29.503", "6.1.6.2.46"⟩, ⟨"29.503", "6.1.6.2.63"⟩, ⟨"29.503", "6.1.6.2.64"⟩, ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩,
    ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn lcsPrivacyMeanings x).isEmpty
  demands x := saysWhatIsWanted lcsPrivacyMeanings x
  respected := { type := "LcsPrivacyData", value := readJson "{}", known := [("meaning of lpi", "the location of the UE is allowed")] }
  broken := { type := "LcsPrivacyData", value := readJson "{\"lpi\":{\"locationPrivacyInd\":\"LOCATION_DISALLOWED\"}}", known := [("meaning of lpi", "the location of the UE is allowed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLcsPrivacyAreWrittenWithTheirMeaning.watch : Watch valuesOfLcsPrivacyAreWrittenWithTheirMeaning where read := sdmValues "values of lcs privacy are written with their meaning"

/-- The receiver takes from an attribute of the types for the privacy of the location, or from its absence, what the table says (`lcsPrivacyMeanings`). -/
abbrev valuesOfLcsPrivacyAreReadWithTheirMeaning : Rule (CommonConclusion "values of lcs privacy are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.42"⟩, ⟨"29.503", "6.1.6.2.43"⟩, ⟨"29.503", "6.1.6.2.46"⟩, ⟨"29.503", "6.1.6.2.63"⟩, ⟨"29.503", "6.1.6.2.64"⟩, ⟨"29.503", "6.1.6.2.65"⟩, ⟨"29.503", "6.1.6.2.66"⟩,
    ⟨"29.503", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead lcsPrivacyMeanings x).isEmpty
  demands x := (meaningsRead lcsPrivacyMeanings x).any fun m => x.result == m.says
  respected := { type := "LcsPrivacyData", value := readJson "{}", field := "lpi", result := "the location of the UE is allowed" }
  broken := { type := "LcsPrivacyData", value := readJson "{}", field := "lpi", result := "nothing at all" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLcsPrivacyAreReadWithTheirMeaning.watch : Watch valuesOfLcsPrivacyAreReadWithTheirMeaning where read := commonConclusions "values of lcs privacy are read with their meaning"

/-! ## The subject -/

def lcsPrivacySubject : Subject where
  title := "5G UDM subscriber data: the privacy of the location"
  members := [⟨typesOfLcsPrivacyHaveTheirAttributes.watch⟩, ⟨neededAttributesOfLcsPrivacyAreGiven.watch⟩, ⟨attributesOfLcsPrivacyStayInTheirCase.watch⟩, ⟨attributesOfLcsPrivacyMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfLcsPrivacyMayBeGiven.watch⟩, ⟨attributesOfLcsPrivacySayWhatIsKnown.watch⟩, ⟨valuesOfLcsPrivacyAvoidWhatIsExcluded.watch⟩,
    ⟨valuesOfLcsPrivacyAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfLcsPrivacyAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfLcsPrivacyHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfLcsPrivacyAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfLcsPrivacyStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfLcsPrivacyMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfLcsPrivacyMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfLcsPrivacySayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfLcsPrivacyAvoidWhatIsExcluded.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfLcsPrivacyAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfLcsPrivacyAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
