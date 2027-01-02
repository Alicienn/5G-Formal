import FiveG.Udm.Service

/-! The structured data types for the privacy of ranging and sidelink positioning (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the privacy of ranging and sidelink positioning: the attributes of each, with their presence and the circumstances that the text gives. -/
def rangingPrivacyTypes : List CommonType := [
  ⟨"RangingSlPrivacyData", "6.1.6.2.112", [
    free "rslppi" (one "Rslppi") "the indication on the privacy of ranging and sidelink positioning",
    free "rangingSlUnrelatedClass" (one "RangingSlUnrelatedClass") "the classes that do not depend on a call or session",
    free "rangingSlPlmnOperatorClasses" (many "RangingSlPlmnOperatorClass") "the operator classes", free "rangingSlEvtRptExpectedArea" (one "GeographicArea") "the area expected for event reports"], []⟩,
  ⟨"Rslppi", "6.1.6.2.113", [
    need "rangingSlPrivacyInd" (one "RangingSlPrivacyInd") "whether ranging and sidelink positioning is allowed", free "validTimePeriod" (one "ValidTimePeriod") "when the privacy indication is valid"], []⟩,
  ⟨"RangingSlUnrelatedClass", "6.1.6.2.114", [
    need "rangingSlDefaultUnrelatedClass" (one "RangingSlDefaultUnrelatedClass") "what applies to clients and AFs that are not identified",
    free "rangingSlExternalUnrelatedClass" (one "RangingSlExternalUnrelatedClass") "what applies to identified clients and AFs",
    free "rangingSlAppIDUnrelatedClasses" (many "RangingSlAppIDUnrelatedClass") "what applies to identified applications"], []⟩,
  ⟨"RangingSlPlmnOperatorClass", "6.1.6.2.115", [
    need "rangingSlLcsClientClass" (one "LcsClientClass") "the class of clients that may use ranging and sidelink positioning on the UE",
    need "lcsClientIds" (many "LcsClientId") "the clients of the class"], []⟩,
  ⟨"RangingSlDefaultUnrelatedClass", "6.1.6.2.116", [
    free "allowedGeographicArea" (many "GeographicArea") "the areas in which the service is allowed",
    free "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "what follows from the privacy check", free "codeWordInd" (one "CodeWordInd") "where a code word is checked",
    free "validTimePeriod" (one "ValidTimePeriod") "when the service is allowed",
    cond "codeWordList" (many "CodeWord") "the code words that the GMLC checks" [[gives "CODEWORD_CHECK_IN_GMLC" "codeWordInd"]]], []⟩,
  ⟨"RangingSlExternalUnrelatedClass", "6.1.6.2.117", [
    free "rangingSlLcsClientExternals" (many "RangingSlLcsClientExternal") "the clients of the list", free "rangingSlAfExternals" (many "RangingSlAfExternal") "the AFs of the list"], []⟩,
  ⟨"RangingSlAfExternal", "6.1.6.2.118", [
    free "afId" (one "AfId") "the AF", free "allowedGeographicArea" (many "GeographicArea") "the areas in which the service is allowed",
    free "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "what follows from the privacy check",
    free "validTimePeriod" (one "ValidTimePeriod") "when the service is allowed"], []⟩,
  ⟨"RangingSlLcsClientExternal", "6.1.6.2.119", [
    free "allowedGeographicArea" (many "GeographicArea") "the areas in which the service is allowed",
    free "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "what follows from the privacy check",
    free "validTimePeriod" (one "ValidTimePeriod") "when the service is allowed"], []⟩,
  ⟨"RangingSlAppIDUnrelatedClass", "6.1.6.2.120", [
    need "rangingSlAppID" (one "ApplicationId") "the application", free "allowedGeographicArea" (many "GeographicArea") "the areas in which the service is allowed",
    free "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "what follows from the privacy check", free "codeWordInd" (one "CodeWordInd") "where a code word is checked",
    free "validTimePeriod" (one "ValidTimePeriod") "when the service is allowed",
    cond "codeWordList" (many "CodeWord") "the code words that the GMLC checks" [[gives "CODEWORD_CHECK_IN_GMLC" "codeWordInd"]]], []⟩]

/-- The values that an attribute cannot take in the types for the privacy of ranging and sidelink positioning, in the case of the row. -/
def rangingPrivacyExcluded : List CommonCase := [
  ⟨"RangingSlAfExternal", "rangingSlPrivacyCheckRelatedAction", [], ["RANGINGSL_NOT_ALLOWED"]⟩, ⟨"RangingSlLcsClientExternal", "rangingSlPrivacyCheckRelatedAction", [], ["RANGINGSL_NOT_ALLOWED"]⟩,
  ⟨"RangingSlAppIDUnrelatedClass", "rangingSlPrivacyCheckRelatedAction", [], ["RANGINGSL_NOT_ALLOWED"]⟩]

/-- What the values of attributes in the types for the privacy of ranging and sidelink positioning mean, those of an absent attribute included, with an empty text. -/
def rangingPrivacyMeanings : List PolicyMeaning := [
  ⟨"RangingSlPrivacyData", "rslppi", "", "ranging and sidelink positioning is allowed for the UE", false⟩, ⟨"Rslppi", "validTimePeriod", "", "the privacy indication has no limit in time", false⟩,
  ⟨"RangingSlDefaultUnrelatedClass", "rangingSlPrivacyCheckRelatedAction", "", "the service is not allowed", false⟩,
  ⟨"RangingSlAfExternal", "rangingSlPrivacyCheckRelatedAction", "", "the service is allowed without notification", false⟩,
  ⟨"RangingSlLcsClientExternal", "rangingSlPrivacyCheckRelatedAction", "", "the service is allowed without notification", false⟩,
  ⟨"RangingSlAppIDUnrelatedClass", "rangingSlPrivacyCheckRelatedAction", "", "the service is allowed without notification", false⟩]

/-! ## The rules -/

/-- Every object of the types for the privacy of ranging and sidelink positioning is as its table says (`rangingPrivacyTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfRangingPrivacyHaveTheirAttributes : Rule (CommonValue "types of ranging privacy have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.112"⟩, ⟨"29.503", "6.1.6.2.113"⟩, ⟨"29.503", "6.1.6.2.114"⟩, ⟨"29.503", "6.1.6.2.115"⟩, ⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.117"⟩, ⟨"29.503", "6.1.6.2.118"⟩,
    ⟨"29.503", "6.1.6.2.119"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf rangingPrivacyTypes
  demands x := hasItsAttributes rangingPrivacyTypes x
  respected := { type := "Rslppi", value := readJson "{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}" }
  broken := { type := "Rslppi", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfRangingPrivacyHaveTheirAttributes.watch : Watch typesOfRangingPrivacyHaveTheirAttributes where read := sdmValues "types of ranging privacy have their attributes"

/-- In the types for the privacy of ranging and sidelink positioning, an attribute is there in each case for which its row calls for it (`needed` in `rangingPrivacyTypes`). -/
abbrev neededAttributesOfRangingPrivacyAreGiven : Rule (CommonValue "needed attributes of ranging privacy are given") where
  sources := [⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf rangingPrivacyTypes && !(neededIn rangingPrivacyTypes x).isEmpty
  demands x := (neededIn rangingPrivacyTypes x).all fun r => x.value.has r.name
  respected := { type := "RangingSlDefaultUnrelatedClass", value := readJson "{\"codeWordInd\":\"CODEWORD_CHECK_IN_GMLC\",\"codeWordList\":[\"abc\"]}" }
  broken := { type := "RangingSlDefaultUnrelatedClass", value := readJson "{\"codeWordInd\":\"CODEWORD_CHECK_IN_GMLC\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfRangingPrivacyAreGiven.watch : Watch neededAttributesOfRangingPrivacyAreGiven where read := sdmValues "needed attributes of ranging privacy are given"

/-- In the types for the privacy of ranging and sidelink positioning, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfRangingPrivacyMayBeGiven : Rule (CommonValue "optional attributes of ranging privacy may be given") where
  sources := [⟨"29.503", "6.1.6.2.112"⟩, ⟨"29.503", "6.1.6.2.113"⟩, ⟨"29.503", "6.1.6.2.114"⟩, ⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.117"⟩, ⟨"29.503", "6.1.6.2.118"⟩, ⟨"29.503", "6.1.6.2.119"⟩,
    ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf rangingPrivacyTypes && !(openIn rangingPrivacyTypes x).isEmpty
  demands x := (openIn rangingPrivacyTypes x).any fun r => x.value.has r.name
  respected := { type := "RangingSlPrivacyData", value := readJson "{\"rslppi\":{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}}" }
  broken := { type := "RangingSlPrivacyData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfRangingPrivacyMayBeGiven.watch : Watch optionalAttributesOfRangingPrivacyMayBeGiven where read := sdmValues "optional attributes of ranging privacy may be given"

/-- In the types for the privacy of ranging and sidelink positioning, an attribute that is there gives what its row names, as the sender knows it (`says` in `rangingPrivacyTypes`). -/
abbrev attributesOfRangingPrivacySayWhatIsKnown : Rule (CommonValue "attributes of ranging privacy say what is known") where
  sources := [⟨"29.503", "6.1.6.2.112"⟩, ⟨"29.503", "6.1.6.2.113"⟩, ⟨"29.503", "6.1.6.2.114"⟩, ⟨"29.503", "6.1.6.2.115"⟩, ⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.117"⟩, ⟨"29.503", "6.1.6.2.118"⟩,
    ⟨"29.503", "6.1.6.2.119"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf rangingPrivacyTypes && !(knownIn rangingPrivacyTypes x).isEmpty
  demands x := (knownIn rangingPrivacyTypes x).all (givesWhatIsKnown x)
  respected := { type := "RangingSlPrivacyData", value := readJson "{\"rslppi\":{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}}", known := [("the indication on the privacy of ranging and sidelink positioning", "{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}")] }
  broken := { type := "RangingSlPrivacyData", value := readJson "{\"rslppi\":{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}}", known := [("the indication on the privacy of ranging and sidelink positioning", "{\"other\":1}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfRangingPrivacySayWhatIsKnown.watch : Watch attributesOfRangingPrivacySayWhatIsKnown where read := sdmValues "attributes of ranging privacy say what is known"

/-- In the types for the privacy of ranging and sidelink positioning, an attribute that is there has none of the values that `rangingPrivacyExcluded` excludes in its case. -/
abbrev valuesOfRangingPrivacyAvoidWhatIsExcluded : Rule (CommonValue "values of ranging privacy avoid what is excluded") where
  sources := [⟨"29.503", "6.1.6.2.118"⟩, ⟨"29.503", "6.1.6.2.119"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(casesIn rangingPrivacyExcluded x).isEmpty
  demands x := (casesIn rangingPrivacyExcluded x).all fun c => !c.values.contains (x.text c.field)
  respected := { type := "RangingSlAfExternal", value := readJson "{\"rangingSlPrivacyCheckRelatedAction\":\"RANGINGSL_ALLOWED_WITH_NOTIFICATION\"}" }
  broken := { type := "RangingSlAfExternal", value := readJson "{\"rangingSlPrivacyCheckRelatedAction\":\"RANGINGSL_NOT_ALLOWED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfRangingPrivacyAvoidWhatIsExcluded.watch : Watch valuesOfRangingPrivacyAvoidWhatIsExcluded where read := sdmValues "values of ranging privacy avoid what is excluded"

/-- The sender who wants to say something with an attribute of the types for the privacy of ranging and sidelink positioning writes the value that means it, or leaves the attribute out where its absence means it (`rangingPrivacyMeanings`). -/
abbrev valuesOfRangingPrivacyAreWrittenWithTheirMeaning : Rule (CommonValue "values of ranging privacy are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.112"⟩, ⟨"29.503", "6.1.6.2.113"⟩, ⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.118"⟩, ⟨"29.503", "6.1.6.2.119"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn rangingPrivacyMeanings x).isEmpty
  demands x := saysWhatIsWanted rangingPrivacyMeanings x
  respected := { type := "RangingSlPrivacyData", value := readJson "{}", known := [("meaning of rslppi", "ranging and sidelink positioning is allowed for the UE")] }
  broken := { type := "RangingSlPrivacyData", value := readJson "{\"rslppi\":{\"rangingSlPrivacyInd\":\"RANGINGSL_DISALLOWED\"}}", known := [("meaning of rslppi", "ranging and sidelink positioning is allowed for the UE")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfRangingPrivacyAreWrittenWithTheirMeaning.watch : Watch valuesOfRangingPrivacyAreWrittenWithTheirMeaning where read := sdmValues "values of ranging privacy are written with their meaning"

/-- The receiver takes from an attribute of the types for the privacy of ranging and sidelink positioning, or from its absence, what the table says (`rangingPrivacyMeanings`). -/
abbrev valuesOfRangingPrivacyAreReadWithTheirMeaning : Rule (CommonConclusion "values of ranging privacy are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.112"⟩, ⟨"29.503", "6.1.6.2.113"⟩, ⟨"29.503", "6.1.6.2.116"⟩, ⟨"29.503", "6.1.6.2.118"⟩, ⟨"29.503", "6.1.6.2.119"⟩, ⟨"29.503", "6.1.6.2.120"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead rangingPrivacyMeanings x).isEmpty
  demands x := (meaningsRead rangingPrivacyMeanings x).any fun m => x.result == m.says
  respected := { type := "RangingSlPrivacyData", value := readJson "{}", field := "rslppi", result := "ranging and sidelink positioning is allowed for the UE" }
  broken := { type := "RangingSlPrivacyData", value := readJson "{}", field := "rslppi", result := "nothing at all" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfRangingPrivacyAreReadWithTheirMeaning.watch : Watch valuesOfRangingPrivacyAreReadWithTheirMeaning where read := commonConclusions "values of ranging privacy are read with their meaning"

/-! ## The subject -/

def rangingPrivacySubject : Subject where
  title := "5G UDM subscriber data: the privacy of ranging and sidelink positioning"
  members := [⟨typesOfRangingPrivacyHaveTheirAttributes.watch⟩, ⟨neededAttributesOfRangingPrivacyAreGiven.watch⟩, ⟨optionalAttributesOfRangingPrivacyMayBeGiven.watch⟩,
    ⟨attributesOfRangingPrivacySayWhatIsKnown.watch⟩, ⟨valuesOfRangingPrivacyAvoidWhatIsExcluded.watch⟩, ⟨valuesOfRangingPrivacyAreWrittenWithTheirMeaning.watch⟩,
    ⟨valuesOfRangingPrivacyAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfRangingPrivacyHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfRangingPrivacyAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 optionalAttributesOfRangingPrivacyMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfRangingPrivacySayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 5 valuesOfRangingPrivacyAvoidWhatIsExcluded.respected ++ SmPolicy.courseOfPolicyValue 6 valuesOfRangingPrivacyAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 7 valuesOfRangingPrivacyAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
