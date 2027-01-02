import FiveG.Udm.Service

/-! The structured data types for the special operation of a UE (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the special operation of a UE: the attributes of each, with their presence and the circumstances that the text gives. -/
def specialOperationTypes : List CommonType := [
  ⟨"MbsrOperationAllowed", "6.1.6.2.103", [
    { name := "mbsrOperationAllowedInd", form := .flagValue, says := "whether the UE may operate as a mobile base station relay", optional := true, needed := [[mbsrAllowed]] },
    offer "mbsrLocationInfo" (one "MbsrLocationInfo") "the places to which the operation as a relay is limited" [[mbsrAllowed]],
    offer "mbsrTimeInfo" (one "MbsrTimeInfo") "the times to which the operation as a relay is limited" [[mbsrAllowed]]], []⟩,
  ⟨"MbsrLocationInfo", "6.1.6.2.109", [
    loose "mbsrLocation" (many "Tai") "the tracking areas for the operation as a relay", loose "mbsrLocationAreas" (many "AreaCode") "the area codes for the operation as a relay"], []⟩,
  ⟨"MbsrTimeInfo", "6.1.6.2.110", [
    free "mbsrTimeWindow" (many "ValidTimePeriod") "when the operation as a relay starts and ends", free "mbsrRecurTime" (many "RecurTime") "the repeated periods for the operation as a relay"], []⟩,
  ⟨"RecurTime", "6.1.6.2.111", [
    free "recurTimeWindow" (one "ValidTimePeriod") "when a period that comes again starts and ends", free "recurType" (one "RecurType") "how the period comes again",
    offer "recurMonth" (many "MonthOfYear") "the months in which the period comes again" [[gives "YEARLY" "recurType"]],
    offer "recurWeek" (.listFrom 1 none (.whole (some 1) (some 64))) "the numbers of the weeks in which the period comes again" [[gives "MONTHLY_BY_DAY" "recurType"]],
    offer "recurDay" (many "DayOfWeek") "the days of the week on which the period comes again" [[gives "WEEKLY" "recurType"], [gives "MONTHLY_BY_DAY" "recurType"]],
    offer "recurDate" (many "DateTime") "the dates on which the period comes again" [[gives "MONTHLY_BY_DATE" "recurType"], [gives "YEARLY" "recurType"]],
    free "recurEndTime" (one "DateTime") "when the period stops coming again"], []⟩,
  ⟨"AerialUeSubscriptionInfo", "6.1.6.2.78", [
    need "aerialUeInd" (one "AerialUeIndication") "whether the UE may use the aerial service",
    cond "3gppUavId" (one "Gpsi") "the identity of the aerial vehicle as an external identifier" [[gives "AERIAL_UE_ALLOWED" "aerialUeInd"]]], []⟩]

/-- What the attributes of one object ask of each other, in the types for the special operation of a UE. -/
def specialOperationBonds : List PolicyBond := [
  ⟨"MbsrLocationInfo", [], .oneOnly ["mbsrLocation", "mbsrLocationAreas"]⟩]

/-- What the values of attributes in the types for the special operation of a UE mean, those of an absent attribute included, with an empty text. -/
def specialOperationMeanings : List PolicyMeaning := [
  ⟨"MbsrOperationAllowed", "mbsrOperationAllowedInd", "true", "the UE may operate as a mobile base station relay", false⟩,
  ⟨"MbsrOperationAllowed", "mbsrOperationAllowedInd", "false", "the UE may not operate as a mobile base station relay", false⟩,
  ⟨"MbsrOperationAllowed", "mbsrOperationAllowedInd", "", "the UE may not operate as a mobile base station relay", false⟩]

/-! ## The rules -/

/-- Every object of the types for the special operation of a UE is as its table says (`specialOperationTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSpecialOperationHaveTheirAttributes : Rule (CommonValue "types of special operation have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.78"⟩, ⟨"29.503", "6.1.6.2.103"⟩, ⟨"29.503", "6.1.6.2.109"⟩, ⟨"29.503", "6.1.6.2.110"⟩, ⟨"29.503", "6.1.6.2.111"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes
  demands x := hasItsAttributes specialOperationTypes x
  respected := { type := "AerialUeSubscriptionInfo", value := readJson "{\"aerialUeInd\":\"AERIAL_UE_ALLOWED\",\"3gppUavId\":\"msisdn-33612345678\"}" }
  broken := { type := "AerialUeSubscriptionInfo", value := readJson "{\"3gppUavId\":\"msisdn-33612345678\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSpecialOperationHaveTheirAttributes.watch : Watch typesOfSpecialOperationHaveTheirAttributes where read := sdmValues "types of special operation have their attributes"

/-- In the types for the special operation of a UE, an attribute is there in each case for which its row calls for it (`needed` in `specialOperationTypes`). -/
abbrev neededAttributesOfSpecialOperationAreGiven : Rule (CommonValue "needed attributes of special operation are given") where
  sources := [⟨"29.503", "6.1.6.2.78"⟩, ⟨"29.503", "6.1.6.2.103"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes && !(neededIn specialOperationTypes x).isEmpty
  demands x := (neededIn specialOperationTypes x).all fun r => x.value.has r.name
  respected := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", told := [(mbsrAllowed, true)] }
  broken := { type := "MbsrOperationAllowed", value := readJson "{}", told := [(mbsrAllowed, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSpecialOperationAreGiven.watch : Watch neededAttributesOfSpecialOperationAreGiven where read := sdmValues "needed attributes of special operation are given"

/-- In the types for the special operation of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `specialOperationTypes`). -/
abbrev attributesOfSpecialOperationStayInTheirCase : Rule (CommonValue "attributes of special operation stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.103"⟩, ⟨"29.503", "6.1.6.2.111"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes && !(shutOutIn specialOperationTypes x).isEmpty
  demands x := (shutOutIn specialOperationTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "MbsrOperationAllowed", value := readJson "{}", told := [(mbsrAllowed, false)] }
  broken := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrLocationInfo\":{\"mbsrLocation\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0a1b\"}]}}", told := [(mbsrAllowed, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSpecialOperationStayInTheirCase.watch : Watch attributesOfSpecialOperationStayInTheirCase where read := sdmValues "attributes of special operation stay in their case"

/-- In the types for the special operation of a UE, an attribute with a case of its own may be given in this case (`offered` in `specialOperationTypes`). -/
abbrev attributesOfSpecialOperationMayBeGivenInTheirCase : Rule (CommonValue "attributes of special operation may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.103"⟩, ⟨"29.503", "6.1.6.2.111"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes && !(offeredIn specialOperationTypes x).isEmpty
  demands x := (offeredIn specialOperationTypes x).any fun r => x.value.has r.name
  respected := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true,\"mbsrLocationInfo\":{\"mbsrLocation\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0a1b\"}]}}", told := [(mbsrAllowed, true)] }
  broken := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", told := [(mbsrAllowed, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSpecialOperationMayBeGivenInTheirCase.watch : Watch attributesOfSpecialOperationMayBeGivenInTheirCase where read := sdmValues "attributes of special operation may be given in their case"

/-- In the types for the special operation of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSpecialOperationMayBeGiven : Rule (CommonValue "optional attributes of special operation may be given") where
  sources := [⟨"29.503", "6.1.6.2.103"⟩, ⟨"29.503", "6.1.6.2.110"⟩, ⟨"29.503", "6.1.6.2.111"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes && !(openIn specialOperationTypes x).isEmpty
  demands x := (openIn specialOperationTypes x).any fun r => x.value.has r.name
  respected := { type := "MbsrTimeInfo", value := readJson "{\"mbsrTimeWindow\":[{}]}" }
  broken := { type := "MbsrTimeInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSpecialOperationMayBeGiven.watch : Watch optionalAttributesOfSpecialOperationMayBeGiven where read := sdmValues "optional attributes of special operation may be given"

/-- In the types for the special operation of a UE, an attribute that is there gives what its row names, as the sender knows it (`says` in `specialOperationTypes`). -/
abbrev attributesOfSpecialOperationSayWhatIsKnown : Rule (CommonValue "attributes of special operation say what is known") where
  sources := [⟨"29.503", "6.1.6.2.78"⟩, ⟨"29.503", "6.1.6.2.103"⟩, ⟨"29.503", "6.1.6.2.109"⟩, ⟨"29.503", "6.1.6.2.110"⟩, ⟨"29.503", "6.1.6.2.111"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf specialOperationTypes && !(knownIn specialOperationTypes x).isEmpty
  demands x := (knownIn specialOperationTypes x).all (givesWhatIsKnown x)
  respected := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", known := [("whether the UE may operate as a mobile base station relay", "true")] }
  broken := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", known := [("whether the UE may operate as a mobile base station relay", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSpecialOperationSayWhatIsKnown.watch : Watch attributesOfSpecialOperationSayWhatIsKnown where read := sdmValues "attributes of special operation say what is known"

/-- In the types for the special operation of a UE, the attributes of an object keep to what the text asks of them together (`specialOperationBonds`). -/
abbrev attributesOfSpecialOperationKeepTheirBonds : Rule (CommonValue "attributes of special operation keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.109"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(bondsFor specialOperationBonds x).isEmpty
  demands x := (bondsFor specialOperationBonds x).all (bondHolds x)
  respected := { type := "MbsrLocationInfo", value := readJson "{\"mbsrLocationAreas\":[\"a1\"]}" }
  broken := { type := "MbsrLocationInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSpecialOperationKeepTheirBonds.watch : Watch attributesOfSpecialOperationKeepTheirBonds where read := sdmValues "attributes of special operation keep their bonds"

/-- The sender who wants to say something with an attribute of the types for the special operation of a UE writes the value that means it, or leaves the attribute out where its absence means it (`specialOperationMeanings`). -/
abbrev valuesOfSpecialOperationAreWrittenWithTheirMeaning : Rule (CommonValue "values of special operation are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.103"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meantIn specialOperationMeanings x).isEmpty
  demands x := saysWhatIsWanted specialOperationMeanings x
  respected := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", known := [("meaning of mbsrOperationAllowedInd", "the UE may operate as a mobile base station relay")] }
  broken := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":false}", known := [("meaning of mbsrOperationAllowedInd", "the UE may operate as a mobile base station relay")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSpecialOperationAreWrittenWithTheirMeaning.watch : Watch valuesOfSpecialOperationAreWrittenWithTheirMeaning where read := sdmValues "values of special operation are written with their meaning"

/-- The receiver takes from an attribute of the types for the special operation of a UE, or from its absence, what the table says (`specialOperationMeanings`). -/
abbrev valuesOfSpecialOperationAreReadWithTheirMeaning : Rule (CommonConclusion "values of special operation are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.103"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meaningsRead specialOperationMeanings x).isEmpty
  demands x := (meaningsRead specialOperationMeanings x).any fun m => x.result == m.says
  respected := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", field := "mbsrOperationAllowedInd", result := "the UE may operate as a mobile base station relay" }
  broken := { type := "MbsrOperationAllowed", value := readJson "{\"mbsrOperationAllowedInd\":true}", field := "mbsrOperationAllowedInd", result := "the UE may not operate as a mobile base station relay" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSpecialOperationAreReadWithTheirMeaning.watch : Watch valuesOfSpecialOperationAreReadWithTheirMeaning where read := commonConclusions "values of special operation are read with their meaning"

/-! ## The subject -/

def specialOperationSubject : Subject where
  title := "5G UDM subscriber data: the special operation of a UE"
  members := [⟨typesOfSpecialOperationHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSpecialOperationAreGiven.watch⟩, ⟨attributesOfSpecialOperationStayInTheirCase.watch⟩,
    ⟨attributesOfSpecialOperationMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfSpecialOperationMayBeGiven.watch⟩, ⟨attributesOfSpecialOperationSayWhatIsKnown.watch⟩,
    ⟨attributesOfSpecialOperationKeepTheirBonds.watch⟩, ⟨valuesOfSpecialOperationAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSpecialOperationAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSpecialOperationHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSpecialOperationAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSpecialOperationStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSpecialOperationMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfSpecialOperationMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfSpecialOperationSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfSpecialOperationKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfSpecialOperationAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfSpecialOperationAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
