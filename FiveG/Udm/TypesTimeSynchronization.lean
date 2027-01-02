import FiveG.Udm.Service

/-! The structured data types for time synchronization (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for time synchronization: the attributes of each, with their presence and the circumstances that the text gives. -/
def timeSynchronizationTypes : List CommonType := [
  ⟨"TimeSyncData", "6.1.6.2.89", [
    need "authorized" .flagValue "whether the time synchronization over the access stratum is authorized",
    free "uuTimeSyncErrBdgt" (one "Uinteger") "the error budget over the radio interface, in nanoseconds", free "tempVals" (many "TemporalValidity") "when the service starts and stops",
    free "coverageArea" (many "Tai") "the tracking areas of the service", free "clockQualityDetailLevel" (one "ClockQualityDetailLevel") "which information on the clock quality the UE gets",
    free "clockQualityAcceptanceCriterion" (one "ClockQualityAcceptanceCriterion") "when the clock quality is acceptable"], []⟩,
  ⟨"TimeSyncSubscriptionData", "6.1.6.2.90", [
    need "afReqAuthorizations" (one "AfRequestAuthorization") "whether the UE may have time synchronization that an AF asks for",
    need "serviceIds" (many "TimeSyncServiceId") "the time synchronization services of the subscription"], []⟩,
  ⟨"AfRequestAuthorization", "6.1.6.2.91", [
    loose "gptpAllowedInfoList" (many "GptpAllowedInfo") "whether services with gPTP are allowed, item by item",
    loose "astiAllowedInfo" (one "AstiAllowedInfo") "whether services over the access stratum are allowed"], []⟩,
  ⟨"TimeSyncServiceId", "6.1.6.2.92", [
    loose "dnn" (one "Dnn") "the DNN of the service", loose "sNssai" (one "Snssai") "the slice of the service", need "reference" words "the configuration of the PTP instance",
    free "tempVals" (many "TemporalValidity") "when the service starts and stops", free "coverageArea" (many "Tai") "the coverage area of the service",
    free "uuTimeSyncErrBdgt" (one "Uinteger") "the error budget over the radio interface, in nanoseconds"], []⟩,
  ⟨"GptpAllowedInfo", "6.1.6.2.107", [
    free "dnn" (one "Dnn") "the DNN of the item", free "sNssai" (one "Snssai") "the slice of the item", need "gptpAllowed" .flagValue "whether the service with gPTP is allowed",
    offer "coverageArea" (many "Tai") "where the service is allowed" [[saysTrue "gptpAllowed"]],
    offer "uuTimeSyncErrBdgt" (one "Uinteger") "the error budget that is allowed over the radio interface, in nanoseconds" [[saysTrue "gptpAllowed"]],
    offer "tempVals" (many "TemporalValidity") "when the service is allowed" [[saysTrue "gptpAllowed"]], free "acceptableInd" .flagValue "whether the clock quality is acceptable to the UE",
    offer "clockQualityAcceptanceCriteria" (one "ClockQualityAcceptanceCriterion") "the criteria of the clock quality that the AF may ask for" [[saysTrue "acceptableInd"]]], []⟩,
  ⟨"AstiAllowedInfo", "6.1.6.2.108", [
    need "astiAllowed" .flagValue "whether the service over the access stratum is allowed", offer "coverageArea" (many "Tai") "where the service is allowed" [[saysTrue "astiAllowed"]],
    offer "uuTimeSyncErrBdgt" (one "Uinteger") "the error budget that is allowed over the radio interface, in nanoseconds" [[saysTrue "astiAllowed"]],
    offer "tempVals" (many "TemporalValidity") "when the service is allowed" [[saysTrue "astiAllowed"]], free "clockQualityMetricsInd" .flagValue "whether the UE gets metrics of the clock quality",
    free "acceptableInd" .flagValue "whether the clock quality is acceptable to the UE",
    offer "clockQualityAcceptanceCriteria" (one "ClockQualityAcceptanceCriterion") "the criteria of the clock quality that the AF may ask for" [[saysTrue "acceptableInd"]]], []⟩]

/-- What the attributes of one object ask of each other, in the types for time synchronization. -/
def timeSynchronizationBonds : List PolicyBond := [
  ⟨"AfRequestAuthorization", [], .oneOnly ["gptpAllowedInfoList", "astiAllowedInfo"]⟩, ⟨"TimeSyncServiceId", [], .someOf ["dnn", "sNssai"]⟩]

/-- What the values of attributes in the types for time synchronization mean, those of an absent attribute included, with an empty text. -/
def timeSynchronizationMeanings : List PolicyMeaning := [
  ⟨"TimeSyncData", "authorized", "true", "the service is authorized", false⟩, ⟨"TimeSyncData", "authorized", "false", "the service is not authorized", false⟩,
  ⟨"GptpAllowedInfo", "gptpAllowed", "true", "the service with gPTP is allowed", false⟩, ⟨"GptpAllowedInfo", "gptpAllowed", "false", "the service with gPTP is not allowed", false⟩,
  ⟨"AstiAllowedInfo", "astiAllowed", "true", "the service over the access stratum is allowed", false⟩,
  ⟨"AstiAllowedInfo", "astiAllowed", "false", "the service over the access stratum is not allowed", false⟩,
  ⟨"GptpAllowedInfo", "acceptableInd", "true", "the clock quality is acceptable to the UE", false⟩,
  ⟨"GptpAllowedInfo", "acceptableInd", "false", "the clock quality is not acceptable to the UE", false⟩,
  ⟨"GptpAllowedInfo", "acceptableInd", "", "the clock quality is not acceptable to the UE", false⟩, ⟨"AstiAllowedInfo", "acceptableInd", "true", "the clock quality is acceptable to the UE", false⟩,
  ⟨"AstiAllowedInfo", "acceptableInd", "false", "the clock quality is not acceptable to the UE", false⟩,
  ⟨"AstiAllowedInfo", "acceptableInd", "", "the clock quality is not acceptable to the UE", false⟩,
  ⟨"AstiAllowedInfo", "clockQualityMetricsInd", "true", "the UE gets metrics of the clock quality", false⟩,
  ⟨"AstiAllowedInfo", "clockQualityMetricsInd", "false", "the UE gets no metrics of the clock quality", false⟩,
  ⟨"AstiAllowedInfo", "clockQualityMetricsInd", "", "the UE gets no metrics of the clock quality", false⟩]

/-! ## The rules -/

/-- Every object of the types for time synchronization is as its table says (`timeSynchronizationTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfTimeSynchronizationHaveTheirAttributes : Rule (CommonValue "types of time synchronization have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.89"⟩, ⟨"29.503", "6.1.6.2.90"⟩, ⟨"29.503", "6.1.6.2.91"⟩, ⟨"29.503", "6.1.6.2.92"⟩, ⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf timeSynchronizationTypes
  demands x := hasItsAttributes timeSynchronizationTypes x
  respected := { type := "TimeSyncData", value := readJson "{\"authorized\":true}" }
  broken := { type := "TimeSyncData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfTimeSynchronizationHaveTheirAttributes.watch : Watch typesOfTimeSynchronizationHaveTheirAttributes where read := sdmValues "types of time synchronization have their attributes"

/-- In the types for time synchronization, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `timeSynchronizationTypes`). -/
abbrev attributesOfTimeSynchronizationStayInTheirCase : Rule (CommonValue "attributes of time synchronization stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf timeSynchronizationTypes && !(shutOutIn timeSynchronizationTypes x).isEmpty
  demands x := (shutOutIn timeSynchronizationTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "GptpAllowedInfo", value := readJson "{\"gptpAllowed\":false}" }
  broken := { type := "GptpAllowedInfo", value := readJson "{\"gptpAllowed\":false,\"coverageArea\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0a1b\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTimeSynchronizationStayInTheirCase.watch : Watch attributesOfTimeSynchronizationStayInTheirCase where read := sdmValues "attributes of time synchronization stay in their case"

/-- In the types for time synchronization, an attribute with a case of its own may be given in this case (`offered` in `timeSynchronizationTypes`). -/
abbrev attributesOfTimeSynchronizationMayBeGivenInTheirCase : Rule (CommonValue "attributes of time synchronization may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf timeSynchronizationTypes && !(offeredIn timeSynchronizationTypes x).isEmpty
  demands x := (offeredIn timeSynchronizationTypes x).any fun r => x.value.has r.name
  respected := { type := "GptpAllowedInfo", value := readJson "{\"gptpAllowed\":true,\"coverageArea\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0a1b\"}]}" }
  broken := { type := "GptpAllowedInfo", value := readJson "{\"gptpAllowed\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTimeSynchronizationMayBeGivenInTheirCase.watch : Watch attributesOfTimeSynchronizationMayBeGivenInTheirCase where read := sdmValues "attributes of time synchronization may be given in their case"

/-- In the types for time synchronization, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfTimeSynchronizationMayBeGiven : Rule (CommonValue "optional attributes of time synchronization may be given") where
  sources := [⟨"29.503", "6.1.6.2.89"⟩, ⟨"29.503", "6.1.6.2.92"⟩, ⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf timeSynchronizationTypes && !(openIn timeSynchronizationTypes x).isEmpty
  demands x := (openIn timeSynchronizationTypes x).any fun r => x.value.has r.name
  respected := { type := "TimeSyncData", value := readJson "{\"authorized\":true,\"uuTimeSyncErrBdgt\":3}" }
  broken := { type := "TimeSyncData", value := readJson "{\"authorized\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfTimeSynchronizationMayBeGiven.watch : Watch optionalAttributesOfTimeSynchronizationMayBeGiven where read := sdmValues "optional attributes of time synchronization may be given"

/-- In the types for time synchronization, an attribute that is there gives what its row names, as the sender knows it (`says` in `timeSynchronizationTypes`). -/
abbrev attributesOfTimeSynchronizationSayWhatIsKnown : Rule (CommonValue "attributes of time synchronization say what is known") where
  sources := [⟨"29.503", "6.1.6.2.89"⟩, ⟨"29.503", "6.1.6.2.90"⟩, ⟨"29.503", "6.1.6.2.91"⟩, ⟨"29.503", "6.1.6.2.92"⟩, ⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf timeSynchronizationTypes && !(knownIn timeSynchronizationTypes x).isEmpty
  demands x := (knownIn timeSynchronizationTypes x).all (givesWhatIsKnown x)
  respected := { type := "TimeSyncData", value := readJson "{\"authorized\":true}", known := [("whether the time synchronization over the access stratum is authorized", "true")] }
  broken := { type := "TimeSyncData", value := readJson "{\"authorized\":true}", known := [("whether the time synchronization over the access stratum is authorized", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTimeSynchronizationSayWhatIsKnown.watch : Watch attributesOfTimeSynchronizationSayWhatIsKnown where read := sdmValues "attributes of time synchronization say what is known"

/-- In the types for time synchronization, the attributes of an object keep to what the text asks of them together (`timeSynchronizationBonds`). -/
abbrev attributesOfTimeSynchronizationKeepTheirBonds : Rule (CommonValue "attributes of time synchronization keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.91"⟩, ⟨"29.503", "6.1.6.2.92"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(bondsFor timeSynchronizationBonds x).isEmpty
  demands x := (bondsFor timeSynchronizationBonds x).all (bondHolds x)
  respected := { type := "TimeSyncServiceId", value := readJson "{\"dnn\":\"internet\",\"reference\":\"ptp1\"}" }
  broken := { type := "TimeSyncServiceId", value := readJson "{\"reference\":\"ptp1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTimeSynchronizationKeepTheirBonds.watch : Watch attributesOfTimeSynchronizationKeepTheirBonds where read := sdmValues "attributes of time synchronization keep their bonds"

/-- The sender who wants to say something with an attribute of the types for time synchronization writes the value that means it, or leaves the attribute out where its absence means it (`timeSynchronizationMeanings`). -/
abbrev valuesOfTimeSynchronizationAreWrittenWithTheirMeaning : Rule (CommonValue "values of time synchronization are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.89"⟩, ⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn timeSynchronizationMeanings x).isEmpty
  demands x := saysWhatIsWanted timeSynchronizationMeanings x
  respected := { type := "TimeSyncData", value := readJson "{\"authorized\":true}", known := [("meaning of authorized", "the service is authorized")] }
  broken := { type := "TimeSyncData", value := readJson "{\"authorized\":false}", known := [("meaning of authorized", "the service is authorized")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfTimeSynchronizationAreWrittenWithTheirMeaning.watch : Watch valuesOfTimeSynchronizationAreWrittenWithTheirMeaning where read := sdmValues "values of time synchronization are written with their meaning"

/-- The receiver takes from an attribute of the types for time synchronization, or from its absence, what the table says (`timeSynchronizationMeanings`). -/
abbrev valuesOfTimeSynchronizationAreReadWithTheirMeaning : Rule (CommonConclusion "values of time synchronization are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.89"⟩, ⟨"29.503", "6.1.6.2.107"⟩, ⟨"29.503", "6.1.6.2.108"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead timeSynchronizationMeanings x).isEmpty
  demands x := (meaningsRead timeSynchronizationMeanings x).any fun m => x.result == m.says
  respected := { type := "TimeSyncData", value := readJson "{\"authorized\":true}", field := "authorized", result := "the service is authorized" }
  broken := { type := "TimeSyncData", value := readJson "{\"authorized\":true}", field := "authorized", result := "the service is not authorized" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfTimeSynchronizationAreReadWithTheirMeaning.watch : Watch valuesOfTimeSynchronizationAreReadWithTheirMeaning where read := commonConclusions "values of time synchronization are read with their meaning"

/-! ## The subject -/

def timeSynchronizationSubject : Subject where
  title := "5G UDM subscriber data: time synchronization"
  members := [⟨typesOfTimeSynchronizationHaveTheirAttributes.watch⟩, ⟨attributesOfTimeSynchronizationStayInTheirCase.watch⟩, ⟨attributesOfTimeSynchronizationMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfTimeSynchronizationMayBeGiven.watch⟩, ⟨attributesOfTimeSynchronizationSayWhatIsKnown.watch⟩, ⟨attributesOfTimeSynchronizationKeepTheirBonds.watch⟩,
    ⟨valuesOfTimeSynchronizationAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfTimeSynchronizationAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfTimeSynchronizationHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 attributesOfTimeSynchronizationStayInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfTimeSynchronizationMayBeGivenInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfTimeSynchronizationMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfTimeSynchronizationSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfTimeSynchronizationKeepTheirBonds.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfTimeSynchronizationAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOfTimeSynchronizationAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
