import FiveG.Udm.Service

/-! The structured data types for SMS and the trace of a UE (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for SMS and the trace of a UE: the attributes of each, with their presence and the circumstances that the text gives. -/
def smsAndTraceTypes : List CommonType := [
  ⟨"SmsSubscriptionData", "6.1.6.2.13", [
    cond "smsSubscribed" (one "SmsSubscribed") "whether SMS over NAS is subscribed" [[notSo (feature "SharedData")], [notSo ("the shared data have smsSubscribed")]],
    cond "sharedSmsSubsDataId" (one "SharedDataId") "the identifier of the shared SMS data" [[notSo (has "smsSubscribed")]],
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports"], []⟩,
  ⟨"SmsManagementSubscriptionData", "6.1.6.2.14", [
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports",
    cond "mtSmsSubscribed" .flagValue "whether the reception of SMS is subscribed" [[notSo (feature "SharedData")], [notSo ("the shared data have mtSmsSubscribed")]],
    free "mtSmsBarringAll" .flagValue "whether all SMS to the UE are barred", free "mtSmsBarringRoaming" .flagValue "whether SMS to the UE are barred when it roams outside its home country",
    cond "moSmsSubscribed" .flagValue "whether the sending of SMS is subscribed" [[notSo (feature "SharedData")], [notSo ("the shared data have moSmsSubscribed")]],
    free "moSmsBarringAll" .flagValue "whether all SMS of the UE are barred", free "moSmsBarringRoaming" .flagValue "whether SMS of the UE are barred when it roams outside its home country",
    { name := "traceData", form := (one "TraceData"), says := "what has to be traced for the UE", optional := true, barred := [("the SMSF is not in the home network", true)] },
    free "chfGroupId" (one "NfGroupId") "the CHF group of the subscription", free "sharedTraceDataId" (one "SharedDataId") "the identifier of the shared trace requirements",
    cond "sharedSmsMngDataIds" (many "SharedDataId") "the identifiers of the shared SMS management data" [[notSo (has "mtSmsSubscribed")], [notSo (has "moSmsSubscribed")], [notSo (has "traceData")]],
    free "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "the subscribed charging characteristics"], []⟩,
  ⟨"TraceDataResponse", "6.1.6.2.29", [
    cond "traceData" (one "TraceData") "what has to be traced for the UE alone" [[notSo (feature "SharedData")], [notSo ("the shared data have traceData")]],
    cond "sharedTraceDataId" (one "SharedDataId") "the identifier of the shared trace requirements" [[notSo (has "traceData")]]], []⟩]

/-- What the values of attributes in the types for SMS and the trace of a UE mean, those of an absent attribute included, with an empty text. -/
def smsAndTraceMeanings : List PolicyMeaning := [
  ⟨"SmsSubscriptionData", "smsSubscribed", "true", "SMS over NAS is subscribed", false⟩, ⟨"SmsSubscriptionData", "smsSubscribed", "false", "SMS over NAS is not subscribed", false⟩,
  ⟨"SmsManagementSubscriptionData", "mtSmsSubscribed", "true", "the reception of SMS is subscribed", false⟩,
  ⟨"SmsManagementSubscriptionData", "mtSmsSubscribed", "false", "the reception of SMS is not subscribed", false⟩,
  ⟨"SmsManagementSubscriptionData", "moSmsSubscribed", "true", "the sending of SMS is subscribed", false⟩,
  ⟨"SmsManagementSubscriptionData", "moSmsSubscribed", "false", "the sending of SMS is not subscribed", false⟩]

/-- What the network functions may do with SMS and the trace of a UE. -/
def smsAndTraceOptions : List UdmDuty := [
  ⟨["SMSF"], "finds the CHF with chfGroupId", [["chfGroupId is there"]]⟩]

/-! ## The rules -/

/-- Every object of the types for SMS and the trace of a UE is as its table says (`smsAndTraceTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSmsAndTraceHaveTheirAttributes : Rule (CommonValue "types of sms and trace have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩, ⟨"29.503", "6.1.6.2.29"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := x.isOf smsAndTraceTypes
  demands x := hasItsAttributes smsAndTraceTypes x
  respected := { type := "SmsSubscriptionData", value := readJson "{\"sharedSmsSubsDataId\":\"12345-abc\"}" }
  broken := { type := "SmsSubscriptionData", value := readJson "{\"sharedSmsSubsDataId\":\"12345-abc\",\"smsSubscribed\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSmsAndTraceHaveTheirAttributes.watch : Watch typesOfSmsAndTraceHaveTheirAttributes where read := sdmValues "types of sms and trace have their attributes"

/-- In the types for SMS and the trace of a UE, an attribute is there in each case for which its row calls for it (`needed` in `smsAndTraceTypes`). -/
abbrev neededAttributesOfSmsAndTraceAreGiven : Rule (CommonValue "needed attributes of sms and trace are given") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩, ⟨"29.503", "6.1.6.2.29"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := x.isOf smsAndTraceTypes && !(neededIn smsAndTraceTypes x).isEmpty
  demands x := (neededIn smsAndTraceTypes x).all fun r => x.value.has r.name
  respected := { type := "SmsSubscriptionData", value := readJson "{\"smsSubscribed\":true}", told := [(feature "SharedData", false)] }
  broken := { type := "SmsSubscriptionData", value := readJson "{}", told := [(feature "SharedData", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSmsAndTraceAreGiven.watch : Watch neededAttributesOfSmsAndTraceAreGiven where read := sdmValues "needed attributes of sms and trace are given"

/-- In the types for SMS and the trace of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `smsAndTraceTypes`). -/
abbrev attributesOfSmsAndTraceStayInTheirCase : Rule (CommonValue "attributes of sms and trace stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := x.isOf smsAndTraceTypes && !(shutOutIn smsAndTraceTypes x).isEmpty
  demands x := (shutOutIn smsAndTraceTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SmsManagementSubscriptionData", value := readJson "{\"sharedSmsMngDataIds\":[\"12345-abc\"]}", told := [("the SMSF is not in the home network", true)] }
  broken := { type := "SmsManagementSubscriptionData", value := readJson "{\"sharedSmsMngDataIds\":[\"12345-abc\"],\"traceData\":{\"traceRef\":\"12345-0a1b2c\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"0a\",\"eventList\":\"0a\"}}", told := [("the SMSF is not in the home network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmsAndTraceStayInTheirCase.watch : Watch attributesOfSmsAndTraceStayInTheirCase where read := sdmValues "attributes of sms and trace stay in their case"

/-- In the types for SMS and the trace of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSmsAndTraceMayBeGiven : Rule (CommonValue "optional attributes of sms and trace may be given") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩]
  strength := .may
  actors := ["UDM", "SMSF"]
  applies x := x.isOf smsAndTraceTypes && !(openIn smsAndTraceTypes x).isEmpty
  demands x := (openIn smsAndTraceTypes x).any fun r => x.value.has r.name
  respected := { type := "SmsSubscriptionData", value := readJson "{\"supportedFeatures\":\"1F\",\"sharedSmsSubsDataId\":\"12345-abc\"}" }
  broken := { type := "SmsSubscriptionData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSmsAndTraceMayBeGiven.watch : Watch optionalAttributesOfSmsAndTraceMayBeGiven where read := sdmValues "optional attributes of sms and trace may be given"

/-- In the types for SMS and the trace of a UE, an attribute that is there gives what its row names, as the sender knows it (`says` in `smsAndTraceTypes`). -/
abbrev attributesOfSmsAndTraceSayWhatIsKnown : Rule (CommonValue "attributes of sms and trace say what is known") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩, ⟨"29.503", "6.1.6.2.29"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := x.isOf smsAndTraceTypes && !(knownIn smsAndTraceTypes x).isEmpty
  demands x := (knownIn smsAndTraceTypes x).all (givesWhatIsKnown x)
  respected := { type := "SmsManagementSubscriptionData", value := readJson "{\"mtSmsSubscribed\":true,\"sharedSmsMngDataIds\":[\"12345-abc\"]}", known := [("whether the reception of SMS is subscribed", "true")] }
  broken := { type := "SmsManagementSubscriptionData", value := readJson "{\"mtSmsSubscribed\":true,\"sharedSmsMngDataIds\":[\"12345-abc\"]}", known := [("whether the reception of SMS is subscribed", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmsAndTraceSayWhatIsKnown.watch : Watch attributesOfSmsAndTraceSayWhatIsKnown where read := sdmValues "attributes of sms and trace say what is known"

/-- The sender who wants to say something with an attribute of the types for SMS and the trace of a UE writes the value that means it, or leaves the attribute out where its absence means it (`smsAndTraceMeanings`). -/
abbrev valuesOfSmsAndTraceAreWrittenWithTheirMeaning : Rule (CommonValue "values of sms and trace are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := !(meantIn smsAndTraceMeanings x).isEmpty
  demands x := saysWhatIsWanted smsAndTraceMeanings x
  respected := { type := "SmsSubscriptionData", value := readJson "{\"smsSubscribed\":true}", known := [("meaning of smsSubscribed", "SMS over NAS is subscribed")] }
  broken := { type := "SmsSubscriptionData", value := readJson "{\"smsSubscribed\":false}", known := [("meaning of smsSubscribed", "SMS over NAS is subscribed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSmsAndTraceAreWrittenWithTheirMeaning.watch : Watch valuesOfSmsAndTraceAreWrittenWithTheirMeaning where read := sdmValues "values of sms and trace are written with their meaning"

/-- The receiver takes from an attribute of the types for SMS and the trace of a UE, or from its absence, what the table says (`smsAndTraceMeanings`). -/
abbrev valuesOfSmsAndTraceAreReadWithTheirMeaning : Rule (CommonConclusion "values of sms and trace are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["UDM", "SMSF"]
  applies x := !(meaningsRead smsAndTraceMeanings x).isEmpty
  demands x := (meaningsRead smsAndTraceMeanings x).any fun m => x.result == m.says
  respected := { type := "SmsSubscriptionData", value := readJson "{\"smsSubscribed\":true}", field := "smsSubscribed", result := "SMS over NAS is subscribed" }
  broken := { type := "SmsSubscriptionData", value := readJson "{\"smsSubscribed\":true}", field := "smsSubscribed", result := "SMS over NAS is not subscribed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSmsAndTraceAreReadWithTheirMeaning.watch : Watch valuesOfSmsAndTraceAreReadWithTheirMeaning where read := commonConclusions "values of sms and trace are read with their meaning"

/-- Each deed of `smsAndTraceOptions` may be done in its case: SMSF finds the CHF with chfGroupId. -/
abbrev optionsOnSmsAndTraceMayBeUsed : Rule (AmfDeed "options on sms and trace may be used") where
  sources := [⟨"29.503", "6.1.6.2.14"⟩]
  strength := .may
  actors := ["SMSF"]
  applies x := dueIn smsAndTraceOptions x
  demands x := x.done
  respected := { nfType := "SMSF", deed := "finds the CHF with chfGroupId", told := [("chfGroupId is there", true)], done := true }
  broken := { nfType := "SMSF", deed := "finds the CHF with chfGroupId", told := [("chfGroupId is there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSmsAndTraceMayBeUsed.watch : Watch optionsOnSmsAndTraceMayBeUsed where read := amfDeeds "options on sms and trace may be used"

/-! ## The subject -/

def smsAndTraceSubject : Subject where
  title := "5G UDM subscriber data: SMS and the trace of a UE"
  members := [⟨typesOfSmsAndTraceHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSmsAndTraceAreGiven.watch⟩, ⟨attributesOfSmsAndTraceStayInTheirCase.watch⟩, ⟨optionalAttributesOfSmsAndTraceMayBeGiven.watch⟩,
    ⟨attributesOfSmsAndTraceSayWhatIsKnown.watch⟩, ⟨valuesOfSmsAndTraceAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSmsAndTraceAreReadWithTheirMeaning.watch⟩, ⟨optionsOnSmsAndTraceMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSmsAndTraceHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSmsAndTraceAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSmsAndTraceStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfSmsAndTraceMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfSmsAndTraceSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 valuesOfSmsAndTraceAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 7 valuesOfSmsAndTraceAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 8 optionsOnSmsAndTraceMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
