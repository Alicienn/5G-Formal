import FiveG.Udm.Service

/-! The structured data types for several data sets in one answer (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for several data sets in one answer: the attributes of each, with their presence and the circumstances that the text gives. -/
def dataSetsTypes : List CommonType := [
  ⟨"SubscriptionDataSets", "6.1.6.2.15", [
    free "amData" (one "AccessAndMobilitySubscriptionData") "the access and mobility data", free "smfSelData" (one "SmfSelectionSubscriptionData") "the SMF selection data",
    free "uecAmfData" (one "UeContextInAmfData") "the context in AMF data", free "uecSmfData" (one "UeContextInSmfData") "the context in SMF data",
    free "uecSmsfData" (one "UeContextInSmsfData") "the context in SMSF data", free "smsSubsData" (one "SmsSubscriptionData") "the SMS data",
    free "smData" (one "SmSubsData") "the session management data", free "traceData" (.either .onlyNull (one "TraceData")) "the trace data",
    free "smsMngData" (one "SmsManagementSubscriptionData") "the SMS management data", free "lcsPrivacyData" (one "LcsPrivacyData") "the LCS privacy data",
    free "lcsMoData" (one "LcsMoData") "the LCS mobile originated data", free "lcsSubscriptionData" (one "LcsSubscriptionData") "the other LCS data",
    free "v2xData" (one "V2xSubscriptionData") "the V2X data", free "lcsBroadcastAssistanceTypesData" (one "LcsBroadcastAssistanceTypesData") "the LCS broadcast assistance data",
    free "proseData" (one "ProseSubscriptionData") "the ProSe data", free "mbsData" (one "MbsSubscriptionData") "the 5MBS data", free "ucData" (one "UcSubscriptionData") "the user consent",
    free "a2xData" (one "A2xSubscriptionData") "the A2X data", free "rangingSlPrivacyData" (one "RangingSlPrivacyData") "the ranging privacy data"], []⟩]

/-- What the values of attributes in the types for several data sets in one answer mean, those of an absent attribute included, with an empty text. -/
def dataSetsMeanings : List PolicyMeaning := [
  ⟨"SubscriptionDataSets", "traceData", "null", "the trace is not active", false⟩]

/-! ## The rules -/

/-- Every object of the types for several data sets in one answer is as its table says (`dataSetsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfDataSetsHaveTheirAttributes : Rule (CommonValue "types of data sets have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf dataSetsTypes
  demands x := hasItsAttributes dataSetsTypes x
  respected := { type := "SubscriptionDataSets", value := readJson "{}" }
  broken := { type := "SubscriptionDataSets", value := readJson "{\"amData\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfDataSetsHaveTheirAttributes.watch : Watch typesOfDataSetsHaveTheirAttributes where read := sdmValues "types of data sets have their attributes"

/-- In the types for several data sets in one answer, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfDataSetsMayBeGiven : Rule (CommonValue "optional attributes of data sets may be given") where
  sources := [⟨"29.503", "6.1.6.2.15"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf dataSetsTypes && !(openIn dataSetsTypes x).isEmpty
  demands x := (openIn dataSetsTypes x).any fun r => x.value.has r.name
  respected := { type := "SubscriptionDataSets", value := readJson "{\"amData\":{}}" }
  broken := { type := "SubscriptionDataSets", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfDataSetsMayBeGiven.watch : Watch optionalAttributesOfDataSetsMayBeGiven where read := sdmValues "optional attributes of data sets may be given"

/-- In the types for several data sets in one answer, an attribute that is there gives what its row names, as the sender knows it (`says` in `dataSetsTypes`). -/
abbrev attributesOfDataSetsSayWhatIsKnown : Rule (CommonValue "attributes of data sets say what is known") where
  sources := [⟨"29.503", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf dataSetsTypes && !(knownIn dataSetsTypes x).isEmpty
  demands x := (knownIn dataSetsTypes x).all (givesWhatIsKnown x)
  respected := { type := "SubscriptionDataSets", value := readJson "{\"amData\":{}}", known := [("the access and mobility data", "{}")] }
  broken := { type := "SubscriptionDataSets", value := readJson "{\"amData\":{}}", known := [("the access and mobility data", "{\"other\":1}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDataSetsSayWhatIsKnown.watch : Watch attributesOfDataSetsSayWhatIsKnown where read := sdmValues "attributes of data sets say what is known"

/-- The sender who wants to say something with an attribute of the types for several data sets in one answer writes the value that means it, or leaves the attribute out where its absence means it (`dataSetsMeanings`). -/
abbrev valuesOfDataSetsAreWrittenWithTheirMeaning : Rule (CommonValue "values of data sets are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn dataSetsMeanings x).isEmpty
  demands x := saysWhatIsWanted dataSetsMeanings x
  respected := { type := "SubscriptionDataSets", value := readJson "{\"traceData\":null}", known := [("meaning of traceData", "the trace is not active")] }
  broken := { type := "SubscriptionDataSets", value := readJson "{}", known := [("meaning of traceData", "the trace is not active")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfDataSetsAreWrittenWithTheirMeaning.watch : Watch valuesOfDataSetsAreWrittenWithTheirMeaning where read := sdmValues "values of data sets are written with their meaning"

/-- The receiver takes from an attribute of the types for several data sets in one answer, or from its absence, what the table says (`dataSetsMeanings`). -/
abbrev valuesOfDataSetsAreReadWithTheirMeaning : Rule (CommonConclusion "values of data sets are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead dataSetsMeanings x).isEmpty
  demands x := (meaningsRead dataSetsMeanings x).any fun m => x.result == m.says
  respected := { type := "SubscriptionDataSets", value := readJson "{\"traceData\":null}", field := "traceData", result := "the trace is not active" }
  broken := { type := "SubscriptionDataSets", value := readJson "{\"traceData\":null}", field := "traceData", result := "nothing at all" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfDataSetsAreReadWithTheirMeaning.watch : Watch valuesOfDataSetsAreReadWithTheirMeaning where read := commonConclusions "values of data sets are read with their meaning"

/-! ## The subject -/

def dataSetsSubject : Subject where
  title := "5G UDM subscriber data: several data sets in one answer"
  members := [⟨typesOfDataSetsHaveTheirAttributes.watch⟩, ⟨optionalAttributesOfDataSetsMayBeGiven.watch⟩, ⟨attributesOfDataSetsSayWhatIsKnown.watch⟩, ⟨valuesOfDataSetsAreWrittenWithTheirMeaning.watch⟩,
    ⟨valuesOfDataSetsAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfDataSetsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 optionalAttributesOfDataSetsMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfDataSetsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 4 valuesOfDataSetsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 valuesOfDataSetsAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
