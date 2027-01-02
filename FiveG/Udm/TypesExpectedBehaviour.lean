import FiveG.Udm.Service

/-! The structured data types for the expected behaviour of a UE (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the expected behaviour of a UE: the attributes of each, with their presence and the circumstances that the text gives. -/
def expectedBehaviourTypes : List CommonType := [
  ⟨"ExpectedUeBehaviourData", "6.1.6.2.49", [
    free "stationaryIndication" (one "StationaryIndication") "whether the UE stays in one place or moves",
    free "communicationDurationTime" (one "DurationSec") "how long the UE normally stays connected for data", free "periodicTime" (one "DurationSec") "the interval between two communications",
    free "scheduledCommunicationTime" (one "ScheduledCommunicationTime") "when in the week the UE can be reached",
    free "scheduledCommunicationType" (one "ScheduledCommunicationType") "the direction of the scheduled communication", free "expectedUmts" (many "LocationArea") "the expected movement of the UE",
    free "trajectorySegments" (many "TrajectorySegment") "the trajectory of the UE in segments", free "trafficProfile" (one "TrafficProfile") "how many packets a transmission has",
    free "batteryIndication" (one "BatteryIndication") "how the UE gets its power", free "validityTime" (one "DateTime") "when the expected behaviour expires",
    free "confidenceLevel" (.such isShareOfOne) "the confidence in the expected behaviour", free "accuracyLevel" (.such isShareOfOne) "the accuracy of the expected behaviour",
    offer "acceptDeviateTime" (one "DurationSec") "how long the UE may deviate from its trajectory" [[has "expectedUmts"], [has "trajectorySegments"]]], []⟩,
  ⟨"AppSpecificExpectedUeBehaviourData", "6.1.6.2.99", [
    loose "appId" (one "ApplicationId") "the application", loose "trafficFilters" (many "FlowInfo") "the packet filters of the application",
    cond "expectedInactivityTime" (one "DurationSec") "how long the application has no traffic" [[]], free "validityTime" (one "DateTime") "when the expected behaviour of the application expires",
    free "confidenceLevel" (.such isShareOfOne) "the confidence in the expected behaviour of the application",
    free "accuracyLevel" (.such isShareOfOne) "the accuracy of the expected behaviour of the application"], []⟩,
  ⟨"ExpectedUeBehaviourThreshold", "6.1.6.2.100", [
    free "expectedUeBehaviourDatasets" (many "ExpectedUeBehaviourDataset") "the parameters that the thresholds are about",
    offer "singleNssais" (many "Snssai") "the slice that the thresholds are about" [[smSpecific]], offer "dnns" (many "Dnn") "the DNN that the thresholds are about" [[smSpecific]],
    loose "confidenceLevel" words "the threshold for the confidence", loose "accuracyLevel" words "the threshold for the accuracy"], []⟩,
  ⟨"TrajectorySegment", "6.1.6.2.129", [
    need "expectedUmts" (many "LocationArea") "the expected movement of the UE in the segment"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the expected behaviour of a UE. -/
def expectedBehaviourBonds : List PolicyBond := [
  ⟨"ExpectedUeBehaviourData", [], .someOf ["stationaryIndication", "communicationDurationTime", "periodicTime", "scheduledCommunicationTime", "scheduledCommunicationType", "expectedUmts", "trajectorySegments", "trafficProfile", "batteryIndication", "confidenceLevel", "accuracyLevel", "acceptDeviateTime"]⟩,
  ⟨"ExpectedUeBehaviourData", [], .onlyWith "scheduledCommunicationType" ["scheduledCommunicationTime"]⟩, ⟨"ExpectedUeBehaviourData", [], .neverBoth "expectedUmts" "trajectorySegments"⟩,
  ⟨"AppSpecificExpectedUeBehaviourData", [], .someOf ["appId", "trafficFilters"]⟩, ⟨"ExpectedUeBehaviourThreshold", [], .someOf ["confidenceLevel", "accuracyLevel"]⟩]

/-- What the values of attributes in the types for the expected behaviour of a UE mean, those of an absent attribute included, with an empty text. -/
def expectedBehaviourMeanings : List PolicyMeaning := [
  ⟨"ExpectedUeBehaviourData", "validityTime", "", "the expected behaviour does not expire", false⟩, ⟨"ExpectedUeBehaviourData", "confidenceLevel", "", "the confidence is 1.00", false⟩,
  ⟨"ExpectedUeBehaviourData", "accuracyLevel", "", "the accuracy is 1.00", false⟩, ⟨"AppSpecificExpectedUeBehaviourData", "validityTime", "", "the expected behaviour does not expire", false⟩,
  ⟨"AppSpecificExpectedUeBehaviourData", "confidenceLevel", "", "the confidence is 1.00", false⟩, ⟨"AppSpecificExpectedUeBehaviourData", "accuracyLevel", "", "the accuracy is 1.00", false⟩]

/-- What the network functions do with the expected behaviour of a UE. -/
def expectedBehaviourDuties : List UdmDuty := [
  ⟨["AMF", "SMF"], "deletes the expected behaviour of the UE", [["its validityTime is over"]]⟩,
  ⟨["AMF", "SMF"], "uses scheduledCommunicationType together with scheduledCommunicationTime", [["scheduledCommunicationType is there"]]⟩,
  ⟨["AMF", "SMF"], "takes the first place of expectedUmts as the start of the movement and the last one as its end", [["expectedUmts is there"]]⟩,
  ⟨["UDM"], "supports the operators =, >, >=, < and <= in a threshold", [["it supports thresholds for the expected behaviour"]]⟩,
  ⟨["UDM"], "takes the threshold as the value to be equal to", [["the threshold has no operator, or an unknown one"]]⟩]

/-- What the network functions do not do with the expected behaviour of a UE. -/
def expectedBehaviourProhibitions : List UdmDuty := [
  ⟨["SMF"], "uses expectedUmts, trajectorySegments or acceptDeviateTime", [["it received expected behaviour of a UE"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the expected behaviour of a UE is as its table says (`expectedBehaviourTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfExpectedBehaviourHaveTheirAttributes : Rule (CommonValue "types of expected behaviour have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩, ⟨"29.503", "6.1.6.2.100"⟩, ⟨"29.503", "6.1.6.2.129"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes
  demands x := hasItsAttributes expectedBehaviourTypes x
  respected := { type := "TrajectorySegment", value := readJson "{\"expectedUmts\":[{}]}" }
  broken := { type := "TrajectorySegment", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfExpectedBehaviourHaveTheirAttributes.watch : Watch typesOfExpectedBehaviourHaveTheirAttributes where read := sdmValues "types of expected behaviour have their attributes"

/-- In the types for the expected behaviour of a UE, an attribute is there in each case for which its row calls for it (`needed` in `expectedBehaviourTypes`). -/
abbrev neededAttributesOfExpectedBehaviourAreGiven : Rule (CommonValue "needed attributes of expected behaviour are given") where
  sources := [⟨"29.503", "6.1.6.2.99"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes && !(neededIn expectedBehaviourTypes x).isEmpty
  demands x := (neededIn expectedBehaviourTypes x).all fun r => x.value.has r.name
  respected := { type := "AppSpecificExpectedUeBehaviourData", value := readJson "{\"expectedInactivityTime\":60,\"appId\":\"app1\"}" }
  broken := { type := "AppSpecificExpectedUeBehaviourData", value := readJson "{\"appId\":\"app1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfExpectedBehaviourAreGiven.watch : Watch neededAttributesOfExpectedBehaviourAreGiven where read := sdmValues "needed attributes of expected behaviour are given"

/-- In the types for the expected behaviour of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `expectedBehaviourTypes`). -/
abbrev attributesOfExpectedBehaviourStayInTheirCase : Rule (CommonValue "attributes of expected behaviour stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.100"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes && !(shutOutIn expectedBehaviourTypes x).isEmpty
  demands x := (shutOutIn expectedBehaviourTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}" }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\",\"acceptDeviateTime\":60}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfExpectedBehaviourStayInTheirCase.watch : Watch attributesOfExpectedBehaviourStayInTheirCase where read := sdmValues "attributes of expected behaviour stay in their case"

/-- In the types for the expected behaviour of a UE, an attribute with a case of its own may be given in this case (`offered` in `expectedBehaviourTypes`). -/
abbrev attributesOfExpectedBehaviourMayBeGivenInTheirCase : Rule (CommonValue "attributes of expected behaviour may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.100"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes && !(offeredIn expectedBehaviourTypes x).isEmpty
  demands x := (offeredIn expectedBehaviourTypes x).any fun r => x.value.has r.name
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"expectedUmts\":[{}],\"acceptDeviateTime\":60}" }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{\"expectedUmts\":[{}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfExpectedBehaviourMayBeGivenInTheirCase.watch : Watch attributesOfExpectedBehaviourMayBeGivenInTheirCase where read := sdmValues "attributes of expected behaviour may be given in their case"

/-- In the types for the expected behaviour of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfExpectedBehaviourMayBeGiven : Rule (CommonValue "optional attributes of expected behaviour may be given") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩, ⟨"29.503", "6.1.6.2.100"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes && !(openIn expectedBehaviourTypes x).isEmpty
  demands x := (openIn expectedBehaviourTypes x).any fun r => x.value.has r.name
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}" }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfExpectedBehaviourMayBeGiven.watch : Watch optionalAttributesOfExpectedBehaviourMayBeGiven where read := sdmValues "optional attributes of expected behaviour may be given"

/-- In the types for the expected behaviour of a UE, an attribute that is there gives what its row names, as the sender knows it (`says` in `expectedBehaviourTypes`). -/
abbrev attributesOfExpectedBehaviourSayWhatIsKnown : Rule (CommonValue "attributes of expected behaviour say what is known") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩, ⟨"29.503", "6.1.6.2.100"⟩, ⟨"29.503", "6.1.6.2.129"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf expectedBehaviourTypes && !(knownIn expectedBehaviourTypes x).isEmpty
  demands x := (knownIn expectedBehaviourTypes x).all (givesWhatIsKnown x)
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}", known := [("whether the UE stays in one place or moves", "\"STATIONARY\"")] }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}", known := [("whether the UE stays in one place or moves", "\"other\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfExpectedBehaviourSayWhatIsKnown.watch : Watch attributesOfExpectedBehaviourSayWhatIsKnown where read := sdmValues "attributes of expected behaviour say what is known"

/-- In the types for the expected behaviour of a UE, the attributes of an object keep to what the text asks of them together (`expectedBehaviourBonds`). -/
abbrev attributesOfExpectedBehaviourKeepTheirBonds : Rule (CommonValue "attributes of expected behaviour keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩, ⟨"29.503", "6.1.6.2.100"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(bondsFor expectedBehaviourBonds x).isEmpty
  demands x := (bondsFor expectedBehaviourBonds x).all (bondHolds x)
  respected := { type := "AppSpecificExpectedUeBehaviourData", value := readJson "{\"appId\":\"app1\",\"expectedInactivityTime\":60}" }
  broken := { type := "AppSpecificExpectedUeBehaviourData", value := readJson "{\"expectedInactivityTime\":60}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfExpectedBehaviourKeepTheirBonds.watch : Watch attributesOfExpectedBehaviourKeepTheirBonds where read := sdmValues "attributes of expected behaviour keep their bonds"

/-- The sender who wants to say something with an attribute of the types for the expected behaviour of a UE writes the value that means it, or leaves the attribute out where its absence means it (`expectedBehaviourMeanings`). -/
abbrev valuesOfExpectedBehaviourAreWrittenWithTheirMeaning : Rule (CommonValue "values of expected behaviour are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(meantIn expectedBehaviourMeanings x).isEmpty
  demands x := saysWhatIsWanted expectedBehaviourMeanings x
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}", known := [("meaning of validityTime", "the expected behaviour does not expire")] }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\",\"validityTime\":\"2026-05-01T10:00:00Z\"}", known := [("meaning of validityTime", "the expected behaviour does not expire")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfExpectedBehaviourAreWrittenWithTheirMeaning.watch : Watch valuesOfExpectedBehaviourAreWrittenWithTheirMeaning where read := sdmValues "values of expected behaviour are written with their meaning"

/-- The receiver takes from an attribute of the types for the expected behaviour of a UE, or from its absence, what the table says (`expectedBehaviourMeanings`). -/
abbrev valuesOfExpectedBehaviourAreReadWithTheirMeaning : Rule (CommonConclusion "values of expected behaviour are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(meaningsRead expectedBehaviourMeanings x).isEmpty
  demands x := (meaningsRead expectedBehaviourMeanings x).any fun m => x.result == m.says
  respected := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}", field := "validityTime", result := "the expected behaviour does not expire" }
  broken := { type := "ExpectedUeBehaviourData", value := readJson "{\"stationaryIndication\":\"STATIONARY\"}", field := "validityTime", result := "nothing at all" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfExpectedBehaviourAreReadWithTheirMeaning.watch : Watch valuesOfExpectedBehaviourAreReadWithTheirMeaning where read := commonConclusions "values of expected behaviour are read with their meaning"

/-- Each deed of `expectedBehaviourDuties` is done in its case: AMF, SMF deletes the expected behaviour of the UE; AMF, SMF uses scheduledCommunicationType together with scheduledCommunicationTime; AMF, SMF takes the first place of expectedUmts as the start of the movement and the last one as its end; UDM supports the operators =, >, >=, < and <= in a threshold; UDM takes the threshold as the value to be equal to. -/
abbrev dutiesOnExpectedBehaviourAreDone : Rule (AmfDeed "duties on expected behaviour are done") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩, ⟨"29.503", "6.1.6.2.99"⟩, ⟨"29.503", "6.1.6.2.100"⟩]
  strength := .must
  actors := ["AMF", "SMF", "UDM"]
  applies x := dueIn expectedBehaviourDuties x
  demands x := x.done
  respected := { nfType := "AMF", deed := "deletes the expected behaviour of the UE", told := [("its validityTime is over", true)], done := true }
  broken := { nfType := "AMF", deed := "deletes the expected behaviour of the UE", told := [("its validityTime is over", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnExpectedBehaviourAreDone.watch : Watch dutiesOnExpectedBehaviourAreDone where read := amfDeeds "duties on expected behaviour are done"

/-- Each deed of `expectedBehaviourProhibitions` is not done in its case: SMF uses expectedUmts, trajectorySegments or acceptDeviateTime. -/
abbrev prohibitionsOnExpectedBehaviourAreKept : Rule (AmfDeed "prohibitions on expected behaviour are kept") where
  sources := [⟨"29.503", "6.1.6.2.49"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := dueIn expectedBehaviourProhibitions x
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses expectedUmts, trajectorySegments or acceptDeviateTime", told := [("it received expected behaviour of a UE", true)], done := false }
  broken := { nfType := "SMF", deed := "uses expectedUmts, trajectorySegments or acceptDeviateTime", told := [("it received expected behaviour of a UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnExpectedBehaviourAreKept.watch : Watch prohibitionsOnExpectedBehaviourAreKept where read := amfDeeds "prohibitions on expected behaviour are kept"

/-! ## The subject -/

def expectedBehaviourSubject : Subject where
  title := "5G UDM subscriber data: the expected behaviour of a UE"
  members := [⟨typesOfExpectedBehaviourHaveTheirAttributes.watch⟩, ⟨neededAttributesOfExpectedBehaviourAreGiven.watch⟩, ⟨attributesOfExpectedBehaviourStayInTheirCase.watch⟩,
    ⟨attributesOfExpectedBehaviourMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfExpectedBehaviourMayBeGiven.watch⟩, ⟨attributesOfExpectedBehaviourSayWhatIsKnown.watch⟩,
    ⟨attributesOfExpectedBehaviourKeepTheirBonds.watch⟩, ⟨valuesOfExpectedBehaviourAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfExpectedBehaviourAreReadWithTheirMeaning.watch⟩,
    ⟨dutiesOnExpectedBehaviourAreDone.watch⟩, ⟨prohibitionsOnExpectedBehaviourAreKept.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfExpectedBehaviourHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfExpectedBehaviourAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfExpectedBehaviourStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfExpectedBehaviourMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfExpectedBehaviourMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfExpectedBehaviourSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfExpectedBehaviourKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfExpectedBehaviourAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfExpectedBehaviourAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 10 dutiesOnExpectedBehaviourAreDone.respected ++
    courseOfAmfDeed 11 prohibitionsOnExpectedBehaviourAreKept.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
