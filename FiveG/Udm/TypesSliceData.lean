import FiveG.Udm.Service

/-! The structured data types for the slices of a subscription (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the slices of a subscription: the attributes of each, with their presence and the circumstances that the text gives. -/
def sliceDataTypes : List CommonType := [
  ⟨"Nssai", "6.1.6.2.2", [
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports", need "defaultSingleNssais" (many "Snssai") "the default slices of the subscription",
    free "singleNssais" (many "Snssai") "the other slices of the subscription",
    { name := "provisioningTime", form := (one "DateTime"), says := "when the changed slices were provided, as the sign of a change", needed := [[ackPending]], barred := [(ackPending, false)] },
    free "additionalSnssaiData" (.mapFrom (.such isSnssaiText) (one "AdditionalSnssaiData")) "what else is known of each slice",
    free "suppressNssrgInd" .flagValue "whether a UE that does not support the groups of slices gets all subscribed slices"], []⟩,
  ⟨"AdditionalSnssaiData", "6.1.6.2.38", [
    free "requiredAuthnAuthz" .flagValue "whether the slice needs authentication and authorization of its own",
    free "subscribedUeSliceMbr" (one "SliceMbrRm") "the maximum bit rate of the UE in the slice over 3GPP access",
    free "subscribedNsSrgList" (many "NsSrg") "the groups with which the slice can be registered at the same time",
    free "nsacMode" (one "NsacAdmissionMode") "who admits UEs to the slice when they roam", free "validTimePeriod" (one "ValidTimePeriod") "the period in which the slice is valid",
    free "validTimePeriodList" (many "RecurTime") "the periods in which the slice is valid",
    free "deregInactTimer" (one "DurationSec") "the inactivity after which the UE is deregistered from the slice", free "onDemand" .flagValue "whether the slice is an on-demand one"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the slices of a subscription. -/
def sliceDataBonds : List PolicyBond := [
  ⟨"AdditionalSnssaiData", [], .neverBoth "validTimePeriod" "validTimePeriodList"⟩]

/-- What the values of attributes in the types for the slices of a subscription mean, those of an absent attribute included, with an empty text. -/
def sliceDataMeanings : List PolicyMeaning := [
  ⟨"Nssai", "suppressNssrgInd", "true", "the AMF gives all subscribed slices to a UE that does not support the groups of slices", false⟩,
  ⟨"Nssai", "suppressNssrgInd", "false", "the AMF need not give all subscribed slices to a UE that does not support the groups of slices", false⟩,
  ⟨"AdditionalSnssaiData", "requiredAuthnAuthz", "true", "the slice needs authentication and authorization of its own", false⟩,
  ⟨"AdditionalSnssaiData", "requiredAuthnAuthz", "false", "the slice needs no authentication and authorization of its own", false⟩,
  ⟨"AdditionalSnssaiData", "requiredAuthnAuthz", "", "the slice needs no authentication and authorization of its own", false⟩,
  ⟨"AdditionalSnssaiData", "onDemand", "true", "the slice is an on-demand one", false⟩, ⟨"AdditionalSnssaiData", "onDemand", "false", "the slice is not an on-demand one", false⟩,
  ⟨"AdditionalSnssaiData", "onDemand", "", "the slice is not an on-demand one", false⟩]

/-- What the network functions do with the slices of a subscription. -/
def sliceDataDuties : List UdmDuty := [
  ⟨["AMF"], "gives all subscribed slices to the UE", [["suppressNssrgInd is true", "the UE does not support restrictions on slices registered together"]]⟩,
  ⟨["UDM"], "has a default slice without admission control and without authentication of its own", [["the UE has to be reachable at all times over one slice at least"]]⟩,
  ⟨["AMF"], "takes the slice as valid without limit in time", [["neither validTimePeriod nor validTimePeriodList is there"]]⟩,
  ⟨["AMF"], "takes the inactivity timer of the slice as switched off", [["deregInactTimer is absent"], ["deregInactTimer is zero"]]⟩,
  ⟨["AMF"], "uses deregInactTimer for 3GPP and for non-3GPP access", [["deregInactTimer is there and not zero"]]⟩]

/-- What the network functions do not do with the slices of a subscription. -/
def sliceDataProhibitions : List UdmDuty := [
  ⟨["UDM"], "notifies the change of the slices", [["the consumer does not support the feature Nssaa", "the change touches only slices with an authentication of their own"]]⟩]

/-- What the network functions may do with the slices of a subscription. -/
def sliceDataOptions : List UdmDuty := [
  ⟨["UDM"], "gives a part of the slices without subscribedNsSrgList", [["the consumer does not support the feature Nssrg"]]⟩,
  ⟨["UDM"], "gives only the default slices and those that share all groups of the default ones", [["the consumer does not support the feature Nssrg"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the slices of a subscription is as its table says (`sliceDataTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSliceDataHaveTheirAttributes : Rule (CommonValue "types of slice data have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf sliceDataTypes
  demands x := hasItsAttributes sliceDataTypes x
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}" }
  broken := { type := "Nssai", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSliceDataHaveTheirAttributes.watch : Watch typesOfSliceDataHaveTheirAttributes where read := sdmValues "types of slice data have their attributes"

/-- In the types for the slices of a subscription, an attribute is there in each case for which its row calls for it (`needed` in `sliceDataTypes`). -/
abbrev neededAttributesOfSliceDataAreGiven : Rule (CommonValue "needed attributes of slice data are given") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf sliceDataTypes && !(neededIn sliceDataTypes x).isEmpty
  demands x := (neededIn sliceDataTypes x).all fun r => x.value.has r.name
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", told := [(ackPending, true)] }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}", told := [(ackPending, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSliceDataAreGiven.watch : Watch neededAttributesOfSliceDataAreGiven where read := sdmValues "needed attributes of slice data are given"

/-- In the types for the slices of a subscription, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `sliceDataTypes`). -/
abbrev attributesOfSliceDataStayInTheirCase : Rule (CommonValue "attributes of slice data stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf sliceDataTypes && !(shutOutIn sliceDataTypes x).isEmpty
  demands x := (shutOutIn sliceDataTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}", told := [(ackPending, false)] }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", told := [(ackPending, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSliceDataStayInTheirCase.watch : Watch attributesOfSliceDataStayInTheirCase where read := sdmValues "attributes of slice data stay in their case"

/-- In the types for the slices of a subscription, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSliceDataMayBeGiven : Rule (CommonValue "optional attributes of slice data may be given") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf sliceDataTypes && !(openIn sliceDataTypes x).isEmpty
  demands x := (openIn sliceDataTypes x).any fun r => x.value.has r.name
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"supportedFeatures\":\"1F\"}" }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSliceDataMayBeGiven.watch : Watch optionalAttributesOfSliceDataMayBeGiven where read := sdmValues "optional attributes of slice data may be given"

/-- In the types for the slices of a subscription, an attribute that is there gives what its row names, as the sender knows it (`says` in `sliceDataTypes`). -/
abbrev attributesOfSliceDataSayWhatIsKnown : Rule (CommonValue "attributes of slice data say what is known") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := x.isOf sliceDataTypes && !(knownIn sliceDataTypes x).isEmpty
  demands x := (knownIn sliceDataTypes x).all (givesWhatIsKnown x)
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":true}", known := [("whether a UE that does not support the groups of slices gets all subscribed slices", "true")] }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":true}", known := [("whether a UE that does not support the groups of slices gets all subscribed slices", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSliceDataSayWhatIsKnown.watch : Watch attributesOfSliceDataSayWhatIsKnown where read := sdmValues "attributes of slice data say what is known"

/-- In the types for the slices of a subscription, the attributes of an object keep to what the text asks of them together (`sliceDataBonds`). -/
abbrev attributesOfSliceDataKeepTheirBonds : Rule (CommonValue "attributes of slice data keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(bondsFor sliceDataBonds x).isEmpty
  demands x := (bondsFor sliceDataBonds x).all (bondHolds x)
  respected := { type := "AdditionalSnssaiData", value := readJson "{\"validTimePeriod\":{}}" }
  broken := { type := "AdditionalSnssaiData", value := readJson "{\"validTimePeriod\":{},\"validTimePeriodList\":[{}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSliceDataKeepTheirBonds.watch : Watch attributesOfSliceDataKeepTheirBonds where read := sdmValues "attributes of slice data keep their bonds"

/-- The sender who wants to say something with an attribute of the types for the slices of a subscription writes the value that means it, or leaves the attribute out where its absence means it (`sliceDataMeanings`). -/
abbrev valuesOfSliceDataAreWrittenWithTheirMeaning : Rule (CommonValue "values of slice data are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(meantIn sliceDataMeanings x).isEmpty
  demands x := saysWhatIsWanted sliceDataMeanings x
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":true}", known := [("meaning of suppressNssrgInd", "the AMF gives all subscribed slices to a UE that does not support the groups of slices")] }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":false}", known := [("meaning of suppressNssrgInd", "the AMF gives all subscribed slices to a UE that does not support the groups of slices")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSliceDataAreWrittenWithTheirMeaning.watch : Watch valuesOfSliceDataAreWrittenWithTheirMeaning where read := sdmValues "values of slice data are written with their meaning"

/-- The receiver takes from an attribute of the types for the slices of a subscription, or from its absence, what the table says (`sliceDataMeanings`). -/
abbrev valuesOfSliceDataAreReadWithTheirMeaning : Rule (CommonConclusion "values of slice data are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(meaningsRead sliceDataMeanings x).isEmpty
  demands x := (meaningsRead sliceDataMeanings x).any fun m => x.result == m.says
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":true}", field := "suppressNssrgInd", result := "the AMF gives all subscribed slices to a UE that does not support the groups of slices" }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"suppressNssrgInd\":true}", field := "suppressNssrgInd", result := "the AMF need not give all subscribed slices to a UE that does not support the groups of slices" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSliceDataAreReadWithTheirMeaning.watch : Watch valuesOfSliceDataAreReadWithTheirMeaning where read := commonConclusions "values of slice data are read with their meaning"

/-- Each deed of `sliceDataDuties` is done in its case: AMF gives all subscribed slices to the UE; UDM has a default slice without admission control and without authentication of its own; AMF takes the slice as valid without limit in time; AMF takes the inactivity timer of the slice as switched off; AMF uses deregInactTimer for 3GPP and for non-3GPP access. -/
abbrev dutiesOnSliceDataAreDone : Rule (AmfDeed "duties on slice data are done") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.38"⟩]
  strength := .must
  actors := ["AMF", "UDM"]
  applies x := dueIn sliceDataDuties x
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives all subscribed slices to the UE", told := [("suppressNssrgInd is true", true), ("the UE does not support restrictions on slices registered together", true)], done := true }
  broken := { nfType := "AMF", deed := "gives all subscribed slices to the UE", told := [("suppressNssrgInd is true", true), ("the UE does not support restrictions on slices registered together", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSliceDataAreDone.watch : Watch dutiesOnSliceDataAreDone where read := amfDeeds "duties on slice data are done"

/-- Each deed of `sliceDataProhibitions` is not done in its case: UDM notifies the change of the slices. -/
abbrev prohibitionsOnSliceDataAreKept : Rule (AmfDeed "prohibitions on slice data are kept") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn sliceDataProhibitions x
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "notifies the change of the slices", told := [("the consumer does not support the feature Nssaa", true), ("the change touches only slices with an authentication of their own", true)], done := false }
  broken := { nfType := "UDM", deed := "notifies the change of the slices", told := [("the consumer does not support the feature Nssaa", true), ("the change touches only slices with an authentication of their own", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnSliceDataAreKept.watch : Watch prohibitionsOnSliceDataAreKept where read := amfDeeds "prohibitions on slice data are kept"

/-- Each deed of `sliceDataOptions` may be done in its case: UDM gives a part of the slices without subscribedNsSrgList; UDM gives only the default slices and those that share all groups of the default ones. -/
abbrev optionsOnSliceDataMayBeUsed : Rule (AmfDeed "options on slice data may be used") where
  sources := [⟨"29.503", "6.1.6.2.38"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := dueIn sliceDataOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives a part of the slices without subscribedNsSrgList", told := [("the consumer does not support the feature Nssrg", true)], done := true }
  broken := { nfType := "UDM", deed := "gives a part of the slices without subscribedNsSrgList", told := [("the consumer does not support the feature Nssrg", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSliceDataMayBeUsed.watch : Watch optionsOnSliceDataMayBeUsed where read := amfDeeds "options on slice data may be used"

/-! ## The subject -/

def sliceDataSubject : Subject where
  title := "5G UDM subscriber data: the slices of a subscription"
  members := [⟨typesOfSliceDataHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSliceDataAreGiven.watch⟩, ⟨attributesOfSliceDataStayInTheirCase.watch⟩, ⟨optionalAttributesOfSliceDataMayBeGiven.watch⟩,
    ⟨attributesOfSliceDataSayWhatIsKnown.watch⟩, ⟨attributesOfSliceDataKeepTheirBonds.watch⟩, ⟨valuesOfSliceDataAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSliceDataAreReadWithTheirMeaning.watch⟩,
    ⟨dutiesOnSliceDataAreDone.watch⟩, ⟨prohibitionsOnSliceDataAreKept.watch⟩, ⟨optionsOnSliceDataMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSliceDataHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSliceDataAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSliceDataStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfSliceDataMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfSliceDataSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfSliceDataKeepTheirBonds.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfSliceDataAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOfSliceDataAreReadWithTheirMeaning.respected ++
    courseOfAmfDeed 9 dutiesOnSliceDataAreDone.respected ++ courseOfAmfDeed 10 prohibitionsOnSliceDataAreKept.respected ++ courseOfAmfDeed 11 optionsOnSliceDataMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
