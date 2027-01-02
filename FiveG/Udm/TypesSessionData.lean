import FiveG.Udm.Service

/-! The structured data types for the session management data of a subscription (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the session management data of a subscription: the attributes of each, with their presence and the circumstances that the text gives. -/
def sessionDataTypes : List CommonType := [
  ⟨"OdbExemptedDnnInfo", "6.1.6.2.122", [
    need "odbExemptedInd" .onlyTrue "that the DNN is exempted from the barring by the operator", need "dnnConfiguration" (one "DnnConfiguration") "the configuration of the exempted DNN",
    cond "odbExemptedConditionsData" (.mapFrom (.such (hasAtMost 32)) (one "OdbExemptedConditions")) "the conditions of the exemption" [["the DNN is exempted only where one of certain conditions is met"]]], []⟩,
  ⟨"OdbExemptedConditions", "6.1.6.2.123", [
    cond "spatialValidityCond" (one "SpatialValidityCond") "the place in which the DNN is exempted" [["the exemption depends on the place"]],
    cond "validityTime" (one "DateTime") "the time in which the DNN is exempted" [["the exemption depends on the time"]]], []⟩,
  ⟨"SessionManagementSubscriptionData", "6.1.6.2.8", [
    need "singleNssai" (one "Snssai") "the slice",
    free "dnnConfigurations" (.either .emptyObject (.mapFrom (.either (one "Dnn") (one "WildcardDnn")) (one "DnnConfiguration"))) "the configurations of the DNNs in the slice",
    free "internalGroupIds" (many "GroupId") "the internal groups of the UE",
    free "sharedVnGroupDataIds" (.mapFrom (one "GroupId") (one "SharedDataId")) "the identifiers of the shared data on the 5G VN groups",
    { name := "traceData", form := (one "TraceData"), says := "what has to be traced for the UE", optional := true, barred := [(awayFromHome, true)] },
    free "sharedDnnConfigurationsId" (one "SharedDataId") "the identifier of the shared DNN configurations",
    free "sharedTraceDataId" (one "SharedDataId") "the identifier of the shared trace requirements",
    free "odbPacketServices" (one "OdbPacketServices") "the barring of packet services by the operator",
    offer "odbExemptedDnnData" (.mapFrom (one "Dnn") (one "OdbExemptedDnnInfo")) "the DNNs that the barring does not touch" [[has "odbPacketServices", "the SMF supports the feature OdbExemptedDnn"]],
    { name := "expectedUeBehavioursList", form := (.mapFrom (one "Dnn") (one "ExpectedUeBehaviourData")), says := "the expected behaviour of the UE for each DNN", optional := true, barred := [(onNudm, false)] },
    { name := "expectedUeBehaviourData", form := (.mapFrom (one "Dnn") (.mapFrom words (one "ExpectedUeBehaviourData"))), says := "the sets of expected behaviour of the UE for each DNN", optional := true, barred := [(onNudm, false)] },
    { name := "appSpecificExpectedUeBehaviourData", form := (.mapFrom (one "Dnn") (.mapFrom words (one "AppSpecificExpectedUeBehaviourData"))), says := "the sets of expected behaviour for single applications, for each DNN", optional := true, barred := [(onNudm, false)] },
    { name := "suggestedPacketNumDlList", form := (.mapFrom (one "Dnn") (one "SuggestedPacketNumDl")), says := "the number of downlink packets to buffer for each DNN", optional := true, barred := [(onNudm, false)] },
    free "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "the subscribed charging characteristics", free "chfGroupId" (one "NfGroupId") "the CHF group of the subscription",
    free "nsacMode" (one "NsacAdmissionMode") "who admits UEs to the slice when they roam", free "sessInactTimer" (one "DurationSec") "the inactivity timer of the PDU sessions in the slice",
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports",
    { name := "additionalSharedDnnConfigurationsIds", form := (many "SharedDataId"), says := "more identifiers of shared DNN configurations", optional := true, barred := [(notSo (has "sharedDnnConfigurationsId"), true)] },
    { name := "ueLevelMeasConfig", form := (one "UeLevelMeasurementsConfiguration"), says := "the configuration of the measurements of the UE", needed := [["a measurement task on the UE based on signalling is activated", notSo awayFromHome]], barred := [(awayFromHome, true)] }], []⟩,
  ⟨"ExtendedSmSubsData", "6.1.6.2.80", [
    free "individualSmSubsData" (.listFrom 0 none (one "SessionManagementSubscriptionData")) "the session management data of the UE alone",
    need "sharedSmSubsDataIds" (many "SharedDataId") "the identifiers of the shared session management data"], []⟩,
  ⟨"PcfSelectionAssistanceInfo", "6.1.6.2.75", [
    need "dnn" (one "Dnn") "the DNN for which one PCF is needed", need "singleNssai" (one "Snssai") "the slice for which one PCF is needed"], []⟩,
  ⟨"SuggestedPacketNumDl", "6.1.6.2.52", [
    need "suggestedPacketNumDl" (.whole (some 1) none) "how many downlink packets to buffer", free "validityTime" (one "DateTime") "when the number of packets expires"], []⟩]

/-- What the values of attributes in the types for the session management data of a subscription mean, those of an absent attribute included, with an empty text. -/
def sessionDataMeanings : List PolicyMeaning := [
  ⟨"SuggestedPacketNumDl", "validityTime", "", "the parameters do not expire", false⟩]

/-- What the network functions do with the session management data of a subscription. -/
def sessionDataDuties : List UdmDuty := [
  ⟨["UDM"], "gives the same odbPacketServices in the session management data and in the access and mobility data", [["both data sets of the UE have odbPacketServices"]]⟩,
  ⟨["SMF"], "decides with odbExemptedDnnData, and not with odbPacketServices, whether the PDU session may be set up", [["odbExemptedDnnData is there"]]⟩,
  ⟨["SMF"], "ignores expectedUeBehavioursList", [["expectedUeBehaviourData is there"]]⟩, ⟨["SMF"], "uses sessInactTimer for 3GPP and for non-3GPP access", [["sessInactTimer is there"]]⟩,
  ⟨["SMF"], "prefers the individual attributes of the DNN configuration", [["the individual and the shared data have the same DNN", "no treatment instruction says otherwise"]]⟩,
  ⟨["SMF"], "prefers the individual attributes of the session management data", [["the individual and the shared data have the same slice", "no treatment instruction says otherwise"]]⟩,
  ⟨["SMF"], "deletes the suggested number of downlink packets", [["its validityTime is over"]]⟩]

/-- What the network functions do not do with the session management data of a subscription. -/
def sessionDataProhibitions : List UdmDuty := [
  ⟨["SMF"], "releases PDU sessions because odbPacketServices changed", [["odbPacketServices changed"]]⟩,
  ⟨["SMF"], "takes a 5G VN group from the key of an entry of sharedVnGroupDataIds", [["it received sharedVnGroupDataIds"]]⟩]

/-- What the network functions may do with the session management data of a subscription. -/
def sessionDataOptions : List UdmDuty := [
  ⟨["SMF"], "finds the CHF with chfGroupId", [["chfGroupId is there"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the session management data of a subscription is as its table says (`sessionDataTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSessionDataHaveTheirAttributes : Rule (CommonValue "types of session data have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.52"⟩, ⟨"29.503", "6.1.6.2.75"⟩, ⟨"29.503", "6.1.6.2.80"⟩, ⟨"29.503", "6.1.6.2.122"⟩, ⟨"29.503", "6.1.6.2.123"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes
  demands x := hasItsAttributes sessionDataTypes x
  respected := { type := "OdbExemptedDnnInfo", value := readJson "{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}" }
  broken := { type := "OdbExemptedDnnInfo", value := readJson "{\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSessionDataHaveTheirAttributes.watch : Watch typesOfSessionDataHaveTheirAttributes where read := sdmValues "types of session data have their attributes"

/-- In the types for the session management data of a subscription, an attribute is there in each case for which its row calls for it (`needed` in `sessionDataTypes`). -/
abbrev neededAttributesOfSessionDataAreGiven : Rule (CommonValue "needed attributes of session data are given") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.122"⟩, ⟨"29.503", "6.1.6.2.123"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes && !(neededIn sessionDataTypes x).isEmpty
  demands x := (neededIn sessionDataTypes x).all fun r => x.value.has r.name
  respected := { type := "OdbExemptedDnnInfo", value := readJson "{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}},\"odbExemptedConditionsData\":{\"a\":{}}}", told := [("the DNN is exempted only where one of certain conditions is met", true)] }
  broken := { type := "OdbExemptedDnnInfo", value := readJson "{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}", told := [("the DNN is exempted only where one of certain conditions is met", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSessionDataAreGiven.watch : Watch neededAttributesOfSessionDataAreGiven where read := sdmValues "needed attributes of session data are given"

/-- In the types for the session management data of a subscription, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `sessionDataTypes`). -/
abbrev attributesOfSessionDataStayInTheirCase : Rule (CommonValue "attributes of session data stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes && !(shutOutIn sessionDataTypes x).isEmpty
  demands x := (shutOutIn sessionDataTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1}}", told := [(awayFromHome, true)] }
  broken := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"traceData\":{\"traceRef\":\"12345-0a1b2c\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"0a\",\"eventList\":\"0a\"}}", told := [(awayFromHome, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionDataStayInTheirCase.watch : Watch attributesOfSessionDataStayInTheirCase where read := sdmValues "attributes of session data stay in their case"

/-- In the types for the session management data of a subscription, an attribute with a case of its own may be given in this case (`offered` in `sessionDataTypes`). -/
abbrev attributesOfSessionDataMayBeGivenInTheirCase : Rule (CommonValue "attributes of session data may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes && !(offeredIn sessionDataTypes x).isEmpty
  demands x := (offeredIn sessionDataTypes x).any fun r => x.value.has r.name
  respected := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"odbPacketServices\":\"ALL_PACKET_SERVICES\",\"odbExemptedDnnData\":{\"internet\":{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}}}", told := [("the SMF supports the feature OdbExemptedDnn", true)] }
  broken := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"odbPacketServices\":\"ALL_PACKET_SERVICES\"}", told := [("the SMF supports the feature OdbExemptedDnn", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionDataMayBeGivenInTheirCase.watch : Watch attributesOfSessionDataMayBeGivenInTheirCase where read := sdmValues "attributes of session data may be given in their case"

/-- In the types for the session management data of a subscription, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSessionDataMayBeGiven : Rule (CommonValue "optional attributes of session data may be given") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.52"⟩, ⟨"29.503", "6.1.6.2.80"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes && !(openIn sessionDataTypes x).isEmpty
  demands x := (openIn sessionDataTypes x).any fun r => x.value.has r.name
  respected := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"a\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}}" }
  broken := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSessionDataMayBeGiven.watch : Watch optionalAttributesOfSessionDataMayBeGiven where read := sdmValues "optional attributes of session data may be given"

/-- In the types for the session management data of a subscription, an attribute that is there gives what its row names, as the sender knows it (`says` in `sessionDataTypes`). -/
abbrev attributesOfSessionDataSayWhatIsKnown : Rule (CommonValue "attributes of session data say what is known") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.52"⟩, ⟨"29.503", "6.1.6.2.75"⟩, ⟨"29.503", "6.1.6.2.80"⟩, ⟨"29.503", "6.1.6.2.122"⟩, ⟨"29.503", "6.1.6.2.123"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf sessionDataTypes && !(knownIn sessionDataTypes x).isEmpty
  demands x := (knownIn sessionDataTypes x).all (givesWhatIsKnown x)
  respected := { type := "OdbExemptedDnnInfo", value := readJson "{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}", known := [("that the DNN is exempted from the barring by the operator", "true")] }
  broken := { type := "OdbExemptedDnnInfo", value := readJson "{\"odbExemptedInd\":true,\"dnnConfiguration\":{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}}", known := [("that the DNN is exempted from the barring by the operator", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionDataSayWhatIsKnown.watch : Watch attributesOfSessionDataSayWhatIsKnown where read := sdmValues "attributes of session data say what is known"

/-- The sender who wants to say something with an attribute of the types for the session management data of a subscription writes the value that means it, or leaves the attribute out where its absence means it (`sessionDataMeanings`). -/
abbrev valuesOfSessionDataAreWrittenWithTheirMeaning : Rule (CommonValue "values of session data are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.52"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(meantIn sessionDataMeanings x).isEmpty
  demands x := saysWhatIsWanted sessionDataMeanings x
  respected := { type := "SuggestedPacketNumDl", value := readJson "{\"suggestedPacketNumDl\":1}", known := [("meaning of validityTime", "the parameters do not expire")] }
  broken := { type := "SuggestedPacketNumDl", value := readJson "{\"suggestedPacketNumDl\":1,\"validityTime\":\"2026-05-01T10:00:00Z\"}", known := [("meaning of validityTime", "the parameters do not expire")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSessionDataAreWrittenWithTheirMeaning.watch : Watch valuesOfSessionDataAreWrittenWithTheirMeaning where read := sdmValues "values of session data are written with their meaning"

/-- The receiver takes from an attribute of the types for the session management data of a subscription, or from its absence, what the table says (`sessionDataMeanings`). -/
abbrev valuesOfSessionDataAreReadWithTheirMeaning : Rule (CommonConclusion "values of session data are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.52"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(meaningsRead sessionDataMeanings x).isEmpty
  demands x := (meaningsRead sessionDataMeanings x).any fun m => x.result == m.says
  respected := { type := "SuggestedPacketNumDl", value := readJson "{\"suggestedPacketNumDl\":1}", field := "validityTime", result := "the parameters do not expire" }
  broken := { type := "SuggestedPacketNumDl", value := readJson "{\"suggestedPacketNumDl\":1}", field := "validityTime", result := "nothing at all" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSessionDataAreReadWithTheirMeaning.watch : Watch valuesOfSessionDataAreReadWithTheirMeaning where read := commonConclusions "values of session data are read with their meaning"

/-- Each deed of `sessionDataDuties` is done in its case: UDM gives the same odbPacketServices in the session management data and in the access and mobility data; SMF decides with odbExemptedDnnData, and not with odbPacketServices, whether the PDU session may be set up; SMF ignores expectedUeBehavioursList; SMF uses sessInactTimer for 3GPP and for non-3GPP access; SMF prefers the individual attributes of the DNN configuration; SMF prefers the individual attributes of the session management data; SMF deletes the suggested number of downlink packets. -/
abbrev dutiesOnSessionDataAreDone : Rule (AmfDeed "duties on session data are done") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.52"⟩, ⟨"29.503", "6.1.6.2.80"⟩]
  strength := .must
  actors := ["SMF", "UDM"]
  applies x := dueIn sessionDataDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives the same odbPacketServices in the session management data and in the access and mobility data", told := [("both data sets of the UE have odbPacketServices", true)], done := true }
  broken := { nfType := "UDM", deed := "gives the same odbPacketServices in the session management data and in the access and mobility data", told := [("both data sets of the UE have odbPacketServices", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSessionDataAreDone.watch : Watch dutiesOnSessionDataAreDone where read := amfDeeds "duties on session data are done"

/-- Each deed of `sessionDataProhibitions` is not done in its case: SMF releases PDU sessions because odbPacketServices changed; SMF takes a 5G VN group from the key of an entry of sharedVnGroupDataIds. -/
abbrev prohibitionsOnSessionDataAreKept : Rule (AmfDeed "prohibitions on session data are kept") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := dueIn sessionDataProhibitions x
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "releases PDU sessions because odbPacketServices changed", told := [("odbPacketServices changed", true)], done := false }
  broken := { nfType := "SMF", deed := "releases PDU sessions because odbPacketServices changed", told := [("odbPacketServices changed", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnSessionDataAreKept.watch : Watch prohibitionsOnSessionDataAreKept where read := amfDeeds "prohibitions on session data are kept"

/-- Each deed of `sessionDataOptions` may be done in its case: SMF finds the CHF with chfGroupId. -/
abbrev optionsOnSessionDataMayBeUsed : Rule (AmfDeed "options on session data may be used") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := dueIn sessionDataOptions x
  demands x := x.done
  respected := { nfType := "SMF", deed := "finds the CHF with chfGroupId", told := [("chfGroupId is there", true)], done := true }
  broken := { nfType := "SMF", deed := "finds the CHF with chfGroupId", told := [("chfGroupId is there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSessionDataMayBeUsed.watch : Watch optionsOnSessionDataMayBeUsed where read := amfDeeds "options on session data may be used"

/-! ## The subject -/

def sessionDataSubject : Subject where
  title := "5G UDM subscriber data: the session management data of a subscription"
  members := [⟨typesOfSessionDataHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSessionDataAreGiven.watch⟩, ⟨attributesOfSessionDataStayInTheirCase.watch⟩, ⟨attributesOfSessionDataMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfSessionDataMayBeGiven.watch⟩, ⟨attributesOfSessionDataSayWhatIsKnown.watch⟩, ⟨valuesOfSessionDataAreWrittenWithTheirMeaning.watch⟩,
    ⟨valuesOfSessionDataAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnSessionDataAreDone.watch⟩, ⟨prohibitionsOnSessionDataAreKept.watch⟩, ⟨optionsOnSessionDataMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSessionDataHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSessionDataAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSessionDataStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSessionDataMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfSessionDataMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfSessionDataSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfSessionDataAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOfSessionDataAreReadWithTheirMeaning.respected ++
    courseOfAmfDeed 9 dutiesOnSessionDataAreDone.respected ++ courseOfAmfDeed 10 prohibitionsOnSessionDataAreKept.respected ++ courseOfAmfDeed 11 optionsOnSessionDataMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
