import FiveG.Udm.Service

/-! The structured data types for the selection of an SMF (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the selection of an SMF: the attributes of each, with their presence and the circumstances that the text gives. -/
def smfSelectionTypes : List CommonType := [
  ⟨"SmfSelectionSubscriptionData", "6.1.6.2.5", [
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports",
    free "subscribedSnssaiInfos" (.either .emptyObject (.mapFrom (.such isSnssaiText) (one "SnssaiInfo"))) "the subscribed slices with their DNNs",
    free "sharedSnssaiInfosId" (one "SharedDataId") "the identifier of the shared slices with their DNNs",
    { name := "hssGroupId", form := (one "NfGroupId"), says := "the HSS group of the subscription", optional := true, barred := [(onNudm, true)] },
    { name := "additionalSharedSnssaiInfosIds", form := (many "SharedDataId"), says := "more identifiers of shared slices with their DNNs", optional := true, barred := [(notSo (has "sharedSnssaiInfosId"), true)] }], []⟩,
  ⟨"DnnInfo", "6.1.6.2.6", [
    need "dnn" (.either (one "Dnn") (one "WildcardDnn")) "the DNN without its operator, or the wildcard", free "defaultDnnIndicator" (one "DnnIndicator") "whether it is the default DNN",
    free "lboRoamingAllowed" (one "LboRoamingAllowed") "whether local breakout is allowed for the DNN when the UE roams",
    free "iwkEpsInd" (one "IwkEpsInd") "whether interworking with EPS and EPC or ePDG is subscribed",
    { name := "dnnBarred", form := .flagValue, says := "whether the DNN is barred", optional := true, barred := [(onNudm, true)] },
    free "invokeNefInd" .flagValue "whether infrequent small data go through the NEF", free "smfList" (many "NfInstanceId") "the SMFs of a static IP address or prefix",
    free "ipv4Index" (one "IpIndex") "the pool or the server for IPv4 by which the AMF selects the SMF",
    free "ipv6Index" (one "IpIndex") "the pool or the server for IPv6 by which the AMF selects the SMF",
    free "sameSmfInd" .flagValue "whether all PDU sessions to the same DNN and slice need the same SMF", free "hrSboAllowed" .flagValue "whether session breakout in the visited network is allowed",
    free "additionalSmfSelectionInfo" (one "AdditionalSmfSelectionInfo") "what else selects the SMF in the target network",
    free "localOffloadingMngtInd" .flagValue "whether the management of local offloading is allowed"], []⟩,
  ⟨"SnssaiInfo", "6.1.6.2.7", [
    need "dnnInfos" (many "DnnInfo") "the DNNs of the slice"], []⟩,
  ⟨"DnnLadnServiceAreas", "6.1.6.2.105", [
    need "dnnLadnServiceAreas" (many "DnnLadnServiceArea") "the LADN service areas of the DNNs"], []⟩,
  ⟨"DnnLadnServiceArea", "6.1.6.2.106", [
    need "dnn" (.either (one "Dnn") (one "WildcardDnn")) "the DNN without its operator, or the wildcard", need "ladnServiceArea" (many "Tai") "the tracking areas of the LADN"], []⟩,
  ⟨"AdditionalSmfSelectionInfo", "6.1.6.2.121", [
    cond "targetPlmn" (one "PlmnIdNid") "the network to which the traffic is routed by the subscription" [["the sender supports the routing to a target core network by the subscription"]]], []⟩]

/-- The values that a case settles in the types for the selection of an SMF, each as a text. -/
def smfSelectionCases : List CommonCase := [
  ⟨"DnnInfo", "defaultDnnIndicator", [gives "*" "dnn"], ["false"]⟩]

/-- What the values of attributes in the types for the selection of an SMF mean, those of an absent attribute included, with an empty text. -/
def smfSelectionMeanings : List PolicyMeaning := [
  ⟨"DnnInfo", "defaultDnnIndicator", "true", "the DNN is the default one", false⟩, ⟨"DnnInfo", "defaultDnnIndicator", "false", "the DNN is not the default one", false⟩,
  ⟨"DnnInfo", "defaultDnnIndicator", "", "the DNN is not the default one", false⟩, ⟨"DnnInfo", "lboRoamingAllowed", "true", "local breakout is allowed for the DNN when the UE roams", false⟩,
  ⟨"DnnInfo", "lboRoamingAllowed", "false", "local breakout is not allowed for the DNN when the UE roams", false⟩,
  ⟨"DnnInfo", "lboRoamingAllowed", "", "local breakout is not allowed for the DNN when the UE roams", false⟩, ⟨"DnnInfo", "iwkEpsInd", "true", "interworking with EPS is subscribed", false⟩,
  ⟨"DnnInfo", "iwkEpsInd", "false", "interworking with EPS is not subscribed", false⟩, ⟨"DnnInfo", "iwkEpsInd", "", "interworking with EPS is not subscribed", false⟩,
  ⟨"DnnInfo", "dnnBarred", "true", "the DNN is barred", false⟩, ⟨"DnnInfo", "dnnBarred", "false", "the DNN is not barred", false⟩, ⟨"DnnInfo", "dnnBarred", "", "the DNN is not barred", false⟩,
  ⟨"DnnInfo", "invokeNefInd", "true", "small data go through the NEF", false⟩, ⟨"DnnInfo", "invokeNefInd", "false", "small data do not go through the NEF", false⟩,
  ⟨"DnnInfo", "invokeNefInd", "", "small data do not go through the NEF", false⟩, ⟨"DnnInfo", "sameSmfInd", "true", "the same SMF is required for all PDU sessions to the DNN and slice", false⟩,
  ⟨"DnnInfo", "sameSmfInd", "false", "the same SMF is not required for all PDU sessions to the DNN and slice", false⟩,
  ⟨"DnnInfo", "sameSmfInd", "", "the same SMF is not required for all PDU sessions to the DNN and slice", false⟩,
  ⟨"DnnInfo", "hrSboAllowed", "true", "session breakout in the visited network is allowed", false⟩,
  ⟨"DnnInfo", "hrSboAllowed", "false", "session breakout in the visited network is not allowed", false⟩,
  ⟨"DnnInfo", "hrSboAllowed", "", "session breakout in the visited network is not allowed", false⟩,
  ⟨"DnnInfo", "localOffloadingMngtInd", "true", "the management of local offloading is allowed", false⟩,
  ⟨"DnnInfo", "localOffloadingMngtInd", "false", "the management of local offloading is not allowed", false⟩,
  ⟨"DnnInfo", "localOffloadingMngtInd", "", "the management of local offloading is not allowed", false⟩]

/-- What the network functions do with the selection of an SMF. -/
def smfSelectionDuties : List UdmDuty := [
  ⟨["UDM"], "takes a barred DNN from the UDR as not subscribed", [["the UDR gave dnnBarred with true"]]⟩,
  ⟨["AMF"], "prefers the individual data on the slice", [["the individual and the shared data have the same slice", "no treatment instruction says otherwise"]]⟩]

/-- What the network functions may do with the selection of an SMF. -/
def smfSelectionOptions : List UdmDuty := [
  ⟨["UDM"], "finds the HSS with hssGroupId of the SMF selection data", [["the UDR gave hssGroupId in the SMF selection data"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the selection of an SMF is as its table says (`smfSelectionTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSmfSelectionHaveTheirAttributes : Rule (CommonValue "types of smf selection have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.6"⟩, ⟨"29.503", "6.1.6.2.7"⟩, ⟨"29.503", "6.1.6.2.105"⟩, ⟨"29.503", "6.1.6.2.106"⟩, ⟨"29.503", "6.1.6.2.121"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf smfSelectionTypes
  demands x := hasItsAttributes smfSelectionTypes x
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\"}" }
  broken := { type := "DnnInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSmfSelectionHaveTheirAttributes.watch : Watch typesOfSmfSelectionHaveTheirAttributes where read := sdmValues "types of smf selection have their attributes"

/-- In the types for the selection of an SMF, an attribute is there in each case for which its row calls for it (`needed` in `smfSelectionTypes`). -/
abbrev neededAttributesOfSmfSelectionAreGiven : Rule (CommonValue "needed attributes of smf selection are given") where
  sources := [⟨"29.503", "6.1.6.2.121"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf smfSelectionTypes && !(neededIn smfSelectionTypes x).isEmpty
  demands x := (neededIn smfSelectionTypes x).all fun r => x.value.has r.name
  respected := { type := "AdditionalSmfSelectionInfo", value := readJson "{\"targetPlmn\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the sender supports the routing to a target core network by the subscription", true)] }
  broken := { type := "AdditionalSmfSelectionInfo", value := readJson "{}", told := [("the sender supports the routing to a target core network by the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSmfSelectionAreGiven.watch : Watch neededAttributesOfSmfSelectionAreGiven where read := sdmValues "needed attributes of smf selection are given"

/-- In the types for the selection of an SMF, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `smfSelectionTypes`). -/
abbrev attributesOfSmfSelectionStayInTheirCase : Rule (CommonValue "attributes of smf selection stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf smfSelectionTypes && !(shutOutIn smfSelectionTypes x).isEmpty
  demands x := (shutOutIn smfSelectionTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SmfSelectionSubscriptionData", value := readJson "{}", told := [(onNudm, true)] }
  broken := { type := "SmfSelectionSubscriptionData", value := readJson "{\"hssGroupId\":\"g1\"}", told := [(onNudm, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmfSelectionStayInTheirCase.watch : Watch attributesOfSmfSelectionStayInTheirCase where read := sdmValues "attributes of smf selection stay in their case"

/-- In the types for the selection of an SMF, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSmfSelectionMayBeGiven : Rule (CommonValue "optional attributes of smf selection may be given") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.6"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf smfSelectionTypes && !(openIn smfSelectionTypes x).isEmpty
  demands x := (openIn smfSelectionTypes x).any fun r => x.value.has r.name
  respected := { type := "SmfSelectionSubscriptionData", value := readJson "{\"supportedFeatures\":\"1F\"}" }
  broken := { type := "SmfSelectionSubscriptionData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSmfSelectionMayBeGiven.watch : Watch optionalAttributesOfSmfSelectionMayBeGiven where read := sdmValues "optional attributes of smf selection may be given"

/-- In the types for the selection of an SMF, an attribute that is there gives what its row names, as the sender knows it (`says` in `smfSelectionTypes`). -/
abbrev attributesOfSmfSelectionSayWhatIsKnown : Rule (CommonValue "attributes of smf selection say what is known") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.6"⟩, ⟨"29.503", "6.1.6.2.7"⟩, ⟨"29.503", "6.1.6.2.105"⟩, ⟨"29.503", "6.1.6.2.106"⟩, ⟨"29.503", "6.1.6.2.121"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf smfSelectionTypes && !(knownIn smfSelectionTypes x).isEmpty
  demands x := (knownIn smfSelectionTypes x).all (givesWhatIsKnown x)
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"invokeNefInd\":true}", known := [("whether infrequent small data go through the NEF", "true")] }
  broken := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"invokeNefInd\":true}", known := [("whether infrequent small data go through the NEF", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmfSelectionSayWhatIsKnown.watch : Watch attributesOfSmfSelectionSayWhatIsKnown where read := sdmValues "attributes of smf selection say what is known"

/-- In the types for the selection of an SMF, an attribute that is there has, in each case of `smfSelectionCases`, one of the values of the row. -/
abbrev valuesOfSmfSelectionFitTheirCase : Rule (CommonValue "values of smf selection fit their case") where
  sources := [⟨"29.503", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(casesIn smfSelectionCases x).isEmpty
  demands x := (casesIn smfSelectionCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"*\",\"defaultDnnIndicator\":false}" }
  broken := { type := "DnnInfo", value := readJson "{\"dnn\":\"*\",\"defaultDnnIndicator\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSmfSelectionFitTheirCase.watch : Watch valuesOfSmfSelectionFitTheirCase where read := sdmValues "values of smf selection fit their case"

/-- The sender who wants to say something with an attribute of the types for the selection of an SMF writes the value that means it, or leaves the attribute out where its absence means it (`smfSelectionMeanings`). -/
abbrev valuesOfSmfSelectionAreWrittenWithTheirMeaning : Rule (CommonValue "values of smf selection are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meantIn smfSelectionMeanings x).isEmpty
  demands x := saysWhatIsWanted smfSelectionMeanings x
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"defaultDnnIndicator\":true}", known := [("meaning of defaultDnnIndicator", "the DNN is the default one")] }
  broken := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"defaultDnnIndicator\":false}", known := [("meaning of defaultDnnIndicator", "the DNN is the default one")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSmfSelectionAreWrittenWithTheirMeaning.watch : Watch valuesOfSmfSelectionAreWrittenWithTheirMeaning where read := sdmValues "values of smf selection are written with their meaning"

/-- The receiver takes from an attribute of the types for the selection of an SMF, or from its absence, what the table says (`smfSelectionMeanings`). -/
abbrev valuesOfSmfSelectionAreReadWithTheirMeaning : Rule (CommonConclusion "values of smf selection are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meaningsRead smfSelectionMeanings x).isEmpty
  demands x := (meaningsRead smfSelectionMeanings x).any fun m => x.result == m.says
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"defaultDnnIndicator\":true}", field := "defaultDnnIndicator", result := "the DNN is the default one" }
  broken := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\",\"defaultDnnIndicator\":true}", field := "defaultDnnIndicator", result := "the DNN is not the default one" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSmfSelectionAreReadWithTheirMeaning.watch : Watch valuesOfSmfSelectionAreReadWithTheirMeaning where read := commonConclusions "values of smf selection are read with their meaning"

/-- Each deed of `smfSelectionDuties` is done in its case: UDM takes a barred DNN from the UDR as not subscribed; AMF prefers the individual data on the slice. -/
abbrev dutiesOnSmfSelectionAreDone : Rule (AmfDeed "duties on smf selection are done") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["AMF", "UDM"]
  applies x := dueIn smfSelectionDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "takes a barred DNN from the UDR as not subscribed", told := [("the UDR gave dnnBarred with true", true)], done := true }
  broken := { nfType := "UDM", deed := "takes a barred DNN from the UDR as not subscribed", told := [("the UDR gave dnnBarred with true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSmfSelectionAreDone.watch : Watch dutiesOnSmfSelectionAreDone where read := amfDeeds "duties on smf selection are done"

/-- Each deed of `smfSelectionOptions` may be done in its case: UDM finds the HSS with hssGroupId of the SMF selection data. -/
abbrev optionsOnSmfSelectionMayBeUsed : Rule (AmfDeed "options on smf selection may be used") where
  sources := [⟨"29.503", "6.1.6.2.5"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := dueIn smfSelectionOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "finds the HSS with hssGroupId of the SMF selection data", told := [("the UDR gave hssGroupId in the SMF selection data", true)], done := true }
  broken := { nfType := "UDM", deed := "finds the HSS with hssGroupId of the SMF selection data", told := [("the UDR gave hssGroupId in the SMF selection data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSmfSelectionMayBeUsed.watch : Watch optionsOnSmfSelectionMayBeUsed where read := amfDeeds "options on smf selection may be used"

/-! ## The subject -/

def smfSelectionSubject : Subject where
  title := "5G UDM subscriber data: the selection of an SMF"
  members := [⟨typesOfSmfSelectionHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSmfSelectionAreGiven.watch⟩, ⟨attributesOfSmfSelectionStayInTheirCase.watch⟩,
    ⟨optionalAttributesOfSmfSelectionMayBeGiven.watch⟩, ⟨attributesOfSmfSelectionSayWhatIsKnown.watch⟩, ⟨valuesOfSmfSelectionFitTheirCase.watch⟩,
    ⟨valuesOfSmfSelectionAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSmfSelectionAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnSmfSelectionAreDone.watch⟩, ⟨optionsOnSmfSelectionMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSmfSelectionHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSmfSelectionAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSmfSelectionStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfSmfSelectionMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfSmfSelectionSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 valuesOfSmfSelectionFitTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfSmfSelectionAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOfSmfSelectionAreReadWithTheirMeaning.respected ++
    courseOfAmfDeed 9 dutiesOnSmfSelectionAreDone.respected ++ courseOfAmfDeed 10 optionsOnSmfSelectionMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
