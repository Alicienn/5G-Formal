import FiveG.Udm.Service

/-! The structured data types for the subscriptions to changes (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the subscriptions to changes: the attributes of each, with their presence and the circumstances that the text gives. -/
def subscriptionsTypes : List CommonType := [
  ⟨"SdmSubscription", "6.1.6.2.3", [
    need "nfInstanceId" (one "NfInstanceId") "the network function that subscribes",
    { name := "implicitUnsubscribe", form := .flagValue, says := "whether the subscription ends with the registration of its subscriber", optional := true, barred := [(onSharedData, true)] },
    cond "expires" (one "DateTime") "when the subscription expires" [[notSo (saysTrue "implicitUnsubscribe")]], need "callbackReference" (one "Uri") "where the notifications go",
    offer "amfServiceName" (one "ServiceName") "the service of the AMF that gets the notifications" [["the consumer is an AMF"]],
    need "monitoredResourceUris" (.listFrom 1 none words) "the resources whose changes are notified",
    offer "singleNssai" (one "Snssai") "the slice to which the notifications are limited" [[fromSmf]],
    offer "dnn" (.either (one "Dnn") (one "WildcardDnn")) "the DNN to which the notifications are limited" [[fromSmf]],
    cond "subscriptionId" words "the subscription in the UDR" [[notSo onNudm, "it is in the answer to a GET"]],
    cond "plmnId" (one "PlmnId") "the network that serves the UE" [["the serving network is not the home network, and the data subscribed depend on the serving network"]],
    free "immediateReport" .flagValue "whether a report is wanted at once",
    cond "report" (one "ImmediateReport") "the data sets that are followed, as they are now" [[inSubscribeAnswer, reportAsked]],
    free "supportedFeatures" (one "SupportedFeatures") "the features that the subscriber supports, or in an answer those that both sides support",
    { name := "contextInfo", form := (one "ContextInfo"), says := "the headers that came with the subscription", barred := [(onNudm, true)] },
    offer "nfChangeFilter" .flagValue "that only a change of the network function is of interest" [[contextsWatched]], free "uniqueSubscription" .flagValue "whether the subscription is the only one",
    free "resetIds" (.listFrom 1 none words) "the identifiers by which a data restoration is matched",
    offer "ueConSmfDataSubFilter" (one "UeContextInSmfDataSubFilter") "the limits for changes of the context in SMF data" [["the changes of the context in SMF data for certain PDU sessions are wanted"]],
    offer "adjacentPlmns" (many "PlmnId") "the networks adjacent to the serving one" [["the changes of the access and mobility data are subscribed"]],
    offer "disasterRoamingInd" .flagValue "whether disaster roaming applies" [["the changes of the access and mobility data, the SMF selection data, the session management data or the slices are subscribed"]],
    free "dataRestorationCallbackUri" (one "Uri") "where the notifications on a data restoration go", free "udrRestartInd" .flagValue "whether the subscription comes from a data restoration",
    { name := "lastSynchronizationTime", form := (one "DateTime"), says := "when the consumer last synchronized", optional := true, offered := [[saysTrue "udrRestartInd"]], barred := [(onNudm, false)] },
    offer "expectedUeBehaviourThresholds" (.mapFrom (.such (hasAtMost 32)) (one "ExpectedUeBehaviourThreshold")) "the confidence and the accuracy that the expected behaviour needs to be notified" [["the consumer needs a certain confidence or accuracy of the expected behaviour"]],
    { name := "guami", form := (one "Guami"), says := "the GUAMI of the AMF that subscribes", optional := true, wanted := [["the consumer is an AMF"]] }], []⟩,
  ⟨"SdmSubsModification", "6.1.6.2.31", [
    free "expires" (one "DateTime") "the new time proposed for the end of the subscription", free "monitoredResourceUris" (.listFrom 1 none words) "the new resources whose changes are notified",
    offer "singleNssai" (one "Snssai") "the slice to which the notifications are limited" [[fromSmf]],
    offer "dnn" (.either (one "Dnn") (one "WildcardDnn")) "the DNN to which the notifications are limited" [[fromSmf]],
    cond "plmnId" (one "PlmnId") "the network that serves the UE" [["the subscriber or the UE is in another network than the UDM"]],
    offer "nfChangeFilter" .flagValue "that only a change of the network function is of interest" [[contextsWatched]],
    offer "ueConSmfDataSubFilter" (one "UeContextInSmfDataSubFilter") "the limits for changes of the context in SMF data" [["the changes of the context in SMF data for certain PDU sessions are wanted"]],
    free "expectedUeBehaviourThresholds" (.mapFrom (.such (hasAtMost 32)) (one "ExpectedUeBehaviourThreshold")) "the new confidence and accuracy that the expected behaviour needs to be notified"], []⟩,
  ⟨"ContextInfo", "6.1.6.2.69", [
    free "origHeaders" (.listFrom 1 none words) "the headers that the UDM received from its consumers",
    free "requestHeaders" (.listFrom 1 none words) "the headers that the UDM sent to network functions"], []⟩]

/-- What the values of attributes in the types for the subscriptions to changes mean, those of an absent attribute included, with an empty text. -/
def subscriptionsMeanings : List PolicyMeaning := [
  ⟨"SdmSubscription", "immediateReport", "true", "a report is required at once", false⟩, ⟨"SdmSubscription", "immediateReport", "false", "a report is not required at once", false⟩,
  ⟨"SdmSubscription", "immediateReport", "", "a report is not required at once", false⟩, ⟨"SdmSubscription", "uniqueSubscription", "true", "the subscription is the only one", false⟩,
  ⟨"SdmSubscription", "uniqueSubscription", "false", "the subscription is not the only one", false⟩, ⟨"SdmSubscription", "disasterRoamingInd", "true", "disaster roaming applies", false⟩,
  ⟨"SdmSubscription", "disasterRoamingInd", "false", "disaster roaming does not apply", false⟩, ⟨"SdmSubscription", "disasterRoamingInd", "", "disaster roaming does not apply", false⟩,
  ⟨"SdmSubscription", "udrRestartInd", "true", "the request comes from a synchronization after a data restoration", false⟩,
  ⟨"SdmSubscription", "udrRestartInd", "false", "the request is a normal one", false⟩, ⟨"SdmSubscription", "udrRestartInd", "", "the request is a normal one", false⟩,
  ⟨"SdmSubscription", "implicitUnsubscribe", "true", "the subscription ends when the subscriber is not registered at the UDM any more", false⟩,
  ⟨"SdmSubscription", "implicitUnsubscribe", "false", "the subscription ends at the time of expires", false⟩,
  ⟨"SdmSubscription", "nfChangeFilter", "true", "the consumer wants a notification when the network function changes", false⟩,
  ⟨"SdmSubscription", "plmnId", "", "the network is the home network", false⟩]

/-- What the network functions do with the subscriptions to changes. -/
def subscriptionsDuties : List UdmDuty := [
  ⟨["UDM"], "removes the subscription", [["implicitUnsubscribe is true", "the last registration of the subscriber for the UE has ended"], ["the time of expires is over"]]⟩,
  ⟨["UDM"], "ignores implicitUnsubscribe", [["the subscription is to shared data"]]⟩,
  ⟨["UDM"], "gives the confirmed time for the end of the subscription in its answer", [["the subscription has expires"]]⟩,
  ⟨[], "sets plmnId of the subscription to the selected network", [["the network is shared through an indirect network sharing", "it gives plmnId in the subscription"]]⟩,
  ⟨["UDM"], "gives in the report the data sets that monitoredResourceUris lists", [["it gives a report at once"]]⟩,
  ⟨["UDM"], "notifies the changes of all DNN configurations and slices", [["the subscription has neither singleNssai nor dnn"]]⟩,
  ⟨["UDM"], "notifies the changes of the slice and of all its DNN configurations", [["the subscription has singleNssai and no dnn"]]⟩,
  ⟨["UDM"], "notifies the changes of the slices that have the DNN and of the configurations of the DNN", [["the subscription has dnn and no singleNssai"]]⟩,
  ⟨["UDM"], "notifies the changes of the slice and of the configuration of the DNN in it", [["the subscription has singleNssai and dnn", "the DNN is available in the slice"]]⟩,
  ⟨["UDM"], "uses singleNssai and dnn as filters for the notifications of the UDR", [["it subscribes at the UDR with the subscription, and the subscription has singleNssai or dnn"]]⟩,
  ⟨["UDM"], "sends the notifications on a data restoration to dataRestorationCallbackUri", [["the subscription has dataRestorationCallbackUri"]]⟩,
  ⟨["UDM"], "writes the headers in ContextInfo as RFC 9110 6.3 does", [["it gives ContextInfo"]]⟩]

/-- What the network functions should do with the subscriptions to changes. -/
def subscriptionsAdvice : List UdmDuty := [
  ⟨["UDM"], "returns a confirmed time for the end of the subscription", [["implicitUnsubscribe is true", "the subscriber is not registered when the subscription comes in"]]⟩,
  ⟨["UDM"], "looks only at the path of a monitored resource behind the name of the API", [["monitoredResourceUris has a URI whose base does not fit"]]⟩]

/-- What the network functions should not do with the subscriptions to changes. -/
def subscriptionsWarnings : List UdmDuty := [
  ⟨[], "changes plmnId of its subscription", [["it modifies its subscription"]]⟩]

/-- What the network functions may do with the subscriptions to changes. -/
def subscriptionsOptions : List UdmDuty := [
  ⟨["UDM"], "ignores the query parameters of a monitored resource", [["monitoredResourceUris has a URI with query parameters"]]⟩,
  ⟨["UDM"], "deletes the subscription in the UDR with subscriptionId", [["the subscription expired or ended with the registration"]]⟩,
  ⟨["UDM"], "gives adjacentPlmnRestrictions or adjacentPlmnMdtUserConsents for the adjacent networks in its report", [["the subscription has adjacentPlmns"]]⟩,
  ⟨[], "subscribes again at the UDM", [["a data restoration notification has a reset identifier of the subscription"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the subscriptions to changes is as its table says (`subscriptionsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSubscriptionsHaveTheirAttributes : Rule (CommonValue "types of subscriptions have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.69"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes
  demands x := hasItsAttributes subscriptionsTypes x
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\"}" }
  broken := { type := "SdmSubscription", value := readJson "{\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSubscriptionsHaveTheirAttributes.watch : Watch typesOfSubscriptionsHaveTheirAttributes where read := sdmValues "types of subscriptions have their attributes"

/-- In the types for the subscriptions to changes, an attribute is there in each case for which its row calls for it (`needed` in `subscriptionsTypes`). -/
abbrev neededAttributesOfSubscriptionsAreGiven : Rule (CommonValue "needed attributes of subscriptions are given") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(neededIn subscriptionsTypes x).isEmpty
  demands x := (neededIn subscriptionsTypes x).all fun r => x.value.has r.name
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\"}" }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSubscriptionsAreGiven.watch : Watch neededAttributesOfSubscriptionsAreGiven where read := sdmValues "needed attributes of subscriptions are given"

/-- In the types for the subscriptions to changes, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `subscriptionsTypes`). -/
abbrev attributesOfSubscriptionsStayInTheirCase : Rule (CommonValue "attributes of subscriptions stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(shutOutIn subscriptionsTypes x).isEmpty
  demands x := (shutOutIn subscriptionsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\"}", told := [(onSharedData, true)] }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\",\"implicitUnsubscribe\":true}", told := [(onSharedData, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionsStayInTheirCase.watch : Watch attributesOfSubscriptionsStayInTheirCase where read := sdmValues "attributes of subscriptions stay in their case"

/-- In the types for the subscriptions to changes, an attribute with a case of its own may be given in this case (`offered` in `subscriptionsTypes`). -/
abbrev attributesOfSubscriptionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of subscriptions may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(offeredIn subscriptionsTypes x).isEmpty
  demands x := (offeredIn subscriptionsTypes x).any fun r => x.value.has r.name
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\",\"guami\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0a1b2c\"},\"amfServiceName\":\"namf-comm\"}", told := [("the consumer is an AMF", true)] }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\",\"guami\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0a1b2c\"}}", told := [("the consumer is an AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionsMayBeGivenInTheirCase.watch : Watch attributesOfSubscriptionsMayBeGivenInTheirCase where read := sdmValues "attributes of subscriptions may be given in their case"

/-- In the types for the subscriptions to changes, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSubscriptionsMayBeGiven : Rule (CommonValue "optional attributes of subscriptions may be given") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.69"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(openIn subscriptionsTypes x).isEmpty
  demands x := (openIn subscriptionsTypes x).any fun r => x.value.has r.name
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}" }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSubscriptionsMayBeGiven.watch : Watch optionalAttributesOfSubscriptionsMayBeGiven where read := sdmValues "optional attributes of subscriptions may be given"

/-- In the types for the subscriptions to changes, an attribute should be there in each case for which its row recommends it (`wanted` in `subscriptionsTypes`). -/
abbrev recommendedAttributesOfSubscriptionsAreGiven : Rule (CommonValue "recommended attributes of subscriptions are given") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩]
  strength := .should
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(wantedIn subscriptionsTypes x).isEmpty
  demands x := (wantedIn subscriptionsTypes x).all fun r => x.value.has r.name
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\",\"guami\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0a1b2c\"}}", told := [("the consumer is an AMF", true)] }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"expires\":\"2026-05-01T10:00:00Z\"}", told := [("the consumer is an AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfSubscriptionsAreGiven.watch : Watch recommendedAttributesOfSubscriptionsAreGiven where read := sdmValues "recommended attributes of subscriptions are given"

/-- In the types for the subscriptions to changes, an attribute that is there gives what its row names, as the sender knows it (`says` in `subscriptionsTypes`). -/
abbrev attributesOfSubscriptionsSayWhatIsKnown : Rule (CommonValue "attributes of subscriptions say what is known") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.69"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := x.isOf subscriptionsTypes && !(knownIn subscriptionsTypes x).isEmpty
  demands x := (knownIn subscriptionsTypes x).all (givesWhatIsKnown x)
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}", known := [("whether a report is wanted at once", "true")] }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}", known := [("whether a report is wanted at once", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionsSayWhatIsKnown.watch : Watch attributesOfSubscriptionsSayWhatIsKnown where read := sdmValues "attributes of subscriptions say what is known"

/-- The sender who wants to say something with an attribute of the types for the subscriptions to changes writes the value that means it, or leaves the attribute out where its absence means it (`subscriptionsMeanings`). -/
abbrev valuesOfSubscriptionsAreWrittenWithTheirMeaning : Rule (CommonValue "values of subscriptions are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := !(meantIn subscriptionsMeanings x).isEmpty
  demands x := saysWhatIsWanted subscriptionsMeanings x
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}", known := [("meaning of immediateReport", "a report is required at once")] }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":false,\"expires\":\"2026-05-01T10:00:00Z\"}", known := [("meaning of immediateReport", "a report is required at once")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSubscriptionsAreWrittenWithTheirMeaning.watch : Watch valuesOfSubscriptionsAreWrittenWithTheirMeaning where read := sdmValues "values of subscriptions are written with their meaning"

/-- The receiver takes from an attribute of the types for the subscriptions to changes, or from its absence, what the table says (`subscriptionsMeanings`). -/
abbrev valuesOfSubscriptionsAreReadWithTheirMeaning : Rule (CommonConclusion "values of subscriptions are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "UDM", "NEF", "NWDAF"]
  applies x := !(meaningsRead subscriptionsMeanings x).isEmpty
  demands x := (meaningsRead subscriptionsMeanings x).any fun m => x.result == m.says
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}", field := "immediateReport", result := "a report is required at once" }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"immediateReport\":true,\"expires\":\"2026-05-01T10:00:00Z\"}", field := "immediateReport", result := "a report is not required at once" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSubscriptionsAreReadWithTheirMeaning.watch : Watch valuesOfSubscriptionsAreReadWithTheirMeaning where read := commonConclusions "values of subscriptions are read with their meaning"

/-- Each deed of `subscriptionsDuties` is done in its case: UDM removes the subscription; UDM ignores implicitUnsubscribe; UDM gives the confirmed time for the end of the subscription in its answer; an NF sets plmnId of the subscription to the selected network; UDM gives in the report the data sets that monitoredResourceUris lists; UDM notifies the changes of all DNN configurations and slices; UDM notifies the changes of the slice and of all its DNN configurations; UDM notifies the changes of the slices that have the DNN and of the configurations of the DNN; UDM notifies the changes of the slice and of the configuration of the DNN in it; UDM uses singleNssai and dnn as filters for the notifications of the UDR; UDM sends the notifications on a data restoration to dataRestorationCallbackUri; UDM writes the headers in ContextInfo as RFC 9110 6.3 does. -/
abbrev dutiesOnSubscriptionsAreDone : Rule (AmfDeed "duties on subscriptions are done") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.69"⟩]
  strength := .must
  actors := ["UDM", "NF"]
  applies x := dueIn subscriptionsDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "removes the subscription", told := [("implicitUnsubscribe is true", true), ("the last registration of the subscriber for the UE has ended", true)], done := true }
  broken := { nfType := "UDM", deed := "removes the subscription", told := [("implicitUnsubscribe is true", true), ("the last registration of the subscriber for the UE has ended", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSubscriptionsAreDone.watch : Watch dutiesOnSubscriptionsAreDone where read := amfDeeds "duties on subscriptions are done"

/-- Each deed of `subscriptionsAdvice` should be done in its case: UDM returns a confirmed time for the end of the subscription; UDM looks only at the path of a monitored resource behind the name of the API. -/
abbrev adviceOnSubscriptionsIsFollowed : Rule (AmfDeed "advice on subscriptions is followed") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := dueIn subscriptionsAdvice x
  demands x := x.done
  respected := { nfType := "UDM", deed := "returns a confirmed time for the end of the subscription", told := [("implicitUnsubscribe is true", true), ("the subscriber is not registered when the subscription comes in", true)], done := true }
  broken := { nfType := "UDM", deed := "returns a confirmed time for the end of the subscription", told := [("implicitUnsubscribe is true", true), ("the subscriber is not registered when the subscription comes in", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnSubscriptionsIsFollowed.watch : Watch adviceOnSubscriptionsIsFollowed where read := amfDeeds "advice on subscriptions is followed"

/-- Each deed of `subscriptionsWarnings` should not be done in its case: an NF changes plmnId of its subscription. -/
abbrev adviceAgainstMisuseOfSubscriptionsIsFollowed : Rule (AmfDeed "advice against misuse of subscriptions is followed") where
  sources := [⟨"29.503", "6.1.6.2.31"⟩]
  strength := .should
  actors := ["NF"]
  applies x := dueIn subscriptionsWarnings x
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "changes plmnId of its subscription", told := [("it modifies its subscription", true)], done := false }
  broken := { nfType := "AMF", deed := "changes plmnId of its subscription", told := [("it modifies its subscription", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceAgainstMisuseOfSubscriptionsIsFollowed.watch : Watch adviceAgainstMisuseOfSubscriptionsIsFollowed where read := amfDeeds "advice against misuse of subscriptions is followed"

/-- Each deed of `subscriptionsOptions` may be done in its case: UDM ignores the query parameters of a monitored resource; UDM deletes the subscription in the UDR with subscriptionId; UDM gives adjacentPlmnRestrictions or adjacentPlmnMdtUserConsents for the adjacent networks in its report; an NF subscribes again at the UDM. -/
abbrev optionsOnSubscriptionsMayBeUsed : Rule (AmfDeed "options on subscriptions may be used") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩]
  strength := .may
  actors := ["UDM", "NF"]
  applies x := dueIn subscriptionsOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "ignores the query parameters of a monitored resource", told := [("monitoredResourceUris has a URI with query parameters", true)], done := true }
  broken := { nfType := "UDM", deed := "ignores the query parameters of a monitored resource", told := [("monitoredResourceUris has a URI with query parameters", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSubscriptionsMayBeUsed.watch : Watch optionsOnSubscriptionsMayBeUsed where read := amfDeeds "options on subscriptions may be used"

/-! ## The subject -/

def subscriptionsSubject : Subject where
  title := "5G UDM subscriber data: the subscriptions to changes"
  members := [⟨typesOfSubscriptionsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSubscriptionsAreGiven.watch⟩, ⟨attributesOfSubscriptionsStayInTheirCase.watch⟩,
    ⟨attributesOfSubscriptionsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfSubscriptionsMayBeGiven.watch⟩, ⟨recommendedAttributesOfSubscriptionsAreGiven.watch⟩,
    ⟨attributesOfSubscriptionsSayWhatIsKnown.watch⟩, ⟨valuesOfSubscriptionsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSubscriptionsAreReadWithTheirMeaning.watch⟩,
    ⟨dutiesOnSubscriptionsAreDone.watch⟩, ⟨adviceOnSubscriptionsIsFollowed.watch⟩, ⟨adviceAgainstMisuseOfSubscriptionsIsFollowed.watch⟩, ⟨optionsOnSubscriptionsMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSubscriptionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSubscriptionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSubscriptionsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSubscriptionsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfSubscriptionsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfSubscriptionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfSubscriptionsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfSubscriptionsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfSubscriptionsAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 10 dutiesOnSubscriptionsAreDone.respected ++
    courseOfAmfDeed 11 adviceOnSubscriptionsIsFollowed.respected ++ courseOfAmfDeed 12 adviceAgainstMisuseOfSubscriptionsIsFollowed.respected ++
    courseOfAmfDeed 13 optionsOnSubscriptionsMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
