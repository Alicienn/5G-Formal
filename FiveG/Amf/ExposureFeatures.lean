import FiveG.Amf.ExposureApi
import FiveG.Amf.Features

/-! The features of the five other services of the AMF: what each brings, how they are negotiated, and what exists only with one of them (29.518 6.2.8, 6.3.8, 6.4.8, 6.5.8, 6.6.8, and the columns on applicability of the data types). The broadcast service has an empty table of features. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (feature givesAttribute toTell)

/-- The features of each service, by the name of the service.
From: 29.518 6.2.8, 29.518 6.3.8, 29.518 6.4.8, 29.518 6.6.8 -/
def namfFeatures : List (String × List AmfFeature) := [
  ("Namf_EventExposure", [⟨1, "ENA", false, "network data analytics"⟩, ⟨2, "APRA", false, "sets of predefined presence reporting areas"⟩, ⟨3, "ESSYNC", false, "synchronisation of event subscriptions"⟩, ⟨4, "ES3XX", true, "redirection"⟩,
    ⟨5, "IERSR", false, "immediate reports in the answer to a subscription on behalf of another NF"⟩, ⟨6, "EneNA", false, "enhanced network data analytics"⟩, ⟨7, "DGEM", false, "changes of the members of a group"⟩, ⟨8, "UARF", false, "filters on UAVs"⟩,
    ⟨9, "MPRA", false, "a map of presence reporting areas"⟩, ⟨10, "STEN", false, "notification of the end of a subscription"⟩, ⟨11, "ENAPH3", false, "exceptions to the muting of events"⟩, ⟨12, "AOIEF", false, "filters on events of an area of interest"⟩,
    ⟨13, "SAR", false, "slices with an area restriction"⟩, ⟨14, "ASETSUB", false, "bulk subscriptions at the level of an AMF set"⟩, ⟨15, "OBGAD", false, "broadcast of GNSS assistance data on demand"⟩, ⟨16, "AIML_CN", false, "positioning capabilities of the UE"⟩]),
  ("Namf_MT", [⟨1, "ES3XX", true, "redirection"⟩, ⟨2, "GRCAP", false, "reachability of a group"⟩]),
  ("Namf_Location", [⟨1, "ES3XX", true, "redirection"⟩, ⟨2, "MUTIQOS", false, "several qualities of service of a location"⟩, ⟨3, "Ranging_SL", false, "ranging and sidelink positioning"⟩, ⟨4, "POSGPSI", true, "positions asked for by GPSI"⟩]),
  ("Namf_MBSCommunication", [⟨1, "RAN-ID-LIST", false, "a list of NG-RAN nodes for an N2 message"⟩])]
def featuresOfService (service : String) : List AmfFeature := ((namfFeatures.find? (·.1 == service)).map (·.2)).getD []
def isNamfFeature (mandatory : Bool) (service name : String) : Bool := (featuresOfService service).any fun f => f.name == name && f.isMandatory == mandatory

/-- The features that the tables call mandatory are supported: ES3XX for Namf_EventExposure, Namf_MT and Namf_Location, and POSGPSI for Namf_Location, which is a feature of the AMF. `about`: the feature; `known`: the service. -/
abbrev mandatoryNamfFeaturesAreSupported : Rule (AmfDeed "mandatory namf features are supported") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a feature of a service" && (x.knows "service").any (isNamfFeature true · x.about) && (x.about != "POSGPSI" || x.isAmf)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a feature of a service", about := "POSGPSI", known := [("service", "Namf_Location")], done := true }
  broken := { nfType := "AMF", deed := "supports a feature of a service", about := "POSGPSI", known := [("service", "Namf_Location")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryNamfFeaturesAreSupported.watch : Watch mandatoryNamfFeaturesAreSupported where read := amfDeeds "mandatory namf features are supported"

/-- An AMF or a consumer may support each of the other features of the tables (`namfFeatures`). `about`: the feature; `known`: the service. -/
abbrev otherNamfFeaturesAreOptional : Rule (AmfDeed "other namf features are optional") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a feature of a service" && (x.knows "service").any (isNamfFeature false · x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a feature of a service", about := "DGEM", known := [("service", "Namf_EventExposure")], done := true }
  broken := { nfType := "AMF", deed := "supports a feature of a service", about := "DGEM", known := [("service", "Namf_EventExposure")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNamfFeaturesAreOptional.watch : Watch otherNamfFeaturesAreOptional where read := amfDeeds "other namf features are optional"

/-- Who carries out what a feature brings.
From: 29.518 6.2.8, 29.518 6.3.8, 29.518 6.4.8, 29.518 6.6.8 -/
inductive FeatureSide where
  | amf | consumer | both
  | only (nfType : String)
deriving DecidableEq
/-- What a node with a feature supports: the service, the feature, the node, and what it has to be able to do.
From: 29.518 6.2.8, 29.518 6.3.8, 29.518 6.4.8, 29.518 6.6.8 -/
structure FeatureTask where
  service : String
  feature : String
  side : FeatureSide
  task : String
def eventTasks : List FeatureTask := ([
  ⟨"ENA", .both, "the procedures of 23.288 for network data analytics"⟩, ⟨"APRA", .amf, "a subscription to PRESENCE_IN_AOI_REPORT with a set of predefined presence reporting areas"⟩,
  ⟨"APRA", .amf, "reports with the identity of the set and that of a single presence reporting area in it"⟩, ⟨"APRA", .consumer, "the reception of PRESENCE_IN_AOI_REPORT with the additional identity of a single presence reporting area in a set"⟩,
  ⟨"ESSYNC", .amf, "the synchronisation of event subscriptions of 29.518 5.3.2.4.2"⟩, ⟨"ESSYNC", .only "UDM", "the synchronisation of event subscriptions of 29.518 5.3.2.4.2"⟩, ⟨"ES3XX", .consumer, "redirection with 307 and 308 for every operation of the service"⟩,
  ⟨"IERSR", .consumer, "the immediate reports in the answer to a subscription on behalf of another NF, as in 29.518 5.3.2.2.2"⟩, ⟨"EneNA", .both, "the enhanced network data analytics of 23.288"⟩,
  ⟨"DGEM", .amf, "the removal and the addition of members of the group in a subscription to events of a group"⟩, ⟨"UARF", .amf, "the additional filters of ueInAreaFilter"⟩,
  ⟨"MPRA", .both, "presenceInfoList as a map when a subscription is created"⟩, ⟨"MPRA", .both, "the change of a PresenceInfo when a subscription is modified"⟩,
  ⟨"STEN", .amf, "the notification of the end of a subscription, when the consumer asked for it"⟩, ⟨"STEN", .consumer, "the processing of the notification of the end of a subscription"⟩, ⟨"ENAPH3", .amf, "the instructions on exceptions to the muting of events of 23.288 6.2.7.2"⟩,
  ⟨"AOIEF", .amf, "subscriptions to PRESENCE_IN_AOI_REPORT that let the area be adjusted to the registration area of the UE"⟩, ⟨"AOIEF", .amf, "subscriptions to PRESENCE_IN_AOI_REPORT with the change of the RAN timing synchronisation status"⟩,
  ⟨"AOIEF", .amf, "subscriptions to PRESENCE_IN_AOI_REPORT with lists of SUPIs, of groups, or of slices and DNNs"⟩, ⟨"AOIEF", .amf, "notifications of events of an area of interest for the UEs of these lists only"⟩,
  ⟨"SAR", .amf, "the presence of the UE, inside, outside or unknown, in the service area of a slice that is partially allowed or restricted to an area"⟩,
  ⟨"ASETSUB", .both, "bulk subscriptions at the level of an AMF set, for a group of UEs or for any UE"⟩, ⟨"OBGAD", .amf, "subscriptions of an LMF to the number of UEs in an area that subscribe to a type of assistance data"⟩,
  ⟨"OBGAD", .amf, "notifications to the LMF of the number of UEs in an area that subscribe to a type of assistance data"⟩, ⟨"AIML_CN", .amf, "the positioning capabilities of the UE, over the control and the user plane, to the consumer"⟩] : List (String × FeatureSide × String)).map fun (f, s, t) => ⟨"Namf_EventExposure", f, s, t⟩
def otherTasks : List FeatureTask := [
  ⟨"Namf_MT", "ES3XX", .consumer, "redirection with 307 and 308 for every operation of the service"⟩, ⟨"Namf_MT", "GRCAP", .amf, "EnableGroupReachability and UEReachabilityInfoNotify"⟩, ⟨"Namf_MT", "GRCAP", .only "SMF", "EnableGroupReachability and UEReachabilityInfoNotify"⟩,
  ⟨"Namf_Location", "ES3XX", .consumer, "redirection with 307 and 308 for every operation of the service"⟩, ⟨"Namf_Location", "MUTIQOS", .both, "more than one quality of service of a location"⟩, ⟨"Namf_Location", "Ranging_SL", .both, "ranging and sidelink positioning"⟩,
  ⟨"Namf_Location", "POSGPSI", .amf, "a request for the position of a UE that is named by its GPSI"⟩,
  ⟨"Namf_MBSCommunication", "RAN-ID-LIST", .both, "a transfer of N2 information with a list of the NG-RAN nodes to which it goes"⟩,
  ⟨"Namf_MBSCommunication", "RAN-ID-LIST", .both, "the notification of a failure at an NG-RAN node of this list, which the AMF found or the node reported"⟩]
def isOnSide (nfType : String) : FeatureSide → Bool | .amf => nfType == "AMF" | .consumer => nfType != "AMF" | .both => true | .only t => t == nfType

/-- A node that supports a feature supports what this feature brings for its side (`eventTasks`, `otherTasks`): some features are for the AMF, some for the consumer, some for both, and two name the other node, the UDM or the SMF. `about`: what the feature brings; `known`: the service and the feature. -/
abbrev supportedNamfFeatureIsCarriedOut : Rule (AmfDeed "supported namf feature is carried out") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports what a feature of a service brings" && x.holds ["it supports the feature"] && (eventTasks ++ otherTasks).any fun t => (x.knows "service").contains t.service && (x.knows "feature").contains t.feature && t.task == x.about && isOnSide x.nfType t.side
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports what a feature of a service brings", about := "the additional filters of ueInAreaFilter", told := [("it supports the feature", true)], known := [("service", "Namf_EventExposure"), ("feature", "UARF")], done := true }
  broken := { nfType := "AMF", deed := "supports what a feature of a service brings", about := "the additional filters of ueInAreaFilter", told := [("it supports the feature", true)], known := [("service", "Namf_EventExposure"), ("feature", "UARF")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedNamfFeatureIsCarriedOut.watch : Watch supportedNamfFeatureIsCarriedOut where read := amfDeeds "supported namf feature is carried out"

/-! ## Negotiation -/

/-- The requests in whose body a consumer tells its features. That for the information of a UE has them in its query. -/
def namfNegotiatingOps : List NamfOp := [.subscribe, .subscribeSet, .enableReachability, .enableGroup, .providePosition, .provideLocation, .cancelLocation, .transferMulticast]

/-- A consumer that supports a feature of the service tells it with `supportedFeatures` in the body of its request to create a subscription to events, to make a UE or a group reachable, for a position or a location, to cancel a location, or to transfer N2 information of a multicast session. -/
abbrev namfConsumerTellsItsFeatures : Rule (AmfSent "namf consumer tells its features") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.wants namfNegotiatingOps && x.byNf && x.is someFeatureSupported
  demands x := x.json.has "supportedFeatures"
  respected := { sent := namfAsk .enableReachability "{\"reachability\":\"REACHABLE\",\"supportedFeatures\":\"3\"}", told := [(someFeatureSupported, true)] }
  broken := { sent := namfAsk .enableReachability "{\"reachability\":\"REACHABLE\"}", told := [(someFeatureSupported, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfConsumerTellsItsFeatures.watch : Watch namfConsumerTellsItsFeatures where read := amfMessages "namf consumer tells its features"

/-- The AMF answers such a request, or one for the information of a UE, when it grants it with a body and the request told features, with the features supported in the `supportedFeatures` of its own body. -/
abbrev amfAnswersWithTheNamfFeatures : Rule (AmfSent "amf answers with the namf features") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.yields (.provideDomain :: namfNegotiatingOps) && x.byAmf && x.status != 204 && (x.askedJson.has "supportedFeatures" || !(askedFor x "supported-features").isEmpty)
  demands x := x.json.has "supportedFeatures"
  respected := { sent := namfAnswer .enableReachability 200 "{\"reachability\":\"REACHABLE\",\"supportedFeatures\":\"2\"}" (asked := "{\"reachability\":\"REACHABLE\",\"supportedFeatures\":\"3\"}") }
  broken := { sent := namfAnswer .enableReachability 200 "{\"reachability\":\"REACHABLE\"}" (asked := "{\"reachability\":\"REACHABLE\",\"supportedFeatures\":\"3\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersWithTheNamfFeatures.watch : Watch amfAnswersWithTheNamfFeatures where read := amfMessages "amf answers with the namf features"

/-- The values of the five services together. -/
def namfValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := namfServices.flatMap fun s => valuesInMessagesOf s aspect es
/-- The features of the service that has this type, if the type has `supportedFeatures`. -/
def featuresForType (type : String) : List AmfFeature := ((namfServices.find? fun s => s.book.objects.any fun t => t.name == type && t.attributes.any (·.name == "supportedFeatures")).map fun s => featuresOfService s.callbackApi).getD []

/-- `supportedFeatures` in a body of the five services has the bit of each feature that the sender has to tell, and of no other one, by the numbers of the table of the service (`namfFeatures`): the first one is 1. -/
abbrev namfFeatureMaskIsTrue : Rule (CommonValue "namf feature mask is true") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.value.has "supportedFeatures" && x.told.any fun (c, _) => (featuresForType x.type).any fun f => toTell f.name == c
  demands x := (featuresForType x.type).all fun f => !x.told.contains (toTell f.name, !featureIn (x.text "supportedFeatures") f.number)
  respected := { type := "EnableGroupReachabilityRspData", value := readJson "{\"supportedFeatures\":\"2\"}", told := [((toTell "GRCAP"), true)] }
  broken := { type := "EnableGroupReachabilityRspData", value := readJson "{\"supportedFeatures\":\"1\"}", told := [((toTell "GRCAP"), true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfFeatureMaskIsTrue.watch : Watch namfFeatureMaskIsTrue where read := namfValues "namf feature mask is true"

/-- How the features of a service are negotiated, as 29.500 6.6 says. -/
def namfNegotiationDeeds : List String := ["negotiates the features of a service as 29.500 6.6 says", "determines the supported features of a service as 29.500 6.6 says"]

/-- The features of each of the five services are negotiated between the AMF and the consumer with the mechanism of 29.500 6.6, and the AMF determines with it which ones are supported. `about`: the service. -/
abbrev namfNegotiationFollowsItsClause : Rule (AmfDeed "namf negotiation follows its clause") where
  sources := [⟨"29.518", "6.2.8"⟩, ⟨"29.518", "6.3.8"⟩, ⟨"29.518", "6.4.8"⟩, ⟨"29.518", "6.5.8"⟩, ⟨"29.518", "6.6.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && namfNegotiationDeeds.contains x.deed && (serviceNamed x.about).isSome
  demands x := x.done
  respected := { nfType := "AMF", deed := "negotiates the features of a service as 29.500 6.6 says", about := "Namf_MT", done := true }
  broken := { nfType := "AMF", deed := "negotiates the features of a service as 29.500 6.6 says", about := "Namf_MT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfNegotiationFollowsItsClause.watch : Watch namfNegotiationFollowsItsClause where read := amfDeeds "namf negotiation follows its clause"

/-! ## What exists only with a feature -/

/-- The attributes that exist only with a feature, or with one of several: the types, the attributes, the features. These are the entries of the columns on applicability. -/
def namfAttributeFeatures : List (List String × List String × List String) := [
  (["AmfEventSubscription"], ["excludeSupiList", "excludeGpsiList", "includeSupiList", "includeGpsiList"], ["DGEM"]), (["AmfEventSubscription"], ["termNotifyInd"], ["STEN"]), (["AmfEvent"], ["presenceInfoList"], ["MPRA"]), (["AmfEvent"], ["ueInAreaFilter"], ["UARF", "OBGAD"]),
  (["AmfEvent"], ["adjustAoIOnRa", "ranTimingSynchroStatusChange", "notifyForSupiList", "notifyForGroupList", "notifyForSnssaiDnnList"], ["AOIEF"]), (["AmfEvent"], ["reportingThreshold"], ["OBGAD"]), (["AmfEventNotification"], ["eventSubsSyncInfo"], ["ESSYNC"]),
  (["AmfEventNotification"], ["amfId"], ["ASETSUB"]), (["AmfEventReport"], ["typeCode", "registrationNumber"], ["ENA"]), (["AmfEventReport"], ["ueIdExt"], ["ENA", "AIML_CN"]), (["AmfEventReport", "UEIdExt"], ["uePosCap", "ueUpPosCap"], ["AIML_CN"]),
  (["AmfEventReport"], ["signallingMeasurementInfo", "signallingMeasurementUeRelatedInfo"], ["AIML_CN"]), (["AmfEventMode"], ["notifFlag"], ["EneNA"]), (["AmfEventMode"], ["mutingExcInstructions", "mutingNotSettings", "varRepPeriodInfo"], ["ENAPH3"]),
  (["AmfEventArea"], ["sliceAreaRestrictionInfo"], ["SAR"]), (["AmfEventArea"], ["sNssai", "nsiId"], ["ENA"]), (["UeInAreaFilter"], ["ueType", "aerialSrvDnnInd", "ueIdOmitInd"], ["UARF"]), (["UeInAreaFilter"], ["lcsBroadcastingAssistanceDataType"], ["OBGAD"]),
  (["ProvidePosInfo", "ProvidePosInfoExt", "NotifiedPosInfo", "NotifiedPosInfoExt"], ["achievedQos"], ["MUTIQOS"]), (["ProvidePosInfo", "ProvidePosInfoExt", "NotifiedPosInfo", "NotifiedPosInfoExt"], ["relatedApplicationlayerId", "distanceDirection", "2dRelativeLocation", "3dRelativeLocation", "relativeVelocity"], ["Ranging_SL"]),
  (["MbsN2MessageTransferReqData"], ["ranNodeIdList", "notifyUri", "notifyCorrelationId"], ["RAN-ID-LIST"])]
/-- Each of these attributes is one of its types. -/
example : namfAttributeFeatures.all (fun (ts, l, _) => ts.all fun t => namfServices.any fun s => s.book.objects.any fun o => o.name == t && l.all fun a => o.attributes.any (·.name == a)) = true := by decide +kernel
/-- The attributes of this type of which the features are all told not to be in use. -/
def attributesWithoutFeature {a : String} (x : CommonValue a) : List String := namfAttributeFeatures.flatMap fun (ts, l, fs) => if ts.contains x.type && fs.all (fun f => x.told.contains (feature f, false)) then l else []

/-- An attribute with a feature in the column on applicability is left out when this feature is not in use; one with two features, when neither is (`namfAttributeFeatures`). -/
abbrev namfAttributesNeedTheirFeature : Rule (CommonValue "namf attributes need their feature") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.16"⟩, ⟨"29.518", "6.2.6.2.21"⟩,
    ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩, ⟨"29.518", "6.6.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(attributesWithoutFeature x).isEmpty
  demands x := (attributesWithoutFeature x).any (givesAttribute x) == false
  respected := { type := "AmfEventMode", value := readJson "{\"trigger\":\"ONE_TIME\"}", told := [((feature "EneNA"), false)] }
  broken := { type := "AmfEventMode", value := readJson "{\"trigger\":\"ONE_TIME\",\"notifFlag\":\"ACTIVATE\"}", told := [((feature "EneNA"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfAttributesNeedTheirFeature.watch : Watch namfAttributesNeedTheirFeature where read := namfValues "namf attributes need their feature"

end FiveG.Amf
