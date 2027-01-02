import FiveG.Udm.Service
import FiveG.Udm.Queries
import FiveG.SmPolicy.Features

/-! The features of Nudm_SubscriberDataManagement: how each side tells them, what each one brings, what the UDM and its consumers do with them and without them, and the attributes that exist only with one (29.503 6.1.8). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.SmPolicy (toTell)

/-! ## The table of the features -/

/-- A feature of the service: its number in `supportedFeatures`, its name, and what it brings. All are optional.
From: 29.503 6.1.8
Differs: FiveG.Amf.AmfFeature, which says what is mandatory -/
structure SdmFeature where
  number : Nat
  name : String
  brings : String
def sdmFeatures : List SdmFeature := [
  ⟨1, "SharedData", "identifiers of shared data in the individual data of a UE"⟩, ⟨2, "ImmediateReport", "a report of the monitored data in the answer to a request to subscribe"⟩,
  ⟨3, "PatchReport", "a report on the changes of a PATCH that were not carried out, as 29.500 5.2.7.2 says"⟩,
  ⟨4, "Nssaa", "the slices with an authentication and authorization of their own, and the information on it"⟩, ⟨5, "CAGFeature", "the information on closed access groups"⟩,
  ⟨6, "SharedDataTreatment", "instructions on how shared data meet individual data"⟩,
  ⟨7, "sorTransparentSupport", "a transparent container for the steering of roaming in place of single attributes"⟩, ⟨8, "Nsac", "the information on the admission control of slices"⟩,
  ⟨9, "SharedSmSubsData", "session management data given as ExtendedSmSubsData, with shared data"⟩, ⟨10, "ENA", "the filter nfChangeFilter for the notifications"⟩,
  ⟨11, "Nssrg", "the groups of slices that can be registered together, 23.501 5.15.12"⟩,
  ⟨12, "upuTransparentSupport", "a transparent container for the update of the UE parameters in place of single attributes"⟩,
  ⟨13, "LimitedSubscriptions", "one subscription for the data sets of a UE, and one for the shared data sets"⟩,
  ⟨14, "SNPN-ID", "the identity of an SNPN in plmn-id when the access and mobility data are read"⟩,
  ⟨15, "UeConSmfDataSubFilter", "the filter ueConSmfDataSubFilter for the notifications on the context in SMF data"⟩, ⟨16, "TempSliceSupport", "the information on when a slice is valid"⟩,
  ⟨17, "ExpectedBehaviourMap", "the expected behaviour of the UE as a map"⟩, ⟨18, "SharedDataExt", "more identifiers of shared DNN configurations and of shared slices with their DNNs"⟩,
  ⟨19, "SNPN-ID-EXT", "the identity of an SNPN in plmn-id when other data than the access and mobility data are read"⟩,
  ⟨20, "OdbExemptedDnn", "a map of the DNNs that operator determined barring does not touch"⟩, ⟨21, "MultiSupiToGpsiTranslation", "the parameter supi-list, to translate several SUPIs into GPSIs"⟩,
  ⟨22, "Cag-Info-With-Validity-Periods", "the periods in which a closed access group is valid"⟩,
  ⟨23, "SUBDMIG", "the attributes on a migration of subscribers in the notification of a data restoration, such as rediscoveryInd, 29.503 6.2.6.2.25"⟩,
  ⟨24, "ECRATU", "the attribute splmnRatUsageControl, for the RAT types that the serving network may restrict"⟩,
  ⟨25, "PCPDEIVID", "the priority, the drop indication and the identifier of a VLAN tag as attributes of their own"⟩]
example : sdmFeatures.map (·.number) = List.range' 1 25 := by decide +kernel
/-- The deeds on features: a node supports one; it carries out what one brings. -/
def supportsSdmFeature : String := "supports a feature of Nudm_SDM"
def carriesOutSdmFeature : String := "supports what the feature of Nudm_SDM brings"
def sdmFeatureSupported : String := "it supports the feature"

/-- The UDM and its consumers may support each feature of the table (`sdmFeatures`). `about`: the feature. -/
abbrev sdmFeaturesAreOptional : Rule (AmfDeed "sdm features are optional") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == supportsSdmFeature && sdmFeatures.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := supportsSdmFeature, about := "Nssaa", done := true }
  broken := { nfType := "UDM", deed := supportsSdmFeature, about := "Nssaa", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeaturesAreOptional.watch : Watch sdmFeaturesAreOptional where read := amfDeeds "sdm features are optional"

/-- A node that supports a feature supports what the feature brings (`sdmFeatures`). `about`: the feature. -/
abbrev supportedSdmFeatureIsCarriedOut : Rule (AmfDeed "supported sdm feature is carried out") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == carriesOutSdmFeature && x.holds [sdmFeatureSupported] && sdmFeatures.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := carriesOutSdmFeature, about := "Nssrg", told := [(sdmFeatureSupported, true)], done := true }
  broken := { nfType := "AMF", deed := carriesOutSdmFeature, about := "Nssrg", told := [(sdmFeatureSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedSdmFeatureIsCarriedOut.watch : Watch supportedSdmFeatureIsCarriedOut where read := amfDeeds "supported sdm feature is carried out"

/-- A node that supports SharedDataTreatment supports SharedData too. -/
abbrev treatmentNeedsSharedData : Rule (AmfDeed "treatment needs shared data") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == supportsSdmFeature && x.about == "SharedData" && x.holds ["it supports SharedDataTreatment"]
  demands x := x.done
  respected := { nfType := "UDM", deed := supportsSdmFeature, about := "SharedData", told := [("it supports SharedDataTreatment", true)], done := true }
  broken := { nfType := "UDM", deed := supportsSdmFeature, about := "SharedData", told := [("it supports SharedDataTreatment", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatmentNeedsSharedData.watch : Watch treatmentNeedsSharedData where read := amfDeeds "treatment needs shared data"

/-- The features of the service are negotiated between the UDM and its consumer with the mechanism of 29.500 6.6. -/
abbrev sdmFeaturesAreNegotiated : Rule (AmfDeed "sdm features are negotiated") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && x.deed == "negotiates features of Nudm_SDM as 29.500 6.6 says"
  demands x := x.done
  respected := { nfType := "UDM", deed := "negotiates features of Nudm_SDM as 29.500 6.6 says", done := true }
  broken := { nfType := "UDM", deed := "negotiates features of Nudm_SDM as 29.500 6.6 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeaturesAreNegotiated.watch : Watch sdmFeaturesAreNegotiated where read := amfDeeds "sdm features are negotiated"

/-- The objects of the service with the attribute `supportedFeatures`. -/
def objectsWithSdmFeatures : List String := ["AccessAndMobilitySubscriptionData", "SmfSelectionSubscriptionData", "Nssai", "SessionManagementSubscriptionData", "SmsSubscriptionData", "SmsManagementSubscriptionData", "SdmSubscription", "IdTranslationResult", "SorUpdateInfo"]
/-- The bits of a text of supported features are those of the features that the sender has to tell, as far as it says so, by the numbers of `sdmFeatures`. -/
def tellsItsFeatures (told : List (String × Bool)) (mask : String) : Bool := sdmFeatures.all fun f => !told.contains (toTell f.name, !featureIn mask f.number)

/-- `supportedFeatures` in an object of the service has the bit of each feature that the sender has to tell, and of no other one, by the numbers of `sdmFeatures`: the first one is 1. -/
abbrev sdmFeatureMaskIsTrue : Rule (CommonValue "sdm feature mask is true") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.13"⟩, ⟨"29.503", "6.1.6.2.14"⟩,
    ⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.55"⟩, ⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := objectsWithSdmFeatures.contains x.type && x.value.has "supportedFeatures" && x.told.any fun (c, _) => sdmFeatures.any fun f => toTell f.name == c
  demands x := tellsItsFeatures x.told (x.text "supportedFeatures")
  respected := { type := "Nssai", value := readJson "{\"supportedFeatures\":\"8\",\"defaultSingleNssais\":[{\"sst\":1}]}", told := [(toTell "Nssaa", true)] }
  broken := { type := "Nssai", value := readJson "{\"supportedFeatures\":\"4\",\"defaultSingleNssais\":[{\"sst\":1}]}", told := [(toTell "Nssaa", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeatureMaskIsTrue.watch : Watch sdmFeatureMaskIsTrue where read := sdmValues "sdm feature mask is true"

/-- The parameter `supported-features` of a request has the bit of each feature that the consumer has to tell, and of no other one, by the numbers of `sdmFeatures`. -/
abbrev sdmFeatureParameterIsTrue : Rule (AmfSent "sdm feature parameter is true") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩,
    ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩,
    ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩,
    ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (opIn x).isSome && hasParameter x "supported-features" && x.told.any fun (c, _) => sdmFeatures.any fun f => toTell f.name == c
  demands x := (asks x "supported-features").all (tellsItsFeatures x.told)
  respected := { sent := sdmAsk .getNssai (query := some "supported-features=8"), told := [(toTell "Nssaa", true)] }
  broken := { sent := sdmAsk .getNssai (query := some "supported-features=4"), told := [(toTell "Nssaa", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeatureParameterIsTrue.watch : Watch sdmFeatureParameterIsTrue where read := amfMessages "sdm feature parameter is true"

/-! ## What exists only with a feature -/

/-- The attributes that exist only with a feature, or with one of several: the type, the attributes, the features. These are the entries of the column on applicability, and the attributes that the descriptions of the features withhold. The periods of closed access groups are left out: 6.1.6.2.94 only advises against them without their feature.
From: 29.503 6.1.6.2, 29.503 6.1.8 -/
def sdmAttributesWithFeature : List (String × List String × List String) := [
  ("AccessAndMobilitySubscriptionData", ["sharedAmDataIds", "sharedVnGroupDataIds", "sharedTraceDataId", "sharedDataList"], ["SharedData"]),
  ("AccessAndMobilitySubscriptionData", ["splmnRatUsageControl"], ["ECRATU"]), ("AccessAndMobilitySubscriptionData", ["odbExemptedDnnData"], ["OdbExemptedDnn"]),
  ("AccessAndMobilitySubscriptionData", ["cagData"], ["CAGFeature"]), ("AccessAndMobilitySubscriptionData", ["expectedUeBehaviourData"], ["ExpectedBehaviourMap"]),
  ("SmfSelectionSubscriptionData", ["sharedSnssaiInfosId"], ["SharedData"]), ("SmfSelectionSubscriptionData", ["additionalSharedSnssaiInfosIds"], ["SharedDataExt"]),
  ("SessionManagementSubscriptionData", ["sharedDnnConfigurationsId", "sharedVnGroupDataIds", "sharedTraceDataId"], ["SharedData"]),
  ("SessionManagementSubscriptionData", ["odbExemptedDnnData"], ["OdbExemptedDnn"]), ("SessionManagementSubscriptionData", ["expectedUeBehaviourData"], ["ExpectedBehaviourMap"]),
  ("SessionManagementSubscriptionData", ["additionalSharedDnnConfigurationsIds"], ["SharedDataExt"]),
  ("DnnConfiguration", ["sharedEcsAddrConfigInfo", "additionalSharedEcsAddrConfigInfoIds"], ["SharedData"]), ("SmsSubscriptionData", ["sharedSmsSubsDataId"], ["SharedData"]),
  ("SmsManagementSubscriptionData", ["sharedSmsMngDataIds", "sharedTraceDataId"], ["SharedData"]), ("TraceDataResponse", ["sharedTraceDataId"], ["SharedData"]),
  ("Nssai", ["additionalSnssaiData"], ["Nssaa", "Nsac", "Nssrg", "TempSliceSupport"]), ("Nssai", ["suppressNssrgInd"], ["Nssrg"]), ("AdditionalSnssaiData", ["requiredAuthnAuthz"], ["Nssaa"]),
  ("AdditionalSnssaiData", ["subscribedUeSliceMbr", "nsacMode"], ["Nsac"]), ("AdditionalSnssaiData", ["subscribedNsSrgList"], ["Nssrg"]),
  ("AdditionalSnssaiData", ["validTimePeriod", "validTimePeriodList"], ["TempSliceSupport"]),
  ("SdmSubscription", ["immediateReport", "report", "adjacentPlmns", "disasterRoamingInd"], ["ImmediateReport"]), ("SdmSubscription", ["nfChangeFilter"], ["ENA"]),
  ("SdmSubscription", ["uniqueSubscription"], ["LimitedSubscriptions"]), ("SdmSubscription", ["ueConSmfDataSubFilter"], ["UeConSmfDataSubFilter"]),
  ("SdmSubsModification", ["nfChangeFilter"], ["ENA"]), ("SdmSubsModification", ["ueConSmfDataSubFilter"], ["UeConSmfDataSubFilter"]),
  ("AcknowledgeInfo", ["sorTransparentContainer"], ["sorTransparentSupport"]), ("AcknowledgeInfo", ["upuTransparentContainer"], ["upuTransparentSupport"]),
  ("SorInfo", ["sorTransparentContainer"], ["sorTransparentSupport"]), ("UpuInfo", ["upuTransparentContainer"], ["upuTransparentSupport"]),
  ("SharedData", ["treatmentInstructions"], ["SharedDataTreatment"]), ("SharedData", ["sharedSmSubsData"], ["SharedSmSubsData"]), ("UeContextInAmfData", ["amfInfo"], ["ENA"]),
  ("ExtendedSmSubsData", ["individualSmSubsData", "sharedSmSubsDataIds"], ["SharedSmSubsData"]), ("VlanTagValue", ["vid", "pcp", "dei"], ["PCPDEIVID"])]
/-- The attributes of the value whose features are all known not to be in use. -/
def attributesOutOfUse {a : String} (x : CommonValue a) : List String := (sdmAttributesWithFeature.filter fun (t, _, l) => t == x.type && l.all fun f => x.told.contains (feature f, false)).flatMap (·.2.1)

/-- An object of the service has no attribute whose feature is not in use between the UDM and the consumer (`sdmAttributesWithFeature`): no identifier of shared data without SharedData, no second list of them without SharedDataExt, no instruction on their treatment without SharedDataTreatment, no information on authentication, admission control, groups or validity of slices without Nssaa, Nsac, Nssrg or TempSliceSupport, no closed access groups without CAGFeature, no transparent container without its feature, no filter or report in a subscription without theirs, and so on. -/
abbrev sdmAttributesNeedTheirFeature : Rule (CommonValue "sdm attributes need their feature") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩, ⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.5"⟩, ⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.9"⟩, ⟨"29.503", "6.1.6.2.13"⟩,
    ⟨"29.503", "6.1.6.2.14"⟩, ⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.27"⟩, ⟨"29.503", "6.1.6.2.29"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.33"⟩,
    ⟨"29.503", "6.1.6.2.38"⟩, ⟨"29.503", "6.1.6.2.70"⟩, ⟨"29.503", "6.1.6.2.79"⟩, ⟨"29.503", "6.1.6.2.80"⟩, ⟨"29.503", "6.1.6.2.127"⟩, ⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !(attributesOutOfUse x).isEmpty
  demands x := (attributesOutOfUse x).all fun n => !givesAttribute x n
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"sharedAmDataIds\":[\"12345-a\"]}", told := [(feature "CAGFeature", false)] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"cagData\":{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000a1b2\"]}}}}", told := [(feature "CAGFeature", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmAttributesNeedTheirFeature.watch : Watch sdmAttributesNeedTheirFeature where read := sdmValues "sdm attributes need their feature"

/-- The names of all attributes in a value, to a depth of `fuel`. -/
def namesWithin : (fuel : Nat) → Json → List String
  | 0, _ => []
  | n + 1, .object l => l.flatMap fun (k, v) => k :: namesWithin n v
  | n + 1, .array l => l.flatMap (namesWithin n)
  | _ + 1, _ => []
/-- The attributes that an answer leaves out when the query of its request does not show the feature: identifiers of shared data, the second lists of them, and the instructions on the treatment of shared data.
From: 29.503 6.1.8 -/
def leftOutWithoutParameter : List (Nat × List String) := [
  (1, ["sharedAmDataIds", "sharedVnGroupDataIds", "sharedTraceDataId", "sharedSnssaiInfosId", "sharedDnnConfigurationsId", "sharedEcsAddrConfigInfo", "sharedEcsAddrConfigInfoId", "sharedSmsSubsDataId", "sharedSmsMngDataIds"]),
  (6, ["treatmentInstructions"]), (18, ["additionalSharedDnnConfigurationsIds", "additionalSharedSnssaiInfosIds"])]
/-- The readings of the data of a UE that can have shared data. -/
def readingsWithSharedData : List SdmOp := [.getDataSets, .getAmData, .getSmfSelection, .getSmData, .getSmsData, .getSmsManagement, .getTraceData]
def featuresNotShown {a : String} (x : AmfSent a) : List (Nat × List String) := leftOutWithoutParameter.filter fun (n, _) => !(asks x "supported-features").any (featureIn · n)

/-- When the query of a reading of the data of a UE does not show SharedData in `supported-features`, the answer has no identifier of shared data; without SharedDataExt it has no second list of them for DNN configurations or slices, and without SharedDataTreatment no instruction on their treatment (`leftOutWithoutParameter`). A query without this parameter shows no feature. -/
abbrev sharedDataNeedTheParameter : Rule (AmfSent "shared data need the parameter") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x readingsWithSharedData && x.byNf && !(featuresNotShown x).isEmpty
  demands x := (featuresNotShown x).all fun (_, l) => (namesWithin 12 x.json).all (!l.contains ·)
  respected := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"]}" (query := some "supported-features=1") }
  broken := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"]}" (query := some "supported-features=2") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataNeedTheParameter.watch : Watch sharedDataNeedTheParameter where read := amfMessages "shared data need the parameter"

/-- Towards a consumer that does not support SharedSmSubsData, the session management data of a UE are a list, one element for each slice, and no ExtendedSmSubsData. -/
abbrev smDataAreAListWithoutItsFeature : Rule (CommonValue "sm data are a list without its feature") where
  sources := [⟨"29.503", "6.1.6.2.79"⟩, ⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "ExtendedSmSubsData" && !(x.told.filter fun (c, _) => c == feature "SharedSmSubsData").isEmpty
  demands x := !x.told.contains (feature "SharedSmSubsData", false)
  respected := { type := "ExtendedSmSubsData", value := readJson "{\"sharedSmSubsDataIds\":[\"12345-a\"]}", told := [(feature "SharedSmSubsData", true)] }
  broken := { type := "ExtendedSmSubsData", value := readJson "{\"sharedSmSubsDataIds\":[\"12345-a\"]}", told := [(feature "SharedSmSubsData", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smDataAreAListWithoutItsFeature.watch : Watch smDataAreAListWithoutItsFeature where read := sdmValues "sm data are a list without its feature"

/-! ## What the two sides do with the features -/

/-- What the descriptions of the features ask a node to do.
From: 29.503 6.1.8 -/
def sdmFeatureDuties : List UdmDuty := [
  ⟨["UDM"], "returns in its answer the representations of the monitored resources", [["it supports ImmediateReport", "the request to subscribe asks for a report at once"]]⟩,
  ⟨["UDM"], "reports to the consumer how the PATCH was carried out", [["PatchReport is in use", "some changes of the PATCH were not carried out"]]⟩,
  ⟨["UDM"], "acts as in step 2c of 5.3.2.2.2 and 5.3.2.2.3, as for a UE that may not have the service", [["the consumer does not support CAGFeature", "the UE may reach 5GS through CAG cells only"]]⟩,
  ⟨["UDM"], "applies nfChangeFilter of the subscription to its notifications", [["it supports ENA", "the subscription has nfChangeFilter"]]⟩,
  ⟨["UDM"], "applies ueConSmfDataSubFilter of the subscription, and notifies only the changes that it names", [["it supports UeConSmfDataSubFilter", "the subscription has ueConSmfDataSubFilter"]]⟩,
  ⟨["UDM"], "takes supi-list as a parameter, to turn several SUPIs into GPSIs", [["it supports MultiSupiToGpsiTranslation"]]⟩,
  ⟨["UDM"], "registers sorTransparentSupport in the NRF", [["it supports sorTransparentSupport"]]⟩, ⟨["UDM"], "registers upuTransparentSupport in the NRF", [["it supports upuTransparentSupport"]]⟩,
  ⟨["AMF"], "handles the groups of slices that it receives as 23.501 5.15.12 says", [["it supports Nssrg", "the subscribed slices came with their groups"]]⟩,
  ⟨["AMF", "UDM"], "handles the attributes on a migration of subscribers in the notification of a data restoration, as 29.503 6.2.6.2.25 says", [["it supports SUBDMIG"]]⟩,
  ⟨["AMF", "UDM"], "handles splmnRatUsageControl as 29.503 6.1.6.2.4 says", [["it supports ECRATU"]]⟩,
  ⟨["AMF"], "handles the restriction of the access as 24.501 4.2 says", [["ECRATU is in use", "the information on splmnRatUsageControl is not available"]]⟩,
  ⟨[], "uses one subscription for the changes of the data sets of a UE, without a further filter or with a certain one", [["it is a consumer that supports LimitedSubscriptions"]]⟩,
  ⟨[], "uses one subscription for the changes of shared data sets", [["it is a consumer that supports LimitedSubscriptions"]]⟩]

/-- A node does what the description of a feature asks of it (`sdmFeatureDuties`): the UDM reports at once or reports on a PATCH, applies the filters of a subscription, translates several SUPIs, registers the two features for transparent containers in the NRF, and, for a UE that may use CAG cells only and an AMF without CAGFeature, acts as in step 2c of 5.3.2.2.2 and 5.3.2.2.3; the AMF handles the groups of slices and the RAT types left to its policy; a consumer with LimitedSubscriptions has one subscription for the data sets of a UE, possibly with a filter such as a DNN or a slice, and one for shared data sets. -/
abbrev sdmFeaturesAreFollowed : Rule (AmfDeed "sdm features are followed") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn sdmFeatureDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "returns in its answer the representations of the monitored resources", told := [("it supports ImmediateReport", true), ("the request to subscribe asks for a report at once", true)], done := true }
  broken := { nfType := "UDM", deed := "returns in its answer the representations of the monitored resources", told := [("it supports ImmediateReport", true), ("the request to subscribe asks for a report at once", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeaturesAreFollowed.watch : Watch sdmFeaturesAreFollowed where read := amfDeeds "sdm features are followed"

/-- What the descriptions of the features forbid a node to do.
From: 29.503 6.1.8 -/
def sdmFeatureBans : List UdmDuty := [
  ⟨["UDM"], "notifies a change that ueConSmfDataSubFilter does not name", [["it supports UeConSmfDataSubFilter", "the subscription has ueConSmfDataSubFilter"]]⟩,
  ⟨["UDM"], "tells of a slice with an authentication and authorization of its own, in an answer, in a report at once or in a notification of this change alone", [["the consumer does not support Nssaa"]]⟩,
  ⟨["UDM"], "tells of the admission control of a slice in an answer 200", [["the consumer does not support Nsac"]]⟩,
  ⟨["UDM"], "tells when a slice is valid in an answer 200", [["the consumer does not support TempSliceSupport"]]⟩,
  ⟨["UDM"], "puts closed access groups in an answer 200", [["the consumer does not support CAGFeature"]]⟩,
  ⟨[], "creates a second subscription for the same data sets of a UE and the same filter, or for shared data sets", [["it is a consumer that supports LimitedSubscriptions"]]⟩]

/-- Towards a consumer that does not support the feature, the UDM tells nothing of slices with an authentication of their own, of the admission control or the validity of slices, or of closed access groups; it notifies no change that ueConSmfDataSubFilter leaves out; and a consumer with LimitedSubscriptions does not subscribe twice (`sdmFeatureBans`). -/
abbrev sdmFeatureBansAreKept : Rule (AmfDeed "sdm feature bans are kept") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn sdmFeatureBans x
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "tells of the admission control of a slice in an answer 200", told := [("the consumer does not support Nsac", true)], done := false }
  broken := { nfType := "UDM", deed := "tells of the admission control of a slice in an answer 200", told := [("the consumer does not support Nsac", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeatureBansAreKept.watch : Watch sdmFeatureBansAreKept where read := amfDeeds "sdm feature bans are kept"

/-- What a node may do with or without a feature. The policy of the operator decides what the UDM does with shared data.
From: 29.503 6.1.8 -/
def sdmFeatureOptions : List UdmDuty := [
  ⟨["UDM"], "sends the shared data as individual data", [["the consumer does not support SharedData", "the individual data of the UE have identifiers of shared data that the consumer cannot take"], ["the consumer does not support SharedDataExt", "the individual data of the UE have identifiers of shared data that the consumer cannot take"], ["the consumer does not support SharedDataTreatment", "the shared data have a treatment that is not the default one"]]⟩,
  ⟨["UDM"], "does nothing more about shared data that it has to leave out", [["the consumer does not support SharedData", "the individual data of the UE have identifiers of shared data that the consumer cannot take"], ["the consumer does not support SharedDataExt", "the individual data of the UE have identifiers of shared data that the consumer cannot take"], ["the consumer does not support SharedDataTreatment", "the shared data have a treatment that is not the default one"]]⟩,
  ⟨["UDM"], "notifies a change of individual data when the shared data that it sends as individual data change, or their identifiers", [["the consumer does not support SharedData", "the consumer subscribed to the individual data", "it sends shared data as individual data"], ["the consumer does not support SharedDataExt", "the consumer subscribed to the individual data", "it sends shared data as individual data"]]⟩,
  ⟨["UDM"], "chooses slices of the subscription that can be used together, and says nothing of their groups", [["the consumer does not support Nssrg"]]⟩,
  ⟨[], "asks for a report at once when it subscribes", [["it detected that the UDM supports ImmediateReport"]]⟩,
  ⟨["AMF"], "applies a local policy to restrict RAT types, within the agreement between the HPLMN and the VPLMN", [["ECRATU is not in use"]]⟩]

/-- When a consumer cannot take the identifiers of shared data, or their treatment, the UDM may do nothing more or send the shared data as individual data, as the policy of the operator says, and may then notify their changes as changes of individual data. Without Nssrg it may choose slices that go together. A consumer that detected ImmediateReport in the UDM may ask for a report at once; an AMF without ECRATU in use may restrict RAT types by a local policy (`sdmFeatureOptions`). -/
abbrev sdmFeaturesLeaveAChoice : Rule (AmfDeed "sdm features leave a choice") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn sdmFeatureOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "sends the shared data as individual data", told := [("the consumer does not support SharedData", true), ("the individual data of the UE have identifiers of shared data that the consumer cannot take", true)], done := true }
  broken := { nfType := "UDM", deed := "sends the shared data as individual data", told := [("the consumer does not support SharedData", true), ("the individual data of the UE have identifiers of shared data that the consumer cannot take", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFeaturesLeaveAChoice.watch : Watch sdmFeaturesLeaveAChoice where read := amfDeeds "sdm features leave a choice"

/-- The feature that lets `plmn-id` have the identity of an SNPN: the one for the access and mobility data, or the one for all others. Several data sets may need both.
From: 29.503 6.1.8 -/
def snpnFeatures {a : String} (x : AmfSent a) : List String := if isAbout x [.getAmData] then ["SNPN-ID"] else if isAbout x [.getDataSets] then (if (dataSetsAsked x).contains "AM" then ["SNPN-ID"] else []) ++ if (dataSetsAsked x).any (· != "AM") then ["SNPN-ID-EXT"] else [] else ["SNPN-ID-EXT"]
/-- The consumer knows that the UDM does not support a feature that an SNPN in this request needs. -/
def snpnIsUnknownThere {a : String} (x : AmfSent a) : Bool := (snpnFeatures x).any fun f => x.is ("the consumer knows that the UDM does not support " ++ f)

/-- A consumer that knows, from earlier exchanges for example, that the UDM does not support SNPN-ID should not send the identity of an SNPN in `plmn-id` when it reads the access and mobility data; the same holds for SNPN-ID-EXT and other data (`snpnFeatures`). -/
abbrev snpnIsNotSentWithoutItsFeature : Rule (AmfSent "snpn is not sent without its feature") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .should
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (opIn x).isSome && snpnIsUnknownThere x
  demands x := (parameterJson x "plmn-id").all fun j => !j.has "nid"
  respected := { sent := sdmAsk .getAmData (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D"), told := [("the consumer knows that the UDM does not support SNPN-ID", true)] }
  broken := { sent := sdmAsk .getAmData (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%2C%22nid%22%3A%22000007ed9d5%22%7D"), told := [("the consumer knows that the UDM does not support SNPN-ID", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnIsNotSentWithoutItsFeature.watch : Watch snpnIsNotSentWithoutItsFeature where read := amfMessages "snpn is not sent without its feature"

/-- When the answer of the UDM cannot have taken the SNPN into account.
From: 29.503 6.1.8 -/
def answersWithoutSnpn : List UdmDuty := [
  ⟨[], "takes the answer to a request with the identity of an SNPN as not valid", [["the request for access and mobility data had the identity of an SNPN", "the answer does not say that the UDM supports SNPN-ID"], ["the request for other data had the identity of an SNPN", "the answer does not say that the UDM supports SNPN-ID-EXT"]]⟩]

/-- A consumer that sent the identity of an SNPN, and whose answer does not say that the UDM supports SNPN-ID for the access and mobility data, or SNPN-ID-EXT for other data, should take this answer as not valid: the UDM did not take account of the network identifier (`answersWithoutSnpn`). -/
abbrev answerWithoutSnpnIsNotValid : Rule (AmfDeed "answer without snpn is not valid") where
  sources := [⟨"29.503", "6.1.8"⟩]
  strength := .should
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn answersWithoutSnpn x
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the answer to a request with the identity of an SNPN as not valid", told := [("the request for access and mobility data had the identity of an SNPN", true), ("the answer does not say that the UDM supports SNPN-ID", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the answer to a request with the identity of an SNPN as not valid", told := [("the request for access and mobility data had the identity of an SNPN", true), ("the answer does not say that the UDM supports SNPN-ID", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerWithoutSnpnIsNotValid.watch : Watch answerWithoutSnpnIsNotValid where read := amfDeeds "answer without snpn is not valid"

/-! ## The subjects -/

def sdmFeaturesSubject : Subject where
  title := "5G UDM subscriber data: features"
  members := [⟨sdmFeaturesAreOptional.watch⟩, ⟨supportedSdmFeatureIsCarriedOut.watch⟩, ⟨treatmentNeedsSharedData.watch⟩, ⟨sdmFeaturesAreNegotiated.watch⟩, ⟨sdmFeatureMaskIsTrue.watch⟩,
    ⟨sdmFeatureParameterIsTrue.watch⟩]
  scenario := courseOfAmfDeed 1 sdmFeaturesAreOptional.respected ++ courseOfAmfDeed 2 supportedSdmFeatureIsCarriedOut.respected ++ courseOfAmfDeed 3 treatmentNeedsSharedData.respected ++
    courseOfAmfDeed 4 sdmFeaturesAreNegotiated.respected ++ SmPolicy.courseOfPolicyValue 5 sdmFeatureMaskIsTrue.respected ++ courseOfAmfMessage 6 sdmFeatureParameterIsTrue.respected
  together := Or.inr (by decide +kernel)

def sdmAttributesWithFeatureSubject : Subject where
  title := "5G UDM subscriber data: what exists only with a feature"
  members := [⟨sdmAttributesNeedTheirFeature.watch⟩, ⟨sharedDataNeedTheParameter.watch⟩, ⟨smDataAreAListWithoutItsFeature.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 sdmAttributesNeedTheirFeature.respected ++ courseOfAmfMessage 2 sharedDataNeedTheParameter.respected ++
    SmPolicy.courseOfPolicyValue 3 smDataAreAListWithoutItsFeature.respected
  together := Or.inr (by decide +kernel)

def sdmFeatureUseSubject : Subject where
  title := "5G UDM subscriber data: use of the features"
  members := [⟨sdmFeaturesAreFollowed.watch⟩, ⟨sdmFeatureBansAreKept.watch⟩, ⟨sdmFeaturesLeaveAChoice.watch⟩, ⟨snpnIsNotSentWithoutItsFeature.watch⟩, ⟨answerWithoutSnpnIsNotValid.watch⟩]
  scenario := courseOfAmfDeed 1 sdmFeaturesAreFollowed.respected ++ courseOfAmfDeed 2 sdmFeatureBansAreKept.respected ++ courseOfAmfDeed 3 sdmFeaturesLeaveAChoice.respected ++
    courseOfAmfMessage 4 snpnIsNotSentWithoutItsFeature.respected ++ courseOfAmfDeed 5 answerWithoutSnpnIsNotValid.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
