import FiveG.Amf.Node
import FiveG.Udm.Shared

/-! The service Nudm_SubscriberDataManagement of the UDM, as `FiveG/Amf/Node.lean` needs it: the names of its types, its operations, with their methods and resources, the types of their bodies, and what a message says of the values in it (29.503 6.1.1, 6.1.3, 6.1.5, 6.1.6.1). The watches of the service rest on this file, and the tables of the rules stand apart from it. Another service of the UDM writes a file like this one, with the same structures. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.Nrf (NrfTurn)
open FiveG.SmPolicy (TypeBook)
open FiveG.Amf (AmfRow AmfService amfResponse valuesInService)

/-! ## The names of the types -/

/-- The simple types, the enumerations and the types that stand for another form, known by the kind of their value only. An enumeration may get more values, so that its values are any text here.
From: 29.503 6.1.6.1, 29.503 6.1.6.3.2 -/
def sdmKinds : List (String × CommonForm) := [
  ("DatasetNames", .listFrom 2 none (one "DataSetName")), ("SharedDataIds", many "SharedDataId"), ("SteeringContainer", .either (many "SteeringInfo") (one "SecuredPacket")),
  ("SmSubsData", .either (many "SessionManagementSubscriptionData") (one "ExtendedSmSubsData")), ("ImmediateReport", .either (one "SubscriptionDataSets") (.listFrom 0 none (one "SharedData"))),
  ("UeUsageType", .whole none none), ("MpsPriorityIndicator", .flagValue), ("McsPriorityIndicator", .flagValue), ("DnnIndicator", .flagValue), ("LboRoamingAllowed", .flagValue),
  ("SmsSubscribed", .flagValue), ("3GppChargingCharacteristics", words), ("MicoAllowed", .flagValue), ("SharedDataId", words), ("IwkEpsInd", .flagValue), ("SecuredPacket", words),
  ("UpuRegInd", .flagValue), ("ExtGroupId", words), ("NbIoTUePriority", .whole none none), ("CodeWord", words), ("AfId", words), ("LcsClientId", words), ("SorTransparentContainer", words),
  ("UpuTransparentContainer", words), ("IpIndex", .either (.whole none none) words), ("SorCmci", words), ("SorSnpnSi", words), ("SorSnpnSiLs", words), ("DataSetName", words), ("UcPurpose", words),
  ("UserConsent", words), ("PduSessionContinuityInd", words), ("LocationPrivacyInd", words), ("PrivacyCheckRelatedAction", words), ("LcsClientClass", words), ("LcsMoServiceClass", words),
  ("OperationMode", words), ("SorUpdateIndicator", words), ("CodeWordInd", words), ("MdtUserConsent", words), ("SharedDataTreatmentInstruction", words), ("GpsiType", words),
  ("AerialUeIndication", words), ("ProseDirectAllowed", words), ("NsacAdmissionMode", words), ("PruInd", words), ("AreaUsageInd", words), ("RangingSlPosAllowed", words),
  ("ExpectedUeBehaviourDataset", words), ("UpLocRepIndAf", words), ("RecurType", words), ("RangingSlPrivacyInd", words), ("RangingSlPrivacyCheckRelatedAction", words), ("VlanTagType", words)]
/-- The types that the service takes from specifications other than 29.571, or from other services of 29.503, known by the kind of their value only: each with the place that defines it.
From: 29.503 6.1.6.1 -/
def sdmTypesFromElsewhere : List (String × String × CommonForm) := [
  ("FlowInfo", "29.122", .anyObject), ("MonitoringSuspension", "29.503 6.4", .anyObject), ("5GVnGroupCommunicationType", "29.503 6.5", words), ("EcsAddrConfigInfo", "29.503 6.5", .anyObject),
  ("LocationArea", "29.503 6.5", .anyObject), ("MaxGroupDataRate", "29.503 6.5", .anyObject), ("PlmnEcInfo", "29.503 6.5", .anyObject), ("DataRestorationNotification", "29.503 6.2", .anyObject),
  ("EpsInterworkingInfo", "29.503 6.2", .anyObject), ("AckInd", "29.509", .flagValue), ("CounterSor", "29.509", words), ("SorMac", "29.509", words), ("SteeringInfo", "29.509", .anyObject),
  ("CounterUpu", "29.509", words), ("UpuAckInd", "29.509", .flagValue), ("UpuData", "29.509", .anyObject), ("UpuHeader", "29.509", words), ("UpuMac", "29.509", words), ("NefId", "29.510", words),
  ("TemporalValidity", "29.514", .anyObject), ("LpHapType", "29.518", words), ("OsId", "29.519", words), ("Accuracy", "29.572", .numeral), ("LMFIdentification", "29.572", words),
  ("LcsQosClass", "29.572", words), ("LcsServiceType", "29.572", .whole none none), ("ResponseTime", "29.572", words)]
/-- The structured types, each with those of its attributes alone that lead to a type of this service. This is what the watches need to find the values in a message: what an object has to have is in the tables of each group of types.
From: 29.503 6.1.6.1 -/
def sdmOutline : List CommonType := [
  ⟨"SubscriptionDataSets", "6.1.6.2.15", [loose "amData" (one "AccessAndMobilitySubscriptionData") "", loose "smfSelData" (one "SmfSelectionSubscriptionData") "", loose "uecAmfData" (one "UeContextInAmfData") "", loose "uecSmfData" (one "UeContextInSmfData") "", loose "uecSmsfData" (one "UeContextInSmsfData") "", loose "smsSubsData" (one "SmsSubscriptionData") "", loose "smData" (one "SmSubsData") "", loose "smsMngData" (one "SmsManagementSubscriptionData") "", loose "lcsPrivacyData" (one "LcsPrivacyData") "", loose "lcsMoData" (one "LcsMoData") "", loose "lcsSubscriptionData" (one "LcsSubscriptionData") "", loose "v2xData" (one "V2xSubscriptionData") "", loose "lcsBroadcastAssistanceTypesData" (one "LcsBroadcastAssistanceTypesData") "", loose "proseData" (one "ProseSubscriptionData") "", loose "mbsData" (one "MbsSubscriptionData") "", loose "ucData" (one "UcSubscriptionData") "", loose "a2xData" (one "A2xSubscriptionData") "", loose "rangingSlPrivacyData" (one "RangingSlPrivacyData") ""], []⟩,
  ⟨"UeContextInSmsfData", "6.1.6.2.23", [loose "smsfInfo3GppAccess" (one "SmsfInfo") "", loose "smsfInfoNon3GppAccess" (one "SmsfInfo") ""], []⟩, ⟨"SmsfInfo", "6.1.6.2.24", [], []⟩,
  ⟨"AccessAndMobilitySubscriptionData", "6.1.6.2.4", [loose "sharedVnGroupDataIds" (.mapFrom words (one "SharedDataId")) "", loose "nssai" (.either .onlyNull (one "Nssai")) "", loose "ueUsageType" (one "UeUsageType") "", loose "mpsPriority" (one "MpsPriorityIndicator") "", loose "mcsPriority" (one "McsPriorityIndicator") "", loose "sorInfo" (one "SorInfo") "", loose "sorUpdateIndicatorList" (many "SorUpdateIndicator") "", loose "upuInfo" (one "UpuInfo") "", loose "micoAllowed" (one "MicoAllowed") "", loose "sharedAmDataIds" (many "SharedDataId") "", loose "odbExemptedDnnData" (.mapFrom words (one "OdbExemptedDnnInfo")) "", loose "mdtUserConsent" (one "MdtUserConsent") "", loose "adjacentPlmnMdtUserConsents" (.mapFrom words (one "MdtUserConsent")) "", loose "sharedTraceDataId" (one "SharedDataId") "", loose "cagData" (one "CagData") "", loose "nbIoTUePriority" (one "NbIoTUePriority") "", loose "ecRestrictionDataWb" (one "EcRestrictionDataWb") "", loose "expectedUeBehaviourList" (one "ExpectedUeBehaviourData") "", loose "expectedUeBehaviourData" (.mapFrom words (one "ExpectedUeBehaviourData")) "", loose "edrxParametersList" (many "EdrxParameters") "", loose "ptwParametersList" (many "PtwParameters") "", loose "adjacentPlmnRestrictions" (.mapFrom words (one "PlmnRestriction")) "", loose "pcfSelectionAssistanceInfos" (many "PcfSelectionAssistanceInfo") "", loose "aerialUeSubInfo" (one "AerialUeSubscriptionInfo") "", loose "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "", loose "timeSyncData" (one "TimeSyncData") "", loose "sharedDataList" (many "SharedData") "", loose "mbsrOperationAllowed" (one "MbsrOperationAllowed") "", loose "ladnServiceAreas" (.either .emptyObject (.mapFrom words (one "DnnLadnServiceAreas"))) ""], []⟩,
  ⟨"DnnLadnServiceAreas", "6.1.6.2.105", [loose "dnnLadnServiceAreas" (many "DnnLadnServiceArea") ""], []⟩, ⟨"DnnLadnServiceArea", "6.1.6.2.106", [], []⟩, ⟨"TimeSyncData", "6.1.6.2.89", [], []⟩,
  ⟨"PcfSelectionAssistanceInfo", "6.1.6.2.75", [], []⟩, ⟨"PlmnRestriction", "6.1.6.2.74", [], []⟩,
  ⟨"ProseSubscriptionData", "6.1.6.2.76", [loose "proseAllowedPlmn" (many "ProSeAllowedPlmn") ""], []⟩,
  ⟨"ProSeAllowedPlmn", "6.1.6.2.82", [loose "proseDirectAllowed" (many "ProseDirectAllowed") ""], []⟩,
  ⟨"CagData", "6.1.6.2.36", [loose "cagInfos" (.either .emptyObject (.mapFrom words (one "CagInfo"))) "", loose "conditionalCagInfos" (.either .emptyObject (.mapFrom words (one "ConditionalCagInfo"))) ""], []⟩,
  ⟨"CagInfo", "6.1.6.2.37", [], []⟩,
  ⟨"SmfSelectionSubscriptionData", "6.1.6.2.5", [loose "subscribedSnssaiInfos" (.either .emptyObject (.mapFrom words (one "SnssaiInfo"))) "", loose "sharedSnssaiInfosId" (one "SharedDataId") "", loose "additionalSharedSnssaiInfosIds" (many "SharedDataId") ""], []⟩,
  ⟨"SnssaiInfo", "6.1.6.2.7", [loose "dnnInfos" (many "DnnInfo") ""], []⟩,
  ⟨"DnnInfo", "6.1.6.2.6", [loose "defaultDnnIndicator" (one "DnnIndicator") "", loose "lboRoamingAllowed" (one "LboRoamingAllowed") "", loose "iwkEpsInd" (one "IwkEpsInd") "", loose "ipv4Index" (one "IpIndex") "", loose "ipv6Index" (one "IpIndex") "", loose "additionalSmfSelectionInfo" (one "AdditionalSmfSelectionInfo") ""], []⟩,
  ⟨"AdditionalSmfSelectionInfo", "6.1.6.2.121", [], []⟩, ⟨"Nssai", "6.1.6.2.2", [loose "additionalSnssaiData" (.mapFrom words (one "AdditionalSnssaiData")) ""], []⟩,
  ⟨"UeContextInAmfData", "6.1.6.2.70", [loose "amfInfo" (.listFrom 1 (some 2) (one "AmfInfo")) ""], []⟩,
  ⟨"UeContextInSmfData", "6.1.6.2.16", [loose "pduSessions" (.either .emptyObject (.mapFrom words (one "PduSession"))) "", loose "pgwInfo" (many "PgwInfo") "", loose "emergencyInfo" (one "EmergencyInfo") ""], []⟩,
  ⟨"EmergencyInfo", "6.1.6.2.32", [loose "pgwIpAddress" (one "IpAddress") ""], []⟩, ⟨"PduSession", "6.1.6.2.17", [], []⟩, ⟨"AmfInfo", "6.1.6.2.81", [], []⟩,
  ⟨"PgwInfo", "6.1.6.2.28", [loose "pgwIpAddr" (one "IpAddress") ""], []⟩,
  ⟨"SessionManagementSubscriptionData", "6.1.6.2.8", [loose "dnnConfigurations" (.either .emptyObject (.mapFrom words (one "DnnConfiguration"))) "", loose "sharedVnGroupDataIds" (.mapFrom words (one "SharedDataId")) "", loose "sharedDnnConfigurationsId" (one "SharedDataId") "", loose "odbExemptedDnnData" (.mapFrom words (one "OdbExemptedDnnInfo")) "", loose "sharedTraceDataId" (one "SharedDataId") "", loose "expectedUeBehavioursList" (.mapFrom words (one "ExpectedUeBehaviourData")) "", loose "expectedUeBehaviourData" (.mapFrom words (.mapFrom words (one "ExpectedUeBehaviourData"))) "", loose "appSpecificExpectedUeBehaviourData" (.mapFrom words (.mapFrom words (one "AppSpecificExpectedUeBehaviourData"))) "", loose "suggestedPacketNumDlList" (.mapFrom words (one "SuggestedPacketNumDl")) "", loose "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "", loose "nsacMode" (one "NsacAdmissionMode") "", loose "additionalSharedDnnConfigurationsIds" (many "SharedDataId") ""], []⟩,
  ⟨"OdbExemptedDnnInfo", "6.1.6.2.122", [loose "dnnConfiguration" (one "DnnConfiguration") "", loose "odbExemptedConditionsData" (.mapFrom words (one "OdbExemptedConditions")) ""], []⟩,
  ⟨"OdbExemptedConditions", "6.1.6.2.123", [], []⟩,
  ⟨"DnnConfiguration", "6.1.6.2.9", [loose "pduSessionTypes" (one "PduSessionTypes") "", loose "sscModes" (one "SscModes") "", loose "iwkEpsInd" (one "IwkEpsInd") "", loose "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "", loose "staticIpAddress" (.listFrom 1 (some 2) (one "IpAddress")) "", loose "pduSessionContinuityInd" (one "PduSessionContinuityInd") "", loose "niddInfo" (one "NiddInformation") "", loose "ipv4FrameRouteList" (many "FrameRouteInfo") "", loose "ipv6FrameRouteList" (many "FrameRouteInfo") "", loose "dnAaaAddress" (one "IpAddress") "", loose "additionalDnAaaAddresses" (many "IpAddress") "", loose "ipv4Index" (one "IpIndex") "", loose "ipv6Index" (one "IpIndex") "", loose "sharedEcsAddrConfigInfo" (one "SharedDataId") "", loose "additionalSharedEcsAddrConfigInfoIds" (many "SharedDataId") "", loose "aerialUeInd" (one "AerialUeIndication") "", loose "requiredUpfFunctionList" (many "UpfFunctionalityData") "", loose "prefUpfFunctionList" (many "UpfFunctionalityDataWithPriority") "", loose "vlanTagAllowed" (many "VlanTagValue") "", loose "vlanTagHandlingInfo" (many "VlanTagHandling") ""], []⟩,
  ⟨"UpfFunctionalityData", "6.1.6.2.125", [], []⟩, ⟨"UpfFunctionalityDataWithPriority", "6.1.6.2.126", [loose "upfFunctionality" (one "UpfFunctionalityData") ""], []⟩,
  ⟨"NiddInformation", "6.1.6.2.35", [], []⟩, ⟨"IpAddress", "6.1.6.2.22", [], []⟩, ⟨"PduSessionTypes", "6.1.6.2.11", [], []⟩, ⟨"SscModes", "6.1.6.2.12", [], []⟩,
  ⟨"SmsSubscriptionData", "6.1.6.2.13", [loose "smsSubscribed" (one "SmsSubscribed") "", loose "sharedSmsSubsDataId" (one "SharedDataId") ""], []⟩,
  ⟨"SmsManagementSubscriptionData", "6.1.6.2.14", [loose "sharedSmsMngDataIds" (many "SharedDataId") "", loose "sharedTraceDataId" (one "SharedDataId") "", loose "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") ""], []⟩,
  ⟨"SdmSubscription", "6.1.6.2.3", [loose "report" (one "ImmediateReport") "", loose "contextInfo" (one "ContextInfo") "", loose "ueConSmfDataSubFilter" (one "UeContextInSmfDataSubFilter") "", loose "expectedUeBehaviourThresholds" (.mapFrom words (one "ExpectedUeBehaviourThreshold")) ""], []⟩,
  ⟨"SdmSubsModification", "6.1.6.2.31", [loose "ueConSmfDataSubFilter" (one "UeContextInSmfDataSubFilter") "", loose "expectedUeBehaviourThresholds" (.mapFrom words (one "ExpectedUeBehaviourThreshold")) ""], []⟩,
  ⟨"ModificationNotification", "6.1.6.2.21", [], []⟩, ⟨"IdTranslationResult", "6.1.6.2.18", [], []⟩,
  ⟨"AcknowledgeInfo", "6.1.6.2.25", [loose "sorTransparentContainer" (one "SorTransparentContainer") "", loose "upuTransparentContainer" (one "UpuTransparentContainer") ""], []⟩,
  ⟨"SorInfo", "6.1.6.2.26", [loose "steeringContainer" (one "SteeringContainer") "", loose "sorTransparentContainer" (one "SorTransparentContainer") "", loose "sorCmci" (one "SorCmci") "", loose "sorSnpnSi" (one "SorSnpnSi") "", loose "sorSnpnSiLs" (one "SorSnpnSiLs") ""], []⟩,
  ⟨"UpuInfo", "6.1.6.2.33", [loose "upuRegInd" (one "UpuRegInd") "", loose "upuTransparentContainer" (one "UpuTransparentContainer") ""], []⟩,
  ⟨"SharedData", "6.1.6.2.27", [loose "sharedDataId" (one "SharedDataId") "", loose "sharedAmData" (one "AccessAndMobilitySubscriptionData") "", loose "sharedSmsSubsData" (one "SmsSubscriptionData") "", loose "sharedSmsMngSubsData" (one "SmsManagementSubscriptionData") "", loose "sharedDnnConfigurations" (.mapFrom words (one "DnnConfiguration")) "", loose "sharedSnssaiInfos" (.mapFrom words (one "SnssaiInfo")) "", loose "sharedVnGroupDatas" (.mapFrom words (one "VnGroupData")) "", loose "treatmentInstructions" (.mapFrom words (one "SharedDataTreatmentInstruction")) "", loose "sharedSmSubsData" (one "SessionManagementSubscriptionData") ""], []⟩,
  ⟨"TraceDataResponse", "6.1.6.2.29", [loose "sharedTraceDataId" (one "SharedDataId") ""], []⟩,
  ⟨"GroupIdentifiers", "6.1.6.2.34", [loose "extGroupId" (one "ExtGroupId") "", loose "ueIdList" (many "UeId") ""], []⟩,
  ⟨"VnGroupData", "6.1.6.2.39", [loose "pduSessionTypes" (one "PduSessionTypes") "", loose "appDescriptors" (many "AppDescriptor") "", loose "dnAaaAddress" (one "IpAddress") "", loose "additionalDnAaaAddresses" (many "IpAddress") ""], []⟩,
  ⟨"AppDescriptor", "6.1.6.2.40", [], []⟩,
  ⟨"AdditionalSnssaiData", "6.1.6.2.38", [loose "nsacMode" (one "NsacAdmissionMode") "", loose "validTimePeriod" (one "ValidTimePeriod") "", loose "validTimePeriodList" (many "RecurTime") ""], []⟩,
  ⟨"AppPortId", "6.1.6.2.41", [], []⟩,
  ⟨"LcsPrivacyData", "6.1.6.2.42", [loose "lpi" (one "Lpi") "", loose "unrelatedClass" (one "UnrelatedClass") "", loose "plmnOperatorClasses" (many "PlmnOperatorClass") "", loose "areaUsageInd" (one "AreaUsageInd") "", loose "upLocRepIndAf" (one "UpLocRepIndAf") ""], []⟩,
  ⟨"Lpi", "6.1.6.2.43", [loose "locationPrivacyInd" (one "LocationPrivacyInd") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"UnrelatedClass", "6.1.6.2.44", [loose "defaultUnrelatedClass" (one "DefaultUnrelatedClass") "", loose "externalUnrelatedClass" (one "ExternalUnrelatedClass") "", loose "serviceTypeUnrelatedClasses" (many "ServiceTypeUnrelatedClass") ""], []⟩,
  ⟨"PlmnOperatorClass", "6.1.6.2.45", [loose "lcsClientClass" (one "LcsClientClass") "", loose "lcsClientIds" (many "LcsClientId") ""], []⟩, ⟨"ValidTimePeriod", "6.1.6.2.46", [], []⟩,
  ⟨"ExternalUnrelatedClass", "6.1.6.2.62", [loose "lcsClientExternals" (many "LcsClientExternal") "", loose "afExternals" (many "AfExternal") "", loose "lcsClientGroupExternals" (many "LcsClientGroupExternal") ""], []⟩,
  ⟨"AfExternal", "6.1.6.2.63", [loose "afId" (one "AfId") "", loose "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"LcsClientExternal", "6.1.6.2.64", [loose "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"LcsClientGroupExternal", "6.1.6.2.65", [loose "lcsClientGroupId" (one "ExtGroupId") "", loose "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"ServiceTypeUnrelatedClass", "6.1.6.2.66", [loose "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "", loose "codeWordInd" (one "CodeWordInd") "", loose "validTimePeriod" (one "ValidTimePeriod") "", loose "codeWordList" (many "CodeWord") ""], []⟩,
  ⟨"LcsMoData", "6.1.6.2.47", [loose "allowedServiceClasses" (many "LcsMoServiceClass") "", loose "moAssistanceDataTypes" (one "LcsBroadcastAssistanceTypesData") ""], []⟩,
  ⟨"LcsSubscriptionData", "6.1.6.2.93", [loose "pruInd" (one "PruInd") ""], []⟩, ⟨"LcsBroadcastAssistanceTypesData", "6.1.6.2.72", [], []⟩, ⟨"EcRestrictionDataWb", "6.1.6.2.48", [], []⟩,
  ⟨"ExpectedUeBehaviourData", "6.1.6.2.49", [loose "trajectorySegments" (many "TrajectorySegment") ""], []⟩, ⟨"SuggestedPacketNumDl", "6.1.6.2.52", [], []⟩, ⟨"FrameRouteInfo", "6.1.6.2.54", [], []⟩,
  ⟨"SorUpdateInfo", "6.1.6.2.55", [], []⟩, ⟨"EnhancedCoverageRestrictionData", "6.1.6.2.56", [], []⟩, ⟨"EdrxParameters", "6.1.6.2.57", [], []⟩,
  ⟨"PtwParameters", "6.1.6.2.58", [loose "operationMode" (one "OperationMode") ""], []⟩, ⟨"UeId", "6.1.6.2.67", [], []⟩, ⟨"V2xSubscriptionData", "6.1.6.2.71", [], []⟩,
  ⟨"DefaultUnrelatedClass", "6.1.6.2.68", [loose "privacyCheckRelatedAction" (one "PrivacyCheckRelatedAction") "", loose "codeWordInd" (one "CodeWordInd") "", loose "validTimePeriod" (one "ValidTimePeriod") "", loose "codeWordList" (many "CodeWord") ""], []⟩,
  ⟨"ContextInfo", "6.1.6.2.69", [], []⟩, ⟨"AerialUeSubscriptionInfo", "6.1.6.2.78", [loose "aerialUeInd" (one "AerialUeIndication") ""], []⟩,
  ⟨"ExtendedSmSubsData", "6.1.6.2.80", [loose "sharedSmSubsDataIds" (many "SharedDataId") "", loose "individualSmSubsData" (.listFrom 0 none (one "SessionManagementSubscriptionData")) ""], []⟩,
  ⟨"MbsSubscriptionData", "6.1.6.2.84", [], []⟩, ⟨"UcSubscriptionData", "6.1.6.2.85", [loose "userConsentPerPurposeList" (.mapFrom words (one "UserConsent")) ""], []⟩,
  ⟨"UeContextInSmfDataSubFilter", "6.1.6.2.86", [], []⟩,
  ⟨"UeIdentifiers", "6.1.6.2.87", [loose "ueIdList" (.mapFrom words (one "SupiInfo")) "", loose "ueIdGpsiList" (.mapFrom words (one "GpsiInformation")) ""], []⟩, ⟨"SupiInfo", "6.1.6.2.88", [], []⟩,
  ⟨"GpsiInformation", "6.1.6.2.124", [], []⟩, ⟨"VlanTagValue", "6.1.6.2.127", [], []⟩,
  ⟨"VlanTagHandling", "6.1.6.2.128", [loose "vlanTag" (one "VlanTagValue") "", loose "vlanTagType" (one "VlanTagType") ""], []⟩,
  ⟨"TimeSyncSubscriptionData", "6.1.6.2.90", [loose "afReqAuthorizations" (one "AfRequestAuthorization") "", loose "serviceIds" (many "TimeSyncServiceId") ""], []⟩,
  ⟨"AfRequestAuthorization", "6.1.6.2.91", [loose "gptpAllowedInfoList" (many "GptpAllowedInfo") "", loose "astiAllowedInfo" (one "AstiAllowedInfo") ""], []⟩,
  ⟨"GptpAllowedInfo", "6.1.6.2.107", [], []⟩, ⟨"AstiAllowedInfo", "6.1.6.2.108", [], []⟩, ⟨"TimeSyncServiceId", "6.1.6.2.92", [], []⟩,
  ⟨"ConditionalCagInfo", "6.1.6.2.94", [loose "validTimePeriod" (one "ValidTimePeriod") "", loose "cagSpecificValidTimePeriodList" (.mapFrom words (many "ValidTimePeriod")) ""], []⟩,
  ⟨"AppSpecificExpectedUeBehaviourData", "6.1.6.2.99", [], []⟩, ⟨"ExpectedUeBehaviourThreshold", "6.1.6.2.100", [loose "expectedUeBehaviourDatasets" (many "ExpectedUeBehaviourDataset") ""], []⟩,
  ⟨"A2xSubscriptionData", "6.1.6.2.101", [], []⟩, ⟨"RangingSlPosQos", "6.1.6.2.102", [], []⟩,
  ⟨"MbsrOperationAllowed", "6.1.6.2.103", [loose "mbsrLocationInfo" (one "MbsrLocationInfo") "", loose "mbsrTimeInfo" (one "MbsrTimeInfo") ""], []⟩, ⟨"MbsrLocationInfo", "6.1.6.2.109", [], []⟩,
  ⟨"MbsrTimeInfo", "6.1.6.2.110", [loose "mbsrTimeWindow" (many "ValidTimePeriod") "", loose "mbsrRecurTime" (many "RecurTime") ""], []⟩,
  ⟨"RecurTime", "6.1.6.2.111", [loose "recurTimeWindow" (one "ValidTimePeriod") "", loose "recurType" (one "RecurType") ""], []⟩,
  ⟨"RangingSlPrivacyData", "6.1.6.2.112", [loose "rslppi" (one "Rslppi") "", loose "rangingSlUnrelatedClass" (one "RangingSlUnrelatedClass") "", loose "rangingSlPlmnOperatorClasses" (many "RangingSlPlmnOperatorClass") ""], []⟩,
  ⟨"Rslppi", "6.1.6.2.113", [loose "rangingSlPrivacyInd" (one "RangingSlPrivacyInd") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"RangingSlUnrelatedClass", "6.1.6.2.114", [loose "rangingSlDefaultUnrelatedClass" (one "RangingSlDefaultUnrelatedClass") "", loose "rangingSlExternalUnrelatedClass" (one "RangingSlExternalUnrelatedClass") "", loose "rangingSlAppIDUnrelatedClasses" (many "RangingSlAppIDUnrelatedClass") ""], []⟩,
  ⟨"RangingSlDefaultUnrelatedClass", "6.1.6.2.116", [loose "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "", loose "codeWordInd" (one "CodeWordInd") "", loose "validTimePeriod" (one "ValidTimePeriod") "", loose "codeWordList" (many "CodeWord") ""], []⟩,
  ⟨"RangingSlPlmnOperatorClass", "6.1.6.2.115", [loose "rangingSlLcsClientClass" (one "LcsClientClass") "", loose "lcsClientIds" (many "LcsClientId") ""], []⟩,
  ⟨"RangingSlExternalUnrelatedClass", "6.1.6.2.117", [loose "rangingSlLcsClientExternals" (many "RangingSlLcsClientExternal") "", loose "rangingSlAfExternals" (many "RangingSlAfExternal") ""], []⟩,
  ⟨"RangingSlAfExternal", "6.1.6.2.118", [loose "afId" (one "AfId") "", loose "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"RangingSlLcsClientExternal", "6.1.6.2.119", [loose "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "", loose "validTimePeriod" (one "ValidTimePeriod") ""], []⟩,
  ⟨"RangingSlAppIDUnrelatedClass", "6.1.6.2.120", [loose "rangingSlPrivacyCheckRelatedAction" (one "RangingSlPrivacyCheckRelatedAction") "", loose "codeWordInd" (one "CodeWordInd") "", loose "validTimePeriod" (one "ValidTimePeriod") "", loose "codeWordList" (many "CodeWord") ""], []⟩,
  ⟨"TrajectorySegment", "6.1.6.2.129", [], []⟩,
  ⟨"RangingSlPosSubscriptionData", "6.1.6.2.97", [loose "rangingSlPosPlmn" (many "RangingSlPosPlmn") "", loose "rangingSlPosQos" (one "RangingSlPosQos") ""], []⟩,
  ⟨"RangingSlPosPlmn", "6.1.6.2.98", [loose "rangingSlPosAllowed" (many "RangingSlPosAllowed") ""], []⟩]
def outline : TypeBook := { simple := sdmKinds ++ sdmTypesFromElsewhere.map (fun (t, _, f) => (t, f)), objects := sdmOutline }
/-- The same names, with every structured type as any object: an attribute is held against the kind of its type, and what is inside is judged with the type itself. -/
def kinds : TypeBook := { simple := outline.simple ++ sdmOutline.map fun t => (t.name, .anyObject) }
/-- Every type that the outline mentions is in it or among the common types, and no name stands twice. -/
example : outline.mentioned.all (fun t => outline.names.contains t || typeNames.contains t) = true := by decide +kernel
example : outline.names.eraseDups.length = outline.names.length := by decide +kernel

/-! ## The operations -/

/-- The operations of Nudm_SubscriberDataManagement as requests, those that the UDM starts towards a URI that it was given included.
From: 29.503 6.1.3.1, 29.503 6.1.5.1 -/
inductive SdmOp where
  | getSharedDataSet | getSharedData | subscribeShared | unsubscribeShared | modifyShared | getGroupIds | getMultipleIds | getDataSets | getNssai | getContextInAmf | getAmData
  | updateSor | ackSor | ackUpu | ackCag | ackSnssais | getEcrData | getSmfSelection | getContextInSmf | getContextInSmsf | getSmData | getSmsData | getSmsManagement | getLcsPrivacy
  | getLcsSubscription | getLcsMo | getLcsBca | getProse | getV2x | getA2x | getMbs | getUserConsent | getTimeSync | getRanging | getRangingPrivacy | translateId | getTraceData
  | subscribe | unsubscribe | modifySubscription | notifyChange | notifyRestoration
deriving DecidableEq

/-- The operations with their names, their methods and the paths of their resources (Table 6.1.3.1-1), and the notifications with the names of their callbacks (29.500 B, OpenAPI file). A path whose first segment is fixed stands before the one that takes any identity. -/
def sdmRows : List (SdmOp × AmfRow) := [
  (.getSharedDataSet, ⟨"retrieve shared data", "GET", ["shared-data"], [], ""⟩), (.getSharedData, ⟨"retrieve one piece of shared data", "GET", ["shared-data", "*"], [], ""⟩),
  (.subscribeShared, ⟨"subscribe to shared data", "POST", ["shared-data-subscriptions"], [], ""⟩),
  (.unsubscribeShared, ⟨"end a subscription to shared data", "DELETE", ["shared-data-subscriptions", "*"], [], ""⟩),
  (.modifyShared, ⟨"modify a subscription to shared data", "PATCH", ["shared-data-subscriptions", "*"], [], ""⟩),
  (.getGroupIds, ⟨"retrieve group identifiers", "GET", ["group-data", "group-identifiers"], [], ""⟩),
  (.getMultipleIds, ⟨"retrieve the identifiers of several UEs", "GET", ["multiple-identifiers"], [], ""⟩), (.getDataSets, ⟨"retrieve several data sets", "GET", ["*"], [], ""⟩),
  (.getNssai, ⟨"retrieve the slices", "GET", ["*", "nssai"], [], ""⟩), (.getContextInAmf, ⟨"retrieve the context in AMF data", "GET", ["*", "ue-context-in-amf-data"], [], ""⟩),
  (.getAmData, ⟨"retrieve the access and mobility data", "GET", ["*", "am-data"], [], ""⟩), (.updateSor, ⟨"update the steering of roaming", "POST", ["*", "am-data", "update-sor"], [], ""⟩),
  (.ackSor, ⟨"acknowledge the steering of roaming", "PUT", ["*", "am-data", "sor-ack"], [], ""⟩),
  (.ackUpu, ⟨"acknowledge the update of the UE parameters", "PUT", ["*", "am-data", "upu-ack"], [], ""⟩),
  (.ackCag, ⟨"acknowledge the closed access groups", "PUT", ["*", "am-data", "cag-ack"], [], ""⟩),
  (.ackSnssais, ⟨"acknowledge the subscribed slices", "PUT", ["*", "am-data", "subscribed-snssais-ack"], [], ""⟩),
  (.getEcrData, ⟨"retrieve the restriction of enhanced coverage", "GET", ["*", "am-data", "ecr-data"], [], ""⟩),
  (.getSmfSelection, ⟨"retrieve the SMF selection data", "GET", ["*", "smf-select-data"], [], ""⟩),
  (.getContextInSmf, ⟨"retrieve the context in SMF data", "GET", ["*", "ue-context-in-smf-data"], [], ""⟩),
  (.getContextInSmsf, ⟨"retrieve the context in SMSF data", "GET", ["*", "ue-context-in-smsf-data"], [], ""⟩), (.getSmData, ⟨"retrieve the session management data", "GET", ["*", "sm-data"], [], ""⟩),
  (.getSmsData, ⟨"retrieve the SMS data", "GET", ["*", "sms-data"], [], ""⟩), (.getSmsManagement, ⟨"retrieve the SMS management data", "GET", ["*", "sms-mng-data"], [], ""⟩),
  (.getLcsPrivacy, ⟨"retrieve the LCS privacy data", "GET", ["*", "lcs-privacy-data"], [], ""⟩),
  (.getLcsSubscription, ⟨"retrieve the LCS subscription data", "GET", ["*", "lcs-subscription-data"], [], ""⟩),
  (.getLcsMo, ⟨"retrieve the LCS mobile originated data", "GET", ["*", "lcs-mo-data"], [], ""⟩), (.getLcsBca, ⟨"retrieve the LCS broadcast assistance data", "GET", ["*", "lcs-bca-data"], [], ""⟩),
  (.getProse, ⟨"retrieve the ProSe data", "GET", ["*", "prose-data"], [], ""⟩), (.getV2x, ⟨"retrieve the V2X data", "GET", ["*", "v2x-data"], [], ""⟩),
  (.getA2x, ⟨"retrieve the A2X data", "GET", ["*", "a2x-data"], [], ""⟩), (.getMbs, ⟨"retrieve the 5MBS data", "GET", ["*", "5mbs-data"], [], ""⟩),
  (.getUserConsent, ⟨"retrieve the user consent", "GET", ["*", "uc-data"], [], ""⟩), (.getTimeSync, ⟨"retrieve the time synchronization data", "GET", ["*", "time-sync-data"], [], ""⟩),
  (.getRanging, ⟨"retrieve the ranging data", "GET", ["*", "ranging-slpos-data"], [], ""⟩),
  (.getRangingPrivacy, ⟨"retrieve the ranging privacy data", "GET", ["*", "rangingsl-privacy-data"], [], ""⟩),
  (.translateId, ⟨"translate an identifier", "GET", ["*", "id-translation-result"], [], ""⟩), (.getTraceData, ⟨"retrieve the trace data", "GET", ["*", "trace-data"], [], ""⟩),
  (.subscribe, ⟨"subscribe to data changes", "POST", ["*", "sdm-subscriptions"], [], ""⟩), (.unsubscribe, ⟨"end a subscription", "DELETE", ["*", "sdm-subscriptions", "*"], [], ""⟩),
  (.modifySubscription, ⟨"modify a subscription", "PATCH", ["*", "sdm-subscriptions", "*"], [], ""⟩),
  (.notifyChange, ⟨"notify a data change", "POST", [], ["Notification", "datachangeNotification"], ""⟩),
  (.notifyRestoration, ⟨"notify a data restoration", "POST", [], ["DataRestorationNotification", "dataRestorationNotification"], ""⟩)]
namespace SdmOp
def row (o : SdmOp) : AmfRow := ((sdmRows.find? (·.1 == o)).map (·.2)).getD ⟨"", "", [], [], ""⟩
def name (o : SdmOp) : String := o.row.op
def ofName (s : String) : Option SdmOp := (sdmRows.find? (·.2.op == s)).map (·.1)
def all : List SdmOp := sdmRows.map (·.1)
/-- The request goes to a URI that an earlier message gave. -/
def isCallback (o : SdmOp) : Bool := o.row.isNotification
end SdmOp
example : SdmOp.all.all (fun o => SdmOp.ofName o.name == some o) = true := by decide +kernel

/-! ## The bodies that the watches look into -/

/-- The types of the bodies of the requests, status 0, and of the successful answers.
From: 29.503 6.1.3, 29.503 6.1.5 -/
def sdmBodies : List (SdmOp × Nat × List CommonForm) := [
  (.getSharedDataSet, 200, [.listFrom 0 none (one "SharedData")]), (.getSharedData, 200, [one "SharedData"]), (.subscribeShared, 0, [one "SdmSubscription"]),
  (.subscribeShared, 201, [one "SdmSubscription"]), (.modifyShared, 0, [one "SdmSubsModification"]), (.modifyShared, 200, [one "PatchResult", one "SdmSubscription"]),
  (.getGroupIds, 200, [one "GroupIdentifiers"]), (.getMultipleIds, 200, [one "UeIdentifiers"]), (.getDataSets, 200, [one "SubscriptionDataSets"]), (.getNssai, 200, [one "Nssai"]),
  (.getContextInAmf, 200, [one "UeContextInAmfData"]), (.getAmData, 200, [one "AccessAndMobilitySubscriptionData"]), (.updateSor, 0, [one "SorUpdateInfo"]), (.updateSor, 200, [one "SorInfo"]),
  (.ackSor, 0, [one "AcknowledgeInfo"]), (.ackUpu, 0, [one "AcknowledgeInfo"]), (.ackCag, 0, [one "AcknowledgeInfo"]), (.ackSnssais, 0, [one "AcknowledgeInfo"]),
  (.getEcrData, 200, [one "EnhancedCoverageRestrictionData"]), (.getSmfSelection, 200, [one "SmfSelectionSubscriptionData"]), (.getContextInSmf, 200, [one "UeContextInSmfData"]),
  (.getContextInSmsf, 200, [one "UeContextInSmsfData"]), (.getSmData, 200, [one "SmSubsData"]), (.getSmsData, 200, [one "SmsSubscriptionData"]),
  (.getSmsManagement, 200, [one "SmsManagementSubscriptionData"]), (.getLcsPrivacy, 200, [one "LcsPrivacyData"]), (.getLcsSubscription, 200, [one "LcsSubscriptionData"]),
  (.getLcsMo, 200, [one "LcsMoData"]), (.getLcsBca, 200, [one "LcsBroadcastAssistanceTypesData"]), (.getProse, 200, [one "ProseSubscriptionData"]), (.getV2x, 200, [one "V2xSubscriptionData"]),
  (.getA2x, 200, [one "A2xSubscriptionData"]), (.getMbs, 200, [one "MbsSubscriptionData"]), (.getUserConsent, 200, [one "UcSubscriptionData"]), (.getTimeSync, 200, [one "TimeSyncSubscriptionData"]),
  (.getRanging, 200, [one "RangingSlPosSubscriptionData"]), (.getRangingPrivacy, 200, [one "RangingSlPrivacyData"]), (.translateId, 200, [one "IdTranslationResult"]),
  (.getTraceData, 200, [one "TraceDataResponse"]), (.subscribe, 0, [one "SdmSubscription"]), (.subscribe, 201, [one "SdmSubscription"]), (.modifySubscription, 0, [one "SdmSubsModification"]),
  (.modifySubscription, 200, [one "PatchResult", one "SdmSubscription"]), (.notifyChange, 0, [one "ModificationNotification"]), (.notifyRestoration, 0, [one "DataRestorationNotification"])]

/-! ## What a message says of the values in it -/

/-- What a message tells of the values in it, besides what its sender says: that it goes over the interface of the UDM, and whether it is a notification of a change, a request to subscribe or the answer to one, whether the subscription is to shared data, whether its request asked for a report at once, and what an acknowledgement is about. -/
def sdmPlaces (op : String) (status : Nat) (asked _own : Json) : List (String × Bool) :=
  let isIn (l : List SdmOp) : Bool := (SdmOp.ofName op).any l.contains
  [(onNudm, true), (inNotice, isIn [.notifyChange] && status == 0), (inSubscribeRequest, isIn [.subscribe, .subscribeShared] && status == 0), (inSubscribeAnswer, isIn [.subscribe, .subscribeShared] && status != 0),
    (onSharedData, isIn [.subscribeShared, .modifyShared]), (reportAsked, isIn [.subscribe, .subscribeShared] && status != 0 && textIn asked "immediateReport" == "true"), (acksSor, isIn [.ackSor]), (acksUpu, isIn [.ackUpu])]

def sdmService : AmfService := {
  api := "nudm-sdm", callbackApi := "Nudm_SDM", rows := sdmRows.map (·.2), book := outline, places := sdmPlaces, bodies := sdmBodies.map fun (o, s, l) => ⟨o.name, s, l, false⟩ }
/-- The values of the types of this service in the messages. -/
def sdmValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInService sdmService aspect es

/-! ## Questions to a message of this service -/

/-- The operation of the request, or of the request that is answered. -/
def opIn {a : String} (x : AmfSent a) : Option SdmOp := (x.opFrom sdmService).bind SdmOp.ofName
def isAbout {a : String} (x : AmfSent a) (l : List SdmOp) : Bool := (opIn x).any l.contains
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : AmfSent a) (l : List SdmOp) : Bool := x.isRequest && isAbout x l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : AmfSent a) (l : List SdmOp) : Bool := !x.isRequest && isAbout x l
/-- It is a successful answer to one of these operations. -/
def grants {a : String} (x : AmfSent a) (l : List SdmOp) : Bool := answersTo x l && x.succeeds
/-- It is an error that answers one of these operations. -/
def refuses {a : String} (x : AmfSent a) (l : List SdmOp) : Bool := answersTo x l && 400 ≤ x.status

/-! ## Examples -/

def theUdm : SbiNode := { nfType := "UDM", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14d01", fqdn := "udm1.example.com", network := "123-45" }
/-- A network function that uses the UDM, here an AMF. -/
def theConsumer : SbiNode := { nfType := "AMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02", fqdn := "amf1.example.com", network := "123-45" }
/-- Who asks for the operation, and who answers. -/
def SdmOp.sides (o : SdmOp) : SbiNode × SbiNode := if o.isCallback then (theUdm, theConsumer) else (theConsumer, theUdm)
def mediaOf (o : SdmOp) (body : String) (headers : List (String × String)) : List (String × String) :=
  if body == "" || headers.any (·.1 == "content-type") then headers else ("content-type", if o.row.method == "PATCH" then "application/merge-patch+json" else "application/json") :: headers
/-- The request for this operation, for the UE or the object `i`. What goes to a URI that was given goes to `/cb/7`. -/
def sdmRequest (o : SdmOp) (body : String := "") (headers : List (String × String) := []) (query : Option String := none) (i : String := "imsi-123450000000001") : Http.Request :=
  { method := o.row.method, path := if o.isCallback then ["cb", "7"] else ["nudm-sdm", "v2"] ++ o.row.path.map (fun s => if s == "*" then i else s), query := query, body := ascii body,
    headers := ("host", o.sides.2.fqdn) :: mediaOf o body headers }
/-- The facts that a request to a given URI has beside those given. -/
def sdmFacts (o : SdmOp) (facts : List SbiFact) : List SbiFact := match o.row.callbacks with | c :: _ => .callback ("Nudm_SDM_" ++ c) 1 :: facts | [] => facts
/-- The message that asks for this operation. -/
def sdmAsk (o : SdmOp) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (query : Option String := none) (i : String := "imsi-123450000000001") : SbiSent :=
  { sender := o.sides.1, next := some o.sides.2, request := sdmRequest o body headers query i, asked := sdmFacts o facts, facts := sdmFacts o facts }
/-- The message that answers the request for this operation. -/
def sdmAnswer (o : SdmOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") (query : Option String := none) (askedHeaders : List (String × String) := []) : SbiSent :=
  { sender := o.sides.2, next := some o.sides.1, request := sdmRequest o asked askedHeaders query, asked := sdmFacts o [], response := some (amfResponse status body headers), facts := facts }
/-- An exchange of this operation, on which another one rests. -/
def sdmTurn (o : SdmOp) (body : String) (status : Nat) (answer : String) (headers : List (String × String) := []) : NrfTurn := ⟨sdmRequest o body, some (amfResponse status answer headers)⟩

/-- Each operation is read back from an example of its request. -/
example : SdmOp.all.all (fun o => opIn ({ sent := sdmAsk o } : AmfSent "") == some o) = true := by decide +kernel

/-- The object has the attributes of its row: each mandatory one once, each other one at most once, and each with the kind of value of its type. What is inside a value with a type of its own is judged with that type. -/
def hasItsAttributes {a : String} (l : List CommonType) (x : CommonValue a) : Bool := x.value.isObject && (SmPolicy.rowsIn l x.type).all fun r => (if r.mandatory then Json.one else Json.atMostOne) x.value r.name (kinds.fitsIn 24 r.form)

end FiveG.Udm
