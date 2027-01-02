import FiveG.Udm.Service

/-! The structured data types for the access and mobility data of a subscription (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the access and mobility data of a subscription: the attributes of each, with their presence and the circumstances that the text gives. -/
def accessDataTypes : List CommonType := [
  ⟨"AccessAndMobilitySubscriptionData", "6.1.6.2.4", [
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports", free "gpsis" (.listFrom 0 none (one "Gpsi")) "the GPSIs of the user",
    free "internalGroupIds" (many "GroupId") "the internal groups of the UE",
    free "sharedVnGroupDataIds" (.mapFrom (one "GroupId") (one "SharedDataId")) "the identifiers of the shared data on the 5G VN groups",
    { name := "hssGroupId", form := (one "NfGroupId"), says := "the HSS group of the subscription", optional := true, barred := [(onNudm, true), (lists "EPC" "coreNetworkTypeRestrictions", true)] },
    free "subscribedUeAmbr" (one "AmbrRm") "the aggregate maximum bit rate of the subscription", free "nssai" (.either .onlyNull (one "Nssai")) "the slices of the subscription",
    { name := "ratRestrictions", form := (.listFrom 0 none (one "RatType")), says := "the RAT types that are restricted in 5GC and EPC", optional := true, needed := [[ratLists, "some RAT types are restricted"]] },
    free "splmnRatUsageControl" (.listFrom 0 none (one "RatType")) "the allowed RAT types that the serving network may restrict by its policy",
    free "forbiddenAreas" (.listFrom 0 none (one "Area")) "the areas in 5GS that are forbidden", free "serviceAreaRestriction" (one "ServiceAreaRestriction") "the restriction of the service area",
    free "coreNetworkTypeRestrictions" (.listFrom 0 none (one "CoreNetworkType")) "the core network types that are restricted",
    free "accessTypeRestrictions" (.listFrom 0 (some 2) (one "AccessType")) "the access types that are restricted",
    free "rfspIndex" (one "RfspIndexRm") "the index for the priority among RATs and frequencies", free "subsRegTimer" (one "DurationSecRm") "the subscribed periodic registration timer",
    free "ueUsageType" (one "UeUsageType") "the usage characteristics that choose a dedicated core network",
    free "mpsPriority" (one "MpsPriorityIndicator") "whether the UE is subscribed to the multimedia priority service",
    { name := "mpsMsgIndication", form := .flagValue, says := "whether the priority for messaging is enabled", needed := [[saysTrue "mpsPriority", "the UDM has an indication on the priority for messaging for the UE"]], barred := [(saysTrue "mpsPriority", false), ("the UDM has an indication on the priority for messaging for the UE", false)] },
    free "mcsPriority" (one "McsPriorityIndicator") "whether the UE is subscribed to the mission critical service",
    free "activeTime" (one "DurationSecRm") "the subscribed active time for power saving mode",
    { name := "sorInfo", form := (one "SorInfo"), says := "the information for the steering of roaming", optional := true, needed := [[onNudm, "the UDM has to send information for the steering of roaming during a registration, or the changed data to the UE"]] },
    { name := "sorInfoExpectInd", form := .flagValue, says := "whether the UE expects information for the steering of roaming at its initial registration", optional := true, barred := [(onNudm, true)] },
    { name := "sorafRetrieval", form := .flagValue, says := "whether the information for the steering of roaming has to be fetched from the SOR-AF", optional := true, barred := [(onNudm, true)] },
    free "sorUpdateIndicatorList" (many "SorUpdateIndicator") "the registration types at which the AMF fetches information for the steering of roaming",
    { name := "upuInfo", form := (one "UpuInfo"), says := "the information for the update of the UE parameters", optional := true, needed := [["the UDM has to send information for the update of the UE parameters, and the UE is authenticated and registered"]] },
    offer "routingIndicator" (.such (digitsIn 1 4)) "the new routing indicator" [[inNotice, "the UE parameters update was sent for the routing indicator, without asking the UE to register again"]],
    free "micoAllowed" (one "MicoAllowed") "whether the UE may use MICO mode", free "sharedAmDataIds" (many "SharedDataId") "the identifiers of the shared access and mobility data",
    free "odbPacketServices" (one "OdbPacketServices") "the barring of packet services by the operator",
    offer "odbExemptedDnnData" (.mapFrom (one "Dnn") (one "OdbExemptedDnnInfo")) "the DNNs that the barring does not touch" [[has "odbPacketServices", "the AMF supports the feature OdbExemptedDnn"]],
    free "subscribedDnnList" (.listFrom 0 none (.either (one "Dnn") (one "WildcardDnn"))) "the subscribed DNNs", free "serviceGapTime" (one "DurationSec") "the value of the service gap timer",
    free "mdtUserConsent" (one "MdtUserConsent") "whether the user agrees to management based MDT",
    offer "adjacentPlmnMdtUserConsents" (.mapFrom (.such isPlmnText) (one "MdtUserConsent")) "whether the user agrees to MDT in each adjacent network" [[has "mdtUserConsent"]],
    cond "mdtConfiguration" (one "MdtConfiguration") "the configuration of the MDT task" [["an MDT task based on signalling is activated"]],
    { name := "traceData", form := (one "TraceData"), says := "what has to be traced for the UE", optional := true, barred := [("the AMF is neither in the home network nor in a network equivalent to it", true)] },
    free "sharedTraceDataId" (one "SharedDataId") "the identifier of the shared trace requirements",
    { name := "cagData", form := (one "CagData"), says := "the closed access groups of the subscription", optional := true, barred := [("no CAG is subscribed for the serving network, and no acknowledgement of the UE is awaited", true)] },
    { name := "stnSr", form := (one "StnSr"), says := "the session transfer number for SRVCC", optional := true, needed := [[srvcc]] },
    { name := "cMsisdn", form := (one "CMsisdn"), says := "the correlation MSISDN", optional := true, needed := [[srvcc]] },
    free "nbIoTUePriority" (one "NbIoTUePriority") "the priority among the UEs on NB-IoT",
    free "nssaiInclusionAllowed" .flagValue "whether the UE may send the NSSAI in clear when it sets up its RRC connection",
    free "rgWirelineCharacteristics" (one "RgWirelineCharacteristics") "the characteristics of the wireline access of the residential gateway",
    free "aun3DeviceConnectivityAllowed" .flagValue "whether the UE may come in as an AUN3 device",
    free "ecRestrictionDataWb" (one "EcRestrictionDataWb") "the restriction of enhanced coverage in WB-N1 mode",
    free "ecRestrictionDataNb" .flagValue "whether enhanced coverage is restricted in NB-N1 mode",
    { name := "expectedUeBehaviourList", form := (one "ExpectedUeBehaviourData"), says := "the expected behaviour of the UE for the AMF", optional := true, barred := [(onNudm, false)] },
    { name := "expectedUeBehaviourData", form := (.mapFrom (.such (hasAtMost 32)) (one "ExpectedUeBehaviourData")), says := "the sets of expected behaviour of the UE for the AMF", optional := true, barred := [(onNudm, false)] },
    { name := "primaryRatRestrictions", form := (.listFrom 0 none (one "RatType")), says := "the RAT types that are restricted as the primary one", optional := true, needed := [[ratLists, "some RAT types are restricted as the primary one"]] },
    { name := "secondaryRatRestrictions", form := (.listFrom 0 none (one "RatType")), says := "the RAT types that are restricted as the secondary one", optional := true, needed := [[ratLists, "some RAT types are restricted as the secondary one"]] },
    free "edrxParametersList" (many "EdrxParameters") "the subscribed parameters for extended DRX in idle mode",
    free "ptwParametersList" (many "PtwParameters") "the subscribed parameters for the paging time window", free "iabOperationAllowed" .flagValue "whether the UE may operate as an IAB node",
    free "adjacentPlmnRestrictions" (.mapFrom (.such isPlmnText) (one "PlmnRestriction")) "the restrictions in each adjacent network",
    free "wirelineForbiddenAreas" (.listFrom 0 none (one "WirelineArea")) "the forbidden areas for wireline gateways",
    free "wirelineServiceAreaRestriction" (one "WirelineServiceAreaRestriction") "the restriction of the service area for wireline gateways",
    free "pcfSelectionAssistanceInfos" (many "PcfSelectionAssistanceInfo") "the DNNs and slices for which the same PCF is needed",
    free "aerialUeSubInfo" (one "AerialUeSubscriptionInfo") "the subscription as an aerial UE", free "roamingRestrictions" (one "RoamingRestrictions") "the restrictions for roaming",
    free "remoteProvInd" .flagValue "whether the UE is allowed for remote provisioning only",
    free "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "the subscribed charging characteristics", free "chfGroupId" (one "NfGroupId") "the CHF group of the subscription",
    free "timeSyncData" (one "TimeSyncData") "the subscription to time synchronization over the access stratum",
    offer "sharedDataList" (many "SharedData") "the shared access and mobility data themselves" [[has "sharedAmDataIds"]],
    free "qmcConfigInfo" (one "QmcConfigInfo") "the configuration for the collection of QoE measurements",
    free "mbsrOperationAllowed" (one "MbsrOperationAllowed") "whether, where and when the UE may operate as a mobile base station relay",
    free "ncrOperationAllowed" .flagValue "whether the UE may operate as a network-controlled repeater",
    free "ladnServiceAreas" (.either .emptyObject (.mapFrom (.such isSnssaiText) (one "DnnLadnServiceAreas"))) "the LADN service areas of the DNNs of each slice",
    cond "ueLevelMeasurementsConfiguration" (one "UeLevelMeasurementsConfiguration") "the configuration of the measurements of the UE" [["a measurement task on the UE based on signalling is activated"]],
    free "allowedRATs" (many "RatType") "the RAT types that the UE may use", free "amPolicyInd" .flagValue "whether the AM policy association is enabled",
    free "uePolicyInd" .flagValue "whether the UE policy association is enabled", free "energySavingInd" (one "EnergySavingIndicator") "how the saving of energy in the network concerns the UE"], []⟩]

/-- What the values of attributes in the types for the access and mobility data of a subscription mean, those of an absent attribute included, with an empty text. -/
def accessDataMeanings : List PolicyMeaning := [
  ⟨"AccessAndMobilitySubscriptionData", "mpsMsgIndication", "true", "the priority for messaging is enabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mpsMsgIndication", "false", "the priority for messaging is not enabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mpsMsgIndication", "", "the priority for messaging is not enabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorInfoExpectInd", "true", "the UE expects information for the steering of roaming at its initial registration in a visited network", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorInfoExpectInd", "false", "the UE does not expect information for the steering of roaming at its initial registration", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorInfoExpectInd", "", "the UE does not expect information for the steering of roaming at its initial registration", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorafRetrieval", "true", "the UDM has to ask the SOR-AF for the information for the steering of roaming", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorafRetrieval", "false", "the SOR-AF need not be asked for the information for the steering of roaming", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorafRetrieval", "", "the SOR-AF need not be asked for the information for the steering of roaming", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "nssaiInclusionAllowed", "true", "the UE may give the NSSAI when it sets up its RRC connection", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "nssaiInclusionAllowed", "false", "the UE may not give the NSSAI when it sets up its RRC connection", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "nssaiInclusionAllowed", "", "the UE may not give the NSSAI when it sets up its RRC connection", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "aun3DeviceConnectivityAllowed", "true", "the UE may come in as an AUN3 device", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "aun3DeviceConnectivityAllowed", "false", "the UE may not come in as an AUN3 device", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "aun3DeviceConnectivityAllowed", "", "the UE may not come in as an AUN3 device", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ecRestrictionDataNb", "true", "enhanced coverage is restricted in NB-N1 mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ecRestrictionDataNb", "false", "enhanced coverage is allowed in NB-N1 mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ecRestrictionDataNb", "", "enhanced coverage is allowed in NB-N1 mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "iabOperationAllowed", "true", "the UE may operate as an IAB node", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "iabOperationAllowed", "false", "the UE may not operate as an IAB node", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "iabOperationAllowed", "", "the UE may not operate as an IAB node", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "remoteProvInd", "true", "the UE is allowed for onboarding only", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "remoteProvInd", "false", "the UE is not limited to onboarding", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "remoteProvInd", "", "the UE is not limited to onboarding", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ncrOperationAllowed", "true", "the UE may operate as a network-controlled repeater", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ncrOperationAllowed", "false", "the UE may not operate as a network-controlled repeater", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ncrOperationAllowed", "", "the UE may not operate as a network-controlled repeater", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "amPolicyInd", "true", "the AM policy association is enabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "amPolicyInd", "false", "the AM policy association is disabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "amPolicyInd", "", "the subscription does not restrict the AM policy association, and the AMF decides by its local policies", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "uePolicyInd", "true", "the UE policy association is enabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "uePolicyInd", "false", "the UE policy association is disabled", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "uePolicyInd", "", "the subscription does not restrict the UE policy association, and the AMF decides by its local policies", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mpsPriority", "true", "the UE is subscribed to the multimedia priority service", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mpsPriority", "false", "the UE is not subscribed to the multimedia priority service", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mcsPriority", "true", "the UE is subscribed to the mission critical service", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mcsPriority", "false", "the UE is not subscribed to the mission critical service", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "micoAllowed", "true", "the UE may use MICO mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "micoAllowed", "false", "the UE may not use MICO mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "sorUpdateIndicatorList", "", "the AMF is not asked to fetch information for the steering of roaming at an initial or an emergency registration", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mdtUserConsent", "", "the user has not agreed to management based MDT", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mdtUserConsent", "CONSENT_NOT_GIVEN", "the user has not agreed to management based MDT", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "mdtUserConsent", "CONSENT_GIVEN", "the user has agreed to management based MDT", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "ecRestrictionDataWb", "", "enhanced coverage is not restricted in WB-N1 mode", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "allowedRATs", "", "the UDM says nothing on which of the RAT types outside ratRestrictions are allowed", false⟩,
  ⟨"AccessAndMobilitySubscriptionData", "energySavingInd", "", "the UE is not concerned by the saving of energy in the network", false⟩]

/-- What the network functions do with the access and mobility data of a subscription. -/
def accessDataDuties : List UdmDuty := [
  ⟨["AMF"], "discards the value 5GC of coreNetworkTypeRestrictions", [["it received coreNetworkTypeRestrictions with 5GC"]]⟩,
  ⟨["UDM"], "rejects or ends the registration of the AMF for non-3GPP access", [["non-3GPP access is restricted"]]⟩,
  ⟨["UDM"], "rejects or ends the registration of the AMF for 3GPP access", [["3GPP access is restricted"]]⟩,
  ⟨["UDM"], "gives accessTypeRestrictions to the AMF", [["it has access restrictions for the UE, and they touch neither 3GPP nor non-3GPP access"]]⟩,
  ⟨["UDM"], "sends information for the steering of roaming to the AMF", [["sorInfoExpectInd is true", "the UE registers for the first time in a visited network"], ["sorInfoExpectInd is true", "the UE registers for the first time in a visited network", "neither the UDR nor the SOR-AF gave any"]]⟩,
  ⟨["UDM"], "says in the steering of roaming information that nothing has to change", [["sorInfoExpectInd is true", "the UE registers for the first time in a visited network", "it could not obtain steering of roaming information"]]⟩,
  ⟨["UDM"], "decides by the policy of the operator whether it sends steering of roaming information", [["sorInfoExpectInd is false or absent", "the UE registers for the first time"]]⟩,
  ⟨["UDM"], "ignores sorInfoExpectInd", [["the UE does not roam outside its home network"]]⟩,
  ⟨["UDM"], "fetches the steering of roaming information from the SOR-AF", [["sorafRetrieval is true", "the UE roams outside its home network"]]⟩,
  ⟨["UDM"], "ignores sorafRetrieval", [["the UE does not roam outside its home network"]]⟩, ⟨["UDM"], "ignores sorUpdateIndicatorList", [["the UE does not roam outside its home network"]]⟩,
  ⟨["UDM"], "ignores the content of sorInfo from the UDR", [["sorafRetrieval is true"]]⟩,
  ⟨["AMF"], "fetches steering of roaming information", [["sorUpdateIndicatorList has INITIAL_REGISTRATION", "the UE makes an initial registration"], ["sorUpdateIndicatorList has EMERGENCY_REGISTRATION", "the UE makes an emergency registration"]]⟩,
  ⟨["AMF"], "releases the PDU session towards the DNN", [["the DNN was taken out of odbExemptedDnnData", "the PDU session towards the DNN is active"]]⟩,
  ⟨["AMF"], "lets odbExemptedDnnData prevail over odbPacketServices", [["odbExemptedDnnData is there"]]⟩, ⟨["AMF"], "ignores subscribedDnnList", [["ladnServiceAreas is there"]]⟩,
  ⟨["AMF"], "ignores expectedUeBehaviourList", [["expectedUeBehaviourData is there"]]⟩,
  ⟨["AMF"], "takes the RAT type as restricted", [["allowedRATs is there and does not have the RAT type"], ["the RAT type is in ratRestrictions"]]⟩,
  ⟨["AMF"], "acts on the PDU sessions as the changed barring of packet services asks", [["odbPacketServices changed"]]⟩,
  ⟨["AMF"], "takes the restricted primary RAT types from primaryRatRestrictions", [["it supports primaryRatRestrictions and secondaryRatRestrictions", "primaryRatRestrictions is there"]]⟩,
  ⟨["AMF"], "takes the restricted secondary RAT types from secondaryRatRestrictions", [["it supports primaryRatRestrictions and secondaryRatRestrictions", "secondaryRatRestrictions is there"]]⟩,
  ⟨["AMF"], "takes the restricted RAT types from ratRestrictions", [["neither primaryRatRestrictions nor secondaryRatRestrictions can be used", "ratRestrictions is there"]]⟩,
  ⟨["AMF"], "selects the same PCF", [["several PDU sessions to one DNN and slice were set up in EPS"]]⟩]

/-- What the network functions do not do with the access and mobility data of a subscription. -/
def accessDataProhibitions : List UdmDuty := [
  ⟨["AMF"], "takes a 5G VN group from the key of an entry of sharedVnGroupDataIds", [["it received sharedVnGroupDataIds"]]⟩]

/-- What the network functions should not do with the access and mobility data of a subscription. -/
def accessDataWarnings : List UdmDuty := [
  ⟨["AMF"], "rejects the registration because of odbPacketServices", [["odbExemptedDnnData is there"]]⟩]

/-- What the network functions may do with the access and mobility data of a subscription. -/
def accessDataOptions : List UdmDuty := [
  ⟨["AMF"], "denies the access with the RAT type because of its local policies", [["the RAT type is in splmnRatUsageControl"]]⟩,
  ⟨["AMF"], "makes the list of networks for management based MDT from adjacentPlmnMdtUserConsents", [["adjacentPlmnMdtUserConsents is there"]]⟩,
  ⟨["AMF"], "sends the restricted secondary RAT types to the MME", [["secondaryRatRestrictions is there", "the UE is handed over from NR standalone to EN-DC"]]⟩,
  ⟨["UDM"], "finds the HSS with hssGroupId", [["the UDR gave hssGroupId"]]⟩, ⟨["UDM"], "finds out by the context of the UE in the UDR that it has to send sorInfo", [["the UE registers"]]⟩,
  ⟨["UDM"], "uses the home profile of the UE for roaming and SNPN cases", [["roamingRestrictions is absent"]]⟩,
  ⟨["UDM"], "gives an area code in place of many tracking areas", [["the UE is forbidden in most tracking areas of the network"], ["a forbidden area has to be given"]]⟩,
  ⟨["UDM"], "gives area codes of a visited network", [["the operators agreed on area codes"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the access and mobility data of a subscription is as its table says (`accessDataTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfAccessDataHaveTheirAttributes : Rule (CommonValue "types of access data have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes
  demands x := hasItsAttributes accessDataTypes x
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{}" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"supportedFeatures\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfAccessDataHaveTheirAttributes.watch : Watch typesOfAccessDataHaveTheirAttributes where read := sdmValues "types of access data have their attributes"

/-- In the types for the access and mobility data of a subscription, an attribute is there in each case for which its row calls for it (`needed` in `accessDataTypes`). -/
abbrev neededAttributesOfAccessDataAreGiven : Rule (CommonValue "needed attributes of access data are given") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes && !(neededIn accessDataTypes x).isEmpty
  demands x := (neededIn accessDataTypes x).all fun r => x.value.has r.name
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"ratRestrictions\":[\"NR\"]}", told := [(ratLists, true), ("some RAT types are restricted", true)] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{}", told := [(ratLists, true), ("some RAT types are restricted", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfAccessDataAreGiven.watch : Watch neededAttributesOfAccessDataAreGiven where read := sdmValues "needed attributes of access data are given"

/-- In the types for the access and mobility data of a subscription, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `accessDataTypes`). -/
abbrev attributesOfAccessDataStayInTheirCase : Rule (CommonValue "attributes of access data stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes && !(shutOutIn accessDataTypes x).isEmpty
  demands x := (shutOutIn accessDataTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{}", told := [(onNudm, true)] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"hssGroupId\":\"g1\"}", told := [(onNudm, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessDataStayInTheirCase.watch : Watch attributesOfAccessDataStayInTheirCase where read := sdmValues "attributes of access data stay in their case"

/-- In the types for the access and mobility data of a subscription, an attribute with a case of its own may be given in this case (`offered` in `accessDataTypes`). -/
abbrev attributesOfAccessDataMayBeGivenInTheirCase : Rule (CommonValue "attributes of access data may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes && !(offeredIn accessDataTypes x).isEmpty
  demands x := (offeredIn accessDataTypes x).any fun r => x.value.has r.name
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"routingIndicator\":\"12\"}", told := [(inNotice, true), ("the UE parameters update was sent for the routing indicator, without asking the UE to register again", true)] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{}", told := [(inNotice, true), ("the UE parameters update was sent for the routing indicator, without asking the UE to register again", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessDataMayBeGivenInTheirCase.watch : Watch attributesOfAccessDataMayBeGivenInTheirCase where read := sdmValues "attributes of access data may be given in their case"

/-- In the types for the access and mobility data of a subscription, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfAccessDataMayBeGiven : Rule (CommonValue "optional attributes of access data may be given") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes && !(openIn accessDataTypes x).isEmpty
  demands x := (openIn accessDataTypes x).any fun r => x.value.has r.name
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"supportedFeatures\":\"1F\"}" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfAccessDataMayBeGiven.watch : Watch optionalAttributesOfAccessDataMayBeGiven where read := sdmValues "optional attributes of access data may be given"

/-- In the types for the access and mobility data of a subscription, an attribute that is there gives what its row names, as the sender knows it (`says` in `accessDataTypes`). -/
abbrev attributesOfAccessDataSayWhatIsKnown : Rule (CommonValue "attributes of access data say what is known") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessDataTypes && !(knownIn accessDataTypes x).isEmpty
  demands x := (knownIn accessDataTypes x).all (givesWhatIsKnown x)
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":true}", known := [("whether the UE may send the NSSAI in clear when it sets up its RRC connection", "true")] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":true}", known := [("whether the UE may send the NSSAI in clear when it sets up its RRC connection", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessDataSayWhatIsKnown.watch : Watch attributesOfAccessDataSayWhatIsKnown where read := sdmValues "attributes of access data say what is known"

/-- The sender who wants to say something with an attribute of the types for the access and mobility data of a subscription writes the value that means it, or leaves the attribute out where its absence means it (`accessDataMeanings`). -/
abbrev valuesOfAccessDataAreWrittenWithTheirMeaning : Rule (CommonValue "values of access data are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meantIn accessDataMeanings x).isEmpty
  demands x := saysWhatIsWanted accessDataMeanings x
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":true}", known := [("meaning of nssaiInclusionAllowed", "the UE may give the NSSAI when it sets up its RRC connection")] }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":false}", known := [("meaning of nssaiInclusionAllowed", "the UE may give the NSSAI when it sets up its RRC connection")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfAccessDataAreWrittenWithTheirMeaning.watch : Watch valuesOfAccessDataAreWrittenWithTheirMeaning where read := sdmValues "values of access data are written with their meaning"

/-- The receiver takes from an attribute of the types for the access and mobility data of a subscription, or from its absence, what the table says (`accessDataMeanings`). -/
abbrev valuesOfAccessDataAreReadWithTheirMeaning : Rule (CommonConclusion "values of access data are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meaningsRead accessDataMeanings x).isEmpty
  demands x := (meaningsRead accessDataMeanings x).any fun m => x.result == m.says
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":true}", field := "nssaiInclusionAllowed", result := "the UE may give the NSSAI when it sets up its RRC connection" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"nssaiInclusionAllowed\":true}", field := "nssaiInclusionAllowed", result := "the UE may not give the NSSAI when it sets up its RRC connection" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfAccessDataAreReadWithTheirMeaning.watch : Watch valuesOfAccessDataAreReadWithTheirMeaning where read := commonConclusions "values of access data are read with their meaning"

/-- Each deed of `accessDataDuties` is done in its case: AMF discards the value 5GC of coreNetworkTypeRestrictions; UDM rejects or ends the registration of the AMF for non-3GPP access; UDM rejects or ends the registration of the AMF for 3GPP access; UDM gives accessTypeRestrictions to the AMF; UDM sends information for the steering of roaming to the AMF; UDM says in the steering of roaming information that nothing has to change; UDM decides by the policy of the operator whether it sends steering of roaming information; UDM ignores sorInfoExpectInd; UDM fetches the steering of roaming information from the SOR-AF; UDM ignores sorafRetrieval; UDM ignores sorUpdateIndicatorList; UDM ignores the content of sorInfo from the UDR; AMF fetches steering of roaming information; AMF releases the PDU session towards the DNN; AMF lets odbExemptedDnnData prevail over odbPacketServices; AMF ignores subscribedDnnList; AMF ignores expectedUeBehaviourList; AMF takes the RAT type as restricted; AMF acts on the PDU sessions as the changed barring of packet services asks; AMF takes the restricted primary RAT types from primaryRatRestrictions; AMF takes the restricted secondary RAT types from secondaryRatRestrictions; AMF takes the restricted RAT types from ratRestrictions; AMF selects the same PCF. -/
abbrev dutiesOnAccessDataAreDone : Rule (AmfDeed "duties on access data are done") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "UDM"]
  applies x := dueIn accessDataDuties x
  demands x := x.done
  respected := { nfType := "AMF", deed := "discards the value 5GC of coreNetworkTypeRestrictions", told := [("it received coreNetworkTypeRestrictions with 5GC", true)], done := true }
  broken := { nfType := "AMF", deed := "discards the value 5GC of coreNetworkTypeRestrictions", told := [("it received coreNetworkTypeRestrictions with 5GC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnAccessDataAreDone.watch : Watch dutiesOnAccessDataAreDone where read := amfDeeds "duties on access data are done"

/-- Each deed of `accessDataProhibitions` is not done in its case: AMF takes a 5G VN group from the key of an entry of sharedVnGroupDataIds. -/
abbrev prohibitionsOnAccessDataAreKept : Rule (AmfDeed "prohibitions on access data are kept") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := dueIn accessDataProhibitions x
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "takes a 5G VN group from the key of an entry of sharedVnGroupDataIds", told := [("it received sharedVnGroupDataIds", true)], done := false }
  broken := { nfType := "AMF", deed := "takes a 5G VN group from the key of an entry of sharedVnGroupDataIds", told := [("it received sharedVnGroupDataIds", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnAccessDataAreKept.watch : Watch prohibitionsOnAccessDataAreKept where read := amfDeeds "prohibitions on access data are kept"

/-- Each deed of `accessDataWarnings` should not be done in its case: AMF rejects the registration because of odbPacketServices. -/
abbrev adviceAgainstMisuseOfAccessDataIsFollowed : Rule (AmfDeed "advice against misuse of access data is followed") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := dueIn accessDataWarnings x
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "rejects the registration because of odbPacketServices", told := [("odbExemptedDnnData is there", true)], done := false }
  broken := { nfType := "AMF", deed := "rejects the registration because of odbPacketServices", told := [("odbExemptedDnnData is there", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceAgainstMisuseOfAccessDataIsFollowed.watch : Watch adviceAgainstMisuseOfAccessDataIsFollowed where read := amfDeeds "advice against misuse of access data is followed"

/-- Each deed of `accessDataOptions` may be done in its case: AMF denies the access with the RAT type because of its local policies; AMF makes the list of networks for management based MDT from adjacentPlmnMdtUserConsents; AMF sends the restricted secondary RAT types to the MME; UDM finds the HSS with hssGroupId; UDM finds out by the context of the UE in the UDR that it has to send sorInfo; UDM uses the home profile of the UE for roaming and SNPN cases; UDM gives an area code in place of many tracking areas; UDM gives area codes of a visited network. -/
abbrev optionsOnAccessDataMayBeUsed : Rule (AmfDeed "options on access data may be used") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .may
  actors := ["AMF", "UDM"]
  applies x := dueIn accessDataOptions x
  demands x := x.done
  respected := { nfType := "AMF", deed := "denies the access with the RAT type because of its local policies", told := [("the RAT type is in splmnRatUsageControl", true)], done := true }
  broken := { nfType := "AMF", deed := "denies the access with the RAT type because of its local policies", told := [("the RAT type is in splmnRatUsageControl", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnAccessDataMayBeUsed.watch : Watch optionsOnAccessDataMayBeUsed where read := amfDeeds "options on access data may be used"

/-! ## The subject -/

def accessDataSubject : Subject where
  title := "5G UDM subscriber data: the access and mobility data of a subscription"
  members := [⟨typesOfAccessDataHaveTheirAttributes.watch⟩, ⟨neededAttributesOfAccessDataAreGiven.watch⟩, ⟨attributesOfAccessDataStayInTheirCase.watch⟩, ⟨attributesOfAccessDataMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfAccessDataMayBeGiven.watch⟩, ⟨attributesOfAccessDataSayWhatIsKnown.watch⟩, ⟨valuesOfAccessDataAreWrittenWithTheirMeaning.watch⟩,
    ⟨valuesOfAccessDataAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnAccessDataAreDone.watch⟩, ⟨prohibitionsOnAccessDataAreKept.watch⟩, ⟨adviceAgainstMisuseOfAccessDataIsFollowed.watch⟩,
    ⟨optionsOnAccessDataMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfAccessDataHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfAccessDataAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfAccessDataStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfAccessDataMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfAccessDataMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfAccessDataSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfAccessDataAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 valuesOfAccessDataAreReadWithTheirMeaning.respected ++
    courseOfAmfDeed 9 dutiesOnAccessDataAreDone.respected ++ courseOfAmfDeed 10 prohibitionsOnAccessDataAreKept.respected ++
    courseOfAmfDeed 11 adviceAgainstMisuseOfAccessDataIsFollowed.respected ++ courseOfAmfDeed 12 optionsOnAccessDataMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
