import FiveG.Udm.Service

/-! The structured data types for the configuration of a DNN (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the configuration of a DNN: the attributes of each, with their presence and the circumstances that the text gives. -/
def dnnConfigurationsTypes : List CommonType := [
  ⟨"DnnConfiguration", "6.1.6.2.9", [
    need "pduSessionTypes" (one "PduSessionTypes") "the default and the allowed types of a PDU session", need "sscModes" (one "SscModes") "the default and the allowed SSC modes",
    free "iwkEpsInd" (one "IwkEpsInd") "whether interworking with EPS and EPC or ePDG is subscribed", free "5gQosProfile" (one "SubscribedDefaultQos") "the QoS parameters of the session",
    free "sessionAmbr" (one "Ambr") "the bit rate that the flows without guaranteed rate of a PDU session share",
    free "3gppChargingCharacteristics" (one "3GppChargingCharacteristics") "the charging characteristics for the data network",
    free "staticIpAddress" (.listFrom 1 (some 2) (one "IpAddress")) "the static IP addresses", free "upSecurity" (one "UpSecurity") "the security policy of the user plane",
    free "pduSessionContinuityInd" (one "PduSessionContinuityInd") "what happens to the PDU session when the UE moves to or from NB-IoT",
    free "niddNefId" (one "NefId") "the NEF for the delivery of non-IP data", free "niddInfo" (one "NiddInformation") "the information for the connection between SMF and NEF",
    free "redundantSessionAllowed" .flagValue "whether redundant PDU sessions are allowed", free "acsInfo" (one "AcsInfo") "the configuration server of the residential gateway",
    free "ipv4FrameRouteList" (many "FrameRouteInfo") "the framed routes of IPv4", free "ipv6FrameRouteList" (many "FrameRouteInfo") "the framed routes of IPv6",
    free "atsssAllowed" .flagValue "whether multi-access PDU sessions are allowed to the DNN", free "secondaryAuth" .flagValue "whether the DN-AAA has to authenticate and authorize the session",
    free "uavSecondaryAuth" .flagValue "whether an aerial vehicle has to be authenticated and authorized over service-based interfaces",
    free "dnAaaIpAddressAllocation" .flagValue "whether the SMF has to ask the DN-AAA for the IP address of the UE", free "dnAaaAddress" (one "IpAddress") "the IP address of the DN-AAA",
    free "additionalDnAaaAddresses" (many "IpAddress") "more IP addresses of the DN-AAA", free "dnAaaFqdn" (one "Fqdn") "the domain name of the DN-AAA",
    free "iptvAccCtrlInfo" words "the access control for IPTV", free "ipv4Index" (one "IpIndex") "the pool or the server for the IPv4 address of the UE",
    free "ipv6Index" (one "IpIndex") "the pool or the server for the IPv6 address of the UE", free "ecsAddrConfigInfo" (one "EcsAddrConfigInfo") "the address of the edge configuration server",
    offer "additionalEcsAddrConfigInfos" (many "EcsAddrConfigInfo") "more addresses of edge configuration servers" [[has "ecsAddrConfigInfo"]],
    free "sharedEcsAddrConfigInfo" (one "SharedDataId") "the identifier of a shared address of the edge configuration server",
    offer "additionalSharedEcsAddrConfigInfoIds" (many "SharedDataId") "more identifiers of shared addresses of edge configuration servers" [[has "sharedEcsAddrConfigInfo"]],
    free "easDiscoveryAuthorized" .flagValue "whether the UE may find edge servers with the EASDF", free "onboardingInd" .flagValue "whether the DNN is for onboarding",
    free "aerialUeInd" (one "AerialUeIndication") "whether the UE may use the aerial service", free "subscribedMaxIpv6PrefixSize" (.whole none none) "the largest IPv6 prefix for the PDU session",
    free "hrSboAuthorized" .flagValue "whether home-routed session breakout is authorized", free "requiredUpfFunctionList" (many "UpfFunctionalityData") "the functions that the UPF has to have",
    free "prefUpfFunctionList" (many "UpfFunctionalityDataWithPriority") "the functions that the UPF had better have",
    offer "vlanTagAllowed" (many "VlanTagValue") "the VLAN tags that the PDU session may use" [[ethernet]],
    offer "vlanTagHandlingInfo" (many "VlanTagHandling") "the VLAN tags that the UPF inserts and removes" [[ethernet]],
    free "localOffloadingMngtInd" .flagValue "whether the management of local offloading is allowed"], []⟩,
  ⟨"PduSessionTypes", "6.1.6.2.11", [
    cond "defaultSessionType" (one "PduSessionType") "the default type of a PDU session" [[notSo ("the sender supports VnGroupData")]],
    free "allowedSessionTypes" (many "PduSessionType") "the other allowed types of a PDU session"], []⟩,
  ⟨"SscModes", "6.1.6.2.12", [
    need "defaultSscMode" (one "SscMode") "the default SSC mode", free "allowedSscModes" (.listFrom 1 (some 2) (one "SscMode")) "the other allowed SSC modes"], []⟩,
  ⟨"IpAddress", "6.1.6.2.22", [
    loose "ipv4Addr" (one "Ipv4Addr") "the IPv4 address", loose "ipv6Addr" (one "Ipv6Addr") "the IPv6 address", loose "ipv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix"], []⟩,
  ⟨"FrameRouteInfo", "6.1.6.2.54", [
    loose "ipv4Mask" (one "Ipv4AddrMask") "the IPv4 addresses behind the UE", loose "ipv6Prefix" (one "Ipv6Prefix") "the IPv6 addresses behind the UE"], []⟩,
  ⟨"NiddInformation", "6.1.6.2.35", [
    need "afId" words "the AF that owns the configuration for non-IP data", free "gpsi" (one "Gpsi") "the GPSI of the user", free "extGroupId" (one "ExternalGroupId") "the external group of the user"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the configuration of a DNN. -/
def dnnConfigurationsBonds : List PolicyBond := [
  ⟨"IpAddress", [], .oneOnly ["ipv4Addr", "ipv6Addr", "ipv6Prefix"]⟩, ⟨"FrameRouteInfo", [], .oneOnly ["ipv4Mask", "ipv6Prefix"]⟩]

/-- What the values of attributes in the types for the configuration of a DNN mean, those of an absent attribute included, with an empty text. -/
def dnnConfigurationsMeanings : List PolicyMeaning := [
  ⟨"DnnConfiguration", "iwkEpsInd", "true", "interworking with EPS is subscribed", false⟩, ⟨"DnnConfiguration", "iwkEpsInd", "false", "interworking with EPS is not subscribed", false⟩,
  ⟨"DnnConfiguration", "iwkEpsInd", "", "interworking with EPS is not subscribed", false⟩, ⟨"DnnConfiguration", "redundantSessionAllowed", "true", "redundant PDU sessions are allowed", false⟩,
  ⟨"DnnConfiguration", "redundantSessionAllowed", "false", "redundant PDU sessions are not allowed", false⟩,
  ⟨"DnnConfiguration", "redundantSessionAllowed", "", "redundant PDU sessions are not allowed", false⟩,
  ⟨"DnnConfiguration", "atsssAllowed", "true", "multi-access PDU sessions are allowed to the DNN", false⟩,
  ⟨"DnnConfiguration", "atsssAllowed", "false", "multi-access PDU sessions are not allowed to the DNN", false⟩,
  ⟨"DnnConfiguration", "atsssAllowed", "", "multi-access PDU sessions are not allowed to the DNN", false⟩,
  ⟨"DnnConfiguration", "secondaryAuth", "true", "the subscription requires the authentication by the DN-AAA", false⟩,
  ⟨"DnnConfiguration", "secondaryAuth", "false", "the authentication by the DN-AAA is not required", false⟩,
  ⟨"DnnConfiguration", "secondaryAuth", "", "the subscription does not require the authentication by the DN-AAA, but the local policies of the SMF may", false⟩,
  ⟨"DnnConfiguration", "uavSecondaryAuth", "true", "the authentication of the aerial vehicle is required", false⟩,
  ⟨"DnnConfiguration", "uavSecondaryAuth", "false", "the authentication of the aerial vehicle is not required", false⟩,
  ⟨"DnnConfiguration", "uavSecondaryAuth", "", "the authentication of the aerial vehicle is not required", false⟩,
  ⟨"DnnConfiguration", "dnAaaIpAddressAllocation", "true", "the subscription requires that the SMF asks the DN-AAA for the address of the UE", false⟩,
  ⟨"DnnConfiguration", "dnAaaIpAddressAllocation", "false", "the SMF need not ask the DN-AAA for the address of the UE", false⟩,
  ⟨"DnnConfiguration", "dnAaaIpAddressAllocation", "", "the subscription does not require that the SMF asks the DN-AAA for the address of the UE, but the local policies of the SMF may", false⟩,
  ⟨"DnnConfiguration", "easDiscoveryAuthorized", "true", "the UE may find edge servers with the EASDF", false⟩,
  ⟨"DnnConfiguration", "easDiscoveryAuthorized", "false", "the UE may not find edge servers with the EASDF", false⟩,
  ⟨"DnnConfiguration", "easDiscoveryAuthorized", "", "the UE may not find edge servers with the EASDF", false⟩,
  ⟨"DnnConfiguration", "onboardingInd", "true", "the DNN is allowed for onboarding only", false⟩, ⟨"DnnConfiguration", "onboardingInd", "false", "the DNN is not limited to onboarding", false⟩,
  ⟨"DnnConfiguration", "onboardingInd", "", "the DNN is not limited to onboarding", false⟩, ⟨"DnnConfiguration", "hrSboAuthorized", "true", "home-routed session breakout is authorized", false⟩,
  ⟨"DnnConfiguration", "hrSboAuthorized", "false", "home-routed session breakout is not authorized", false⟩,
  ⟨"DnnConfiguration", "hrSboAuthorized", "", "home-routed session breakout is not authorized", false⟩,
  ⟨"DnnConfiguration", "localOffloadingMngtInd", "true", "the management of local offloading is allowed", false⟩,
  ⟨"DnnConfiguration", "localOffloadingMngtInd", "false", "the management of local offloading is not allowed", false⟩,
  ⟨"DnnConfiguration", "localOffloadingMngtInd", "", "the management of local offloading is not allowed", false⟩,
  ⟨"DnnConfiguration", "pduSessionContinuityInd", "", "the local policy says what happens to the PDU session", false⟩]

/-- What the network functions do with the configuration of a DNN. -/
def dnnConfigurationsDuties : List UdmDuty := [
  ⟨["SMF"], "prefers the charging characteristics of the DNN configuration to those of the slice", [["the DNN configuration has 3gppChargingCharacteristics"]]⟩,
  ⟨["UDM"], "gives what concerns the DN-AAA as the data of the 5G VN group in the service on parameter provision have it", [["the DNN belongs to a 5G VN group with data on the DN-AAA"]]⟩,
  ⟨["SMF"], "selects a UPF that has all functions of requiredUpfFunctionList", [["requiredUpfFunctionList is there"]]⟩,
  ⟨["SMF"], "lets only Ethernet packets pass whose outer tag is in vlanTagAllowed", [["vlanTagAllowed is there"]]⟩]

/-- What the network functions should do with the configuration of a DNN. -/
def dnnConfigurationsAdvice : List UdmDuty := [
  ⟨["SMF"], "reaches the DN-AAA by its IP addresses", [["the domain name and IP addresses of the DN-AAA are there"]]⟩,
  ⟨["SMF"], "prefers a UPF that has functions of prefUpfFunctionList with a high priority", [["prefUpfFunctionList is there"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the configuration of a DNN is as its table says (`dnnConfigurationsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfDnnConfigurationsHaveTheirAttributes : Rule (CommonValue "types of dnn configurations have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩, ⟨"29.503", "6.1.6.2.11"⟩, ⟨"29.503", "6.1.6.2.12"⟩, ⟨"29.503", "6.1.6.2.22"⟩, ⟨"29.503", "6.1.6.2.35"⟩, ⟨"29.503", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes
  demands x := hasItsAttributes dnnConfigurationsTypes x
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfDnnConfigurationsHaveTheirAttributes.watch : Watch typesOfDnnConfigurationsHaveTheirAttributes where read := sdmValues "types of dnn configurations have their attributes"

/-- In the types for the configuration of a DNN, an attribute is there in each case for which its row calls for it (`needed` in `dnnConfigurationsTypes`). -/
abbrev neededAttributesOfDnnConfigurationsAreGiven : Rule (CommonValue "needed attributes of dnn configurations are given") where
  sources := [⟨"29.503", "6.1.6.2.11"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes && !(neededIn dnnConfigurationsTypes x).isEmpty
  demands x := (neededIn dnnConfigurationsTypes x).all fun r => x.value.has r.name
  respected := { type := "PduSessionTypes", value := readJson "{\"defaultSessionType\":\"IPV4\"}", told := [("the sender supports VnGroupData", false)] }
  broken := { type := "PduSessionTypes", value := readJson "{}", told := [("the sender supports VnGroupData", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfDnnConfigurationsAreGiven.watch : Watch neededAttributesOfDnnConfigurationsAreGiven where read := sdmValues "needed attributes of dnn configurations are given"

/-- In the types for the configuration of a DNN, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `dnnConfigurationsTypes`). -/
abbrev attributesOfDnnConfigurationsStayInTheirCase : Rule (CommonValue "attributes of dnn configurations stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes && !(shutOutIn dnnConfigurationsTypes x).isEmpty
  demands x := (shutOutIn dnnConfigurationsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"additionalEcsAddrConfigInfos\":[{}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDnnConfigurationsStayInTheirCase.watch : Watch attributesOfDnnConfigurationsStayInTheirCase where read := sdmValues "attributes of dnn configurations stay in their case"

/-- In the types for the configuration of a DNN, an attribute with a case of its own may be given in this case (`offered` in `dnnConfigurationsTypes`). -/
abbrev attributesOfDnnConfigurationsMayBeGivenInTheirCase : Rule (CommonValue "attributes of dnn configurations may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes && !(offeredIn dnnConfigurationsTypes x).isEmpty
  demands x := (offeredIn dnnConfigurationsTypes x).any fun r => x.value.has r.name
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"ecsAddrConfigInfo\":{},\"additionalEcsAddrConfigInfos\":[{}]}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"ecsAddrConfigInfo\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDnnConfigurationsMayBeGivenInTheirCase.watch : Watch attributesOfDnnConfigurationsMayBeGivenInTheirCase where read := sdmValues "attributes of dnn configurations may be given in their case"

/-- In the types for the configuration of a DNN, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfDnnConfigurationsMayBeGiven : Rule (CommonValue "optional attributes of dnn configurations may be given") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩, ⟨"29.503", "6.1.6.2.11"⟩, ⟨"29.503", "6.1.6.2.12"⟩, ⟨"29.503", "6.1.6.2.35"⟩]
  strength := .may
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes && !(openIn dnnConfigurationsTypes x).isEmpty
  demands x := (openIn dnnConfigurationsTypes x).any fun r => x.value.has r.name
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"iwkEpsInd\":true}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfDnnConfigurationsMayBeGiven.watch : Watch optionalAttributesOfDnnConfigurationsMayBeGiven where read := sdmValues "optional attributes of dnn configurations may be given"

/-- In the types for the configuration of a DNN, an attribute that is there gives what its row names, as the sender knows it (`says` in `dnnConfigurationsTypes`). -/
abbrev attributesOfDnnConfigurationsSayWhatIsKnown : Rule (CommonValue "attributes of dnn configurations say what is known") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩, ⟨"29.503", "6.1.6.2.11"⟩, ⟨"29.503", "6.1.6.2.12"⟩, ⟨"29.503", "6.1.6.2.22"⟩, ⟨"29.503", "6.1.6.2.35"⟩, ⟨"29.503", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := x.isOf dnnConfigurationsTypes && !(knownIn dnnConfigurationsTypes x).isEmpty
  demands x := (knownIn dnnConfigurationsTypes x).all (givesWhatIsKnown x)
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"redundantSessionAllowed\":true}", known := [("whether redundant PDU sessions are allowed", "true")] }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"redundantSessionAllowed\":true}", known := [("whether redundant PDU sessions are allowed", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDnnConfigurationsSayWhatIsKnown.watch : Watch attributesOfDnnConfigurationsSayWhatIsKnown where read := sdmValues "attributes of dnn configurations say what is known"

/-- In the types for the configuration of a DNN, the attributes of an object keep to what the text asks of them together (`dnnConfigurationsBonds`). -/
abbrev attributesOfDnnConfigurationsKeepTheirBonds : Rule (CommonValue "attributes of dnn configurations keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.22"⟩, ⟨"29.503", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(bondsFor dnnConfigurationsBonds x).isEmpty
  demands x := (bondsFor dnnConfigurationsBonds x).all (bondHolds x)
  respected := { type := "IpAddress", value := readJson "{\"ipv4Addr\":\"198.51.100.9\"}" }
  broken := { type := "IpAddress", value := readJson "{\"ipv4Addr\":\"198.51.100.9\",\"ipv6Addr\":\"2001:db8::1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDnnConfigurationsKeepTheirBonds.watch : Watch attributesOfDnnConfigurationsKeepTheirBonds where read := sdmValues "attributes of dnn configurations keep their bonds"

/-- The sender who wants to say something with an attribute of the types for the configuration of a DNN writes the value that means it, or leaves the attribute out where its absence means it (`dnnConfigurationsMeanings`). -/
abbrev valuesOfDnnConfigurationsAreWrittenWithTheirMeaning : Rule (CommonValue "values of dnn configurations are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(meantIn dnnConfigurationsMeanings x).isEmpty
  demands x := saysWhatIsWanted dnnConfigurationsMeanings x
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"iwkEpsInd\":true}", known := [("meaning of iwkEpsInd", "interworking with EPS is subscribed")] }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"iwkEpsInd\":false}", known := [("meaning of iwkEpsInd", "interworking with EPS is subscribed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfDnnConfigurationsAreWrittenWithTheirMeaning.watch : Watch valuesOfDnnConfigurationsAreWrittenWithTheirMeaning where read := sdmValues "values of dnn configurations are written with their meaning"

/-- The receiver takes from an attribute of the types for the configuration of a DNN, or from its absence, what the table says (`dnnConfigurationsMeanings`). -/
abbrev valuesOfDnnConfigurationsAreReadWithTheirMeaning : Rule (CommonConclusion "values of dnn configurations are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM", "SMF"]
  applies x := !(meaningsRead dnnConfigurationsMeanings x).isEmpty
  demands x := (meaningsRead dnnConfigurationsMeanings x).any fun m => x.result == m.says
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"iwkEpsInd\":true}", field := "iwkEpsInd", result := "interworking with EPS is subscribed" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"iwkEpsInd\":true}", field := "iwkEpsInd", result := "interworking with EPS is not subscribed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfDnnConfigurationsAreReadWithTheirMeaning.watch : Watch valuesOfDnnConfigurationsAreReadWithTheirMeaning where read := commonConclusions "values of dnn configurations are read with their meaning"

/-- Each deed of `dnnConfigurationsDuties` is done in its case: SMF prefers the charging characteristics of the DNN configuration to those of the slice; UDM gives what concerns the DN-AAA as the data of the 5G VN group in the service on parameter provision have it; SMF selects a UPF that has all functions of requiredUpfFunctionList; SMF lets only Ethernet packets pass whose outer tag is in vlanTagAllowed. -/
abbrev dutiesOnDnnConfigurationsAreDone : Rule (AmfDeed "duties on dnn configurations are done") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["SMF", "UDM"]
  applies x := dueIn dnnConfigurationsDuties x
  demands x := x.done
  respected := { nfType := "SMF", deed := "prefers the charging characteristics of the DNN configuration to those of the slice", told := [("the DNN configuration has 3gppChargingCharacteristics", true)], done := true }
  broken := { nfType := "SMF", deed := "prefers the charging characteristics of the DNN configuration to those of the slice", told := [("the DNN configuration has 3gppChargingCharacteristics", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnDnnConfigurationsAreDone.watch : Watch dutiesOnDnnConfigurationsAreDone where read := amfDeeds "duties on dnn configurations are done"

/-- Each deed of `dnnConfigurationsAdvice` should be done in its case: SMF reaches the DN-AAA by its IP addresses; SMF prefers a UPF that has functions of prefUpfFunctionList with a high priority. -/
abbrev adviceOnDnnConfigurationsIsFollowed : Rule (AmfDeed "advice on dnn configurations is followed") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := dueIn dnnConfigurationsAdvice x
  demands x := x.done
  respected := { nfType := "SMF", deed := "reaches the DN-AAA by its IP addresses", told := [("the domain name and IP addresses of the DN-AAA are there", true)], done := true }
  broken := { nfType := "SMF", deed := "reaches the DN-AAA by its IP addresses", told := [("the domain name and IP addresses of the DN-AAA are there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnDnnConfigurationsIsFollowed.watch : Watch adviceOnDnnConfigurationsIsFollowed where read := amfDeeds "advice on dnn configurations is followed"

/-! ## The subject -/

def dnnConfigurationsSubject : Subject where
  title := "5G UDM subscriber data: the configuration of a DNN"
  members := [⟨typesOfDnnConfigurationsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfDnnConfigurationsAreGiven.watch⟩, ⟨attributesOfDnnConfigurationsStayInTheirCase.watch⟩,
    ⟨attributesOfDnnConfigurationsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfDnnConfigurationsMayBeGiven.watch⟩, ⟨attributesOfDnnConfigurationsSayWhatIsKnown.watch⟩,
    ⟨attributesOfDnnConfigurationsKeepTheirBonds.watch⟩, ⟨valuesOfDnnConfigurationsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfDnnConfigurationsAreReadWithTheirMeaning.watch⟩,
    ⟨dutiesOnDnnConfigurationsAreDone.watch⟩, ⟨adviceOnDnnConfigurationsIsFollowed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfDnnConfigurationsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfDnnConfigurationsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfDnnConfigurationsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfDnnConfigurationsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfDnnConfigurationsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfDnnConfigurationsSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfDnnConfigurationsKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfDnnConfigurationsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfDnnConfigurationsAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 10 dutiesOnDnnConfigurationsAreDone.respected ++
    courseOfAmfDeed 11 adviceOnDnnConfigurationsIsFollowed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
