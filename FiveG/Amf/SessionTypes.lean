import FiveG.Amf.Conditions

/-! The structured data types of the communication service of the AMF: the mobility management context, the security data and the contexts of the PDU sessions (29.518 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. The circumstances are written with the words of `FiveG/Amf/Conditions.lean`; an attribute with a feature in the column on applicability has it among the circumstances that call for it. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

def sessionContextTypes : List CommonType := [
  ⟨"MmContext", "6.1.6.2.34", [
    need "accessType" (one "AccessType") "the access type of the context",
    cond "nasSecurityMode" (one "NasSecurityMode") "the NAS security algorithms in use" [[isAvailable "nasSecurityMode", gives "3GPP_ACCESS" "accessType"]],
    cond "epsNasSecurityMode" (one "EpsNasSecurityMode") "the EPS NAS security algorithms given to the UE" [[gives "3GPP_ACCESS" "accessType", "EPS NAS security algorithms were selected and given to the UE"]],
    cond "nasDownlinkCount" (one "NasCount") "the NAS downlink count" [[isAvailable "nasDownlinkCount", gives "3GPP_ACCESS" "accessType"]],
    cond "nasUplinkCount" (one "NasCount") "the NAS uplink count" [[isAvailable "nasUplinkCount", gives "3GPP_ACCESS" "accessType"]],
    cond "ueSecurityCapability" (one "UeSecurityCapability") "the security capability of the UE" [[isAvailable "ueSecurityCapability", gives "3GPP_ACCESS" "accessType"]],
    cond "s1UeNetworkCapability" (one "S1UeNetworkCapability") "the S1 network capability of the UE" [[isAvailable "s1UeNetworkCapability", gives "3GPP_ACCESS" "accessType"]],
    cond "allowedNssai" (many "Snssai") "the allowed slices for the access type" [[isAvailable "allowedNssai", samePlmn]],
    cond "nssaiMappingList" (many "NssaiMapping") "the mapping of the allowed slices" [[isAvailable "nssaiMappingList", samePlmn]],
    cond "allowedHomeNssai" (many "Snssai") "the slices of the home network for the allowed ones" [[isAvailable "allowedHomeNssai", notSo samePlmn]],
    cond "partiallyAllowedNssai" (many "PartiallyAllowedSnssai") "the partially allowed slices with their tracking areas" [[feature "PAR-NS", samePlmn]],
    cond "replacedSnssaiMappingList" (many "SliceReplacementMapping") "the slices that were replaced, with the alternative ones" [[samePlmn, "network slice replacement is supported", "a slice was replaced with an alternative one"]],
    held "nsInstanceList" (many "NsiId") "the network slice instances of the UE", held "expectedUEbehavior" (one "ExpectedUeBehavior") "where the UE is expected to move",
    held "ueDifferentiationInfo" (one "UeDifferentiationInfo") "the differentiation information of the UE",
    cond "plmnAssiUeRadioCapId" (one "PlmnAssiUeRadioCapId") "the UE radio capability ID that the PLMN assigned" [[isAvailable "plmnAssiUeRadioCapId", sourceHasRacs]],
    cond "manAssiUeRadioCapId" (one "ManAssiUeRadioCapId") "the UE radio capability ID that the manufacturer assigned" [[isAvailable "manAssiUeRadioCapId", sourceHasRacs]],
    cond "ucmfDicEntryId" words "the dictionary entry of the UCMF" [[isAvailable "ucmfDicEntryId", sourceHasRacs]],
    cond "n3IwfId" (one "GlobalRanNodeId") "the N3IWF of the UE" [[amfChanges, "the old AMF holds a context of the UE over an N3IWF", otherAccessMoves]],
    cond "wagfId" (one "GlobalRanNodeId") "the W-AGF of the UE" [[amfChanges, "the old AMF holds a context of the UE over a W-AGF", otherAccessMoves]],
    cond "tngfId" (one "GlobalRanNodeId") "the TNGF of the UE" [[amfChanges, "the old AMF holds a context of the UE over a TNGF", otherAccessMoves]],
    cond "anN2ApId" (.whole none none) "the RAN UE NGAP ID" [[amfChanges, "the UE is connected over an N3IWF, a W-AGF or a TNGF of the old AMF", otherAccessMoves]],
    held "nssaaStatusList" (many "NssaaStatus") "the status of the slices under slice specific authentication", held "pendingNssaiMappingList" (many "NssaiMapping") "the mapping of the pending slices",
    cond "uuaaMmStatus" (one "UuaaMmStatus") "the status of the UUAA-MM" [[isAvailable "uuaaMmStatus", gives "3GPP_ACCESS" "accessType"]],
    cond "deregInactTimerList" (.mapFrom (.such isSnssaiText) (one "DeregInactTimerInfo")) "the running deregistration inactivity timer of each slice" [[feature "SliceUsageCtrl", withinPlmn, "a slice deregistration inactivity timer of the UE is running in the old AMF"]],
    offer "voSupportMatchInd" .flagValue "whether the radio capabilities of the UE fit the network for IMS voice" [["a handover within the PLMN is going on", "the configuration for the match of voice support is the same in the whole PLMN"]]], []⟩,
  ⟨"SeafData", "6.1.6.2.35", [
    need "ngKsi" (one "NgKsi") "the key set identifier of the key", need "keyAmf" (one "KeyAmf") "the key of the AMF", cond "nh" (.such (hexIn 1 1000)) "the next hop value" [["an N2 handover is going on"]],
    cond "ncc" (.whole (some 0) (some 7)) "the counter of the next hop chaining" [["an N2 handover is going on"]],
    cond "keyAmfChangeInd" .flagValue "whether the target AMF has to renew the access stratum keys" [["the source AMF wants new access stratum keys in the N2 handover"]],
    cond "keyAmfHDerivationInd" .flagValue "whether the source AMF derived the key horizontally" [["the source AMF derived a new KAMF horizontally"]]], []⟩,
  ⟨"NasSecurityMode", "6.1.6.2.36", [
    need "integrityAlgorithm" (one "IntegrityAlgorithm") "the integrity algorithm", need "cipheringAlgorithm" (one "CipheringAlgorithm") "the ciphering algorithm"], []⟩,
  ⟨"EpsNasSecurityMode", "6.1.6.2.60", [
    need "integrityAlgorithm" (one "EpsNasIntegrityAlgorithm") "the integrity algorithm of EPS NAS", need "cipheringAlgorithm" (one "EpsNasCipheringAlgorithm") "the ciphering algorithm of EPS NAS"], []⟩,
  ⟨"NgKsi", "6.1.6.2.49", [
    need "tsc" (one "ScType") "whether the security context is native or mapped", need "ksi" (.whole (some 0) (some 6)) "the key set identifier"], []⟩,
  ⟨"KeyAmf", "6.1.6.2.50", [
    need "keyType" (one "KeyAmfType") "whether the key is KAMF or K'AMF", need "keyVal" (.such (hexIn 1 1000)) "the value of the key"], []⟩,
  ⟨"PduSessionContext", "6.1.6.2.37", [
    need "pduSessionId" (one "PduSessionId") "the PDU session", need "smContextRef" (one "Uri") "the URI of the SM context", need "sNssai" (one "Snssai") "the slice of the PDU session in the home network",
    cond "altSnssai" (one "Snssai") "the alternative slice in the home network" [["the slice of the home network was replaced with an alternative one"]],
    cond "additionalSnssai" (one "Snssai") "the slice of the PDU session in the visited network" [["the UE moves within a visited PLMN, with a PDU session of local breakout or home-routed"]],
    cond "altAdditionalSnssai" (one "Snssai") "the alternative slice in the visited network" [["the slice of the visited network was replaced with an alternative one"]], need "dnn" (one "Dnn") "the data network",
    cond "selectedDnn" (one "Dnn") "the data network selected" [["another DNN than the one of the UE was selected"]], need "accessType" (one "AccessType") "the access type of the PDU session",
    cond "additionalAccessType" (one "AccessType") "the other access type of the PDU session" [["the PDU session is a multi-access one", "the UE is registered over 3GPP and non-3GPP access"]],
    cond "allocatedEbiList" (many "EbiArpMapping") "the EPS bearer identities of the PDU session" [["an EPS bearer identity is allocated to the PDU session"]],
    cond "hsmfId" (one "NfInstanceId") "the SMF of the home network" [[nonRoaming], [homeRouted]], held "hsmfSetId" (one "NfSetId") "the NF set of this SMF",
    held "hsmfServiceSetId" (one "NfServiceSetId") "the NF service set of this SMF", cond "smfBinding" (one "SbiBindingLevel") "the binding level of the SM context at the SMF" [[isAvailable "smfBinding", nonRoaming]],
    cond "vsmfId" (one "NfInstanceId") "the SMF of the visited network" [["the PDU session is a roaming one"]], held "vsmfSetId" (one "NfSetId") "the NF set of the V-SMF",
    held "vsmfServiceSetId" (one "NfServiceSetId") "the NF service set of the V-SMF", held "vsmfBinding" (one "SbiBindingLevel") "the binding level of the SM context at the V-SMF",
    cond "ismfId" (one "NfInstanceId") "the I-SMF" [[feature "DTSSA", "an I-SMF is involved in the PDU session"]], cond "ismfSetId" (one "NfSetId") "the NF set of the I-SMF" [[isAvailable "ismfSetId", feature "DTSSA"]],
    cond "ismfServiceSetId" (one "NfServiceSetId") "the NF service set of the I-SMF" [[isAvailable "ismfServiceSetId", feature "DTSSA"]],
    cond "ismfBinding" (one "SbiBindingLevel") "the binding level of the SM context at the I-SMF" [[isAvailable "ismfBinding", feature "DTSSA"]], held "nsInstance" (one "NsiId") "the network slice instance",
    free "smfServiceInstanceId" words "the service instance of the SMF that serves the SM context", held "maPduSession" .flagValue "whether the PDU session is a multi-access one",
    held "cnAssistedRanPara" (one "CnAssistedRanPara") "the parameters of the SMF for the tuning of the RAN",
    cond "nrfManagementUri" (one "Uri") "the API URI of the NF management service of the NRF" [["the NSSF returned the API URI of the NF management service"]],
    cond "nrfDiscoveryUri" (one "Uri") "the API URI of the NF discovery service of the NRF" [["the NSSF returned the API URI of the NF discovery service"]],
    cond "nrfAccessTokenUri" (one "Uri") "the API URI of the access token service of the NRF" [["the NSSF returned the API URI of the access token service"]],
    cond "smfBindingInfo" words "the binding indication of the SM context at the SMF" [[isAvailable "smfBindingInfo", nonRoaming]], held "vsmfBindingInfo" words "the binding indication of the SM context at the V-SMF",
    cond "ismfBindingInfo" words "the binding indication of the SM context at the I-SMF" [[isAvailable "ismfBindingInfo", feature "DTSSA"]], held "interPlmnApiRoot" (one "Uri") "the apiRoot of the SM context between PLMNs",
    free "pgwFqdn" (one "Fqdn") "the FQDN of the PGW", free "pgwIpAddr" (one "IpAddress") "the IP address of the PGW", free "plmnId" (one "PlmnId") "the PLMN of the PGW-C+SMF",
    free "anchorSmfSupportedFeatures" (one "SupportedFeatures") "the features of the PDU session service at the anchor SMF",
    offer "anchorSmfOauth2Required" .flagValue "whether the anchor SMF requires OAuth 2.0" [["the new and the old AMF are in the same PLMN"]],
    cond "hrsboAllowedInd" .flagValue "whether session breakout is allowed for the home-routed PDU session" [[isAvailable "hrsboAllowedInd", "an N2 handover within the PLMN is going on"]],
    cond "localOffloadingMgtAllowedInd" .flagValue "whether the I-SMF may manage local offloading" [["the subscription data say whether the I-SMF may manage local offloading"]],
    held "pduSessionPrio" (one "PduSessionPriority") "the priority of the PDU session"], []⟩,
  ⟨"NssaiMapping", "6.1.6.2.38", [
    need "mappedSnssai" (one "Snssai") "the slice in the serving network", need "hSnssai" (one "Snssai") "the slice in the home network"], []⟩,
  ⟨"ExpectedUeBehavior", "6.1.6.2.51", [
    need "expMoveTrajectory" (many "UserLocation") "where the UE is expected to move", need "validityTime" (one "DateTime") "until when this is valid"], []⟩,
  ⟨"UeDifferentiationInfo", "6.1.6.2.68", [
    free "periodicComInd" (one "PeriodicCommunicationIndicator") "whether the UE communicates periodically", free "periodicTime" (one "DurationSec") "the interval of the periodic communication",
    free "scheduledComTime" (one "ScheduledCommunicationTime") "when the UE is available for communication", free "stationaryInd" (one "StationaryIndication") "whether the UE is stationary",
    free "trafficProfile" (one "TrafficProfile") "the type of the data transmission", free "batteryInd" (one "BatteryIndication") "the power consumption of the UE",
    free "validityTime" (one "DateTime") "when the parameters expire"], []⟩,
  ⟨"DeregInactTimerInfo", "6.1.6.2.85", [
    need "deregInactExpiryTime" (one "DateTime") "when the timer expires"], []⟩,
  ⟨"SliceReplacementMapping", "6.1.6.2.87", [
    need "replacedSnssai" (one "Snssai") "the slice that was replaced", need "altSnssai" (one "Snssai") "the alternative slice"], []⟩,
  ⟨"SliceDeregInactConfig", "6.1.6.2.88", [
    cond "deregInactTimer" (one "DurationSec") "the value of the slice deregistration inactivity timer" [["the PCF sent the value of the timer"]]], []⟩]

end FiveG.Amf
