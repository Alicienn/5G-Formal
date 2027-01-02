import FiveG.Amf.Conditions

/-! The structured data types of the communication service of the AMF: what is asked and answered about the context of a UE (29.518 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. The circumstances are written with the words of `FiveG/Amf/Conditions.lean`; an attribute with a feature in the column on applicability has it among the circumstances that call for it. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

def contextTypes : List CommonType := [
  ⟨"AssignEbiData", "6.1.6.2.5", [
    need "pduSessionId" (one "PduSessionId") "the PDU session", cond "arpList" (many "Arp") "the priorities of the QoS flows that need an EPS bearer identity" [["EPS bearer identities are asked for"]],
    cond "releasedEbiList" (many "EpsBearerId") "the EPS bearer identities to release" [["assigned EPS bearer identities have to be released"]],
    cond "oldGuami" (one "Guami") "the GUAMI of the AMF that served the UE" [[plannedRemoval]],
    cond "modifiedEbiList" (many "EbiArpMapping") "the EPS bearer identities whose priority changed, with the new one" [[feature "EAEA", "the priority of a QoS flow with an EPS bearer identity changed in a modification of the PDU session"]]], []⟩,
  ⟨"AssignedEbiData", "6.1.6.2.6", [
    need "pduSessionId" (one "PduSessionId") "the PDU session", need "assignedEbiList" (.listFrom 0 none (one "EbiArpMapping")) "the EPS bearer identities that were assigned, with their priorities",
    cond "failedArpList" (many "Arp") "the priorities for which no EPS bearer identity was assigned" [["the AMF cannot allocate EPS bearer identities for some priorities"]],
    cond "releasedEbiList" (many "EpsBearerId") "the EPS bearer identities that were released" [["the request asks to release EPS bearer identities"], ["the AMF took back an EPS bearer identity of the PDU session"]],
    cond "modifiedEbiList" (many "EpsBearerId") "the EPS bearer identities whose priority was updated" [[feature "EAEA", "the request asks to update the priority of an EPS bearer identity"]]], []⟩,
  ⟨"AssignEbiFailed", "6.1.6.2.7", [
    need "pduSessionId" (one "PduSessionId") "the PDU session",
    cond "failedArpList" (many "Arp") "the priorities for which no EPS bearer identity was assigned" [["the AMF cannot allocate EPS bearer identities for some priorities"]]], []⟩,
  ⟨"AssignEbiError", "6.1.6.2.40", [
    need "error" (one "ProblemDetails") "what went wrong", need "failureDetails" (one "AssignEbiFailed") "the PDU session and the priorities without an EPS bearer identity"], []⟩,
  ⟨"UEContextRelease", "6.1.6.2.8", [
    cond "supi" (one "Supi") "the SUPI that is not authenticated" [[emergencyUnauthenticated]], cond "unauthenticatedSupi" .flagValue "whether the SUPI is not authenticated" [[has "supi", emergencyUnauthenticated]],
    need "ngapCause" (one "NgApCause") "the cause in the Handover Cancel message of the source access network"], []⟩,
  ⟨"RegistrationContextContainer", "6.1.6.2.20", [
    need "ueContext" (one "UeContext") "the context of the UE", free "localTimeZone" (one "TimeZone") "the time zone of the UE", need "anType" (one "AccessType") "the access type of the UE",
    need "anN2ApId" (.whole none none) "the RAN UE NGAP ID", need "ranNodeId" (one "GlobalRanNodeId") "the RAN node", need "initialAmfName" (one "AmfName") "the name of the initial AMF",
    need "userLocation" (one "UserLocation") "the user location received from the access network",
    cond "anN2IPv4Addr" (one "Ipv4Addr") "the IPv4 address of the access network on N2" [["the N2 interface of the access network has an IPv4 address"]],
    cond "anN2IPv6Addr" (one "Ipv6Addr") "the IPv6 address of the access network on N2" [["the N2 interface of the access network has an IPv6 address"]],
    cond "rrcEstCause" (.such (hexIn 1 1000)) "the RRC establishment cause" [[fromAn "RRC establishment cause"]],
    cond "ueContextRequest" .flagValue "whether the NG-RAN needs the UE context with its security" [[fromAn "UE context request"]], held "initialAmfN2ApId" (.whole none none) "the AMF UE NGAP ID of the initial AMF",
    free "allowedNssai" (one "AllowedNssai") "the allowed NSSAI of the UE, with the slices of the home network",
    { name := "configuredNssai", form := (many "ConfiguredSnssai"), says := "the configured slices that the NSSF authorised", optional := true, needed := [[fromNssf "configured NSSAI"]] },
    { name := "rejectedNssaiInPlmn", form := (many "Snssai"), says := "the slices rejected in the PLMN", optional := true, needed := [[fromNssf "rejected NSSAI in the PLMN"]] },
    { name := "rejectedNssaiInTa", form := (many "Snssai"), says := "the slices rejected in the tracking area", optional := true, needed := [[fromNssf "rejected NSSAI in the tracking area"]] },
    { name := "selectedPlmnId", form := (one "PlmnId"), says := "the PLMN selected for the non-3GPP access", optional := true, needed := [[fromAn "selected PLMN"]] },
    { name := "iabNodeInd", form := .flagValue, says := "whether the access network is an IAB node", needed := [[fromAn "IAB node indication", notSo (saysTrue "mbsrNodeInd")]], barred := [(saysTrue "mbsrNodeInd", true)] },
    { name := "mbsrNodeInd", form := .flagValue, says := "whether the access network is an MBSR node", needed := [[fromAn "MBSR node indication", notSo (saysTrue "iabNodeInd")]], barred := [(saysTrue "iabNodeInd", true)] },
    { name := "ceModeBInd", form := (one "CeModeBInd"), says := "whether CE mode B is supported", optional := true, needed := [[fromAn "CE mode B support indicator"]] },
    { name := "lteMInd", form := (one "LteMInd"), says := "whether the UE indicated LTE-M", optional := true, needed := [[fromAn "LTE-M indication"]] },
    { name := "authenticatedInd", form := .flagValue, says := "whether the access network authenticated the UE", optional := true, needed := [[fromAn "authenticated indication"]] },
    { name := "npnAccessInfo", form := (one "NpnAccessInfo"), says := "the access information of the non-public network", optional := true, needed := [[fromAn "NPN access information"]] }], []⟩,
  ⟨"CeModeBInd", "6.1.6.2.69", [
    need "ceModeBSupportInd" .flagValue "whether CE mode B is supported"], []⟩,
  ⟨"LteMInd", "6.1.6.2.70", [
    need "lteCatMInd" .flagValue "whether the UE indicated LTE-M"], []⟩,
  ⟨"NpnAccessInfo", "6.1.6.2.71", [
    free "cellCagInfo" (many "CagId") "the closed access groups of the cell"], []⟩,
  ⟨"UeContextTransferReqData", "6.1.6.2.23", [
    need "reason" (one "TransferReason") "why the UE context is asked for", need "accessType" (one "AccessType") "the access type of the UE", free "plmnId" (one "PlmnIdNid") "the network of the AMF that asks",
    free "regRequest" (one "N1MessageContainer") "the registration request that started the transfer",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]], []⟩,
  ⟨"UeContextTransferRspData", "6.1.6.2.24", [
    need "ueContext" (one "UeContext") "the context of the UE", cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "ueRadioCapability" (one "N2InfoContent") "the radio capability of the UE" [[isAvailable "ueRadioCapability", notSo racsSpares]],
    cond "ueRadioCapabilityForPaging" (one "N2InfoContent") "the radio capability of the UE for paging" [[isAvailable "ueRadioCapabilityForPaging", notSo racsSpares]],
    cond "ueNbiotRadioCapability" (one "N2InfoContent") "the NB-IoT radio capability of the UE" [[isAvailable "ueNbiotRadioCapability", feature "CIOT"]],
    held "xrDeviceWith2Rx" (one "XrDeviceWith2Rx") "that the UE is an XR device with two receive antennas"], []⟩,
  ⟨"UeContextCreateData", "6.1.6.2.41", [
    need "ueContext" (one "UeContext") "the context of the UE", need "targetId" (one "NgRanTargetId") "the target of the handover in the RAN",
    need "sourceToTargetData" (one "N2InfoContent") "the Source to Target Transparent Container", need "pduSessionList" (many "N2SmInformation") "the Handover Required Transfer of each PDU session",
    need "n2NotifyUri" (one "Uri") "where N2 information is notified", cond "ueRadioCapability" (one "N2InfoContent") "the radio capability of the UE" [[isAvailable "ueRadioCapability", notSo racsSpares]],
    cond "ueRadioCapabilityForPaging" (one "N2InfoContent") "the radio capability of the UE for paging" [[isAvailable "ueRadioCapabilityForPaging", notSo racsSpares]],
    held "ngapCause" (one "NgApCause") "the NGAP cause received from the RAN", cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "servingNetwork" (one "PlmnIdNid") "the network that serves the UE now" [["a source AMF of this release sends it"]],
    held "xrDeviceWith2Rx" (one "XrDeviceWith2Rx") "that the UE is an XR device with two receive antennas"], []⟩,
  ⟨"UeContextCreatedData", "6.1.6.2.42", [
    need "ueContext" (one "UeContext") "the context of the UE", need "targetToSourceData" (one "N2InfoContent") "the Target to Source Transparent Container",
    need "pduSessionList" (many "N2SmInformation") "the Handover Command Transfer of each PDU session",
    cond "pcfReselectedInd" .onlyTrue "that the target AMF selected another PCF" [["the target AMF selects another PCF than the one of the UE context"]],
    cond "failedSessionList" (many "N2SmInformation") "the PDU sessions that could not be handed over, each with its Handover Preparation Unsuccessful Transfer" [["a PDU session could not be handed over, or the target AMF does not accept it"]],
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    cond "analyticsNotUsedList" (many "Uri") "the analytics subscriptions that the target AMF does not take over" [["the target AMF does not take over some analytics subscriptions"]]], []⟩,
  ⟨"UeContextCreateError", "6.1.6.2.43", [
    need "error" (one "ProblemDetails") "what went wrong", held "ngapCause" (one "NgApCause") "the NGAP cause received from the RAN",
    cond "targetToSourceFailureData" (one "N2InfoContent") "the Target to Source Failure Transparent Container" [[feature "NPN", "the target NG-RAN sent a Target to Source Failure Transparent Container"]]], []⟩,
  ⟨"NgRanTargetId", "6.1.6.2.44", [
    need "ranNodeId" (one "GlobalRanNodeId") "the target RAN node", need "tai" (one "Tai") "the tracking area selected"], []⟩,
  ⟨"UeContextRelocateData", "6.1.6.2.61", [
    need "ueContext" (one "UeContext") "the context of the UE", need "targetId" (one "NgRanTargetId") "the target of the handover in the RAN",
    need "sourceToTargetData" (one "N2InfoContent") "the Source to Target Transparent Container", need "forwardRelocationRequest" (one "RefToBinaryData") "the binary part with the Forward Relocation Request",
    cond "pduSessionList" (many "N2SmInformation") "the PDU Session Resource Setup Request Transfer of each PDU session" [["an SMF sent a PDU Session Resource Setup Request Transfer"]],
    held "ueRadioCapability" (one "N2InfoContent") "the radio capability of the UE", held "ngapCause" (one "NgApCause") "the NGAP cause for the S1AP cause of the source E-UTRAN",
    cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]],
    held "xrDeviceWith2Rx" (one "XrDeviceWith2Rx") "that the UE is an XR device with two receive antennas"], []⟩,
  ⟨"UeContextRelocatedData", "6.1.6.2.62", [
    need "ueContext" (one "UeContext") "the context of the UE"], []⟩,
  ⟨"UeContextCancelRelocateData", "6.1.6.2.67", [
    cond "supi" (one "Supi") "the SUPI that is not authenticated" [[emergencyUnauthenticated]], need "relocationCancelRequest" (one "RefToBinaryData") "the binary part with the Relocation Cancel Request"], []⟩,
  ⟨"UeRegStatusUpdateReqData", "6.1.6.2.39", [
    need "transferStatus" (one "UeContextTransferStatus") "whether the transfer of the UE context was completed",
    cond "toReleaseSessionList" (many "PduSessionId") "the PDU sessions whose slices are no longer available" [[slicesAreLost]],
    cond "pcfReselectedInd" .onlyTrue "that the target AMF selected another PCF" [["the target AMF selects another PCF than the one of the UE context"]],
    cond "smfChangeInfoList" (many "SmfChangeInfo") "what became of the I-SMF or V-SMF of the PDU sessions" [[feature "DTSSA", smfChanges]],
    cond "analyticsNotUsedList" (many "Uri") "the analytics subscriptions that the target AMF does not take over" [["the target AMF does not take over some analytics subscriptions"]],
    cond "toReleaseSessionInfo" (many "ReleaseSessionInfo") "the PDU sessions to release, each group with its cause" [[sessionsAreLost]]], []⟩,
  ⟨"UeRegStatusUpdateRspData", "6.1.6.2.52", [
    need "regStatusTransferComplete" .flagValue "whether the source AMF completed the update of the status"], []⟩,
  ⟨"SmfChangeInfo", "6.1.6.2.56", [
    need "pduSessionIdList" (many "PduSessionId") "the PDU sessions concerned", need "smfChangeInd" (one "SmfChangeIndication") "what became of the I-SMF or V-SMF"], []⟩,
  ⟨"ReleaseSessionInfo", "6.1.6.2.77", [
    need "releaseSessionList" (many "PduSessionId") "the PDU sessions to release", need "releaseCause" (one "ReleaseCause") "why the PDU sessions are released"], []⟩]

end FiveG.Amf
