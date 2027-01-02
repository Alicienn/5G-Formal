import FiveG.Smf.Enumerations
import FiveG.Smf.ContextTypes
import FiveG.Smf.SessionTypes
import FiveG.Smf.FlowTypes
import FiveG.Smf.TransferredTypes

/-! The book of the data types of the PDU session service of the SMF, with what stands beside the tables of the attributes: what the attributes of an object ask of each other, and what the values of the flags, of other attributes and of absent ones mean (29.502 6.1.6). -/
namespace FiveG.Smf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook PolicyBond PolicyMeaning rowsIn meaningsIn has notSo gives)

/-- The errors that put two types together: Problem Details with what this service adds to them, and the same with the time for which the UE cannot be reached. -/
def combinedErrorTypes : List CommonType := [
  ⟨"ExtProblemDetails", "6.1.6.2.63", rowsIn genericTypes "ProblemDetails" ++ rowsIn contextMessageTypes "ProblemDetailsAddInfo", []⟩,
  ⟨"TransferMtDataError", "6.1.6.2.52", rowsIn genericTypes "ProblemDetails" ++ rowsIn contextMessageTypes "ProblemDetailsAddInfo" ++ rowsIn sessionMessageTypes "TransferMtDataAddInfo", []⟩]
def contextObjects : List CommonType := contextMessageTypes ++ combinedErrorTypes
def sessionObjects : List CommonType := contextObjects ++ sessionMessageTypes ++ flowItemTypes ++ smfContextTypes
def sessionBook : TypeBook := { simple := sessionSimpleTypes ++ sessionTypesFromElsewhere.map fun (t, _, f) => (t, f), enumerations := sessionEnumerations, objects := sessionObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : sessionBook.mentioned.all (fun t => sessionBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : sessionBook.names.eraseDups.length = sessionBook.names.length := by decide +kernel
/-- No type of this book has the name of a common one. -/
example : sessionBook.names.all (fun t => !typeNames.contains t) = true := by decide +kernel

/-- What the descriptions and the notes under the tables ask of the attributes of one object: a tunnel has an address of one version at least, an address is of one kind only, a marking or monitoring is asked for in one place only, and so on. -/
def sessionBonds : List PolicyBond := [
  ⟨"TunnelInfo", [], .someOf ["ipv4Addr", "ipv6Addr"]⟩, ⟨"IndirectDataForwardingTunnelInfo", [], .someOf ["ipv4Addr", "ipv6Addr"]⟩, ⟨"IndirectDataForwardingTunnelInfo", [], .neverBoth "drbId" "additionalTnlNb"⟩,
  ⟨"CnAssistedRanPara", [], .someOf ["stationaryIndication", "communicationDurationTime", "periodicTime", "scheduledCommunicationTime", "scheduledCommunicationType", "trafficProfile", "batteryIndication"]⟩,
  ⟨"CnAssistedRanPara", [], .onlyWith "scheduledCommunicationType" ["scheduledCommunicationTime"]⟩, ⟨"IpAddress", [], .oneOnly ["ipv4Addr", "ipv6Addr", "ipv6Prefix"]⟩,
  ⟨"EasInfoToRefresh", [], .someOf ["ipv4AddressRanges", "ipv6AddressRanges", "fqdnList"]⟩, ⟨"EcnMarkingCongestionInfoReq", [], .oneOnly ["ecnMarkingRanReq", "ecnMarkingUpfReq", "congestionInfoReq"]⟩,
  ⟨"QosFlowProfile", [], .neverBoth "nonDynamic5Qi" "dynamic5Qi"⟩, ⟨"QosFlowItem", [], .neverBoth "currentQosProfileIndex" "nullQoSProfileIndex"⟩, ⟨"QosFlowNotifyItem", [], .neverBoth "currentQosProfileIndex" "nullQoSProfileIndex"⟩,
  ⟨"SmContextCreateData", [], .onlyWith "hNwPubKeyId" ["routingIndicator"]⟩, ⟨"PduSessionCreateData", [], .onlyWith "hNwPubKeyId" ["routingIndicator"]⟩, ⟨"SmContext", [], .onlyWith "hNwPubKeyId" ["routingIndicator"]⟩,
  ⟨"SmContextStatusNotification", [statusIs "TRANSFERRED"], .someOf ["newSmfId", "newSmfSetId"]⟩,
  ⟨"SmContextCreateData", [], .onlyWith "altSnssai" ["sNssai"]⟩, ⟨"SmContextCreateData", [], .onlyWith "altHplmnSnssai" ["hplmnSnssai"]⟩, ⟨"PduSessionCreateData", [], .onlyWith "altSnssai" ["sNssai"]⟩]

/-! ## The values of the flags -/

/-- A flag that some types share: what true and false mean, and whether an absent flag means false.
From: 29.502 6.1.6.2
Differs: FiveG.Amf.AmfFlag, which belongs to one type -/
structure SharedFlag where
  types : List String
  field : String
  whenTrue : String
  whenFalse : String
  byDefault : Bool := true
/-- The flags on the UE, on the access and on the kind of the PDU session. -/
def requestFlags : List SharedFlag := [
  ⟨["SmContextCreateData", "PduSessionCreateData"], "unauthenticatedSupi", "the SUPI is not authenticated", "the SUPI is authenticated", true⟩,
  ⟨["SmContextCreateData"], "roamingUeInd", "the UE roams", "the UE does not roam", false⟩,
  ⟨["SmContextCreateData"], "perLadnDnnSnssaiInd", "the service area of the LADN is set per DNN and slice", "the service area of the LADN is not set per DNN and slice", true⟩,
  ⟨["SmContextCreateData"], "indirectForwardingFlag", "indirect data forwarding is applicable", "indirect data forwarding is not applicable", false⟩,
  ⟨["SmContextCreateData"], "directForwardingFlag", "direct data forwarding is applicable", "direct data forwarding is not applicable", false⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData"], "cpCiotEnabled", "the Control Plane CIoT 5GS Optimisation is enabled", "the Control Plane CIoT 5GS Optimisation is not enabled", true⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData"], "cpOnlyInd", "the PDU session uses nothing but the Control Plane CIoT 5GS Optimisation", "the PDU session is not limited to the Control Plane CIoT 5GS Optimisation", true⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData"], "invokeNef", "the data go through the NEF", "the data do not go through the NEF", true⟩,
  ⟨["SmContextCreateData", "SmContextUpdateData", "PduSessionCreateData", "HsmfUpdateData"], "maRequestInd", "a multi-access PDU session is asked for", "no multi-access PDU session is asked for", true⟩,
  ⟨["SmContextCreateData", "SmContextUpdateData", "PduSessionCreateData", "HsmfUpdateData"], "maNwUpgradeInd", "the PDU session may become a multi-access one", "the PDU session may not become a multi-access one", true⟩,
  ⟨["SmContextCreateData"], "n3gPathSwitchSupportInd", "the switch of the non-3GPP path is supported", "the switch of the non-3GPP path is not supported", true⟩,
  ⟨["SmContextCreateData"], "extendedNasSmTimerInd", "the UE has the extended NAS SM timers", "the UE has the normal NAS SM timers", true⟩,
  ⟨["SmContextUpdateData"], "extendedNasSmTimerInd", "the UE has the extended NAS SM timers", "the UE has the normal NAS SM timers", false⟩,
  ⟨["SmContextCreateData", "SmContextRetrievedData"], "dlDataWaitingInd", "downlink data wait for the UE", "no downlink data wait for the UE", true⟩,
  ⟨["SmContextCreateData"], "smfTransferInd", "the SMF context is transferred", "the SMF context is not transferred", true⟩,
  ⟨["SmContextCreateData"], "ranUnchangedInd", "the NG-RAN stays the same", "the NG-RAN changes", false⟩,
  ⟨["SmContextRetrieveData"], "ranUnchangedInd", "the NG-RAN stays the same, and its tunnel is wanted", "the NG-RAN changes, and its tunnel is not wanted", true⟩,
  ⟨["SmContextCreateData"], "samePcfSelectionInd", "the SMF has to select the same PCF", "the SMF need not select the same PCF", true⟩,
  ⟨["SmContextCreateData"], "onboardingInd", "the UE is registered for onboarding in an SNPN", "the UE is not registered for onboarding in an SNPN", true⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData"], "smPolicyNotifyInd", "the PCF for the UE is told when the SM policy association begins and ends", "the PCF for the UE need not be told when the SM policy association begins and ends", true⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData", "MmeCapabilities"], "upipSupported", "the integrity protection of the user plane with EPS is supported", "the integrity protection of the user plane with EPS is not supported", true⟩,
  ⟨["SmContextCreateData", "PduSessionCreateData"], "disasterRoamingInd", "the UE is registered for disaster roaming", "the UE is not registered for disaster roaming", true⟩,
  ⟨["SmContextCreateData", "SmContext"], "anchorSmfOauth2Required", "the anchor SMF requires OAuth 2.0", "the anchor SMF does not require OAuth 2.0", false⟩,
  ⟨["SmContextCreateData"], "smContextSmfOauth2Required", "the SMF with the SM context requires OAuth 2.0", "the SMF with the SM context does not require OAuth 2.0", false⟩,
  ⟨["SmContextCreateData"], "hrsboAllowedInd", "session breakout is allowed for the home-routed PDU session", "session breakout is not allowed for the home-routed PDU session", true⟩,
  ⟨["SmContextUpdateData"], "sliceAreaRestrictInd", "the slice of the PDU session is from now on restricted to an area", "the slice of the PDU session is not restricted to an area any more", false⟩,
  ⟨["SmContextUpdateData", "LocalOffloadingMgtInfoFromIsmf"], "localOffloadingMgtAllowedInd", "the I-SMF may manage local offloading", "the I-SMF may not manage local offloading", false⟩,
  ⟨["SmContext", "LocalOffloadingMgtInfoToIsmf"], "localOffloadingMgtAllowedInd", "the SMF allows the I-SMF to manage local offloading", "the SMF does not allow the I-SMF to manage local offloading", false⟩,
  ⟨["PduSessionCreateData"], "pduSetSupportInd", "the access network handles PDU sets as such", "the access network does not handle PDU sets as such", true⟩,
  ⟨["HsmfUpdateData", "VsmfUpdatedData"], "pduSetSupportInd", "the access network handles PDU sets as such", "the access network does not handle PDU sets as such", false⟩,
  ⟨["PduSessionCreateData", "HsmfUpdateData"], "hoPreparationIndication", "a handover is being prepared, and the downlink is not switched yet", "no handover is being prepared, and the downlink is switched", false⟩,
  ⟨["PduSessionCreateData", "HsmfUpdateData"], "alwaysOnRequested", "an always-on PDU session is asked for", "no always-on PDU session is asked for", true⟩]
/-- The flags on what is to be done with the PDU session, and on what was done. -/
def actionFlags : List SharedFlag := [
  ⟨["SmContextUpdateData"], "toBeSwitched", "the PDU session is to be switched", "the PDU session is not to be switched", true⟩,
  ⟨["SmContextUpdateData"], "dataForwarding", "data forwarding tunnels have to be set up, direct or indirect ones", "no data forwarding tunnels have to be set up", true⟩,
  ⟨["SmContextUpdateData"], "release", "the PDU session has to be released", "the PDU session need not be released", true⟩,
  ⟨["SmContextUpdateData", "HsmfUpdateData"], "anTypeCanBeChanged", "the access type of the PDU session can change", "the access type of the PDU session cannot change", true⟩,
  ⟨["SmContextUpdateData"], "skipN2PduSessionResRelInd", "the N2 message for the release of the resources is left out", "the N2 message for the release of the resources is sent", true⟩,
  ⟨["SmContextUpdatedData", "PduSessionCreatedData", "VsmfUpdateData"], "maAcceptedInd", "the PDU session is a multi-access one", "the PDU session has a single access", true⟩,
  ⟨["SmContextReleaseData"], "vsmfReleaseOnly", "the SM context and the PDU session are released in the V-SMF only", "the SM context and the PDU session are released in the V-SMF and in the H-SMF", true⟩,
  ⟨["SmContextReleaseData"], "ismfReleaseOnly", "only the SM context in the I-SMF is released", "the SM context and the PDU session are released in the I-SMF and in the SMF", true⟩,
  ⟨["SmContextRetrieveData"], "hrsboSupportInd", "session breakout of home-routed PDU sessions is supported", "session breakout of home-routed PDU sessions is not supported", true⟩,
  ⟨["SmContextRetrieveData"], "ismfLomSupportInd", "the management of local offloading by the I-SMF is supported", "the management of local offloading by the I-SMF is not supported", true⟩,
  ⟨["SmContextStatusNotification"], "ddnFailureStatus", "a downlink data notification failed", "no downlink data notification failed", true⟩,
  ⟨["StatusInfo"], "remoteError", "the cause comes from the anchor SMF", "the cause comes from the sender", false⟩, ⟨["ProblemDetailsAddInfo", "ExtProblemDetails", "TransferMtDataError"], "remoteError", "the error comes from the remote entity", "the error comes from the sender", false⟩,
  ⟨["ExemptionInd"], "dnnCongestion", "the message was exempted from the congestion control by DNN", "the message was not exempted from the congestion control by DNN", true⟩,
  ⟨["ExemptionInd"], "snssaiOnlyCongestion", "the message was exempted from the congestion control by slice", "the message was not exempted from the congestion control by slice", true⟩,
  ⟨["ExemptionInd"], "snssaiDnnCongestion", "the message was exempted from the congestion control by slice and DNN", "the message was not exempted from the congestion control by slice and DNN", true⟩,
  ⟨["DdnFailureSubs"], "ddnFailureSubsInd", "failures of downlink data notifications are subscribed to", "failures of downlink data notifications are not subscribed to", true⟩,
  ⟨["HsmfUpdateData"], "pauseCharging", "charging pauses from now on", "charging does not pause any more", false⟩, ⟨["VsmfUpdateData"], "n9DataForwardingInd", "N9 forwarding tunnels have to be set up between branching points", "no N9 forwarding tunnels have to be set up between branching points", true⟩,
  ⟨["VsmfUpdatedData"], "modifiedEbiListNotDelivered", "the new priorities did not reach the AMF", "the new priorities reached the AMF", false⟩, ⟨["RetrieveData"], "smallDataRateStatusReq", "the status of the small data rate control is asked for", "the status of the small data rate control is not asked for", true⟩]
/-- The flags on what the network supports, grants or keeps for the PDU session. -/
def grantFlags : List SharedFlag := [
  ⟨["MmeCapabilities"], "nonIpSupported", "the MME supports the non-IP PDN type", "the MME does not support the non-IP PDN type", true⟩, ⟨["MmeCapabilities"], "ethernetSupported", "the MME supports the Ethernet PDN type", "the MME does not support the Ethernet PDN type", true⟩,
  ⟨["PduSessionCreatedData", "SmContext"], "enablePauseCharging", "charging may be paused", "charging may not be paused", true⟩, ⟨["PduSessionCreatedData", "VsmfUpdateData", "SmContext"], "alwaysOnGranted", "the PDU session is an always-on one", "the PDU session is not an always-on one", true⟩,
  ⟨["PduSessionCreatedData", "HsmfUpdatedData"], "ipv6MultiHomingInd", "IPv6 multi-homing is permitted", "IPv6 multi-homing is not permitted", true⟩, ⟨["PduSessionCreatedData", "SmContext"], "nefExtBufSupportInd", "the NEF supports extended buffering", "the NEF does not support extended buffering", true⟩,
  ⟨["PduSessionCreatedData"], "smallDataRateControlEnabled", "small data rate control applies", "small data rate control does not apply", true⟩, ⟨["VsmfUpdateData"], "smallDataRateControlEnabled", "small data rate control applies", "small data rate control does not apply", false⟩,
  ⟨["QosMonitoringInfo"], "qosMonitoringInd", "the delay is accumulated end to end in the uplink packets", "the delay is monitored in another way than end to end in the uplink packets", true⟩,
  ⟨["AnchorSmfFeatures"], "psetrSupportInd", "the anchor SMF supports PSETR", "the anchor SMF does not support PSETR", false⟩, ⟨["QosFlowSetupItem"], "defaultQosRuleInd", "the QoS flow has the default QoS rule", "the QoS flow does not have the default QoS rule", false⟩,
  ⟨["SmContext"], "forwardingInd", "a tunnel is needed for the buffered downlink data", "no tunnel is needed for the buffered downlink data", true⟩, ⟨["SmContext"], "dlsetSupportInd", "the anchor SMF supports DLSET", "the anchor SMF does not support DLSET", false⟩,
  ⟨["SmContext", "HrsboInfoFromHplmn"], "hrsboAuthResult", "session breakout is authorized", "session breakout is not authorized", false⟩,
  ⟨["DnaiInformation"], "noDnaiChangeInd", "the DNAI has to stay", "the DNAI may change", false⟩, ⟨["DnaiInformation"], "noLocalPsaChangeInd", "the local anchor UPF has to stay", "the local anchor UPF may change", false⟩,
  ⟨["NotificationInfo"], "upBufferInd", "the uplink has to be buffered", "the uplink need not be buffered", true⟩, ⟨["HrsboInfoFromVplmn"], "easIpReplSupportInd", "the V-SMF supports the replacement of the address of the edge server", "the V-SMF does not support the replacement of the address of the edge server", true⟩]
/-- The flags that can only be true, and what they mean. -/
def trueFlags : List (List String × String × String) := [
  (["SmContextCreateData"], "estabRejectionInd", "the establishment has to be rejected"), (["SmContextCreateData"], "sliceAreaRestrictInd", "the slice of the PDU session is restricted to an area"),
  (["SmContextCreateData", "PduSessionCreateData"], "pgwChangeInd", "the PDN connection is restored at another PGW-C+SMF"), (["SmContextCreateData"], "localOffloadingMgtAllowedInd", "the I-SMF may manage local offloading"),
  (["SmContextCreateData", "SmContext"], "priorityUserInd", "the subscriber is a priority user"), (["SmContextUpdateData"], "n3gPathSwitchExecutionInd", "a second non-3GPP path is added for a switch"),
  (["SmContextUpdateData", "HsmfUpdateData"], "smPolicyNotifyInd", "the PCF for the UE is told when the SM policy association begins and ends"), (["SmContextUpdateData"], "cnBasedMt", "the core network handles the downlink data of an inactive UE with eDRX"),
  (["SmContextUpdateData", "HsmfUpdateData"], "nsReplTerminInd", "the replacement of the slice ends"), (["SmContextUpdateData", "HsmfUpdateData"], "amfResynchedInd", "the AMF synchronised the data of the UE again"),
  (["HsmfUpdateData"], "disasterRoamingInd", "the UE is registered for disaster roaming"), (["VsmfUpdateData"], "pduSessionRetainInd", "the PDU session is kept for the other slice of the home network"),
  (["VsmfUpdateData"], "netLocInfoReqInd", "the location and the time zone of the UE are asked for"), (["QosFlowSetupItem", "QosFlowAddModifyRequestItem"], "transpLevelMarkInd", "transport level marking applies to the QoS flow"),
  (["QosFlowProfile"], "dlPduSetMarkSupInd", "PDU sets are handled in the downlink without parameters"), (["QosFlowProfile"], "noQosMonPdWoN3DlTeid", "the SMF is told when the resources in the NG-RAN are set up or released"),
  (["HrsboInfoFromVplmn"], "hrsboAuthReqInd", "the permission of session breakout is asked for"), (["HrsboInfoFromVplmn", "LocalOffloadingMgtInfoFromIsmf"], "easRediscoveryInd", "a new discovery of the edge server is asked for"),
  (["SmContextUpdateData"], "failedToBeSwitched", "the PDU session was not set up in the target RAN"), (["QosFlowItem", "QosFlowNotifyItem"], "nullQoSProfileIndex", "not even the lowest alternative QoS profile is fulfilled"),
  (["PduSessionCreatedData", "SmContext"], "nspuSupportInd", "the pause of charging can be told in the user plane"), (["SmContext"], "n9fscSupportInd", "the SMF supports N9FSC")]
/-- The meanings of the flags, those of an absent flag included. -/
def sharedFlagMeanings (l : List SharedFlag) : List PolicyMeaning := l.flatMap fun f => f.types.flatMap fun t =>
  [⟨t, f.field, "true", f.whenTrue, false⟩, ⟨t, f.field, "false", f.whenFalse, false⟩] ++ if f.byDefault then [⟨t, f.field, "", f.whenFalse, false⟩] else []
def trueFlagMeanings : List PolicyMeaning := trueFlags.flatMap fun (l, f, s) => l.map fun t => ⟨t, f, "true", s, false⟩
def sessionFlags : List SharedFlag := requestFlags ++ actionFlags ++ grantFlags
/-- Each flag is a flag in the table of its types. -/
example : sessionFlags.all (fun f => f.types.all fun t => (rowsIn sessionObjects t).any fun r => r.name == f.field && r.form matches .flagValue) = true := by decide +kernel
example : trueFlags.all (fun (l, f, _) => l.all fun t => (rowsIn sessionObjects t).any fun r => r.name == f) = true := by decide +kernel

/-! ## Other values, and absent attributes -/

/-- What an empty string, an empty array, or an absent attribute means, where a description says it. An absent uplink recommendation means no support only while the QoS flow is being created. -/
def otherMeanings : List PolicyMeaning := [
  ⟨"SmContextCreateData", "nrfOauth2Required", "", "nothing is said on OAuth 2.0 at the NRF", false⟩, ⟨"SmContextCreateData", "anchorSmfOauth2Required", "", "nothing is said on OAuth 2.0 at the anchor SMF", false⟩,
  ⟨"SmContextCreateData", "smContextSmfOauth2Required", "", "nothing is said on OAuth 2.0 at the SMF with the SM context", false⟩, ⟨"SmContext", "anchorSmfOauth2Required", "", "nothing is said on OAuth 2.0 at the anchor SMF", false⟩,
  ⟨"PduSessionCreatedData", "hrsboInfo", "", "session breakout is not allowed for the home-routed PDU session", false⟩, ⟨"VsmfUpdateData", "dnaiList", "", "the DNAIs of interest are the ones told before", false⟩,
  ⟨"VsmfUpdateData", "dnaiList", "[]", "no DNAI is of interest for the PDU session any more", false⟩, ⟨"VsmfUpdatedData", "modifiedEbiListNotDelivered", "", "it is not known whether the new priorities reached the AMF", false⟩,
  ⟨"GbrQosFlowInformation", "alternativeQosProfileList", "[]", "all alternative QoS profiles of the QoS flow are deleted", false⟩, ⟨"N4Information", "n4DnaiInfo", "", "the N4 information is about a branching point or uplink classifier", false⟩,
  ⟨"QosFlowProfile", "ulBitrateAdaptInd", "true", "the recommendation of the uplink bit rate is supported", false⟩, ⟨"QosFlowProfile", "ulBitrateAdaptInd", "false", "the recommendation of the uplink bit rate is not supported", false⟩,
  ⟨"QosFlowProfile", "ulBitrateAdaptInd", "", "the recommendation of the uplink bit rate is not supported", true⟩,
  ⟨"LocalOffloadingMgtInfoFromIsmf", "storedOffloadIds", "", "the I-SMF has no offload identifiers", false⟩, ⟨"HrsboInfoFromVplmn", "storedOffloadIds", "", "the V-SMF has no offload identifiers of the home network", false⟩,
  ⟨"HrsboInfoFromHplmn", "vplmnOffloadingInfoList", "[]", "all offloading policies of the PDU session are removed", false⟩, ⟨"LocalOffloadingMgtInfoToIsmf", "localOffloadingInfoList", "[]", "all offloading policies of the PDU session are removed", false⟩]
def sessionMeanings : List PolicyMeaning := meaningsIn sessionEnumerations ++ sharedFlagMeanings sessionFlags ++ trueFlagMeanings ++ otherMeanings
example : otherMeanings.all (fun m => (rowsIn sessionObjects m.type).any (·.name == m.field)) = true := by decide +kernel

/-- What an absent attribute does not say, although one could think so: the type, the attribute, and the wrong conclusion. -/
def notConcluded : List (String × String × String) := [
  ("SmContextCreateData", "anchorSmfFeatures", "the anchor SMF supports no feature"), ("SmContextCreateData", "additionalAnchorSmfFeatures", "the other anchor SMFs support no feature"),
  ("QosFlowSetupItem", "defaultQosRuleInd", "the QoS flow does not have the default QoS rule")]

end FiveG.Smf
