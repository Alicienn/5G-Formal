import FiveG.Smf.Conditions

/-! The structured data types of the PDU session service of the SMF: the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge (29.502 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality; the bounds and the patterns are those of the OpenAPI file, and so are the flags that may only be true. The circumstances are written with the words of `FiveG/Smf/Conditions.lean`; an attribute that is called for and has a feature in the column on applicability has it among the circumstances. -/
namespace FiveG.Smf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives feature notSo)
open FiveG.Amf (homeRouted nonRoaming)

/-- The types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge. -/
def smfContextTypes : List CommonType := [
  ⟨"SmContext", "6.1.6.2.39", [
    need "pduSessionId" (one "PduSessionId") "the PDU session", need "dnn" (one "Dnn") "the DNN asked for", cond "selectedDnn" (one "Dnn") "the DNN selected in place of the one asked for" [[otherDnn]],
    need "sNssai" (one "Snssai") "the slice in the serving network",
    cond "altSnssai" (one "Snssai") "the slice that replaces the one of the serving network" [[feature "NSRP", "the slice of the serving network was replaced"]],
    cond "hplmnSnssai" (one "Snssai") "the slice in the home network" [[homeRouted], [nonRoaming, fromAmf "hplmnSnssai"]],
    cond "altHplmnSnssai" (one "Snssai") "the slice that replaces the one of the home network" [[feature "NSRP", "the slice of the home network was replaced"]],
    need "pduSessionType" (one "PduSessionType") "the type of the PDU session", held "gpsi" (one "Gpsi") "the GPSI of the user", cond "hSmfUri" (one "Uri") "the service of the H-SMF" [[homeRouted]],
    cond "smfUri" (one "Uri") "the service of the SMF" [[withIsmf]], cond "pduSessionRef" (one "Uri") "the PDU session in the anchor SMF" [[homeRouted], [withIsmf]],
    held "interPlmnApiRoot" (one "Uri") "the root of the PDU session for requests between networks", held "intraPlmnApiRoot" (one "Uri") "the root of the PDU session for requests within the network",
    free "pcfId" (one "NfInstanceId") "the PCF that the AMF selected", offer "pcfGroupId" (one "NfGroupId") "the PCF group that serves the UE" [[nonRoaming], [homeRouted]],
    offer "pcfSetId" (one "NfSetId") "the set of the PCF that the AMF selected" [[has "pcfId"]], held "selMode" (one "DnnSelectionMode") "how the DNN stands to the subscription",
    free "udmGroupId" (one "NfGroupId") "the UDM group that serves the UE", free "routingIndicator" words "the routing indicator of the UE",
    free "hNwPubKeyId" (.whole none none) "the identifier of the public key of the home network", need "sessionAmbr" (one "Ambr") "the session AMBR granted",
    need "qosFlowsList" (many "QosFlowSetupItem") "the QoS flows of the PDU session", cond "hSmfInstanceId" (one "NfInstanceId") "the H-SMF" [[homeRouted]], cond "smfInstanceId" (one "NfInstanceId") "the SMF" [[withIsmf]],
    held "pduSessionSmfSetId" (one "NfSetId") "the set of the anchor SMF", held "pduSessionSmfServiceSetId" (one "NfServiceSetId") "the service set of the anchor SMF",
    held "pduSessionSmfBinding" (one "SbiBindingLevel") "how far the PDU session is bound at the anchor SMF",
    cond "enablePauseCharging" .flagValue "whether charging may be paused" [[homeRouted, isAvailable "enablePauseCharging"]],
    cond "ueIpv4Address" (one "Ipv4Addr") "the IPv4 address of the UE" [["the UE has an IPv4 address in the PDU session"]],
    cond "ueIpv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix of the UE" [["the UE has an IPv6 prefix in the PDU session"]], cond "epsPdnCnxInfo" (one "EpsPdnCnxInfo") "the PDN connection for a move to EPS" [[mayMoveToEps]],
    cond "epsBearerInfo" (many "EpsBearerInfo") "the EPS bearers for a move to EPS" [[mayMoveToEps]],
    cond "maxIntegrityProtectedDataRate" (one "MaxIntegrityProtectedDataRate") "the uplink rate with integrity protection" [[has "upSecurity", integrityWanted]],
    offer "maxIntegrityProtectedDataRateDl" (one "MaxIntegrityProtectedDataRate") "the downlink rate with integrity protection" [[has "upSecurity", integrityWanted]],
    held "alwaysOnGranted" .flagValue "whether the PDU session is an always-on one", free "upSecurity" (one "UpSecurity") "the security policy of the user plane",
    offer "hSmfServiceInstanceId" words "the service instance of the H-SMF" [[homeRouted]], offer "smfServiceInstanceId" words "the service instance of the SMF" [[withIsmf]],
    offer "recoveryTime" (one "DateTime") "when the service instance was started" [[isAvailable "recoveryTime"]],
    cond "forwardingInd" .flagValue "whether a tunnel is needed for buffered downlink data" [["downlink data are buffered at the I-UPF"]], held "psaTunnelInfo" (one "TunnelInfo") "the N9 tunnel of the anchor UPF",
    cond "chargingId" (.such isPlainCharging) "the charging identifier of the PDU session" [[homeRouted, vsmfInserted], [homeRouted, vsmfChanged], [homeRouted, vsmfRemoved]],
    cond "smfChargingId" (one "SmfChargingId") "the charging identifier of the PDU session as a string" [[feature "SCID", homeRouted, vsmfInserted, isAvailable "smfChargingId"], [feature "SCID", homeRouted, vsmfChanged, isAvailable "smfChargingId"], [feature "SCID", homeRouted, vsmfRemoved, isAvailable "smfChargingId"]],
    cond "chargingInfo" (one "ChargingInformation") "the addresses of the V-CHF" [[homeRouted, isAvailable "chargingInfo", notSo betweenPlmns]],
    cond "roamingChargingProfile" (one "RoamingChargingProfile") "the charging profile that the home network selected" [[homeRouted, isAvailable "roamingChargingProfile", notSo betweenPlmns]],
    cond "nefExtBufSupportInd" .flagValue "whether the NEF supports extended buffering" [["the NEF said that it supports extended buffering"]],
    cond "ipv6Index" (one "IpIndex") "the IPv6 index of the PCF" [[ismfChanged, "the old I-SMF had received an IPv6 index"]], free "dnAaaAddress" (one "IpAddress") "the address of the DN-AAA server",
    cond "redundantPduSessionInfo" (one "RedundantPduSessionInformation") "the RSN and the pair of the PDU session" [[withIsmf, "the RSN and the pair of the PDU session were received before"]],
    cond "ranTunnelInfo" (one "QosFlowTunnel") "the tunnel of the NG-RAN with its QoS flows" [[ranTunnelAsked]],
    cond "addRanTunnelInfo" (many "QosFlowTunnel") "the other tunnels of the NG-RAN for a split PDU session" [[ranTunnelAsked]],
    cond "redRanTunnelInfo" (one "QosFlowTunnel") "the tunnel of the NG-RAN for redundant QoS flows" [[ranTunnelAsked]],
    cond "addRedRanTunnelInfo" (many "QosFlowTunnel") "the other tunnels for redundant QoS flows of a split PDU session" [[ranTunnelAsked]],
    cond "nspuSupportInd" .flagValue "that the pause of charging can be told in the user plane" [[saysTrue "enablePauseCharging", "the SMF and its UPF support the notification of the pause of charging in the user plane"]],
    held "smfBindingInfo" words "the binding indication of the PDU session", free "satelliteBackhaulCat" (one "SatelliteBackhaulCategory") "the kind of satellite backhaul told last to the anchor SMF",
    held "sscMode" (.such isSscMode) "the SSC mode", cond "dlsetSupportInd" .flagValue "whether the anchor SMF supports DLSET" [["the anchor SMF supports DLSET"]],
    cond "n9fscSupportInd" .flagValue "that the SMF supports N9FSC" [["the SMF supports N9FSC"]], offer "anchorSmfOauth2Required" .flagValue "whether the anchor SMF requires OAuth 2.0" [[samePlmnSmfs]],
    free "fullDnaiList" (many "Dnai") "all DNAIs of interest but those of the anchor SMF",
    cond "hrsboAuthResult" .flagValue "whether session breakout is permitted" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo]],
    cond "hDnsAddr" (one "IpAddress") "the DNS server of the home network" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "hDnsAddr"]],
    cond "hPlmnAddr" (one "IpAddress") "the address of the home network for DNS queries" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "hPlmnAddr"]],
    cond "vplmnOffloadingInfoList" (many "VplmnOffloadingInfo") "the offloading policies that the new V-SMF does not know" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "vplmnOffloadingInfoList"]],
    cond "vplmnDlAmbr" (one "VplmnDlAmbr") "the downlink AMBR for offloading" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "vplmnDlAmbr"]],
    cond "offloadIds" (many "OffloadIdentifier") "the offload identifiers that the new SMF already knows" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "offloadIds", idsAmongStored], [feature "ISMF-LOM", withIsmf, ismfChanged, lomAllowed, newIsmfHasLom, isAvailable "offloadIds"]],
    cond "easInfoToRefresh" (one "EasInfoToRefresh") "the EAS information to refresh" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "easInfoToRefresh"], [feature "ISMF-LOM", withIsmf, ismfChanged, lomAllowed, newIsmfHasLom, isAvailable "easInfoToRefresh"]],
    cond "targetDnai" (one "Dnai") "the DNAI that the H-SMF sent" [[feature "HR-SBO", homeRouted, "the H-SMF sent a target DNAI for a new discovery of the edge server"]],
    cond "trafficInfluInfo" (one "TrafficInfluenceInfo") "the influence of the AF on the traffic" [[feature "HR-SBO", homeRouted, vsmfChanged, notSo betweenPlmns, sboAuthorized, newVsmfHasSbo, isAvailable "trafficInfluInfo"], [feature "ISMF-LOM", withIsmf, ismfChanged, lomAllowed, newIsmfHasLom, isAvailable "trafficInfluInfo"]],
    { name := "pendingUpdateInfoList", form := many "PendingUpdateInfo", says := "the changes that need not be told at once", optional := true, wanted := [["the anchor SMF had sent the changes that need not be told at once"]] },
    cond "localOffloadingMgtAllowedInd" .flagValue "whether the SMF allowed the management of local offloading" [[feature "ISMF-LOM", withIsmf, ismfChanged, lomAllowed, newIsmfHasLom]],
    cond "dnsAddr" (one "IpAddress") "the DNS server for the traffic that is not offloaded" [[feature "ISMF-LOM", withIsmf, ismfChanged, newIsmfHasLom, saysTrue "localOffloadingMgtAllowedInd", isAvailable "dnsAddr"]],
    cond "psaUpfAddr" (one "IpAddress") "the address of the anchor UPF for DNS queries" [[feature "ISMF-LOM", withIsmf, ismfChanged, newIsmfHasLom, saysTrue "localOffloadingMgtAllowedInd", isAvailable "psaUpfAddr"]],
    cond "localOffloadingInfoList" (many "LocalOffloadingManagementInfo") "the offloading policies that the new I-SMF does not know" [[feature "ISMF-LOM", withIsmf, ismfChanged, newIsmfHasLom, saysTrue "localOffloadingMgtAllowedInd", isAvailable "localOffloadingInfoList"]],
    cond "priorityUserInd" .onlyTrue "that the subscriber is a priority user" [[vsmfChanged, notSo betweenPlmns, "the AMF or the old V-SMF said that the subscriber is a priority user"]],
    cond "qosMonitoringInfo" (one "QosMonitoringInfo") "the monitoring of the QoS" [["the monitoring of the packet delay is active for a QoS flow"]]], []⟩,
  ⟨"TunnelInfo", "6.1.6.2.28", [
    loose "ipv4Addr" (one "Ipv4Addr") "the IPv4 address of the tunnel", loose "ipv6Addr" (one "Ipv6Addr") "the IPv6 address of the tunnel", need "gtpTeid" (one "Teid") "the TEID of the tunnel",
    cond "anType" (one "AccessType") "the access type of the N9 tunnel" [[feature "MAPDU", maSession, "the tunnel is told over N16 or N16a"]]], []⟩,
  ⟨"PsaInformation", "6.1.6.2.41", [
    need "psaInd" (one "PsaIndication") "what the I-SMF inserted or removed", need "dnaiList" (many "Dnai") "the DNAIs of the anchor UPF",
    cond "ueIpv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix of the UE at the anchor UPF" [[multiHoming, gives "PSA_INSERTED" "psaInd"], [multiHoming, gives "PSA_REMOVED" "psaInd"]],
    cond "psaUpfId" (one "NfInstanceId") "the anchor UPF" [[gives "PSA_INSERTED" "psaInd"], [gives "PSA_INSERTED_ONLY" "psaInd"]], free "upfEvents" (many "EventType") "the events that the anchor UPF exposes"], []⟩,
  ⟨"DnaiInformation", "6.1.6.2.42", [
    need "dnai" (one "Dnai") "the DNAI", cond "noDnaiChangeInd" .flagValue "whether the DNAI has to stay" [[localPsaInserted]],
    cond "noLocalPsaChangeInd" .flagValue "whether the local anchor UPF has to stay" [[localPsaInserted]]], []⟩,
  ⟨"N4Information", "6.1.6.2.43", [
    need "n4MessageType" (one "N4MessageType") "the type of the PFCP message", need "n4MessagePayload" (one "RefToBinaryData") "the PFCP message",
    cond "n4DnaiInfo" (one "DnaiInformation") "the DNAI to which the N4 information belongs" [["the N4 information is about an anchor UPF"]],
    offer "psaUpfId" (one "NfInstanceId") "the anchor UPF to which the N4 information applies" [[fromAnchor, "several local anchor UPFs are inserted"]],
    free "ulClBpId" (one "NfInstanceId") "the uplink classifier or branching point to which the N4 information applies",
    cond "n9UlPdrIdList" (many "Uint16") "the rules of the uplink forwarding over N9" [[feature "N9FSC", fromAnchor, branchingMove, "the session with the edge server has to continue"]]], []⟩,
  ⟨"IndirectDataForwardingTunnelInfo", "6.1.6.2.44", [
    loose "ipv4Addr" (one "Ipv4Addr") "the IPv4 address of the tunnel", loose "ipv6Addr" (one "Ipv6Addr") "the IPv6 address of the tunnel", need "gtpTeid" (one "Teid") "the TEID of the tunnel",
    { name := "drbId", form := one "DrbId", says := "the data radio bearer of the tunnel", needed := [["the tunnel is for one data radio bearer"]], barred := [(has "additionalTnlNb", true)] },
    { name := "additionalTnlNb", form := one "AdditionalTnlNb", says := "which additional tunnel it is", needed := [["the tunnel is an additional one for multi-connectivity"]], barred := [(has "drbId", true)] }], []⟩,
  ⟨"CnAssistedRanPara", "6.1.6.2.48", [
    free "stationaryIndication" (one "StationaryIndication") "whether the UE is stationary", free "communicationDurationTime" (one "DurationSec") "how long the UE stays connected",
    free "periodicTime" (one "DurationSec") "the interval of the communication", free "scheduledCommunicationTime" (one "ScheduledCommunicationTime") "when the UE is available for communication",
    free "scheduledCommunicationType" (one "ScheduledCommunicationType") "the direction of the scheduled communication", free "trafficProfile" (one "TrafficProfile") "the kind of data transmission",
    free "batteryIndication" (one "BatteryIndication") "how the UE is powered"], []⟩,
  ⟨"UlclBpInformation", "6.1.6.2.49", [
    cond "ulclBpUpfId" (one "NfInstanceId") "the uplink classifier or branching point" [["an uplink classifier or branching point apart from the local anchor is inserted"]],
    free "upfEvents" (many "EventType") "the events that it exposes"], []⟩,
  ⟨"IpAddress", "6.1.6.2.65", [
    loose "ipv4Addr" (one "Ipv4Addr") "the IPv4 address", loose "ipv6Addr" (one "Ipv6Addr") "the IPv6 address", loose "ipv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix"], []⟩,
  ⟨"AfCoordinationInfo", "6.1.6.2.69", [
    held "sourceDnai" (one "Dnai") "the source DNAI", held "sourceUeIpv4Addr" (one "Ipv4Addr") "the IPv4 address of the UE at the source DNAI",
    held "sourceUeIpv6Prefix" (one "Ipv6Prefix") "the IPv6 prefix of the UE at the source DNAI", held "notificationInfoList" (many "NotificationInfo") "where the AF is notified"], []⟩,
  ⟨"NotificationInfo", "6.1.6.2.70", [
    need "notifId" words "the correlation identity of the notification", need "notifUri" (one "Uri") "where the notifications are sent", held "upBufferInd" .flagValue "whether the uplink has to be buffered"], []⟩,
  ⟨"HrsboInfoFromVplmn", "6.1.6.2.72", [
    cond "hrsboAuthReqInd" .onlyTrue "that the permission of session breakout is asked for" [[asksSbo, atCreation], [asksSbo, atUpdate, vsmfInserted], [asksSbo, atUpdate, vsmfChanged, betweenPlmns]],
    cond "vEasdfAddr" (one "IpAddress") "the address of the V-EASDF" [[asksSbo, viaVeasdf, isAvailable "vEasdfAddr"], [changedSince "vEasdfAddr"]],
    offer "localDnsAddr" (one "IpAddress") "the local DNS server of the visited network" [[viaLocalDns]],
    cond "easRediscoveryInd" .onlyTrue "that a new discovery of the edge server is asked for" [[wantsRediscovery, atUpdate, vsmfInserted], [wantsRediscovery, atUpdate, vsmfChanged, betweenPlmns]],
    cond "easInfoToRefresh" (one "EasInfoToRefresh") "the EAS information to refresh" [[saysTrue "easRediscoveryInd", easInfoReceived]],
    cond "storedOffloadIds" (many "OffloadIdentifier") "the offload identifiers that the V-SMF already has" [[offloadIdsStored]],
    free "easIpReplSupportInd" .flagValue "whether the V-SMF supports the replacement of the address of the edge server", free "vEasdfSecurityInfo" (many "DnsServerSecurityInformation") "the security of the V-EASDF",
    free "localDnsSecurityInfo" (many "DnsServerSecurityInformation") "the security of the local DNS server"], []⟩,
  ⟨"HrsboInfoFromHplmn", "6.1.6.2.73", [
    cond "hrsboAuthResult" .flagValue "whether session breakout is permitted" [[sboAsked, atCreationAnswer], [sboAsked, atUpdateAnswer, vsmfInserted], [sboAsked, atUpdateAnswer, vsmfChanged, betweenPlmns]],
    cond "hDnsAddr" (one "IpAddress") "the DNS server of the home network" [[viaVeasdf, isAvailable "hDnsAddr"], [viaIpReplacement, isAvailable "hDnsAddr"]],
    offer "hPlmnAddr" (one "IpAddress") "the address of the home network for DNS queries" [[viaVeasdf]],
    free "vplmnOffloadingInfoList" (.listFrom 0 none (one "VplmnOffloadingInfo")) "the offloading policies that the V-SMF does not know", free "vplmnDlAmbr" (one "VplmnDlAmbr") "the downlink AMBR for offloading",
    loose "offloadIds" (.listFrom 0 none (one "OffloadIdentifier")) "the offload identifiers that the V-SMF already knows", free "internalGroupIds" (many "GroupId") "the internal groups of the UE",
    cond "targetDnai" (one "Dnai") "the DNAI that the AF sent" [["the AF sent a target DNAI for a new discovery of the edge server"]],
    offer "trafficInfluInfo" (one "TrafficInfluenceInfo") "the influence of the AF on the traffic" [["the AF influences the PDU session with session breakout through the home network"]]], []⟩,
  ⟨"EasInfoToRefresh", "6.1.6.2.74", [
    held "ipv4AddressRanges" (many "Ipv4AddressRange") "the ranges of IPv4 addresses to refresh", held "ipv6AddressRanges" (many "Ipv6AddressRange") "the ranges of IPv6 addresses to refresh",
    held "fqdnList" (many "Fqdn") "the names to refresh"], []⟩,
  ⟨"TrafficInfluenceInfo", "6.1.6.2.79", [
    loose "traffInfluData" (many "TrafficInfluenceData") "the flows and the influence of the AF on their routing",
    cond "traffContDecs" (.mapFrom words (one "TrafficControlData")) "the traffic control data by their identities" [[refersToTc]]], []⟩,
  ⟨"TrafficInfluenceData", "6.1.6.2.80", [
    loose "flowInfos" (many "FlowInformation") "the packet filters of the flow", loose "appId" words "the application detection filter",
    { name := "precedence", form := one "Uinteger", says := "the order in which the entry applies", optional := true, needed := [[has "flowInfos"]], offered := [[has "appId"]] },
    free "refTcData" (.listFrom 1 (some 1) words) "the traffic control data of the entry"], []⟩,
  ⟨"LocalOffloadingMgtInfoFromIsmf", "6.1.6.2.81", [
    cond "localOffloadingMgtAllowedInd" .flagValue "whether the AMF allows the management of local offloading" [[amfAllowsLom, atCreation, ismfInserted], [amfAllowsLom, atUpdate, ismfChanged], [atUpdate, changedSince "localOffloadingMgtAllowedInd"]],
    free "easdfAddr" (one "IpAddress") "the address of the EASDF", free "easdfSecurityInfo" (many "DnsServerSecurityInformation") "the security of the EASDF",
    cond "easRediscoveryInd" .onlyTrue "that a new discovery of the edge server is asked for" [[atUpdate, "the UE supports a new discovery of the edge server and the I-SMF needs one"]],
    offer "easInfoToRefresh" (one "EasInfoToRefresh") "the EAS information to refresh" [[atUpdate, saysTrue "easRediscoveryInd"]],
    cond "storedOffloadIds" (many "OffloadIdentifier") "the offload identifiers that the I-SMF already has" [[offloadIdsStored]]], []⟩,
  ⟨"LocalOffloadingMgtInfoToIsmf", "6.1.6.2.82", [
    cond "localOffloadingMgtAllowedInd" .flagValue "whether the SMF allows the management of local offloading" [[lomAsked]], free "dnsAddr" (one "IpAddress") "the DNS server for the traffic that is not offloaded",
    free "psaUpfAddr" (one "IpAddress") "the address of the anchor UPF for DNS queries",
    free "localOffloadingInfoList" (.listFrom 0 none (one "LocalOffloadingManagementInfo")) "the offloading policies that the I-SMF does not know",
    loose "offloadIds" (.listFrom 0 none (one "OffloadIdentifier")) "the offload identifiers that the I-SMF already knows", free "trafficInfluInfo" (one "TrafficInfluenceInfo") "the influence of the AF on the traffic"], []⟩]

end FiveG.Smf
