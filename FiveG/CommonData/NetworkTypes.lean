import FiveG.CommonData.Forms
import FiveG.CommonData.SimpleTypes

/-! The structured data types about the 5G network (29.571 5.4.4, 5.4.5): their attributes, when each is there, and what they ask of each other. -/
namespace FiveG.CommonData
open FiveG.Sbi

def inSnpn : String := "the network is an SNPN"
/-- The interfaces where a location over non-3GPP access is given without the tracking area and without the N3IWF. -/
def overN5 : String := "the value goes over N5"
def overN7ForEpc : String := "the value goes over N7 or N40 for interworking with EPC"
def inside3gpp : String := "the value goes over another interface inside the PLMN"
def byNon3gpp : String := "the UE comes over a trusted or untrusted non-3GPP access"
def byTrustedWlan : String := "the UE comes over a trusted WLAN"

/-! ## Identities of slices, networks and areas -/

def sdForm : CommonForm := .such (hexIn 6 6)
def hex4 : CommonForm := .such (hexIn 4 4)
def sliceTypes : List CommonType := [
  ⟨"SubscribedDefaultQos", "5.4.4.1", [need "5qi" (one "5Qi") "default 5QI", need "arp" (one "Arp") "default ARP", free "priorityLevel" (one "5QiPriorityLevel") "priority level in place of the one of the 5QI"], []⟩,
  ⟨"Snssai", "5.4.4.2", [need "sst" (.whole (some 0) (some 255)) "slice and service type", { free "sd" sdForm "slice differentiator" with barred := [("the SST has an SD", false)] }], []⟩,
  ⟨"PlmnId", "5.4.4.3", [need "mcc" (one "Mcc") "country", need "mnc" (one "Mnc") "network"], []⟩,
  ⟨"PlmnIdNid", "5.4.4.33", [need "mcc" (one "Mcc") "country", need "mnc" (one "Mnc") "network", { cond "nid" (one "Nid") "network identifier" [[inSnpn]] with barred := [(inSnpn, false)] }], []⟩,
  ⟨"NssaaStatus", "5.4.4.60", [need "snssai" (one "Snssai") "subscribed slice", need "status" (one "AuthStatus") "state of its authentication"], []⟩,
  ⟨"SnssaiExtension", "5.4.4.66", [loose "sdRanges" (many "SdRange") "ranges of SD supported with the SST", loose "wildcardSd" .onlyTrue "every SD is supported with the SST"], [.neverBoth "sdRanges" "wildcardSd"]⟩,
  ⟨"SdRange", "5.4.4.67", [need "start" sdForm "first SD", need "end" sdForm "last SD"], []⟩,
  ⟨"PartiallyAllowedSnssai", "5.4.4.86", [need "snssai" (one "Snssai") "slice allowed in a part of the registration area", need "allowedTaiList" (many "Tai") "where it is allowed"], []⟩,
  ⟨"SliceUsageControlInfo", "5.4.4.91", [need "sNssai" (one "Snssai") "the slice", loose "deregInactTimer" (one "DurationSec") "inactivity before the slice is deregistered", loose "sessInactTimer" (one "DurationSec") "inactivity before a PDU session ends"],
    [.someOf ["deregInactTimer", "sessInactTimer"]]⟩,
  ⟨"SnssaiDnnItem", "5.4.4.93", [loose "snssaiList" (many "ExtSnssai") "slices", loose "dnnList" (many "Dnn") "DNNs"], [.someOf ["snssaiList", "dnnList"]]⟩,
  ⟨"MitigationInfo", "5.4.4.95", [cond "percValueNumUes" (.whole (some 0) (some 100)) "percentage of the registered UEs whose slice is replaced" [["only the percentage is available"]], cond "newUesInd" .onlyTrue "the replacement is for new UEs" [["only the indication for new UEs is available"]]],
    [.oneOnly ["percValueNumUes", "newUesInd"]]⟩,
  ⟨"ExtSnssai", "5.4.5.1", [need "sst" (.whole (some 0) (some 255)) "slice and service type", { free "sd" sdForm "slice differentiator" with barred := [("the SST has an SD", false)] }, loose "sdRanges" (many "SdRange") "ranges of SD supported with the SST",
    loose "wildcardSd" .onlyTrue "every SD is supported with the SST"], [.neverBoth "sdRanges" "wildcardSd", .onlyWith "sdRanges" ["sd"], .onlyWith "wildcardSd" ["sd"]]⟩,
  ⟨"SnssaiReplaceInfo", "5.4.5.2", [need "snssai" (one "Snssai") "slice concerned", cond "status" (one "SnssaiStatus") "availability of the slice concerned" [["the status of the slice changes"]],
    cond "altSnssai" (one "Snssai") "slice that takes its place, of the same PLMN" [["another slice is to take its place"]], cond "nsReplTerminInd" (one "TerminationIndication") "how the replacement ends" [["the end of the replacement is notified"]],
    cond "plmnId" (one "PlmnId") "PLMN of the slices" [["the UE is roaming", "the slice concerned is one of the home PLMN"]], offer "mitigationInfo" (one "MitigationInfo") "how the congestion is mitigated" [["the replacement of a slice is notified"]]], []⟩]

/-! ## Locations and areas -/

def positionRows : List CommonAttribute := [free "ageOfLocationInformation" (.whole (some 0) (some 32767)) "minutes since the last contact with the UE", free "ueLocationTimestamp" (one "DateTime") "when the location was obtained",
  free "geographicalInformation" (.such fun s => charsIn (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')) 16 16 s.toList) "ellipsoid point with its uncertainty circle, of 23.032",
  free "geodeticInformation" (.such fun s => charsIn (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')) 20 20 s.toList) "ellipsoid point with its uncertainty circle, of Q.763"]
def oldAreaRows : List CommonAttribute := [free "cgi" (one "CellGlobalId") "cell", free "sai" (one "ServiceAreaId") "service area", free "lai" (one "LocationAreaId") "location area", free "rai" (one "RoutingAreaId") "routing area"]
def locationTypes : List CommonType := [
  ⟨"Tai", "5.4.4.4", [need "plmnId" (one "PlmnId") "PLMN", need "tac" (one "Tac") "tracking area code", { free "nid" (one "Nid") "network identifier" with needed := [[inSnpn]] }], []⟩,
  ⟨"Ecgi", "5.4.4.5", [need "plmnId" (one "PlmnId") "PLMN", need "eutraCellId" (one "EutraCellId") "E-UTRA cell", free "nid" (one "Nid") "network identifier"], []⟩,
  ⟨"Ncgi", "5.4.4.6", [need "plmnId" (one "PlmnId") "PLMN", need "nrCellId" (one "NrCellId") "NR cell", cond "nid" (one "Nid") "network identifier" [[inSnpn]]], []⟩,
  ⟨"UserLocation", "5.4.4.7", [loose "eutraLocation" (one "EutraLocation") "location in E-UTRA", loose "nrLocation" (one "NrLocation") "location in NR", loose "n3gaLocation" (one "N3gaLocation") "location over non-3GPP access",
    loose "utraLocation" (one "UtraLocation") "location in UTRAN", loose "geraLocation" (one "GeraLocation") "location in GERAN", loose "plmnLocation" (one "PlmnLocation") "PLMN where the UE is"],
    [.someOf ["eutraLocation", "nrLocation", "n3gaLocation", "utraLocation", "geraLocation", "plmnLocation"]]⟩,
  ⟨"EutraLocation", "5.4.4.8", [need "tai" (one "Tai") "tracking area", free "ignoreTai" .flagValue "whether tai is to be ignored", need "ecgi" (one "Ecgi") "E-UTRA cell", free "ignoreEcgi" .flagValue "whether ecgi is to be ignored"] ++ positionRows ++
    [free "globalNgenbId" (one "GlobalRanNodeId") "ng-eNB where the UE is", free "globalENbId" (one "GlobalRanNodeId") "eNB where the UE is"], [.oneOnly ["globalNgenbId", "globalENbId"]]⟩,
  ⟨"NrLocation", "5.4.4.9", [need "tai" (one "Tai") "tracking area", need "ncgi" (one "Ncgi") "NR cell", free "ignoreNcgi" .flagValue "whether ncgi is to be ignored"] ++ positionRows ++
    [free "globalGnbId" (one "GlobalRanNodeId") "gNB where the UE is", free "ntnTaiInfo" (one "NtnTaiInfo") "tracking areas of the satellite access"], []⟩,
  ⟨"N3gaLocation", "5.4.4.10", [{ cond "n3gppTai" (one "Tai") "tracking area that the N3IWF, TNGF, TWIF or W-AGF told" [[inside3gpp]] with barred := [(overN5, true), (overN7ForEpc, true)] },
    { cond "n3IwfId" (.such (hexIn 1 1000000)) "N3IWF received over NGAP" [[inside3gpp, "the UE comes over an untrusted non-3GPP access"]] with barred := [(overN5, true), (overN7ForEpc, true)] },
    loose "ueIpv4Addr" (one "Ipv4Addr") "local IPv4 address of the UE", loose "ueIpv6Addr" (one "Ipv6Addr") "local IPv6 address of the UE",
    cond "portNumber" (one "Uinteger") "source port of the UE" [[byNon3gpp, "a NAT is detected", "the source port is available"]], free "protocol" (one "TransportProtocol") "transport protocol of the UE towards the core",
    loose "tnapId" (one "TnapId") "trusted access point", loose "twapId" (one "TwapId") "trusted WLAN access point, or WLAN location for interworking with an ePDG",
    cond "hfcNodeId" (one "HfcNodeId") "HFC node received over NGAP" [["a 5G-CRG or FN-CRG comes over wireline access"], ["an AUN3 device comes behind a 5G-CRG"]],
    cond "gli" (one "Gli") "global line identifier" [["a 5G-BRG or FN-BRG comes over wireline access"], ["an AUN3 device comes behind a 5G-BRG"]], offer "w5gbanLineType" (one "LineType") "kind of line" [["a 5G-BRG or FN-BRG comes over wireline access"]],
    cond "gci" (one "Gci") "global cable identifier" [["an N5GC device comes over wireline access"], ["an AUN3 device comes behind a 5G-CRG"]]], [.onlyWith "protocol" ["portNumber"]]⟩,
  ⟨"GlobalRanNodeId", "5.4.4.28", [need "plmnId" (one "PlmnId") "PLMN of the node", cond "n3IwfId" (one "N3IwfId") "the N3IWF" [["the node is an N3IWF"]], cond "gNbId" (one "GNbId") "the gNB" [["the node is a gNB"]],
    cond "ngeNbId" (one "NgeNbId") "the ng-eNB" [["the node is an ng-eNB"]], cond "wagfId" (one "WAgfId") "the W-AGF" [["the node is a W-AGF"]], cond "tngfId" (one "TngfId") "the TNGF" [["the node is a TNGF"]],
    { free "nid" (one "Nid") "network identifier" with needed := [[inSnpn]] }, cond "eNbId" (one "ENbId") "the eNB" [["the node is an eNB"]]], [.oneOnly ["n3IwfId", "gNbId", "ngeNbId", "wagfId", "tngfId", "eNbId"]]⟩,
  ⟨"GNbId", "5.4.4.29", [need "bitLength" (.whole (some 22) (some 32)) "number of bits", need "gNBValue" (.such (hexIn 6 8)) "the gNB ID"], []⟩,
  ⟨"UtraLocation", "5.4.4.52", oldAreaRows ++ positionRows, [.oneOnly ["cgi", "sai", "lai"]]⟩,
  ⟨"GeraLocation", "5.4.4.53", free "locationNumber" words "location number in the PLMN" :: oldAreaRows ++ [free "vlrNumber" words "number of the VLR", free "mscNumber" words "number of the MSC"] ++ positionRows, [.oneOnly ["cgi", "sai", "lai"]]⟩,
  ⟨"CellGlobalId", "5.4.4.54", [need "plmnId" (one "PlmnId") "PLMN", need "lac" hex4 "location area code", need "cellId" hex4 "cell"], []⟩,
  ⟨"ServiceAreaId", "5.4.4.55", [need "plmnId" (one "PlmnId") "PLMN", need "lac" hex4 "location area code", need "sac" hex4 "service area code"], []⟩,
  ⟨"LocationAreaId", "5.4.4.56", [need "plmnId" (one "PlmnId") "PLMN", need "lac" hex4 "location area code"], []⟩,
  ⟨"RoutingAreaId", "5.4.4.57", [need "plmnId" (one "PlmnId") "PLMN", need "lac" hex4 "location area code", need "rac" (.such (hexIn 2 2)) "routing area code"], []⟩,
  ⟨"NtnTaiInfo", "5.4.4.94", [need "plmnId" (one "PlmnIdNid") "serving PLMN of the UE", need "tacList" (many "Tac") "codes received, without those forbidden to the UE",
    offer "derivedTac" (one "Tac") "code derived from the place of the UE" [["the satellite access gave a derived TAC"]]], []⟩,
  ⟨"PlmnLocation", "5.4.4.98", [need "plmnId" (one "PlmnIdNid") "PLMN"], []⟩]

/-! ## Areas with their restrictions, wireline access, presence -/

def areaTypes : List CommonType := [
  ⟨"Area", "5.4.4.17", [loose "tacs" (many "Tac") "tracking area codes", loose "areaCode" (one "AreaCode") "area code"], [.oneOnly ["tacs", "areaCode"]]⟩,
  ⟨"ServiceAreaRestriction", "5.4.4.18", [loose "restrictionType" (one "RestrictionType") "whether the areas are allowed or not", free "areas" (.listFrom 0 none (one "Area")) "areas", loose "maxNumOfTAs" (one "Uinteger") "most tracking areas, with allowed areas",
    loose "maxNumOfTAsForNotAllowedAreas" (one "Uinteger") "most tracking areas, with areas that are not allowed"],
    [.bothOrNone "restrictionType" "areas", .shuts "restrictionType" ["NOT_ALLOWED_AREAS"] ["maxNumOfTAs"], .shuts "restrictionType" ["ALLOWED_AREAS"] ["maxNumOfTAsForNotAllowedAreas"]]⟩,
  ⟨"PresenceInfo", "5.4.4.27", [
    cond "praId" (.such (decimalTo 16777215)) "presence reporting area" [["the area is a presence reporting area"], ["the area is a set of presence reporting areas of the core network"]],
    offer "additionalPraId" (.such (decimalTo 16777215)) "one area of the set" [["the area is a set of presence reporting areas of the core network"]], loose "presenceState" (one "PresenceState") "where the UE is with respect to the area",
    cond "trackingAreaList" (many "Tai") "tracking areas that make the area" [["the presence in tracking areas is followed"]], cond "ecgiList" (many "Ecgi") "E-UTRA cells that make the area" [["the area is a list of E-UTRA cells"]],
    cond "ncgiList" (many "Ncgi") "NR cells that make the area" [["the area is a list of NR cells"]], cond "globalRanNodeIdList" (many "GlobalRanNodeId") "NG-RAN nodes that make the area" [["the area is a list of NG-RAN nodes"]],
    cond "globaleNbIdList" (many "GlobalRanNodeId") "eNBs that make the area" [["the area is a list of eNBs"]]], [.onlyWith "additionalPraId" ["praId"]]⟩,
  ⟨"HfcNodeId", "5.4.4.36", [need "hfcNId" (one "HfcNId") "HFC node"], []⟩,
  ⟨"WirelineArea", "5.4.4.38", [loose "globalLineIds" (many "Gli") "lines of 5G-BRGs, or of AUN3 devices behind them", loose "hfcNIds" (many "HfcNId") "HFC nodes of 5G-CRGs and FN-CRGs", loose "areaCodeB" (one "AreaCode") "area of 5G-BRGs, or of AUN3 devices behind them",
    loose "areaCodeC" (one "AreaCode") "area of 5G-CRGs and FN-CRGs", loose "combGciAndHfcNIds" (many "CombGciAndHfcNIds") "cable identifiers with HFC nodes, of 5G-CRGs or of AUN3 devices behind them"],
    [.oneOnly ["globalLineIds", "hfcNIds", "areaCodeB", "areaCodeC", "combGciAndHfcNIds"]]⟩,
  ⟨"WirelineServiceAreaRestriction", "5.4.4.39", [loose "restrictionType" (one "RestrictionType") "whether the areas are allowed or not", loose "areas" (.listFrom 0 none (one "WirelineArea")) "areas"], [.bothOrNone "restrictionType" "areas"]⟩,
  ⟨"TnapId", "5.4.4.62", [cond "ssId" words "SSID received over NGAP" [[byTrustedWlan]], cond "bssId" words "BSSID received over NGAP" [[byTrustedWlan, "the BSSID is available"]],
    cond "civicAddress" (one "Bytes") "civic address of the access point, or of the 5G-RG" [[byTrustedWlan, "the civic address is available"], ["the UE comes behind a 5G-RG over a trusted WLAN"]]], []⟩,
  ⟨"TwapId", "5.4.4.64", [need "ssId" words "SSID received over NGAP", held "bssId" words "BSSID of the access point", held "civicAddress" (one "Bytes") "civic address of the access point"], []⟩,
  ⟨"SpatialValidityCond", "5.4.4.74", [held "trackingAreaList" (many "Tai") "tracking areas", free "countries" (many "Mcc") "countries", free "geographicalServiceArea" (one "GeoServiceArea") "geographical service area"], []⟩,
  ⟨"GeoServiceArea", "5.4.4.82", [free "geographicAreaList" (many "GeographicArea") "areas by their shapes", free "civicAddressList" (many "CivicAddress") "civic addresses"], []⟩,
  ⟨"CombGciAndHfcNIds", "5.4.4.92", [loose "globalCableId" (one "Gci") "cable of an AUN3 device behind a 5G-CRG", loose "hfcNId" (one "HfcNId") "HFC node of an AUN3 device behind a 5G-CRG"], []⟩,
  ⟨"CagProvisionInformation", "5.4.4.98", [need "cagInfo" (many "CagId") "CAGs allowed", loose "commonValidTimePeriodList" (.listFrom 0 none (one "ValidTimePeriod")) "periods for all these CAGs",
    offer "additionalValidTimePeriodList" (.mapFrom (one "CagId") (many "ValidTimePeriod")) "periods of single CAGs" [["some CAGs have periods that differ from the common ones"]], free "provisionOperation" (one "CagProvisionOperation") "what to do with the CAGs"],
    [.calls "provisionOperation" ["", "ADD", "REPLACE"] ["commonValidTimePeriodList"]]⟩]

/-! ## Authorizations and capabilities of the UE -/

def authorizations (rows : List (String × String)) : List CommonAttribute := rows.map fun (n, s) => held n (one "UeAuth") s
def authorizationTypes : List CommonType := [
  ⟨"UpSecurity", "5.4.4.11", [need "upIntegr" (one "UpIntegrity") "integrity protection of the user plane", need "upConfid" (one "UpConfidentiality") "ciphering of the user plane"], []⟩,
  ⟨"AtsssCapability", "5.4.4.32", [free "atsssLL" .flagValue "steering with ATSSS-LL", free "mptcp" .flagValue "steering with MPTCP", free "mpquic" .flagValue "steering with MPQUIC-UDP",
    { free "rttWithoutPmf" .flagValue "the UPF measures the round trip without PMF" with barred := [("the capability is the one of a UPF", false)] }, free "mpquicIp" .flagValue "steering with MPQUIC-IP", free "mpquicE" .flagValue "steering with MPQUIC-E"], [.settles "rttWithoutPmf" "true" "mptcp" "true"]⟩,
  ⟨"BatteryIndication", "5.4.4.43", [free "batteryInd" .flagValue "whether the UE lives on a battery", free "replaceableInd" .flagValue "whether the battery can be replaced", free "rechargeableInd" .flagValue "whether the battery can be charged"],
    [.shuts "batteryInd" ["", "false"] ["replaceableInd", "rechargeableInd"]]⟩,
  ⟨"NrV2xAuth", "5.4.4.47", authorizations [("vehicleUeAuth", "authorized as vehicle"), ("pedestrianUeAuth", "authorized as pedestrian")], []⟩,
  ⟨"LteV2xAuth", "5.4.4.48", authorizations [("vehicleUeAuth", "authorized as vehicle"), ("pedestrianUeAuth", "authorized as pedestrian")], []⟩,
  ⟨"Pc5QoSPara", "5.4.4.49", [need "pc5QosFlowList" (many "Pc5QosFlowItem") "PC5 flows", held "pc5LinkAmbr" (one "BitRate") "aggregate bit rate of the non-GBR flows of the PC5 link"], []⟩,
  ⟨"Pc5QosFlowItem", "5.4.4.50", [need "pqi" (one "5Qi") "PQI", held "pc5FlowBitRates" (one "Pc5FlowBitRates") "bit rates of the PC5 flow", held "range" (one "Uinteger") "range in metres"], []⟩,
  ⟨"Pc5FlowBitRates", "5.4.4.51", [held "guaFbr" (one "BitRate") "guaranteed bit rate", held "maxFbr" (one "BitRate") "highest bit rate"], []⟩,
  ⟨"ProseServiceAuth", "5.4.4.68", authorizations [("proseDirectDiscoveryAuth", "authorized for direct discovery"), ("proseDirectCommunicationAuth", "authorized for direct communication"), ("proseL2RelayAuth", "authorized as layer-2 relay to the network"),
    ("proseL3RelayAuth", "authorized as layer-3 relay to the network"), ("proseL2RemoteAuth", "authorized as layer-2 remote UE"), ("proseL3RemoteAuth", "authorized as layer-3 remote UE"),
    ("proseMultipathComL2RemoteAuth", "authorized for several paths, Uu and a layer-2 relay, as layer-2 remote UE"), ("proseL2UeRelayAuth", "authorized as layer-2 relay between UEs"), ("proseL3UeRelayAuth", "authorized as layer-3 relay between UEs"),
    ("proseL2EndAuth", "authorized as layer-2 end UE"), ("proseL3EndAuth", "authorized as layer-3 end UE"), ("proseL3IntermediateRelayAuth", "authorized as layer-3 intermediate relay to the network"),
    ("proseL3RemoteMultihopAuth", "authorized as layer-3 remote UE over several hops"), ("proseL3RelayMultihopAuth", "authorized as layer-3 relay to the network over several hops"),
    ("proseL3UeRelayMultihopAuth", "authorized as layer-3 relay between UEs over several hops"), ("proseL3EndMultihopAuth", "authorized as layer-3 end UE over several hops"),
    ("proseL2IntermediateRelayAuth", "authorized as layer-2 intermediate relay to the network"), ("proseL2RemoteMultihopAuth", "authorized as layer-2 remote UE over several hops"),
    ("proseL2RelayMultihopAuth", "authorized as layer-2 relay to the network over several hops")], []⟩,
  ⟨"RoamingRestrictions", "5.4.4.81", [loose "accessAllowed" .flagValue "whether access to the serving network, PLMN or SNPN, is allowed"], []⟩,
  ⟨"RangingSlPosAuth", "5.4.4.88", authorizations [("rgSlPosPc5Auth", "authorized for ranging and sidelink positioning over PC5"), ("rgSlPosLocAuth", "authorized as located UE"), ("rgSlPosClientAuth", "authorized as client UE of sidelink positioning"),
    ("rgSlPosServerAuth", "authorized as server UE of sidelink positioning")], []⟩,
  ⟨"NrA2xAuth", "5.4.4.89", authorizations [("uavUeAuth", "authorized as UAV")], []⟩, ⟨"LteA2xAuth", "5.4.4.90", authorizations [("uavUeAuth", "authorized as UAV")], []⟩]

/-! ## Traffic: routes, servers, offloading -/

def trafficLists (dn : String) (row : String → CommonForm → String → CommonAttribute) : List CommonAttribute := [
  row "ipv4AddressRanges" (many "Ipv4AddressRange") ("IPv4 ranges for the local part of the DN" ++ dn), row "ipv4AddrMasks" (many "Ipv4AddrMask") ("IPv4 subnets for the local part of the DN" ++ dn),
  row "ipv6AddressRanges" (many "Ipv6AddressRange") ("IPv6 ranges for the local part of the DN" ++ dn), row "ipv6PrefixRanges" (many "Ipv6PrefixRange") ("ranges of IPv6 prefixes for the local part of the DN" ++ dn),
  row "fqdnList" (many "Fqdn") ("names for the local part of the DN" ++ dn), row "fqdnPatterns" (many "FqdnPatternMatchingRule") ("patterns of names for the local part of the DN" ++ dn)]
def trafficNames : List String := ["ipv4AddressRanges", "ipv4AddrMasks", "ipv6AddressRanges", "ipv6PrefixRanges", "fqdnList", "fqdnPatterns"]
def trafficTypes : List CommonType := [
  ⟨"RouteToLocation", "5.4.4.15", [need "dnai" (one "Dnai") "place of the application", loose "routeInfo" (one "RouteInformation") "route of the traffic", loose "routeProfId" words "routing profile"], [.someOf ["routeInfo", "routeProfId"]]⟩,
  ⟨"RouteInformation", "5.4.4.16", [loose "ipv4Addr" (one "Ipv4Addr") "IPv4 address of the tunnel end in the data network", loose "ipv6Addr" (one "Ipv6Addr") "IPv6 address of the tunnel end in the data network",
    need "portNumber" (one "Uinteger") "UDP port of the tunnel end in the data network"], [.someOf ["ipv4Addr", "ipv6Addr"]]⟩,
  ⟨"AcsInfo", "5.4.4.45", [free "acsUrl" (one "Uri") "URL of the ACS", free "acsIpv4Addr" (one "Ipv4Addr") "IPv4 address of the ACS", free "acsIpv6Addr" (one "Ipv6Addr") "IPv6 address of the ACS"], [.someOf ["acsUrl", "acsIpv4Addr", "acsIpv6Addr"]]⟩,
  ⟨"DddTrafficDescriptor", "5.4.4.58", [loose "ipv4Addr" (one "Ipv4Addr") "IPv4 address of the source of downlink data", loose "ipv6Addr" (one "Ipv6Addr") "IPv6 address of the source of downlink data",
    free "portNumber" (one "Uinteger") "port of the source of downlink data", loose "macAddr" (one "MacAddr48") "source MAC address"], [.oneGroup ["ipv4Addr", "ipv6Addr"] ["macAddr"]]⟩,
  ⟨"EcsServerAddr", "5.4.4.69", [held "ecsFqdnList" (many "Fqdn") "names of the ECSs", held "ecsIpAddressList" (many "IpAddr") "addresses of the ECSs", held "ecsUriList" (many "Uri") "URIs of the ECSs", held "ecsProviderId" words "provider of the ECSs"], []⟩,
  ⟨"IpAddr", "5.4.4.71", [loose "ipv4Addr" (one "Ipv4Addr") "IPv4 address", loose "ipv6Addr" (one "Ipv6Addr") "IPv6 address", loose "ipv6Prefix" (one "Ipv6Prefix") "IPv6 network"], [.oneOnly ["ipv4Addr", "ipv6Addr", "ipv6Prefix"]]⟩,
  ⟨"ServerAddressingInfo", "5.4.4.76", [loose "ipv4Addresses" (many "Ipv4Addr") "IPv4 addresses of the server", loose "ipv6Addresses" (many "Ipv6Addr") "IPv6 addresses of the server", loose "fqdnList" (many "Fqdn") "names of the server"],
    [.someOf ["ipv4Addresses", "ipv6Addresses", "fqdnList"]]⟩,
  ⟨"EasIpReplacementInfo", "5.4.4.79", [need "source" (one "EasServerAddress") "address of the EAS before", need "target" (one "EasServerAddress") "address of the EAS after"], []⟩,
  ⟨"EasServerAddress", "5.4.4.80", [need "ip" (one "IpAddr") "IP address", need "port" (one "Uinteger") "port"], []⟩,
  ⟨"VplmnOffloadingInfo", "5.4.4.85", [free "offloadIdentifier" (one "OffloadIdentifier") "identifier of this information of the HPLMN", free "vplmnId" (one "PlmnId") "VPLMN", free "allowedTraffic" .flagValue "whether the traffic described may be offloaded"] ++
    trafficLists " in the VPLMN" free, [.callsOne "allowedTraffic" ["false"] trafficNames]⟩,
  ⟨"VplmnDlAmbr", "5.4.4.96", [need "vplmnId" (one "PlmnId") "VPLMN", need "sessionDlAmbr" (one "BitRate") "downlink AMBR authorized for offloading"], []⟩,
  ⟨"LocalOffloadingManagementInfo", "5.4.4.97", [loose "offloadIdentifier" (one "OffloadIdentifier") "identifier of this information in the PLMN", free "allowedTraffic" .flagValue "whether the traffic described may be offloaded"] ++ trafficLists "" loose,
    [.someOf ("offloadIdentifier" :: trafficNames)]⟩]

/-! ## Status, counters, sessions and notifications -/

def sessionTypes : List CommonType := [
  ⟨"NgApCause", "5.4.4.12", [need "group" (.whole (some 0) (some 4)) "group of the NGAP cause", need "value" (one "Uinteger") "NGAP cause in its group"], []⟩,
  ⟨"BackupAmfInfo", "5.4.4.13", [need "backupAmf" (one "AmfName") "name of the backup AMF", loose "guamiList" (many "Guami") "GUAMIs of the primary AMF that it can serve"], []⟩,
  ⟨"RefToBinaryData", "5.4.4.14", [need "contentId" words "Content-ID of the binary part"], []⟩,
  ⟨"SmallDataRateStatus", "5.4.4.35", [held "remainPacketsUl" (.whole (some 0) none) "packets that the UE may still send uplink in the PDU session", held "remainPacketsDl" (.whole (some 0) none) "packets that the AF may still send downlink in the PDU session",
    held "validityTime" (one "DateTime") "end of the validity of the status", held "remainExReportsUl" (.whole (some 0) none) "exception reports that the UE may still send uplink in the PDU session",
    held "remainExReportsDl" (.whole (some 0) none) "exception reports that the AF may still send downlink in the PDU session"], []⟩,
  ⟨"ApnRateStatus", "5.4.4.40", [held "remainPacketsUl" (.whole (some 0) none) "packets that the UE may still send uplink to the APN", held "remainPacketsDl" (.whole (some 0) none) "packets that may still go downlink for the APN",
    held "validityTime" (one "DateTime") "end of the validity of the status", held "remainExReportsUl" (.whole (some 0) none) "exception reports that the UE may still send uplink to the APN",
    held "remainExReportsDl" (.whole (some 0) none) "exception reports that the AF may still send downlink for the APN"], []⟩,
  ⟨"ScheduledCommunicationTime", "5.4.4.41", [free "daysOfWeek" (.listFrom 1 (some 6) (one "DayOfWeek")) "days", free "timeOfDayStart" (one "TimeOfDay") "start in the day", free "timeOfDayEnd" (one "TimeOfDay") "end in the day"], []⟩,
  ⟨"MoExpDataCounter", "5.4.4.59", [need "counter" (.whole (some 0) none) "mobile originated exception data counter", free "timeStamp" (one "DateTime") "when the counter went from 0 to 1"], []⟩,
  ⟨"SACInfo", "5.4.4.72", [{ offer "numericValNumUes" (.whole none none) "registered UEs: the threshold where one is configured, otherwise how many there are" [["a threshold on registered UEs is configured"], ["the status of the slice for registered UEs is reported"]] with needed := [["the status of the slice for registered UEs is reported", "the threshold on registered UEs was set as a number"]] },
    { offer "numericValNumPduSess" (.whole none none) "PDU sessions: the threshold where one is configured, otherwise how many there are" [["a threshold on PDU sessions is configured"], ["the status of the slice for PDU sessions is reported"]] with needed := [["the status of the slice for PDU sessions is reported", "the threshold on PDU sessions was set as a number"]] },
    { offer "percValueNumUes" (.whole (some 0) (some 100)) "registered UEs in percent: the threshold where one is configured, otherwise how many there are" [["a threshold on registered UEs is configured"], ["the status of the slice for registered UEs is reported"]] with needed := [["the status of the slice for registered UEs is reported", "the threshold on registered UEs was set as a percentage"]] },
    { offer "percValueNumPduSess" (.whole (some 0) (some 100)) "PDU sessions in percent: the threshold where one is configured, otherwise how many there are" [["a threshold on PDU sessions is configured"], ["the status of the slice for PDU sessions is reported"]] with needed := [["the status of the slice for PDU sessions is reported", "the threshold on PDU sessions was set as a percentage"]] },
    offer "uesWithPduSessionInd" .flagValue "whether only UEs with a session are counted" [["the status of the slice for registered UEs is reported"]]], [.onlyWith "uesWithPduSessionInd" ["numericValNumUes", "percValueNumUes"]]⟩,
  ⟨"SACEventStatus", "5.4.4.73", [free "reachedNumUes" (one "SACInfo") "registered UEs at the threshold, or now", free "reachedNumPduSess" (one "SACInfo") "PDU sessions at the threshold, or now"], []⟩,
  ⟨"PcfUeCallbackInfo", "5.4.4.77", [need "callbackUri" (one "Uri") "callback URI of the PCF for the UE", { free "bindingInfo" (.such (isHeaderValue "3gpp-sbi-binding")) "binding indications of the callback URI" with needed := [[isAvailable "bindingInfo"]] }], []⟩,
  ⟨"PduSessionInfo", "5.4.4.78", [need "snssai" (one "Snssai") "slice of the PDU session in the serving PLMN", need "dnn" (one "Dnn") "DNN of the PDU session, after any replacement"], []⟩,
  ⟨"MutingExceptionInstructions", "5.4.4.83", [free "bufferedNotifs" (one "BufferedNotificationsAction") "what to do with buffered notifications", free "subscription" (one "SubscriptionAction") "what to do with the subscription"], []⟩,
  ⟨"MutingNotificationsSettings", "5.4.4.84", [free "maxNoOfNotif" (.whole none none) "most notifications kept while muted", free "durationBufferedNotif" (one "DurationSec") "seconds for which notifications are kept while muted"], []⟩,
  ⟨"VarRepPeriod", "5.4.4.87", [need "repPeriod" (one "DurationSec") "period of the reports", cond "percValueNfLoad" (.whole (some 0) (some 100)) "load of the producer in percent" [["the period depends on the load of the producer"]]], []⟩]

end FiveG.CommonData
