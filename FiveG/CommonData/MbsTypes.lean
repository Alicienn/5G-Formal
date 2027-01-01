import FiveG.CommonData.QosTypes

/-! The common data types about multicast and broadcast services (29.571 5.9). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- How many bytes a base64 text stands for. -/
def bytesIn (s : String) : Nat := let cs := s.toList; cs.length / 4 * 3 - (cs.reverse.takeWhile (· == '=')).length
/-- So many bytes, in base64. -/
def bytesOf (n : Nat) : CommonForm := .such fun s => isBase64 s && bytesIn s == n

def mbsSimpleTypes : List (String × CommonForm) := [
  ("AreaSessionId", one "Uint16"), ("AreaSessionPolicyId", one "Uint16"), ("MbsFsaId", .such (hexIn 6 6)), ("IntendedServiceArea", one "Bytes"), ("AssociatedSessionId", .either (one "Ssm") words)]
/-- What is needed to recognize a value of the types of 29.514 that the tables of 5.9 use. -/
def mbsTypesFromElsewhere : List (String × CommonForm) := [("ReservPriority", words), ("AfAppId", words), ("FlowDescription", words), ("MediaType", words), ("CodecData", words)]
def mbsEnumerations : List CommonEnumeration := [
  ⟨"MbsServiceType", "5.9.3.1", [("MULTICAST", "multicast"), ("BROADCAST", "broadcast")]⟩,
  ⟨"MbsSessionActivityStatus", "5.9.3.2", [("ACTIVE", "the session is active"), ("INACTIVE", "the session is not active")]⟩,
  ⟨"MbsSessionEventType", "5.9.3.3", [("MBS_REL_TMGI_EXPIRY", "the session is released because its TMGI expired"), ("BROADCAST_DELIVERY_STATUS", "the delivery of the broadcast session changes its status"),
    ("INGRESS_TUNNEL_ADD_CHANGE", "the ingress tunnel address changes")]⟩,
  ⟨"BroadcastDeliveryStatus", "5.9.3.4", [("STARTED", "the session started"), ("TERMINATED", "the session ended")]⟩,
  ⟨"NrRedCapUeInfo", "5.9.3.5", [("NR_REDCAP_UE_ONLY", "only RedCap UEs and eRedCap UEs are expected"), ("BOTH_NR_REDCAP_UE_AND_NON_REDCAP_UE", "every kind of UE is expected"),
    ("NON_REDCAP_UE_ONLY", "only UEs that are neither RedCap nor eRedCap are expected")]⟩]

def inRequest : String := "the value stands in a request"
def inResponse : String := "the value stands in a response"
def creationAnswer : String := "it answers the creation of an MBS session with success"
def isDependent : String := "the MBS session is location dependent"
def isLocal : String := "the MBS session is local"
def overN33 : String := "the value goes over N33"
def notOverN33 : String := "the value goes over another interface than N33"
def areaReduced : String := "the service area asked for the session is not all inside the service area of one MB-SMF"
def outsideCreation : String := "the subscription is not inside a request to create an MBS session"
def noKeyRequest : String := "it is not a request of the MBSTF to the MBSF for an updated MSK"
/-- An attribute that only a request gives, although its presence is M. -/
def needInRequest (name : String) (form : CommonForm) (says : String) : CommonAttribute := cond name form says [[inRequest]]

/-- `MbsSession` and `MbsSessionSubscription` describe a resource: which of their attributes go in a request alone or in a response alone is in `requestOnly` and `responseOnly`.
In `MbsKeyInfo` the OpenAPI description writes `mskId` and `mtkId` for the `mskID` and `mtkID` of the table. Either is taken. -/
def mbsTypes : List CommonType := [
  ⟨"MbsSessionId", "5.9.4.1", [loose "tmgi" (one "Tmgi") "TMGI of the session", loose "ssm" (one "Ssm") "SSM of the session", free "nid" (one "Nid") "network that gives the TMGI its meaning in an SNPN"], [.someOf ["tmgi", "ssm"]]⟩,
  ⟨"Tmgi", "5.9.4.2", [need "mbsServiceId" (.such (hexIn 6 6)) "MBS service", need "plmnId" (one "PlmnId") "PLMN"], []⟩,
  ⟨"Ssm", "5.9.4.3", [need "sourceIpAddr" (one "IpAddr") "address of the source of the service", need "destIpAddr" (one "IpAddr") "address to which the service is sent"], []⟩,
  ⟨"MbsServiceArea", "5.9.4.4", [loose "ncgiList" (many "NcgiTai") "cells of the service area", loose "taiList" (many "Tai") "tracking areas of the service area",
    free "intendedServAreaList" (many "IntendedServiceArea") "intended service areas of a non-terrestrial network"], [.someOf ["ncgiList", "taiList"]]⟩,
  ⟨"NcgiTai", "5.9.4.5", [need "tai" (one "Tai") "tracking area of the cells", need "cellList" (many "Ncgi") "cells"], []⟩,
  ⟨"MbsSession", "5.9.4.6", [loose "mbsSessionId" (one "MbsSessionId") "identity of the session", loose "tmgiAllocReq" .flagValue "whether a TMGI is asked for",
    cond "tmgi" (one "Tmgi") "TMGI allocated" [[creationAnswer, "the request had tmgiAllocReq with true"]], cond "expirationTime" (one "DateTime") "when the TMGI expires" [[creationAnswer, "the request had tmgiAllocReq with true"]],
    needInRequest "serviceType" (one "MbsServiceType") "kind of service", free "locationDependent" .flagValue "whether the session is location dependent",
    cond "areaSessionId" (one "AreaSessionId") "area session identifier given by the MB-SMF" [[creationAnswer, "the request had locationDependent with true"]], free "ingressTunAddrReq" .flagValue "whether an ingress address is asked for",
    cond "ingressTunAddr" (many "TunnelAddress") "ingress addresses allocated" [[creationAnswer, "the request had ingressTunAddrReq with true"]],
    cond "ssm" (one "Ssm") "SSM of the transport" [[inRequest, "multicast transport applies over N6mb", "the session is not identified by the SSM"]],
    offer "mbsServiceArea" (one "MbsServiceArea") "service area" [[isDependent], [isLocal]], offer "extMbsServiceArea" (one "ExternalMbsServiceArea") "service area for a party outside" [[isDependent, overN33], [isLocal, overN33]],
    cond "redMbsServArea" (one "MbsServiceArea") "reduced service area" [[inResponse, areaReduced, notOverN33]],
    { name := "extRedMbsServArea", form := one "ExternalMbsServiceArea", says := "reduced service area for a party outside", needed := [[inResponse, areaReduced, overN33]], barred := [(overN33, false), (notOverN33, true)] },
    free "dnn" (one "Dnn") "DNN", free "snssai" (one "Snssai") "slice", free "activationTime" (one "DateTime") "start of the session, in the deprecated attribute", free "startTime" (one "DateTime") "start of the session",
    free "terminationTime" (one "DateTime") "end of the session", free "mbsServInfo" (one "MbsServiceInfo") "service information", free "mbsSessionSubsc" (one "MbsSessionSubscription") "subscription asked for with the session",
    free "activityStatus" (one "MbsSessionActivityStatus") "whether the session is active", free "anyUeInd" .flagValue "whether every UE may join", free "mbsFsaIdList" (many "MbsFsaId") "frequency selection areas",
    free "associatedSessionId" (one "AssociatedSessionId") "identity common to the sessions with the same content", free "nrRedCapUeInfo" (one "NrRedCapUeInfo") "kinds of UE expected"],
    [.someOf ["mbsSessionId", "tmgiAllocReq"], .neverBoth "redMbsServArea" "extRedMbsServArea", .shuts "serviceType" ["BROADCAST"] ["activityStatus", "anyUeInd"], .shuts "serviceType" ["MULTICAST"] ["mbsFsaIdList"]]⟩,
  ⟨"MbsSessionSubscription", "5.9.4.7", [cond "mbsSessionId" (one "MbsSessionId") "session of the subscription" [[outsideCreation]], cond "areaSessionId" (one "AreaSessionId") "area session of the subscription" [[outsideCreation, isDependent]],
    need "eventList" (many "MbsSessionEvent") "events subscribed", needInRequest "notifyUri" (one "Uri") "where notifications go", free "notifyCorrelationId" words "notification correlation identifier",
    free "expiryTime" (one "DateTime") "end of the subscription", cond "nfcInstanceId" (one "NfInstanceId") "NF instance of the consumer" [[inRequest, isAvailable "nfcInstanceId"]],
    cond "mbsSessionSubscUri" (one "Uri") "URI of the subscription" [[creationAnswer, "the request asked for a subscription to events of the session", "the subscription was created"]]], []⟩,
  ⟨"MbsSessionEventReportList", "5.9.4.8", [need "eventReportList" (many "MbsSessionEventReport") "events to report",
    cond "notifyCorrelationId" words "notification correlation identifier" [["the subscription has a notification correlation identifier"]]], []⟩,
  ⟨"MbsSessionEvent", "5.9.4.9", [need "eventType" (one "MbsSessionEventType") "event"], []⟩,
  ⟨"MbsSessionEventReport", "5.9.4.10", [need "eventType" (one "MbsSessionEventType") "event", { name := "timeStamp", form := one "DateTime", says := "when the event came", wanted := [[isAvailable "when the event came"]] },
    loose "ingressTunAddrInfo" (one "IngressTunAddrInfo") "new ingress addresses", loose "broadcastDelStatus" (one "BroadcastDeliveryStatus") "status of the delivery"],
    [.calls "eventType" ["INGRESS_TUNNEL_ADD_CHANGE"] ["ingressTunAddrInfo"], .calls "eventType" ["BROADCAST_DELIVERY_STATUS"] ["broadcastDelStatus"]]⟩,
  ⟨"ExternalMbsServiceArea", "5.9.4.11", [loose "geographicAreaList" (many "GeographicArea") "geographic areas", loose "civicAddressList" (many "CivicAddress") "civic addresses"], [.oneOnly ["geographicAreaList", "civicAddressList"]]⟩,
  ⟨"MbsSecurityContext", "5.9.4.12", [need "keyList" (.mapFrom (.such fun s => s.toList.length ≤ 32) (one "MbsKeyInfo")) "keys and their identities"], []⟩,
  ⟨"MbsKeyInfo", "5.9.4.13", [need "keyDomainId" (bytesOf 3) "key domain", loose "mskID" (bytesOf 4) "identity of the MSK", loose "mskId" (bytesOf 4) "identity of the MSK",
    { name := "msk", form := bytesOf 16, says := "the MSK", needed := [[noKeyRequest]], barred := [(noKeyRequest, false)] }, free "mskLifetime" (one "DateTime") "end of the MSK",
    loose "mtkID" (bytesOf 2) "identity of the MTK", loose "mtkId" (bytesOf 2) "identity of the MTK", held "mtk" (bytesOf 16) "the MTK"], [.oneOnly ["mskID", "mskId"], .neverBoth "mtkID" "mtkId"]⟩,
  ⟨"IngressTunAddrInfo", "5.9.4.14", [need "ingressTunAddr" (many "TunnelAddress") "ingress addresses that replace the earlier ones"], []⟩,
  ⟨"MbsServiceAreaInfo", "5.9.4.15", [need "areaSessionId" (one "AreaSessionId") "area session identifier", need "mbsServiceArea" (one "MbsServiceArea") "service area"], []⟩,
  ⟨"MbsServiceInfo", "5.9.4.16", [need "mbsMediaComps" (.mapFrom words (one "MbsMediaCompRm")) "media components", free "mbsSdfResPrio" (one "ReservPriority") "reservation priority of the components", free "afAppId" (one "AfAppId") "application of the AF",
    free "mbsSessionAmbr" (one "BitRate") "AMBR that the session needs"], []⟩,
  ⟨"MbsMediaComp", "5.9.4.17", [need "mbsMedCompNum" (.whole none none) "number of the component", free "mbsFlowDescs" (many "FlowDescription") "downlink flows", free "mbsSdfResPrio" (one "ReservPriority") "reservation priority of the component",
    free "mbsMediaInfo" (one "MbsMediaInfo") "what the media are", free "qosRef" words "QoS defined beforehand", free "mbsQoSReq" (one "MbsQoSReq") "QoS that the component needs"],
    [.neverBoth "mbsMediaInfo" "qosRef", .neverBoth "mbsMediaInfo" "mbsQoSReq", .neverBoth "qosRef" "mbsQoSReq"]⟩,
  ⟨"MbsQoSReq", "5.9.4.19", [need "5qi" (one "5Qi") "5QI that is needed", free "guarBitRate" (one "BitRate") "guaranteed bit rate that is needed", free "maxBitRate" (one "BitRate") "highest bit rate that is needed",
    { name := "averWindow", form := one "AverWindow", says := "averaging window", barred := [("the QoS flow is GBR, delay critical or not", false)] }, free "reqMbsArp" (one "Arp") "ARP asked for"], []⟩,
  ⟨"MbsMediaInfo", "5.9.4.20", [free "mbsMedType" (one "MediaType") "type of the media", free "maxReqMbsBwDl" (one "BitRate") "highest bandwidth asked for", free "minReqMbsBwDl" (one "BitRate") "lowest bandwidth asked for",
    free "codecs" (.listFrom 1 (some 2) (one "CodecData")) "codecs"], []⟩]
def nullableMbsObjects : List (String × String) := [("MbsMediaCompRm", "MbsMediaComp")]

/-- The attributes that the text marks as written but not read: they go in requests. -/
def requestOnly : List (String × List String) := [
  ("MbsSession", ["tmgiAllocReq", "serviceType", "ingressTunAddrReq", "ssm", "mbsServiceArea", "extMbsServiceArea", "dnn", "snssai", "anyUeInd"]), ("MbsSessionSubscription", ["notifyUri", "notifyCorrelationId", "nfcInstanceId"])]
/-- Those that it marks as read but not written: they go in responses. -/
def responseOnly : List (String × List String) := [
  ("MbsSession", ["tmgi", "expirationTime", "areaSessionId", "ingressTunAddr", "redMbsServArea", "extRedMbsServArea"]), ("MbsSessionSubscription", ["mbsSessionSubscUri"])]

def mbsFlags : List CommonMeaning :=
  flagOf "MbsSession" "tmgiAllocReq" "a TMGI is asked for" "no TMGI is asked for" ++ flagOf "MbsSession" "locationDependent" "the session is location dependent" "the session is not location dependent" ++
  flagOf "MbsSession" "ingressTunAddrReq" "an ingress address is asked for" "no ingress address is asked for" ++ flagOf "MbsSession" "anyUeInd" "every UE may join the session" "the session is not open to every UE"
/-- A location dependent session is marked as one. -/
def mbsCases : List CommonCase := [⟨"MbsSession", "locationDependent", [isDependent], ["true"]⟩]

end FiveG.CommonData
