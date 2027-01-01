import FiveG.CommonData.QosTypes

/-! The common data types about the IMS and its data channels (29.571 5.11). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- The name of a hash function, a white space, and two or more pairs of hexadecimal digits in upper case with colons between them. -/
def isFingerprint (s : String) : Bool :=
  let blank (c : Char) : Bool := c == ' ' || c == '\t'
  let name := s.toList.takeWhile fun c => !blank c; let pairs := cut ':' (String.ofList (s.toList.drop (name.length + 1)))
  ["SHA-1", "SHA-224", "SHA-256", "SHA-384", "SHA-512", "MD5", "MD2"].contains (String.ofList name) && 2 ≤ pairs.length && pairs.all fun p => hexIn 2 2 p && p.toList.all fun c => !c.isLower
/-- `sip:`, a user, an at sign and a name of two labels or more, the last one of two small letters or more; or `tel:+` and 5 to 15 digits. -/
def isImsIdentity (s : String) : Bool :=
  (after "tel:+" s).any (charsIn Char.isDigit 5 15) || (after "sip:" s).any fun r => match cut '@' (String.ofList r) with
    | [user, host] => user != "" && user.toList.all (fun c => isAlnum c || "_-.!~*()&=+$,;?/".toList.contains c) &&
      let l := cut '.' host; 2 ≤ l.length && l.getLast?.any (fun t => charsIn (fun c => 'a' ≤ c && c ≤ 'z') 2 1000 t.toList) && l.dropLast.all fun t => charsIn (fun c => isAlnum c || c == '-') 2 1000 t.toList && t.toList.head?.any isAlnum
    | _ => false

def imsSimpleTypes : List (String × CommonForm) := [
  ("Fingerprint", .such isFingerprint), ("MediaId", words), ("MaxMessageSize", .whole (some 0) none), ("SessionId", words), ("TlsId", .such fun s => charsIn (fun c => isAlnum c || "+/_-".toList.contains c) 20 255 s.toList),
  ("ImsTranspInfo", .anyObject)]
def imsEnumerations : List CommonEnumeration := [
  ⟨"MediaResourceType", "5.11.3.1", [("DC", "data channel"), ("AUDIO", "audio"), ("VIDEO", "video")]⟩,
  ⟨"MediaProxy", "5.11.3.2", [("HTTP_PROXY", "HTTP proxy"), ("UDP_PROXY", "UDP proxy"), ("DC_APPLICATION_PROXY", "proxy of data channel applications")]⟩,
  ⟨"SecuritySetup", "5.11.3.3", [("ACTIVE", "the endpoint opens the connection"), ("PASSIVE", "the endpoint takes the connection that the other opens"), ("ACTPASS", "the endpoint is ready to open the connection or to take it")]⟩,
  ⟨"BdcUsedBy", "5.11.3.4", [("SENDER", "the UE that sends the SDP uses the bootstrap data channel"), ("RECEIVER", "the bootstrap data channel is for the UE that receives the SDP")]⟩,
  ⟨"AdcEndpointType", "5.11.3.5", [("UE", "the other end is the peer UE"), ("SERVER", "the other end is the application server")]⟩,
  ⟨"ImsEvent", "5.11.3.6", [("ADC_ESTABLISHMENT", "an application data channel is set up"), ("ADC_RELEASE", "an application data channel is released"), ("BDC_ESTABLISHMENT", "a bootstrap data channel is set up"),
    ("BDC_RELEASE", "a bootstrap data channel is released"), ("ADC_IWK_ESTABLISHMENT", "an application data channel that needs interworking is set up")]⟩,
  ⟨"AdcStatus", "5.11.3.7", [("ADC_ESTABLISHED", "the application data channel is set up"), ("ADC_RELEASED", "the application data channel is released"), ("ADC_IWK_ESTABLISHED", "the application data channel is set up and needs interworking")]⟩,
  ⟨"BdcStatus", "5.11.3.8", [("BDC_ESTABLISHED", "the bootstrap data channel is set up"), ("BDC_RELEASED", "the bootstrap data channel is released")]⟩,
  ⟨"ImsReportMode", "5.11.3.9", [("ON_EVENT_DETECTION", "a report when the event is detected"), ("PERIODIC", "a report at regular times")]⟩,
  ⟨"RenderingMode", "5.11.3.10", [("UE_CENTRIC", "the UE renders the avatar"), ("NET_CENTRIC_MF", "the network renders the avatar, in the MF"), ("NET_CENTRIC_DCAS", "the network renders the avatar, in the DCAS")]⟩]
def nullableImsTypes : List (String × String) := [("MediaIdRm", "MediaId")]

def portNumber : CommonForm := .whole (some 0) (some 65535)
def overDtls : String := "the connection uses DTLS"
def texts : CommonForm := .listFrom 1 none words
/-- The report of an IMS event gives the event in `imsevent` in its table, and in `imsEvent` in the OpenAPI description. Either is taken. -/
def channelTypes : List CommonType := [
  ⟨"DcEndpoint", "5.11.4.1", [free "sctpPort" portNumber "SCTP port of the data channel", free "fingerprint" (one "Fingerprint") "fingerprint of the certificate, in the deprecated attribute", free "fingerprints" (many "Fingerprint") "fingerprints of the certificates",
    free "tlsId" (one "TlsId") "TLS identity", free "securitySetup" (one "SecuritySetup") "which end opens the DTLS association"], []⟩,
  ⟨"DcStream", "5.11.4.2", [need "streamId" portNumber "the stream", free "subprotocol" words "subprotocol of the stream", free "order" .flagValue "whether the messages come in order", free "maxRetry" (.whole none none) "how often a message is sent again",
    free "maxTime" (.whole none none) "milliseconds during which a message may be sent", free "priority" (.whole none none) "priority of the data channel"], [.neverBoth "maxRetry" "maxTime"]⟩,
  ⟨"ReplaceHttpUrl", "5.11.4.3", [need "replaceHttpUrl" (one "Uri") "URL that replaces the one of the stream", need "streamId" (.either (.whole (some 0) (some 0)) (.whole (some 100) (some 100))) "the stream"], []⟩,
  ⟨"Endpoint", "5.11.4.4", [need "ip" (one "IpAddr") "IP address of the endpoint", need "transport" (one "TransportProtocol") "transport protocol", need "portNumber" (one "Uinteger") "port of the endpoint"], []⟩,
  ⟨"AppBindingInfo", "5.11.4.5", [need "applicationId" words "the application", free "plmnId" (one "NetworkId") "the PLMN", free "appDcInfo" (one "AppDcInfo") "the other end of an application data channel, in the deprecated attribute",
    free "appDcInfoList" (many "AppDcInfo") "the other ends of the application data channels"], []⟩,
  ⟨"AppDcInfo", "5.11.4.6", [need "streamId" (.whole none none) "stream of the data channel", free "adcEndpointType" (one "AdcEndpointType") "kind of the other end"], []⟩,
  ⟨"MdcEndpoint", "5.11.4.7", [need "ip" (one "IpAddr") "IP address of the endpoint", need "portNumber" (one "Uinteger") "port over IP", cond "sctpPort" portNumber "SCTP port over DTLS" [["the connection is SCTP over DTLS"]],
    cond "fingerprint" (one "Fingerprint") "fingerprint of the certificate, in the deprecated attribute" [[overDtls]], cond "fingerprints" (many "Fingerprint") "fingerprints of the certificates" [[overDtls]], loose "tlsId" (one "TlsId") "TLS identity",
    offer "securitySetup" (one "SecuritySetup") "which end opens the DTLS association" [[overDtls]]], []⟩,
  ⟨"AudioVideoMedia", "5.11.4.24", [need "transportProto" words "transport in the m line of the SDP", need "fmt" (.whole none none) "format in the m line of the SDP", free "codec" words "encoding name in the rtpmap attribute",
    free "clockRate" (one "Uinteger") "clock rate in the rtpmap attribute", free "channels" (one "Uinteger") "channels in the rtpmap attribute", free "formatParams" (.listFrom 0 none words) "values of the fmtp attributes of the media"], []⟩]
def adcEvents : List String := ["ADC_ESTABLISHMENT", "ADC_RELEASE", "ADC_IWK_ESTABLISHMENT"]
def imsEventTypes : List CommonType := [
  ⟨"ImsReportingOptions", "5.11.4.8", [free "reportMode" (one "ImsReportMode") "when reports are sent", offer "oneTimeReport" .flagValue "whether one report is enough" [["an immediate report is requested"]],
    free "oneTimeNotification" .flagValue "whether one notification is enough", loose "maxNumOfReports" (.whole none none) "most reports", loose "reportPeriod" (one "DurationSec") "seconds between two reports",
    cond "expiry" (one "DateTime") "when monitoring ends" [["the value stands in a response to a subscription", "the policy of the operator makes the IMS AS give an expiry time"]]],
    [.neverBoth "reportMode" "oneTimeReport", .neverBoth "maxNumOfReports" "oneTimeReport", .calls "reportMode" ["PERIODIC"] ["reportPeriod"], .callsOne "reportMode" ["PERIODIC"] ["maxNumOfReports", "expiry"]]⟩,
  ⟨"ImsEventConfiguration", "5.11.4.9", [need "imsEvent" (one "ImsEvent") "event subscribed", free "eventInfo" (one "EventInformation") "more about the event", free "reqCurrentStatus" .flagValue "whether the present status is asked for",
    free "imsEventFilters" (many "ImsEventFilter") "filters of the event"], []⟩,
  ⟨"EventInformation", "5.11.4.10", [free "imsTranspEventConfig" (one "ImsTranspInfo") "configuration of the event that is passed on as it is"], []⟩,
  ⟨"ImsEventFilter", "5.11.4.11", [free "callingId" (.such isImsIdentity) "public identity of the calling subscriber", free "calledId" (.such isImsIdentity) "public identity of the called subscriber",
    free "appBindingInfo" (one "AppBindingInfo") "binding of the data channel application", free "sessionId" (one "SessionId") "the IMS session", free "imsTranspFilter" (one "ImsTranspInfo") "filter that is passed on as it is"], []⟩,
  ⟨"ImsEventReport", "5.11.4.12", [loose "imsevent" (one "ImsEvent") "event reported", loose "imsEvent" (one "ImsEvent") "event reported", free "referenceId" (one "ReferenceId") "reference of the event",
    free "eventReport" (one "ImsEventReportInfo") "what the report says", free "sessionId" (one "SessionId") "the IMS session"], [.oneOnly ["imsevent", "imsEvent"]]⟩,
  ⟨"ImsEventReportInfo", "5.11.4.13", [free "adcReport" (one "AdcReport") "report of an application data channel", free "bdcReport" (one "BdcReport") "report of a bootstrap data channel",
    free "imsTranspEventReport" (one "ImsTranspInfo") "report that is passed on as it is"], []⟩,
  ⟨"AdcReport", "5.11.4.14", [need "adcStatus" (one "AdcStatus") "status of the channel", loose "callingId" (.such isImsIdentity) "public identity of the calling subscriber"], [.calls "adcStatus" ["ADC_IWK_ESTABLISHED"] ["callingId"]]⟩,
  ⟨"BdcReport", "5.11.4.15", [need "bdcStatus" (one "BdcStatus") "status of the channel"], []⟩]
/-- What the network tells of a caller. Each attribute of the last six types holds a property of a jCard. `uid` is a URI in its table, which adds that it may be a free text: any text is taken. -/
def callerTypes : List CommonType := [
  ⟨"RcdProperties", "5.11.4.16", [free "rcdSrvAddr" (one "ServerAddressingInfo") "server of the data about the subscriber", free "rcdUrl" (one "Uri") "URL of the data about the subscriber", free "rcdInfo" (one "RcdInformation") "data about the subscriber"], []⟩,
  ⟨"RcdInformation", "5.11.4.17", [need "identifProps" (one "IdentificationProperties") "who it is", free "delvAddrProps" (one "DeliveringAddrProperties") "addresses for delivery", free "commsProps" (one "CommunicationsProperties") "ways to communicate",
    free "geogrProps" (one "GeographicalProperties") "where it is", free "organProps" (one "OrganizationalProperties") "organization", free "explanProps" (one "ExplanatoryProperties") "other information"], []⟩,
  ⟨"IdentificationProperties", "5.11.4.18", [need "fns" texts "property fn", free "nProp" words "property n", free "nickNames" texts "property nickname", free "photos" (many "Uri") "property photo"], []⟩,
  ⟨"DeliveringAddrProperties", "5.11.4.19", [free "adrs" texts "property adr"], []⟩,
  ⟨"CommunicationsProperties", "5.11.4.20", [free "tels" texts "property tel", free "emails" texts "property email", free "langs" texts "property lang"], []⟩,
  ⟨"GeographicalProperties", "5.11.4.21", [free "tzs" texts "property tz", free "geos" (many "Uri") "property geo"], []⟩,
  ⟨"OrganizationalProperties", "5.11.4.22", [free "titles" texts "property title", free "roles" texts "property role", free "logos" (many "Uri") "property logo", free "orgs" texts "property org"], []⟩,
  ⟨"ExplanatoryProperties", "5.11.4.23", [free "categories" texts "property categories", free "notes" texts "property note", free "sounds" (many "Uri") "property sound", free "uid" words "property uid", free "urls" (many "Uri") "property url",
    need "version" words "property version"], []⟩]

def channelMeanings : List CommonMeaning := [
  ⟨"DcStream", "order", "true", "messages come in order"⟩, ⟨"DcStream", "order", "false", "messages may come out of order"⟩, ⟨"DcStream", "maxRetry", "", "0"⟩, ⟨"DcStream", "maxTime", "", "0"⟩, ⟨"DcStream", "priority", "", "256"⟩,
  ⟨"ImsReportingOptions", "reportMode", "", "a report when the event is detected"⟩] ++
  flagOf "ImsReportingOptions" "oneTimeReport" "one notification or status report" "notifications go on after the immediate report" ++ flagOf "ImsReportingOptions" "oneTimeNotification" "one notification" "notifications go on" ++
  flagOf "ImsEventConfiguration" "reqCurrentStatus" "the present status is asked for in the response" "the present status is not asked for"

end FiveG.CommonData
