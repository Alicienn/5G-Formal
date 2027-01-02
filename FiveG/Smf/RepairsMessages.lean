import FiveG.Smf.Api
import FiveG.Smf.Duties
import FiveG.Smf.Enumerations

/-! What the first readings found missing in the PDU session service of the SMF as a service: the operations on a PDU session in a V-SMF or an I-SMF, the URI of a new SM context, where the re-used data types come from, and what a V-SMF or an I-SMF may do with a timer that it received (29.502 6.1.3.7.4, 6.1.6). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-- What stands in the path of the request behind the URI that the V-SMF or the I-SMF gave for its PDU session, when there is something behind it. -/
def behindTheVisitedSession {a : String} (x : AmfSent a) : List (List String) := ((urisGivenFor x .notifyStatus).filterMap Http.Uri.read).filterMap fun u => if u.path.isPrefixOf x.request.path && u.path.length < x.request.path.length then some (x.request.path.drop u.path.length) else none

/-- Behind the URI that a V-SMF or an I-SMF gave for its PDU session, a request has `modify` or `transfer-mt-data` and nothing else, and its method is POST. OPTIONS is left aside. -/
abbrev visitedSessionHasTwoOperations : Rule (AmfSent "visited session has two operations") where
  sources := [⟨"29.502", "6.1.3.7.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && x.byNf && x.request.method != "OPTIONS" && !(behindTheVisitedSession x).isEmpty
  demands x := x.request.method == "POST" && (behindTheVisitedSession x).all fun p => onVisited.any fun o => !o.tail.isEmpty && o.tail == p
  respected := { sent := sessionAsk .updateVisited "{}", follows := some (sessionTurn .createSession "{\"vsmfPduSessionUri\":\"https://smf1.example.com/cb/7\"}" 201 "{}") }
  broken := { sent := { sessionAsk .updateVisited "{}" with request := { sessionRequest .updateVisited "{}" with path := ["cb", "7", "release"] } }, follows := some (sessionTurn .createSession "{\"vsmfPduSessionUri\":\"https://smf1.example.com/cb/7\"}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSessionHasTwoOperations.watch : Watch visitedSessionHasTwoOperations where read := amfMessages "visited session has two operations"

def rootWithinTheNetwork : String := "root of the URI of the SM context for requests within the network"

/-- The Location header of the answer that creates an SM context has a URI for the requests within the network, also when the SMF has another root for those between networks. `known`: this root. -/
abbrev newContextHasItsUriWithinTheNetwork : Rule (AmfSent "new context has its uri within the network") where
  sources := [⟨"29.502", "6.1.6.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := grants x [.createContext] && isSentBy x "SMF" && x.status == 201 && !(x.known rootWithinTheNetwork).isEmpty
  demands x := (x.known rootWithinTheNetwork).any fun r => (x.header "location").any fun l => l.startsWith (r ++ "/")
  respected := { sent := sessionAnswer .createContext 201 "{}" (headers := [("location", "https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) (facts := [.known rootWithinTheNetwork "https://smf1.example.com"]) }
  broken := { sent := sessionAnswer .createContext 201 "{}" (headers := [("location", "https://smf1.ipx.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) (facts := [.known rootWithinTheNetwork "https://smf1.example.com"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextHasItsUriWithinTheNetwork.watch : Watch newContextHasItsUriWithinTheNetwork where read := amfMessages "new context has its uri within the network"

/-- The data types that the service takes from the common data types of 29.571.
From: 29.502 6.1.6.1 -/
def sessionTypesOf29571 : List String := [
  "Uint32", "Ipv4Addr", "Ipv6Prefix", "Uri", "Supi", "Pei", "Gpsi", "AccessType", "SupportedFeatures", "Qfi", "PduSessionId", "PduSessionType", "Ambr", "5Qi", "Arp",
  "ReflectiveQoSAttribute", "Dynamic5Qi", "NonDynamic5Qi", "PacketLossRate", "NotificationControl", "Dnn", "Snssai", "NfInstanceId", "UserLocation", "TimeZone", "ProblemDetails",
  "UpSecurity", "RefToBinaryData", "Guami", "BackupAmfInfo", "PresenceState", "TraceData", "PlmnId", "RatType", "NgApCause", "5GMmCause", "DurationSec", "AdditionalQosFlowInfo",
  "NfGroupId", "SecondaryRatUsageReport", "SecondaryRatUsageInfo", "Dnai", "PlmnIdNid", "SmallDataRateStatus", "ApnRateStatus", "StationaryIndication", "ScheduledCommunicationTime",
  "ScheduledCommunicationType", "TrafficProfile", "BatteryIndication", "NfSetId", "MoExpDataCounter", "DddTrafficDescriptor", "NfServiceSetId", "RedirectResponse", "ServerAddressingInfo",
  "PcfUeCallbackInfo", "SatelliteBackhaulCategory", "Uint16", "GeoSatelliteId", "Uinteger", "VplmnOffloadingInfo", "GroupId", "OffloadIdentifier", "Ipv4AddressRange", "Ipv6AddressRange",
  "Fqdn", "PduSetQosPara", "SmfChargingId", "Int32", "VplmnDlAmbr", "UeLevelMeasurementsConfiguration", "LocalOffloadingManagementInfo", "SatelliteId", "Bitrate"]
/-- The specification that defines a re-used data type which `sessionTypesFromElsewhere` does not have. -/
def originOfCommonType (type : String) : Option String := if type == "ServiceName" then some "29.510" else if sessionTypesOf29571.contains type then some "29.571" else none

/-- ServiceName is the type of 29.510, and the other re-used types of `sessionTypesOf29571` are those of 29.571. `about`: the type; `known`: the specification. -/
abbrev commonTypesComeFromTheirSpecification : Rule (AmfDeed "common types come from their specification") where
  sources := [⟨"29.502", "6.1.6.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && (originOfCommonType x.about).isSome && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => originOfCommonType x.about == some s
  respected := { nfType := "SMF", deed := "takes a data type from a specification", about := "ServiceName", known := [("specification", "29.510")], done := true }
  broken := { nfType := "SMF", deed := "takes a data type from a specification", about := "ServiceName", known := [("specification", "29.571")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonTypesComeFromTheirSpecification.watch : Watch commonTypesComeFromTheirSpecification where read := amfDeeds "common types come from their specification"

/-- What a V-SMF or an I-SMF may do with a timer that the anchor SMF gave.
From: 29.502 6.1.6.2.14, 29.502 6.1.6.2.15 -/
def timersToUse : List CommonDuty := [
  ⟨"uses the value of backOffTimer when it rejects the NAS message of the UE", [[visitedPart, "an error of an update from the anchor SMF gave backOffTimer"]]⟩,
  ⟨"sets the inactivity timer of the N9 forwarding tunnel at its branching point or uplink classifier from n9InactivityTimer", [["it is the I-SMF", "both sides support N9FSC", "the anchor SMF gave n9InactivityTimer"]]⟩]

/-- A V-SMF or an I-SMF may use the back-off timer from an error of the anchor SMF when it rejects the NAS message of the UE, and an I-SMF may set the inactivity timer of an N9 forwarding tunnel from the one that the anchor SMF gave (`timersToUse`). -/
abbrev visitedSmfMayUseTheseTimers : Rule (AmfDeed "visited smf may use these timers") where
  sources := [⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue timersToUse
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the value of backOffTimer when it rejects the NAS message of the UE", told := [(visitedPart, true), ("an error of an update from the anchor SMF gave backOffTimer", true)], done := true }
  broken := { nfType := "SMF", deed := "uses the value of backOffTimer when it rejects the NAS message of the UE", told := [(visitedPart, true), ("an error of an update from the anchor SMF gave backOffTimer", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSmfMayUseTheseTimers.watch : Watch visitedSmfMayUseTheseTimers where read := amfDeeds "visited smf may use these timers"

end FiveG.Smf
