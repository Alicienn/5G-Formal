import FiveG.CommonData.Forms

/-! The enumerations of the common data types and what each value means (29.571 5.2.3, 5.3.3, 5.4.3), and what the values of some attributes mean, above all when they are absent (5.2.4, 5.4.4). -/
namespace FiveG.CommonData

/-- An enumeration: its values, each with its meaning in our words. `clause`: where 29.571 defines it.
From: 29.571 5.2.3, 29.571 5.4.3 -/
structure CommonEnumeration where
  name : String
  clause : String
  values : List (String × String)

def genericEnumerations : List CommonEnumeration := [
  ⟨"PatchOperation", "5.2.3.1", [("add", "JSON Patch add"), ("copy", "JSON Patch copy"), ("move", "JSON Patch move"), ("remove", "JSON Patch remove"), ("replace", "JSON Patch replace"), ("test", "JSON Patch test")]⟩,
  ⟨"UriScheme", "5.2.3.2", [("http", "the scheme of HTTP"), ("https", "the scheme of HTTPS")]⟩,
  ⟨"ChangeType", "5.2.3.3", [("ADD", "something new was added to the resource"), ("MOVE", "something went to another path of the resource"), ("REMOVE", "something was deleted from the resource"), ("REPLACE", "something received a new value")]⟩,
  ⟨"HttpMethod", "5.2.3.4", [("GET", "method GET"), ("POST", "method POST"), ("PUT", "method PUT"), ("DELETE", "method DELETE"), ("PATCH", "method PATCH"), ("OPTIONS", "method OPTIONS"), ("HEAD", "method HEAD"),
    ("CONNECT", "method CONNECT"), ("TRACE", "method TRACE")]⟩,
  ⟨"MatchingOperator", "5.2.3.6", [("FULL_MATCH", "the text is the one given"), ("MATCH_ALL", "every text matches"), ("STARTS_WITH", "the text begins with the one given"), ("NOT_START_WITH", "the text does not begin with the one given"),
    ("ENDS_WITH", "the text ends with the one given"), ("NOT_END_WITH", "the text does not end with the one given"), ("CONTAINS", "the text has the one given in it"), ("NOT_CONTAIN", "the text does not have the one given in it")]⟩,
  ⟨"UpfPacketInspectionFunctionality", "5.2.3.7", [("DEEP_PACKET_INSPECTION", "inspection of the higher layers"), ("MAC_FILTER_BASED_PACKET_DETECTION", "detection with MAC filters"), ("IP_FILTER_BASED_PACKET_DETECTION", "detection with IP filters")]⟩]

/-- Access, radio access and core networks, PDU sessions. -/
def accessEnumerations : List CommonEnumeration := [
  ⟨"AccessType", "5.4.3.1", [("3GPP_ACCESS", "3GPP access"), ("NON_3GPP_ACCESS", "non-3GPP access")]⟩,
  ⟨"RatType", "5.4.3.2", [("NR", "NR"), ("EUTRA", "wideband E-UTRA"), ("WLAN", "untrusted WLAN"), ("VIRTUAL", "the N3IWF does not know which technology"), ("NBIOT", "NB-IoT"), ("WIRELINE", "wireline"), ("WIRELINE_CABLE", "wireline, cable"),
    ("WIRELINE_BBF", "wireline, BBF"), ("LTE-M", "LTE-M"), ("NR_U", "NR in unlicensed bands"), ("EUTRA_U", "wideband E-UTRA in unlicensed bands"), ("TRUSTED_N3GA", "trusted non-3GPP"), ("TRUSTED_WLAN", "trusted WLAN"),
    ("UTRA", "UTRA"), ("GERA", "GERAN"), ("NR_LEO", "NR by a LEO satellite"), ("NR_MEO", "NR by a MEO satellite"), ("NR_GEO", "NR by a GEO satellite"), ("NR_OTHER_SAT", "NR by another satellite"), ("NR_REDCAP", "NR RedCap"),
    ("WB_E_UTRAN_LEO", "wideband E-UTRAN by a LEO satellite"), ("WB_E_UTRAN_MEO", "wideband E-UTRAN by a MEO satellite"), ("WB_E_UTRAN_GEO", "wideband E-UTRAN by a GEO satellite"), ("WB_E_UTRAN_OTHERSAT", "wideband E-UTRAN by another satellite"),
    ("NB_IOT_LEO", "NB-IoT by a LEO satellite"), ("NB_IOT_MEO", "NB-IoT by a MEO satellite"), ("NB_IOT_GEO", "NB-IoT by a GEO satellite"), ("NB_IOT_OTHERSAT", "NB-IoT by another satellite"), ("LTE_M_LEO", "LTE-M by a LEO satellite"),
    ("LTE_M_MEO", "LTE-M by a MEO satellite"), ("LTE_M_GEO", "LTE-M by a GEO satellite"), ("LTE_M_OTHERSAT", "LTE-M by another satellite"), ("NR_EREDCAP", "NR eRedCap"), ("HSPA_EVOLUTION", "HSPA Evolution")]⟩,
  ⟨"PduSessionType", "5.4.3.3", [("IPV4", "IPv4"), ("IPV6", "IPv6"), ("IPV4V6", "IPv4v6"), ("UNSTRUCTURED", "unstructured"), ("ETHERNET", "Ethernet")]⟩,
  ⟨"SscMode", "5.4.3.6", [("SSC_MODE_1", "SSC mode 1"), ("SSC_MODE_2", "SSC mode 2"), ("SSC_MODE_3", "SSC mode 3")]⟩,
  ⟨"DnaiChangeType", "5.4.3.7", [("EARLY", "told before the user plane path changes"), ("EARLY_LATE", "told before and after the user plane path changes"), ("LATE", "told after the user plane path changed")]⟩,
  ⟨"RestrictionType", "5.4.3.8", [("ALLOWED_AREAS", "the areas are allowed"), ("NOT_ALLOWED_AREAS", "the areas are not allowed")]⟩,
  ⟨"CoreNetworkType", "5.4.3.9", [("5GC", "5G core"), ("EPC", "EPC")]⟩,
  ⟨"LineType", "5.4.3.33", [("DSL", "DSL"), ("PON", "PON")]⟩,
  ⟨"TransportProtocol", "5.4.3.38", [("UDP", "UDP"), ("TCP", "TCP")]⟩,
  ⟨"SatelliteBackhaulCategory", "5.4.3.39", [("GEO", "GEO backhaul"), ("MEO", "MEO backhaul"), ("LEO", "LEO backhaul"), ("OTHER_SAT", "backhaul by another satellite"), ("DYNAMIC_GEO", "GEO backhaul, dynamic"), ("DYNAMIC_MEO", "MEO backhaul, dynamic"),
    ("DYNAMIC_LEO", "LEO backhaul, dynamic"), ("DYNAMIC_OTHER_SAT", "backhaul by another satellite, dynamic"), ("NON_SATELLITE", "no satellite backhaul towards the access network of the UE any more")]⟩,
  ⟨"DelayMeasurementProtocol", "5.4.3.45", [("TWAMP", "TWAMP"), ("OWAMP", "OWAMP"), ("STAMP", "STAMP"), ("OTHER", "a protocol that has no value of its own")]⟩]

/-- The state of a UE and of its traffic, authorizations, slices, and how notifications are handled. -/
def serviceEnumerations : List CommonEnumeration := [
  ⟨"UpIntegrity", "5.4.3.4", [("REQUIRED", "integrity protection for all the traffic is required"), ("PREFERRED", "integrity protection for all the traffic is preferred"), ("NOT_NEEDED", "no integrity protection")]⟩,
  ⟨"UpConfidentiality", "5.4.3.5", [("REQUIRED", "ciphering of all the traffic is required"), ("PREFERRED", "ciphering of all the traffic is preferred"), ("NOT_NEEDED", "no ciphering")]⟩,
  ⟨"PresenceState", "5.4.3.20", [("IN_AREA", "the UE is in the area, or enters it"), ("OUT_OF_AREA", "the UE is out of the area, or leaves it"), ("UNKNOWN", "nobody knows whether the UE is in the area"), ("INACTIVE", "the area is not active in the serving node")]⟩,
  ⟨"StationaryIndication", "5.4.3.21", [("STATIONARY", "the UE does not move"), ("MOBILE", "the UE moves")]⟩,
  ⟨"ScheduledCommunicationType", "5.4.3.23", [("DOWNLINK_ONLY", "only downlink"), ("UPLINK_ONLY", "only uplink"), ("BIDIRECTIONAL", "both directions")]⟩,
  ⟨"TrafficProfile", "5.4.3.25", [("SINGLE_TRANS_UL", "one packet, uplink"), ("SINGLE_TRANS_DL", "one packet, downlink"), ("DUAL_TRANS_UL_FIRST", "one packet uplink, then one downlink"), ("DUAL_TRANS_DL_FIRST", "one packet downlink, then one uplink"),
    ("MULTI_TRANS", "several packets")]⟩,
  ⟨"LcsServiceAuth", "5.4.3.27", [("LOCATION_ALLOWED_WITH_NOTIFICATION", "allowed, and the user is told"), ("LOCATION_ALLOWED_WITHOUT_NOTIFICATION", "allowed, and the user is not told"),
    ("LOCATION_ALLOWED_WITHOUT_RESPONSE", "the user is told and asked; without an answer, allowed"), ("LOCATION_RESTRICTED_WITHOUT_RESPONSE", "the user is told and asked; without an answer, refused"), ("NOTIFICATION_ONLY", "the user is only told"),
    ("NOTIFICATION_AND_VERIFICATION_ONLY", "the user is only told and asked")]⟩,
  ⟨"UeAuth", "5.4.3.28", [("AUTHORIZED", "the UE is authorized"), ("NOT_AUTHORIZED", "the UE is not authorized")]⟩,
  ⟨"DlDataDeliveryStatus", "5.4.3.29", [("BUFFERED", "the first matching downlink data is kept, with extended buffering"), ("TRANSMITTED", "the first matching downlink data goes out, after some was kept or dropped, since the UE became active"),
    ("DISCARDED", "the first matching downlink data is dropped: the buffering time is over or there is too much of it")]⟩,
  ⟨"AuthStatus", "5.4.3.32", [("EAP_SUCCESS", "slice authentication succeeded"), ("EAP_FAILURE", "slice authentication failed"), ("PENDING", "slice authentication goes on")]⟩,
  ⟨"NotificationFlag", "5.4.3.37", [("ACTIVATE", "events are notified as they come"), ("DEACTIVATE", "notification is muted"), ("RETRIEVAL", "the buffered events are asked for")]⟩,
  ⟨"BufferedNotificationsAction", "5.4.3.41", [("SEND_ALL", "send all that is buffered"), ("DISCARD_ALL", "drop all that is buffered"), ("DROP_OLD", "drop the oldest to make room")]⟩,
  ⟨"SubscriptionAction", "5.4.3.42", [("CLOSE", "end the subscription"), ("CONTINUE_WITH_MUTING", "keep the subscription, muted"), ("CONTINUE_WITHOUT_MUTING", "keep the subscription, no longer muted")]⟩,
  ⟨"SnssaiStatus", "5.4.3.43", [("AVAILABLE", "the slice becomes available"), ("UNAVAILABLE", "the slice becomes unavailable")]⟩,
  ⟨"TerminationIndication", "5.4.3.44", [("NEW_UES_TERMINATION", "the replacement of the slice ends for new UEs"), ("ALL_UES_TERMINATION", "the replacement of the slice ends for all UEs")]⟩,
  ⟨"CagProvisionOperation", "5.4.3.46", [("ADD", "add these CAGs to those configured"), ("REPLACE", "these CAGs take the place of those configured"), ("REMOVE", "take these CAGs out of those configured")]⟩]

def meaningsOf (l : List CommonEnumeration) : List CommonMeaning := l.flatMap fun e => e.values.map fun (v, m) => ⟨e.name, "", v, m⟩

/-- Simple types with values of a fixed meaning: months, days, and the area that is the whole PLMN. -/
def numberedMeanings : List CommonMeaning :=
  (["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"].zipIdx 1).map (fun (m, i) => ⟨"MonthOfYear", "", toString i, m⟩) ++
  (["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"].zipIdx 1).map fun (m, i) => ⟨"DayOfWeek", "", toString i, m⟩
def identityMeanings : List CommonMeaning := [
  ⟨"NsacSai", "", "ENTIRE_PLMN", "the NSACF serves the whole PLMN"⟩, ⟨"GroupServiceId", "", "1", "NAS congestion control for the group"⟩, ⟨"GroupServiceId", "", "2", "counting the UEs of the group that are in an area"⟩,
  ⟨"GroupServiceId", "", "3", "service of a 5G LAN for the group"⟩]

/-- A flag that is false when it is absent. -/
def flagOf (type field yes no : String) : List CommonMeaning := [⟨type, field, "true", yes⟩, ⟨type, field, "false", no⟩, ⟨type, field, "", no⟩]
def genericFlags : List CommonMeaning :=
  flagOf "Property" "required" "the property is required" "the property is not required" ++ flagOf "NfSignallingInfo" "unexpStatusInd" "the NF is at an unexpected status" "the NF is at no unexpected status"
/-- The attributes of the structured types of 5.4 that say something by their value, or by being absent. -/
def networkFlags : List CommonMeaning :=
  flagOf "EutraLocation" "ignoreTai" "tai is to be ignored" "tai counts" ++ flagOf "EutraLocation" "ignoreEcgi" "ecgi is to be ignored" "ecgi counts" ++ flagOf "NrLocation" "ignoreNcgi" "ncgi is to be ignored" "ncgi counts" ++
  ["atsssLL", "mptcp", "mpquic", "rttWithoutPmf", "mpquicIp", "mpquicE"].flatMap (fun n => flagOf "AtsssCapability" n "supported" "not supported") ++
  flagOf "BatteryIndication" "batteryInd" "the UE lives on a battery" "the UE does not live on a battery" ++ flagOf "BatteryIndication" "replaceableInd" "the battery can be replaced" "the battery cannot be replaced" ++
  flagOf "BatteryIndication" "rechargeableInd" "the battery can be charged" "the battery cannot be charged" ++
  flagOf "SACInfo" "uesWithPduSessionInd" "the UEs counted have a PDU session or a PDN connection" "the UEs counted are all those registered" ++
  ["VplmnOffloadingInfo", "LocalOffloadingManagementInfo"].flatMap (fun t => [⟨t, "allowedTraffic", "true", "the traffic described may be offloaded"⟩, ⟨t, "allowedTraffic", "", "the traffic described may be offloaded"⟩,
    ⟨t, "allowedTraffic", "false", "the traffic described may not be offloaded"⟩]) ++ [
  ⟨"N3gaLocation", "protocol", "UDP", "UDP"⟩, ⟨"N3gaLocation", "protocol", "TCP", "TCP"⟩, ⟨"N3gaLocation", "protocol", "", "UDP or TCP, it is not said which"⟩,
  ⟨"NgApCause", "group", "0", "radio network"⟩, ⟨"NgApCause", "group", "1", "transport"⟩, ⟨"NgApCause", "group", "2", "NAS"⟩, ⟨"NgApCause", "group", "3", "protocol"⟩, ⟨"NgApCause", "group", "4", "miscellaneous"⟩,
  ⟨"SnssaiExtension", "wildcardSd", "true", "every SD is supported with the SST"⟩, ⟨"ExtSnssai", "wildcardSd", "true", "every SD is supported with the SST"⟩,
  ⟨"MitigationInfo", "newUesInd", "true", "the replacement of the slice is for new UEs"⟩,
  ⟨"ServiceAreaRestriction", "areas", "[]", "nowhere"⟩, ⟨"WirelineServiceAreaRestriction", "areas", "[]", "nowhere"⟩, ⟨"CagProvisionInformation", "commonValidTimePeriodList", "[]", "no common period"⟩]
/-- What the absence of an attribute says, where no value of it means the same. -/
def absenceMeanings : List CommonMeaning := [
  ⟨"BackupAmfInfo", "guamiList", "", "the backup AMF can serve every GUAMI of the primary AMF"⟩, ⟨"ScheduledCommunicationTime", "daysOfWeek", "", "every day of the week"⟩, ⟨"VplmnOffloadingInfo", "vplmnId", "", "the PLMN that serves the UE"⟩,
  ⟨"SnssaiDnnItem", "dnnList", "", "all the DNNs of the slices listed"⟩, ⟨"SnssaiDnnItem", "snssaiList", "", "all the slices of the DNNs listed"⟩,
  ⟨"CagProvisionInformation", "provisionOperation", "", "these CAGs take the place of those configured"⟩, ⟨"SnssaiReplaceInfo", "mitigationInfo", "", "the replacement is for all registered UEs and for new ones"⟩]

end FiveG.CommonData
