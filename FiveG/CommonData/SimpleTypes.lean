import FiveG.CommonData.Forms

/-! The common data types that are not objects: what values each has (29.571 5.2.2, 5.3.2, 5.4.2), and the texts that stand for objects in the keys of maps (5.4.4). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- The simple types for generic usage, from `Binary` to `Fqdn`, and the two lists of 5.2.4.4 and 5.2.3.5 that have no attribute of their own. -/
def genericSimpleTypes : List (String × CommonForm) := [
  ("Binary", words), ("Bytes", .such isBase64), ("Date", .such isDate), ("DateTime", .such fun s => (Json.string s).isDateTime), ("DiameterIdentity", one "Fqdn"), ("Double", .numeral),
  ("DurationSec", .whole (some 0) none), ("Float", .numeral), ("Uint16", .whole (some 0) (some 65535)), ("Int32", .whole (some (-2147483648)) (some 2147483647)),
  ("Int64", .whole (some (-9223372036854775808)) (some 9223372036854775807)), ("Ipv4Addr", .such isIpv4), ("Ipv4AddrMask", .such isIpv4Masked), ("Ipv6Addr", .such isIpv6), ("Ipv6Prefix", .such isIpv6Prefix),
  ("MacAddr48", .such fun s => isHexPairs 6 (cut '-' s)), ("SupportedFeatures", .such (hexIn 0 1000000)), ("Uinteger", .whole (some 0) none), ("Uint32", .whole (some 0) (some 4294967295)),
  ("Uint64", .whole (some 0) (some 18446744073709551615)), ("Uri", .such isUri), ("VarUeId", .such notEmpty), ("TimeZone", .such isTimeZone), ("StnSr", words), ("CMsisdn", .such (digitsIn 5 15)),
  ("MonthOfYear", .whole (some 1) (some 12)), ("DayOfWeek", .whole (some 1) (some 7)), ("TimeOfDay", .such isTime), ("EmptyObject", .emptyObject), ("Fqdn", .such isFullName)]
def nullAndLinks : List (String × CommonForm) := [("NullValue", .onlyNull), ("LinksValueSchema", .either (many "Link") (one "Link"))]

def supiKinds : List String := ["IMSI", "network specific identifier", "GCI", "GLI"]
def gpsiKinds : List String := ["External Identifier", "MSISDN"]
def peiKinds : List String := ["IMEI", "IMEISV", "MAC address", "MAC address not trusted as an equipment identity", "EUI-64"]
/-- The simple types for subscription, identification and numbering. A value of `GroupServiceId` is one of the three that the text defines, or above 1000, which is left to the operator. -/
def identitySimpleTypes : List (String × CommonForm) := [
  ("Dnn", .such isDotted), ("WildcardDnn", .oneOf ["*"]), ("Gpsi", .such (isIdentity gpsiKinds)), ("GroupId", .such isGroupId), ("ExternalGroupId", .such (isIdentity ["External Group Identifier"])),
  ("Pei", .such notEmpty), ("Supi", .such (isIdentity supiKinds)), ("NfInstanceId", .such isUuid4), ("AmfId", .such (hexIn 6 6)), ("AmfRegionId", .such (hexIn 2 2)),
  ("AmfSetId", .such fun s => hexIn 3 3 s && s.toList.head?.any fun c => '0' ≤ c && c ≤ '3'), ("RfspIndex", .whole (some 1) (some 256)), ("NfGroupId", words), ("MtcProviderInformation", words), ("CagId", .such (hexIn 8 8)),
  ("SupiOrSuci", .such notEmpty), ("Imsi", .such (digitsIn 5 15)), ("ApplicationlayerId", words), ("NsacSai", words), ("GroupServiceId", .either (.whole (some 1) (some 3)) (.whole (some 1001) none))]

def ngeNbKinds : List String := ["Macro NG-eNB ID", "Long Macro NG-eNB ID", "Short Macro NG-eNB ID"]
def eNbKinds : List String := ["Macro eNB ID", "Long Macro eNB ID", "Short Macro eNB ID", "Home eNB ID"]
/-- The simple types about the 5G network. A TAC has two or three octets. -/
def networkSimpleTypes : List (String × CommonForm) := [
  ("ApplicationId", words), ("PduSessionId", .whole (some 0) (some 255)), ("Mcc", .such (digitsIn 3 3)), ("Mnc", .such (digitsIn 2 3)), ("Tac", .such fun s => hexIn 4 4 s || hexIn 6 6 s), ("EutraCellId", .such (hexIn 7 7)),
  ("NrCellId", .such (hexIn 9 9)), ("Dnai", words), ("5GMmCause", one "Uinteger"), ("AmfName", one "Fqdn"), ("AreaCode", words), ("N3IwfId", .such (hexIn 1 1000000)), ("WAgfId", .such (hexIn 1 1000000)),
  ("TngfId", .such (hexIn 1 1000000)), ("NgeNbId", .such (isIdentity ngeNbKinds)), ("Nid", .such (hexIn 11 11)), ("NfSetId", .such isNfSet), ("NfServiceSetId", .such isNfServiceSet), ("PlmnAssiUeRadioCapId", one "Bytes"),
  ("ManAssiUeRadioCapId", one "Bytes"), ("TypeAllocationCode", .such (digitsIn 8 8)), ("HfcNId", .such fun s => s.toList.length ≤ 6), ("ENbId", .such (isIdentity eNbKinds)),
  ("Gli", .such fun s => isBase64 s && s.toList.length ≤ 200), ("Gci", .such notEmpty), ("NsSrg", words), ("RelayServiceCode", .whole (some 0) (some 16777215)), ("5GPrukId", .such isPrukId), ("NsagId", .whole (some 0) (some 255)),
  ("GeoSatelliteId", words), ("OffloadIdentifier", .such isOffloadIdentifier), ("OpConfiguredCapability", words), ("SatelliteId", words), ("EnergySavingIndicator", one "Uinteger"),
  ("OverloadControlInfo", .such (isHeaderValue "3gpp-sbi-oci"))]

/-- The texts that stand for an object where a text is needed, as in the key of a map. -/
def objectsAsText : List (String × CommonForm) := [("Snssai as text", .such isSnssaiText), ("PlmnId as text", .such isPlmnText), ("PlmnIdNid as text", .such isPlmnNidText)]

/-- The types that take the values of another one and null beside them: the "nullable" ones of 5.2.2, 5.3.2 and 5.4.2. -/
def nullableSimpleTypes : List (String × String) := [
  ("BinaryRm", "Binary"), ("BytesRm", "Bytes"), ("DateRm", "Date"), ("DateTimeRm", "DateTime"), ("DiameterIdentityRm", "DiameterIdentity"), ("DoubleRm", "Double"), ("DurationSecRm", "DurationSec"), ("FloatRm", "Float"),
  ("Uint16Rm", "Uint16"), ("Int32Rm", "Int32"), ("Int64Rm", "Int64"), ("Ipv4AddrRm", "Ipv4Addr"), ("Ipv4AddrMaskRm", "Ipv4AddrMask"), ("Ipv6AddrRm", "Ipv6Addr"), ("Ipv6PrefixRm", "Ipv6Prefix"), ("MacAddr48Rm", "MacAddr48"),
  ("UintegerRm", "Uinteger"), ("Uint32Rm", "Uint32"), ("Uint64Rm", "Uint64"), ("UriRm", "Uri"), ("VarUeIdRm", "VarUeId"), ("TimeZoneRm", "TimeZone"), ("StnSrRm", "StnSr"), ("CMsisdnRm", "CMsisdn"), ("FqdnRm", "Fqdn"),
  ("DnnRm", "Dnn"), ("WildcardDnnRm", "WildcardDnn"), ("GpsiRm", "Gpsi"), ("GroupIdRm", "GroupId"), ("ExternalGroupIdRm", "ExternalGroupId"), ("PeiRm", "Pei"), ("SupiRm", "Supi"), ("RfspIndexRm", "RfspIndex"),
  ("ApplicationIdRm", "ApplicationId"), ("MccRm", "Mcc"), ("MncRm", "Mnc"), ("TacRm", "Tac"), ("EutraCellIdRm", "EutraCellId"), ("NrCellIdRm", "NrCellId"), ("DnaiRm", "Dnai"), ("AreaCodeRm", "AreaCode"), ("NidRm", "Nid"),
  ("HfcNIdRm", "HfcNId"), ("NsSrgRm", "NsSrg"), ("NsagIdRm", "NsagId")]
/-- Those among the enumerations of 5.4.3. -/
def nullableEnumerations : List (String × String) := [
  ("AccessTypeRm", "AccessType"), ("RatTypeRm", "RatType"), ("PduSessionTypeRm", "PduSessionType"), ("UpIntegrityRm", "UpIntegrity"), ("UpConfidentialityRm", "UpConfidentiality"), ("SscModeRm", "SscMode"),
  ("DnaiChangeTypeRm", "DnaiChangeType"), ("RestrictionTypeRm", "RestrictionType"), ("CoreNetworkTypeRm", "CoreNetworkType"), ("StationaryIndicationRm", "StationaryIndication"),
  ("ScheduledCommunicationTypeRm", "ScheduledCommunicationType"), ("TrafficProfileRm", "TrafficProfile"), ("DlDataDeliveryStatusRm", "DlDataDeliveryStatus"), ("LineTypeRm", "LineType"),
  ("SatelliteBackhaulCategoryRm", "SatelliteBackhaulCategory")]
/-- Those among the structured types of 5.2.4, 5.3.4 and 5.4.4. -/
def nullableObjects : List (String × String) := [
  ("LinkRm", "Link"), ("GuamiRm", "Guami"), ("PlmnIdRm", "PlmnId"), ("TaiRm", "Tai"), ("EcgiRm", "Ecgi"), ("NcgiRm", "Ncgi"), ("EutraLocationRm", "EutraLocation"), ("NrLocationRm", "NrLocation"), ("UpSecurityRm", "UpSecurity"),
  ("RefToBinaryDataRm", "RefToBinaryData"), ("PresenceInfoRm", "PresenceInfo"), ("PlmnIdNidRm", "PlmnIdNid"), ("HfcNodeIdRm", "HfcNodeId"), ("ScheduledCommunicationTimeRm", "ScheduledCommunicationTime"),
  ("BatteryIndicationRm", "BatteryIndication"), ("AcsInfoRm", "AcsInfo"), ("NssaaStatusRm", "NssaaStatus"), ("TnapIdRm", "TnapId"), ("TwapIdRm", "TwapId"), ("EcsServerAddrRm", "EcsServerAddr"),
  ("SpatialValidityCondRm", "SpatialValidityCond")]

/-- What is needed to recognize a value of the types that the tables use and that are defined elsewhere: in 29.571 5.5, 29.510, 29.572, 29.503 and 29.122. -/
def typesFromElsewhere : List (String × CommonForm) := [
  ("5Qi", .whole (some 0) (some 255)), ("5QiPriorityLevel", .whole (some 1) (some 127)), ("Arp", .anyObject), ("BitRate", words), ("AccessTokenErr", .anyObject), ("AccessTokenReq", .anyObject), ("NoProfileMatchInfo", .anyObject),
  ("NFType", words), ("ServiceName", words), ("DataSetId", words), ("PlmnSnssai", .anyObject), ("GeographicArea", .anyObject), ("CivicAddress", .anyObject), ("ValidTimePeriod", .anyObject), ("ReferenceId", .whole none none),
  ("TimeWindow", .anyObject)]
/-- The types that 5.2.1A takes from other specifications, each with the one that defines it. -/
def reusedTypes : List (String × String) := [
  ("NFType", "29.510"), ("ServiceName", "29.510"), ("DataSetId", "29.510"), ("PlmnSnssai", "29.510"), ("GeographicArea", "29.572"), ("CivicAddress", "29.572"), ("NoProfileMatchInfo", "29.510"), ("ValidTimePeriod", "29.503"),
  ("ReferenceId", "29.503"), ("TimeWindow", "29.122")]

end FiveG.CommonData
