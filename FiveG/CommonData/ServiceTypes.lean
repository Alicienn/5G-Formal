import FiveG.CommonData.QosTypes

/-! The common data types about operator determined barring (29.571 5.7), charging (5.8), time synchronization (5.10) and ambient IoT (5.12). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- A number up to 4294967295 without useless zero, `.smf-`, and a UUID in lower case. -/
def isSmfChargingId (s : String) : Bool := match cut '.' s with
  | [base, smf] => decimalTo 4294967295 base && (after "smf-" smf).any fun u => isUuid (String.ofList u) && u.all fun c => !c.isUpper
  | _ => false

/-- 5.7.2 and 5.10.2 define none. -/
def serviceSimpleTypes : List (String × CommonForm) := [
  ("ChargingId", one "Uint32"), ("SmfChargingId", .such isSmfChargingId), ("ApplicationChargingId", words), ("RatingGroup", one "Uint32"), ("ServiceId", one "Uint32"),
  ("AiotAreaCode", .such (hexIn 6 6)), ("AiotFilteringInformation", one "Bytes"), ("AiotDevPermId", one "Bytes")]

def barringEnumerations : List CommonEnumeration := [
  ⟨"RoamingOdb", "5.7.3.1", [("OUTSIDE_HOME_PLMN", "no roaming outside the home network"), ("OUTSIDE_HOME_PLMN_COUNTRY", "no roaming outside the country of the home network")]⟩,
  ⟨"OdbPacketServices", "5.7.3.2", [("ALL_PACKET_SERVICES", "no packet service"), ("ROAMER_ACCESS_HPLMN_AP", "while roaming, no packet service from access points of the home network"),
    ("ROAMER_ACCESS_VPLMN_AP", "no packet service from access points of the visited network")]⟩,
  ⟨"SynchronizationState", "5.10.3.1", [("LOCKED", "locked"), ("HOLDOVER", "holdover"), ("FREERUN", "free run")]⟩,
  ⟨"TimeSource", "5.10.3.2", [("SYNC_E", "synchronous Ethernet"), ("PTP", "PTP"), ("GNSS", "GNSS"), ("ATOMIC_CLOCK", "atomic clock"), ("TERRESTRIAL_RADIO", "terrestrial radio"), ("SERIAL_TIME_CODE", "serial time code"),
    ("NTP", "NTP"), ("HAND_SET", "set by hand"), ("OTHER", "another source")]⟩,
  ⟨"ClockQualityDetailLevel", "5.10.3.3", [("CLOCK_QUALITY_METRICS", "the UE is to receive the metrics of the clock"), ("ACCEPT_INDICATION", "the UE is to receive whether the clock is acceptable or not")]⟩]
def nullableServiceTypes : List (String × String) := [("ClockQualityDetailLevelRm", "ClockQualityDetailLevel"), ("ClockQualityAcceptanceCriterionRm", "ClockQualityAcceptanceCriterionRm non-null"), ("ClockQualityRm", "ClockQualityRm non-null")]

/-- The volumes of a period, and when it was. -/
def usageRows : List CommonAttribute := [need "startTimeStamp" (one "DateTime") "start of the period of collection, in UTC", need "endTimeStamp" (one "DateTime") "end of the period of collection, in UTC",
  need "downlinkVolume" (one "Int64") "octets downlink", need "uplinkVolume" (one "Int64") "octets uplink"]
def clockFlags : List CommonAttribute := [free "traceabilityToGnss" .flagValue "whether the clock follows GNSS", free "traceabilityToUtc" .flagValue "whether the clock follows UTC"]
def accuracyIndex : CommonForm := .such (hexIn 2 2)
def accuracyValue : CommonForm := .whole (some 1) (some 40000000)
/-- 5.8.4.2 is headed `QoSFlowUsageReport`; the tables that use the type, and its OpenAPI description, write `QosFlowUsageReport`. -/
def serviceTypes : List CommonType := [
  ⟨"OdbData", "5.7.4.1", [free "roamingOdb" (one "RoamingOdb") "barring of roaming"], []⟩,
  ⟨"SecondaryRatUsageReport", "5.8.4.1", [need "secondaryRatType" (one "RatType") "secondary RAT", need "qosFlowsUsageData" (many "QosFlowUsageReport") "usage of the QoS flows"], []⟩,
  ⟨"QosFlowUsageReport", "5.8.4.2", need "qfi" (one "Qfi") "the QoS flow" :: usageRows, []⟩,
  ⟨"SecondaryRatUsageInfo", "5.8.4.3", [need "secondaryRatType" (one "RatType") "secondary RAT", free "qosFlowsUsageData" (many "QosFlowUsageReport") "usage of the QoS flows",
    free "pduSessionUsageData" (many "VolumeTimedReport") "usage of the PDU session"], []⟩,
  ⟨"VolumeTimedReport", "5.8.4.4", usageRows, []⟩,
  ⟨"ClockQualityAcceptanceCriterion", "5.10.4.1", [free "synchronizationState" (many "SynchronizationState") "states of synchronization", free "clockQuality" (one "ClockQuality") "quality of the clock",
    free "parentTimeSource" (many "TimeSource") "sources of time"], []⟩,
  ⟨"ClockQualityAcceptanceCriterionRm non-null", "5.10.4.1A", [free "synchronizationState" (orNull (many "SynchronizationState")) "states of synchronization", free "clockQuality" (one "ClockQualityRm") "quality of the clock",
    free "parentTimeSource" (orNull (many "TimeSource")) "sources of time"], []⟩,
  ⟨"ClockQuality", "5.10.4.2", clockFlags ++ [free "frequencyStability" (one "Uint16") "frequency stability", free "clockAccuracyIndex" accuracyIndex "index of the accuracy of the clock",
    free "clockAccuracyValue" accuracyValue "accuracy of the clock in units of 25 ns"], []⟩,
  ⟨"ClockQualityRm non-null", "5.10.4.2A", clockFlags ++ [free "frequencyStability" (one "Uint16Rm") "frequency stability", free "clockAccuracyIndex" (orNull accuracyIndex) "index of the accuracy of the clock",
    free "clockAccuracyValue" (orNull accuracyValue) "accuracy of the clock in units of 25 ns"], []⟩,
  ⟨"AiotArea", "5.12.4.1", [need "areaIds" (many "AiotAreaId") "areas of the service area"], []⟩,
  ⟨"AiotAreaId", "5.12.4.2", [need "plmnId" (one "PlmnId") "the PLMN", free "nid" (one "Nid") "the network in the PLMN", need "aiotAreaCode" (one "AiotAreaCode") "code of the area"], []⟩]
def removableClockAttributes : List (String × List String) := [
  ("ClockQualityAcceptanceCriterionRm non-null", ["synchronizationState", "clockQuality", "parentTimeSource"]), ("ClockQualityRm non-null", ["frequencyStability", "clockAccuracyIndex", "clockAccuracyValue"])]

def clockMeanings : List CommonMeaning := ["ClockQuality", "ClockQualityRm non-null"].flatMap fun t => [
  ⟨t, "traceabilityToGnss", "true", "the clock follows GNSS"⟩, ⟨t, "traceabilityToGnss", "false", "the clock does not follow GNSS"⟩, ⟨t, "traceabilityToUtc", "true", "the clock follows UTC"⟩, ⟨t, "traceabilityToUtc", "false", "the clock does not follow UTC"⟩]
def clockMeasures : List CommonMeasure := [⟨"ClockQuality", "clockAccuracyValue", "clock accuracy in nanoseconds", timesUnit 25⟩, ⟨"ClockQualityRm non-null", "clockAccuracyValue", "clock accuracy in nanoseconds", timesUnit 25⟩]

end FiveG.CommonData
