import FiveG.Amf.ReachTypes

/-! The data types of the location service of the AMF, Namf_Location (29.518 6.4.6).
The rows come from the tables of each clause, with the spelling of the OpenAPI file: `additionalLcsSuppGADShapes`, where the table writes `additionalSuppGADShapes`, and `addProvidePosInfos` also in a notification, where the table writes `addNotifiedPosInfos`. `losNlosMeasureInd` stands twice in the table of the answer; the OpenAPI file has it in the answer and in the notification, and so has this one. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook rowsIn has saysTrue gives lists notSo)

/-! ## Circumstances -/

def deferred : List String := [gives "DEFERRED_LOCATION" "lcsLocation"]
/-- The location service in a PNI-NPN, whose signalling is spared (23.273 6.1.2). -/
def sparedSignalling : String := "the location service is for a PNI-NPN with signalling optimisation"
def mayMoveToEps : String := "the UE may move to EPS"
/-- The LMF gave this to the AMF. -/
def fromLmf (thing : String) : String := "the LMF sent: " ++ thing
def emergencyToEps : String := "an IMS emergency call is handed over to EPS"
def handoverToEps : String := "the UE is handed over from 5GS to EPS"
def emergencyToUtran : String := "an IMS emergency call goes to UTRAN by 5G-SRVCC"
def askedIntegrity : String := "the request had integrity requirements"
def ofDeferredLocation : String := "the event belongs to a deferred location"
def severalQosClasses : String := "the request asks for the multiple QoS class"
def locationAsked : String := "the consumer asks for the 5GS location"
/-- The deferred location to cancel began in EPS, and the UE has neither the URI nor the reference of 5GS for it. -/
def deferredInEps : String := "the deferred location was started in EPS, before the UE moved to 5GS"

/-- A hexadecimal string of this many pairs. -/
def hexPairsIn (least most : Nat) (s : String) : Bool := hexIn (2 * least) (2 * most) s && s.toList.length % 2 == 0

/-! ## Tables -/

/-- The types that the location service takes from specifications other than 29.571, known here only by the kind of their value: each with the specification that defines it. -/
def locationTypesFromElsewhere : List (String × String × CommonForm) :=
  ["ExternalClientType", "SupportedGADShapes", "AccuracyFulfilmentIndicator", "VelocityRequested", "LcsPriority", "LdrType", "LMFIdentification", "TerminationCause", "RangingSlResult", "LosNlosMeasureInd", "IndoorOutdoorInd"].map (·, "29.572", words) ++
  ["LocationQoS", "GeographicArea", "PositioningMethodAndUsage", "VelocityEstimate", "GnssPositioningMethodAndUsage", "CivicAddress", "LocalArea", "MinorLocationQoS", "PeriodicEventInfo", "AreaEventInfo", "MotionEventInfo", "ReportingArea", "RelatedUe",
    "HighAccuracyGnssMetrics", "MappedLocationQoSEps", "RangeDirection", "2DRelativeLocation", "3DRelativeLocation"].map (·, "29.572", .anyObject) ++
  [("AgeOfLocationEstimate", "29.572", .whole (some 0) (some 32767)), ("BarometricPressure", "29.572", .whole (some 30000) (some 115000)), ("Altitude", "29.572", .numeral), ("LcsServiceType", "29.572", .whole (some 0) (some 127)),
    ("LdrReference", "29.572", .such (hexPairsIn 1 255)), ("LirReference", "29.572", .such (hexIn 2 510)), ("EpsLdrReference", "29.572", .such (hexPairsIn 1 1)), ("ApplicationlayerId", "29.571", words), ("E164Number", "29.503", .such (digitsIn 1 15))] ++
  ["ExternalClientIdentification", "CodeWord", "ReportingInd"].map (·, "29.515", words) ++ ["UePrivacyRequirements", "IntegrityRequirements", "UpLocRepInfoAf", "IntegrityResult"].map (·, "29.515", .anyObject)

def locationEnumerations : List CommonEnumeration := [
  ⟨"LocationType", "6.4.6.3.3", [("CURRENT_LOCATION", "the current location is wanted"), ("CURRENT_OR_LAST_KNOWN_LOCATION", "the current or the last known location is wanted"),
    ("NOTIFICATION_VERIFICATION_ONLY", "only a notification or a verification by the UE is wanted, and no estimate of the location"), ("DEFERRED_LOCATION", "a deferred location is wanted")]⟩,
  ⟨"LocationEvent", "6.4.6.3.4", [("EMERGENCY_CALL_ORIGINATION", "an emergency session began"), ("EMERGENCY_CALL_RELEASE", "an emergency session ended"), ("EMERGENCY_CALL_HANDOVER", "an emergency session was handed over"),
    ("ACTIVATION_OF_DEFERRED_LOCATION", "periodic or triggered location was activated in the UE"), ("UE_MOBILITY_FOR_DEFERRED_LOCATION", "the UE moved to another network function"), ("CANCELLATION_OF_DEFERRED_LOCATION", "a deferred location was cancelled")]⟩,
  ⟨"LocationPrivacyVerResult", "6.4.6.3.5", [("LOCATION_ALLOWED", "the UE allows its location"), ("LOCATION_NOT_ALLOWED", "the UE does not allow its location"), ("RESPONSE_TIME_OUT", "the UE did not respond in time"),
    ("RANGING_ALLOWED", "the UE allows ranging and sidelink positioning"), ("RANGING_NOT_ALLOWED", "the UE does not allow ranging and sidelink positioning")]⟩,
  ⟨"LpHapType", "6.4.6.3.6", [("LOW_POW_HIGH_ACCU_POS", "positioning with low power and high accuracy")]⟩]

/-- What an answer and a notification both may say of the location of a UE. -/
def positionRows : List CommonAttribute := [
  free "locationEstimate" (one "GeographicArea") "the estimate of the location of the UE, with its accuracy", free "localLocationEstimate" (one "LocalArea") "the location of the UE as a local area", free "ageOfLocationEstimate" (one "AgeOfLocationEstimate") "how long ago the estimate was obtained",
  free "timestampOfLocationEstimate" (one "DateTime") "when the UE was where the estimate says", free "velocityEstimate" (one "VelocityEstimate") "the estimate of the velocity of the UE",
  free "positioningDataList" (.listFrom 0 (some 9) (one "PositioningMethodAndUsage")) "the use of each positioning method without GANSS that was tried", free "gnssPositioningDataList" (.listFrom 0 (some 9) (one "GnssPositioningMethodAndUsage")) "the use of each GANSS positioning method that was tried",
  free "ecgi" (one "Ecgi") "the current E-UTRAN cell of the UE", free "ncgi" (one "Ncgi") "the current NR cell of the UE, or of its relay UE when remoteUeInd is true", cond "remoteUeInd" .onlyTrue "the UE is a remote one" [[fromLmf "remoteUeInd"]],
  cond "utranSrvccInd" .flagValue "whether an IMS emergency call is handed over to UTRAN" [[emergencyToUtran]], free "civicAddress" (one "CivicAddress") "the estimate of the location as a civic address",
  free "barometricPressure" (one "BarometricPressure") "the barometric pressure that the UE measured", free "altitude" (one "Altitude") "the altitude of the estimate", free "indoorOutdoorInd" (one "IndoorOutdoorInd") "whether the UE is indoors or outdoors",
  free "losNlosMeasureInd" (one "LosNlosMeasureInd") "whether the measurement was in line of sight", free "relatedApplicationlayerId" (one "ApplicationlayerId") "the application layer identity of the related UE",
  free "distanceDirection" (one "RangeDirection") "the distance and the direction from one point to another", free "2dRelativeLocation" (one "2DRelativeLocation") "the relative location in two dimensions", free "3dRelativeLocation" (one "3DRelativeLocation") "the relative location in three dimensions",
  free "relativeVelocity" (one "VelocityEstimate") "the velocity of the UE relative to the related UE", { name := "integrityResult", form := one "IntegrityResult", says := "the integrity result", optional := true, wanted := [[askedIntegrity]] }]

def provideRows : List CommonAttribute := positionRows ++ [
  free "accuracyFulfilmentIndicator" (one "AccuracyFulfilmentIndicator") "whether the accuracy asked for was met", free "targetServingNode" (one "NfInstanceId") "the serving node on the target side of a handover of an IMS emergency call within 5GS",
  { name := "targetMmeName", form := one "DiameterIdentity", says := "the Diameter host name of the target MME", needed := [[emergencyToEps]], offered := [[handoverToEps]] },
  { name := "targetMmeRealm", form := one "DiameterIdentity", says := "the Diameter realm of the target MME", needed := [[emergencyToEps]], offered := [[handoverToEps]] }, supportedFeaturesRow,
  free "servingLMFIdentification" (one "LMFIdentification") "the LMF that serves a periodic or triggered location", free "locationPrivacyVerResult" (one "LocationPrivacyVerResult") "how the UE answered the verification of its privacy",
  cond "achievedQos" (one "MinorLocationQoS") "the accuracy that was achieved" [[fromLmf "achievedQos"]], cond "directReportInd" .flagValue "whether the LMF sends the location to the GMLC directly" [[fromLmf "directReportInd"]],
  cond "acceptedPeriodicEventInfo" (one "PeriodicEventInfo") "the periodic event reporting that was accepted" [[fromLmf "acceptedPeriodicEventInfo"]],
  { name := "haGnssMetrics", form := one "HighAccuracyGnssMetrics", says := "the high accuracy GNSS metrics of the estimate", wanted := [[fromLmf "haGnssMetrics"]] }]
def notifiedRows : List CommonAttribute := [
  need "locationEvent" (one "LocationEvent") "the event that started the location procedure", held "supi" (one "Supi") "the SUPI of the UE", held "gpsi" (one "Gpsi") "the GPSI of the UE", held "pei" (one "Pei") "the PEI of the UE"] ++ positionRows ++ [
  free "servingNode" (one "NfInstanceId") "the serving node of the UE: on the target side for a handover of an IMS emergency call within 5GS, the new one when a UE with periodic or triggered location moved",
  cond "targetMmeName" (one "DiameterIdentity") "the Diameter host name of the target MME" [[emergencyToEps]], cond "targetMmeRealm" (one "DiameterIdentity") "the Diameter realm of the target MME" [[emergencyToEps]],
  cond "hgmlcCallBackURI" (one "Uri") "the callback URI of the H-GMLC" [[ofDeferredLocation, "the consumer is not the H-GMLC"]], cond "ldrReference" (one "LdrReference") "the reference of the deferred location" [[ofDeferredLocation]],
  cond "servingLMFIdentification" (one "LMFIdentification") "the LMF that serves the periodic or triggered location" [[ofDeferredLocation, "the location is a periodic or triggered one with a serving LMF"]],
  cond "terminationCause" (one "TerminationCause") "why the deferred location ended" [[ofDeferredLocation, "the deferred location ended"]],
  { name := "achievedQos", form := one "MinorLocationQoS", says := "the accuracy that was achieved", optional := true, needed := [[fromLmf "achievedQos"]] },
  offer "mscServerId" (one "E164Number") "the E.164 number of the MSC server that the MME_SRVCC selected" [["the UE is handed over from NG-RAN to UTRAN by 5G-SRVCC"]],
  { name := "haGnssMetrics", form := one "HighAccuracyGnssMetrics", says := "the high accuracy GNSS metrics of the estimate", optional := true, wanted := [[fromLmf "haGnssMetrics"]] },
  cond "nrppaPeriodicInd" .onlyTrue "the periodic estimates come from periodic measurements over NRPPa" [["the periodic location estimates rest on NRPPa periodic measurements"]]]

def locationObjects : List CommonType := [
  ⟨"RequestPosInfo", "6.4.6.2.2", [
    need "lcsClientType" (one "ExternalClientType") "the type of the LCS client that asks", need "lcsLocation" (one "LocationType") "the type of the location that is asked for", held "supi" (one "Supi") "the SUPI of the UE", held "gpsi" (one "Gpsi") "the GPSI of the UE",
    loose "requestedRangingSlResult" (many "RangingSlResult") "the types of result wanted of ranging and sidelink positioning", loose "relatedUes" (many "RelatedUe") "the related UEs of ranging and sidelink positioning", free "lmfId" (one "LMFIdentification") "the LMF to select",
    free "priority" (one "LcsPriority") "the priority of the LCS client", free "lcsQoS" (one "LocationQoS") "the quality of service asked for", free "velocityRequested" (one "VelocityRequested") "whether the velocity of the UE is wanted",
    free "lcsSupportedGADShapes" (one "SupportedGADShapes") "one GAD shape that the LCS client supports",
    { name := "additionalLcsSuppGADShapes", form := many "SupportedGADShapes", says := "the other GAD shapes that the LCS client supports", needed := [[has "lcsSupportedGADShapes", "the LCS client supports more than one GAD shape"]], barred := [(has "lcsSupportedGADShapes", false)] },
    cond "locationNotificationUri" (one "Uri") "where the location events are notified" [deferred ++ ["the consumer has to be notified of location events"]], supportedFeaturesRow, oldGuamiRow,
    cond "pei" (one "Pei") "the PEI of the UE" [[notSo (isAvailable "supi"), notSo (isAvailable "gpsi")]], free "lcsServiceType" (one "LcsServiceType") "the LCS service type of an external client", cond "ldrType" (one "LdrType") "the type of the deferred location" [deferred],
    cond "hgmlcCallBackURI" (one "Uri") "the callback URI of the H-GMLC" [deferred, [sparedSignalling]], cond "hgmlcAddr" (one "IpAddr") "the address of the H-GMLC for reports once the UE is in EPS" [[has "hgmlcCallBackURI", mayMoveToEps]],
    cond "lirGmlcCallBackUri" (one "Uri") "where the GMLC receives intermediate locations" [[saysTrue "intermediateLocationInd"]], cond "ldrReference" (one "LdrReference") "the reference of the deferred location" [deferred, [sparedSignalling]],
    cond "epsLdrReference" (one "EpsLdrReference") "the reference of the deferred location for reports once the UE is in EPS" [[has "ldrReference", mayMoveToEps]],
    cond "lirReference" (one "LirReference") "the reference of a request for multiple locations" [[saysTrue "intermediateLocationInd"]], cond "periodicEventInfo" (one "PeriodicEventInfo") "how periodic events are reported" [[gives "PERIODIC" "ldrType"]],
    cond "areaEventInfo" (one "AreaEventInfo") "how the events of an area are reported" [[gives "ENTERING_INTO_AREA" "ldrType"], [gives "LEAVING_FROM_AREA" "ldrType"], [gives "BEING_INSIDE_AREA" "ldrType"]],
    cond "motionEventInfo" (one "MotionEventInfo") "how the events of a motion are reported" [[gives "MOTION" "ldrType"]], free "externalClientIdentification" (one "ExternalClientIdentification") "the external LCS client", free "afID" (one "NfInstanceId") "the AF that started the request",
    free "codeWord" (one "CodeWord") "the codeword that the UE verifies", free "uePrivacyRequirements" (one "UePrivacyRequirements") "the notification or the verification wanted of the UE, and the check of the codeword in the UE", free "scheduledLocTime" (one "DateTime") "when the UE has to be located",
    cond "reliableLocReq" .flagValue "whether reliable location information of the UE is required" [["reliable location information of the UE is required"]],
    cond "intermediateLocationInd" .flagValue "whether intermediate locations are accepted" [["the consumer accepts intermediate locations in a procedure of multiple locations for the regulatory service"]],
    cond "maxRespTime" (one "DurationSec") "the greatest time until the final location" [[saysTrue "intermediateLocationInd"]], cond "ueUnawareInd" .onlyTrue "the UE has to stay unaware of the positioning" [["the UE has to stay unaware of the positioning"]],
    cond "lpHapType" (one "LpHapType") "whether positioning with low power and high accuracy is wanted" [["positioning with low power and high accuracy is wanted"]],
    free "evtRptAllowedAreas" (.listFrom 1 (some 250) (one "ReportingArea")) "the areas where the UE may report events", offer "reportingInd" (one "ReportingInd") "whether the UE reports inside or outside of these areas" [[has "evtRptAllowedAreas"]],
    free "integrityRequirements" (one "IntegrityRequirements") "the integrity requirements", cond "upLocRepInfoAf" (one "UpLocRepInfoAf") "the information for reports over the user plane" [["the request is for location reports over the user plane"]],
    { name := "mappedQoSEps", form := one "MappedLocationQoSEps", says := "the location QoS that applies in EPS", offered := [[severalQosClasses]] },
    offer "coordinateID" (.whole none none) "the local coordinates" [[lists "ABSOLUTE_LOCATION" "requestedRangingSlResult"]]], []⟩,
  ⟨"ProvidePosInfo", "6.4.6.2.3", provideRows, []⟩, ⟨"NotifiedPosInfo", "6.4.6.2.4", notifiedRows, [.someOf ["supi", "gpsi", "pei"]]⟩,
  ⟨"RequestLocInfo", "6.4.6.2.5", [
    cond "req5gsLoc" .flagValue "whether the location of the UE is wanted" [[locationAsked]], { name := "reqCurrentLoc", form := .flagValue, says := "whether the current location of the UE is wanted", offered := [[saysTrue "req5gsLoc"]] },
    cond "reqRatType" .flagValue "whether the RAT type of the UE is wanted" [["the consumer asks for the RAT type"]], cond "reqTimeZone" .flagValue "whether the local time zone of the UE is wanted" [["the consumer asks for the local time zone"]], supportedFeaturesRow, oldGuamiRow], []⟩,
  ⟨"ProvideLocInfo", "6.4.6.2.6", [
    cond "currentLoc" .flagValue "whether the location is the current one" [[locationAsked]], free "location" (one "UserLocation") "the location of the UE",
    { name := "additionalLocation", form := one "UserLocation", says := "the location of the UE over non-3GPP access", optional := true, needed := [[has "location", "the AMF reports a 3GPP location and a non-3GPP one"]] },
    free "geoInfo" (one "GeographicArea") "the geographical information of the UE", free "locationAge" (one "AgeOfLocationEstimate") "the age of the location", free "ratType" (one "RatType") "the current RAT type of the UE", free "timezone" (one "TimeZone") "the local time zone of the UE",
    supportedFeaturesRow], []⟩,
  ⟨"CancelPosInfo", "6.4.6.2.7", [
    need "supi" (one "Supi") "the SUPI of the UE", need "hgmlcCallBackURI" (one "Uri") "the callback URI of the H-GMLC", need "ldrReference" (one "LdrReference") "the reference of the deferred location to cancel",
    held "servingLMFIdentification" (one "LMFIdentification") "the serving LMF", supportedFeaturesRow,
    cond "nrppaPeriodicInd" .onlyTrue "the periodic estimates come from periodic measurements over NRPPa" [["the LMF said that the periodic location estimates rest on NRPPa periodic measurements"]],
    cond "hgmlcAddr" (one "IpAddr") "the address of the H-GMLC that the UE got in EPS" [[deferredInEps]], cond "epsLdrReference" (one "EpsLdrReference") "the reference that the UE got in EPS" [[deferredInEps]]], []⟩,
  ⟨"AddProvidePosInfos", "6.4.6.2.9", [free "addProvidePosInfos" (many "ProvidePosInfo") "the locations of further UEs"], []⟩,
  ⟨"AddNotifiedPosInfos", "6.4.6.2.10", [free "addProvidePosInfos" (many "NotifiedPosInfo") "the notified locations of further UEs"], []⟩,
  ⟨"ProblemDetailsProvidePosInfo", "6.4.6.2.8", rowsIn allObjects "ProblemDetails" ++ provideRows.filter (·.name != "supportedFeatures"), []⟩,
  ⟨"ProvidePosInfoExt", "6.4.6.2.11", provideRows ++ [free "addProvidePosInfos" (many "ProvidePosInfo") "the locations of further UEs"], []⟩,
  ⟨"NotifiedPosInfoExt", "6.4.6.2.12", notifiedRows ++ [free "addProvidePosInfos" (many "NotifiedPosInfo") "the notified locations of further UEs"], [.someOf ["supi", "gpsi", "pei"]]⟩]
def locationBook : TypeBook := { simple := locationTypesFromElsewhere.map fun (t, _, f) => (t, f), enumerations := locationEnumerations, objects := locationObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : locationBook.mentioned.all (fun t => locationBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : locationBook.names.eraseDups.length = locationBook.names.length := by decide +kernel

end FiveG.Amf
