import FiveG.Amf.ExposureNotes

/-! The data types of the location service of the AMF: what their objects have, what their flags and values mean, and what the consumer and the AMF do with them (29.518 6.4.6). The methods, the errors, the features and the security are with those of the other services, in the files whose names start with `Exposure`. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)
open FiveG.SmPolicy (valuesAlong hasAlong)

/-- Every object of the types for the location of a UE is as its table says (`locationObjects`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfLocationsHaveTheirAttributes : Rule (CommonValue "objects of locations have their attributes") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.7"⟩, ⟨"29.518", "6.4.6.2.9"⟩, ⟨"29.518", "6.4.6.2.10"⟩, ⟨"29.518", "6.4.6.2.11"⟩,
    ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects
  demands x := locationBook.fitsType x.type x.value
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\"}" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfLocationsHaveTheirAttributes.watch : Watch objectsOfLocationsHaveTheirAttributes where read := locationValues "objects of locations have their attributes"

/-- In the types for the location of a UE, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `locationObjects`). -/
abbrev neededAttributesOfLocationsAreGiven : Rule (CommonValue "needed attributes of locations are given") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.7"⟩, ⟨"29.518", "6.4.6.2.11"⟩,
    ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(neededIn locationObjects x).isEmpty
  demands x := (neededIn locationObjects x).all fun r => x.value.has r.name
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"intermediateLocationInd\":true,\"lirGmlcCallBackUri\":\"https://gmlc1.example.com/n\",\"lirReference\":\"0A\",\"maxRespTime\":60}" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"intermediateLocationInd\":true,\"lirGmlcCallBackUri\":\"https://gmlc1.example.com/n\",\"lirReference\":\"0A\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfLocationsAreGiven.watch : Watch neededAttributesOfLocationsAreGiven where read := locationValues "needed attributes of locations are given"

/-- In the types for the location of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `locationObjects`). -/
abbrev attributesOfLocationsStayInTheirCase : Rule (CommonValue "attributes of locations stay in their case") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(shutOutIn locationObjects x).isEmpty
  demands x := (shutOutIn locationObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"lcsSupportedGADShapes\":\"POINT\",\"additionalLcsSuppGADShapes\":[\"POLYGON\"]}" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"additionalLcsSuppGADShapes\":[\"POLYGON\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLocationsStayInTheirCase.watch : Watch attributesOfLocationsStayInTheirCase where read := locationValues "attributes of locations stay in their case"

/-- In the types for the location of a UE, an attribute with a case of its own may be given in this case (`offered` in `locationObjects`). -/
abbrev attributesOfLocationsMayBeGivenInTheirCase : Rule (CommonValue "attributes of locations may be given in their case") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(offeredIn locationObjects x).isEmpty
  demands x := (offeredIn locationObjects x).any fun r => x.value.has r.name
  respected := { type := "RequestLocInfo", value := readJson "{\"req5gsLoc\":true,\"reqCurrentLoc\":true}" }
  broken := { type := "RequestLocInfo", value := readJson "{\"req5gsLoc\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLocationsMayBeGivenInTheirCase.watch : Watch attributesOfLocationsMayBeGivenInTheirCase where read := locationValues "attributes of locations may be given in their case"

/-- In the types for the location of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfLocationsMayBeGiven : Rule (CommonValue "optional attributes of locations may be given") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.7"⟩, ⟨"29.518", "6.4.6.2.9"⟩, ⟨"29.518", "6.4.6.2.10"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(openIn locationObjects x).isEmpty
  demands x := (openIn locationObjects x).any fun r => x.value.has r.name
  respected := { type := "ProvidePosInfo", value := readJson "{\"barometricPressure\":100000}" }
  broken := { type := "ProvidePosInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfLocationsMayBeGiven.watch : Watch optionalAttributesOfLocationsMayBeGiven where read := locationValues "optional attributes of locations may be given"

/-- In the types for the location of a UE, an attribute should be there in each case for which its row recommends it (`wanted` in `locationObjects`). -/
abbrev recommendedAttributesOfLocationsAreGiven : Rule (CommonValue "recommended attributes of locations are given") where
  sources := [⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .should
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(wantedIn locationObjects x).isEmpty
  demands x := (wantedIn locationObjects x).all fun r => x.value.has r.name
  respected := { type := "ProvidePosInfo", value := readJson "{\"integrityResult\":{}}", told := [(askedIntegrity, true)] }
  broken := { type := "ProvidePosInfo", value := readJson "{}", told := [(askedIntegrity, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfLocationsAreGiven.watch : Watch recommendedAttributesOfLocationsAreGiven where read := locationValues "recommended attributes of locations are given"

/-- In the types for the location of a UE, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `locationObjects`). -/
abbrev attributesOfLocationsSayWhatIsKnown : Rule (CommonValue "attributes of locations say what is known") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.7"⟩, ⟨"29.518", "6.4.6.2.9"⟩, ⟨"29.518", "6.4.6.2.10"⟩, ⟨"29.518", "6.4.6.2.11"⟩,
    ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf locationObjects && !(knownIn locationObjects x).isEmpty
  demands x := (knownIn locationObjects x).all (givesWhatIsKnown x)
  respected := { type := "ProvideLocInfo", value := readJson "{\"ratType\":\"NR\"}", known := [("the current RAT type of the UE", "\"NR\"")] }
  broken := { type := "ProvideLocInfo", value := readJson "{\"ratType\":\"EUTRA\"}", known := [("the current RAT type of the UE", "\"NR\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLocationsSayWhatIsKnown.watch : Watch attributesOfLocationsSayWhatIsKnown where read := locationValues "attributes of locations say what is known"

/-- In the types for the location of a UE, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, never two together, or one for a value of another (`bonds` in `locationObjects`). -/
abbrev attributesOfLocationsKeepTheirBonds : Rule (CommonValue "attributes of locations keep their bonds") where
  sources := [⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(bondsFor (bondsOfTypes locationObjects) x).isEmpty
  demands x := (bondsFor (bondsOfTypes locationObjects) x).all (bondHolds x)
  respected := { type := "NotifiedPosInfo", value := readJson "{\"locationEvent\":\"EMERGENCY_CALL_RELEASE\",\"gpsi\":\"msisdn-123456\"}" }
  broken := { type := "NotifiedPosInfo", value := readJson "{\"locationEvent\":\"EMERGENCY_CALL_RELEASE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfLocationsKeepTheirBonds.watch : Watch attributesOfLocationsKeepTheirBonds where read := locationValues "attributes of locations keep their bonds"

/-- The sender who wants to say something with a value of an enumeration on the location of a UE writes the value that means it (`meaningsIn locationEnumerations`). -/
abbrev valuesOfLocationsAreWrittenWithTheirMeaning : Rule (CommonValue "values of locations are written with their meaning") where
  sources := [⟨"29.518", "6.4.6.3.3"⟩, ⟨"29.518", "6.4.6.3.4"⟩, ⟨"29.518", "6.4.6.3.5"⟩, ⟨"29.518", "6.4.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn locationEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn locationEnumerations) x
  respected := { type := "LocationType", value := readJson "\"NOTIFICATION_VERIFICATION_ONLY\"", known := [("meaning", "only a notification or a verification by the UE is wanted, and no estimate of the location")] }
  broken := { type := "LocationType", value := readJson "\"CURRENT_LOCATION\"", known := [("meaning", "only a notification or a verification by the UE is wanted, and no estimate of the location")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLocationsAreWrittenWithTheirMeaning.watch : Watch valuesOfLocationsAreWrittenWithTheirMeaning where read := locationValues "values of locations are written with their meaning"

/-- The receiver takes from a value of an enumeration on the location of a UE what the table says (`meaningsIn locationEnumerations`). -/
abbrev valuesOfLocationsAreReadWithTheirMeaning : Rule (CommonConclusion "values of locations are read with their meaning") where
  sources := [⟨"29.518", "6.4.6.3.3"⟩, ⟨"29.518", "6.4.6.3.4"⟩, ⟨"29.518", "6.4.6.3.5"⟩, ⟨"29.518", "6.4.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn locationEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn locationEnumerations) x).any fun m => x.result == m.says
  respected := { type := "LocationPrivacyVerResult", value := readJson "\"RESPONSE_TIME_OUT\"", field := "", result := "the UE did not respond in time" }
  broken := { type := "LocationPrivacyVerResult", value := readJson "\"RESPONSE_TIME_OUT\"", field := "", result := "the UE allows its location" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLocationsAreReadWithTheirMeaning.watch : Watch valuesOfLocationsAreReadWithTheirMeaning where read := commonConclusions "values of locations are read with their meaning"

/-- A value of an enumeration on the location of a UE is one of those in its table (`locationEnumerations`). -/
abbrev valuesOfLocationsAreInTheirTable : Rule (CommonValue "values of locations are in their table") where
  sources := [⟨"29.518", "6.4.6.3.3"⟩, ⟨"29.518", "6.4.6.3.4"⟩, ⟨"29.518", "6.4.6.3.5"⟩, ⟨"29.518", "6.4.6.3.6"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := locationEnumerations.any fun e => e.name == x.type
  demands x := locationBook.fitsType x.type x.value
  respected := { type := "LpHapType", value := readJson "\"LOW_POW_HIGH_ACCU_POS\"" }
  broken := { type := "LpHapType", value := readJson "\"LOW_POW\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLocationsAreInTheirTable.watch : Watch valuesOfLocationsAreInTheirTable where read := locationValues "values of locations are in their table"

/-- The flags on the location of a UE.
From: 29.518 6.4.6.2 -/
def locationFlags : List AmfFlag := [
  ⟨"RequestPosInfo", "reliableLocReq", "reliable location information of the UE is required", "reliable location information of the UE is not required", true⟩, ⟨"RequestPosInfo", "intermediateLocationInd", "intermediate locations are accepted", "intermediate locations are not accepted", true⟩,
  ⟨"RequestLocInfo", "req5gsLoc", "the location of the UE is wanted", "the location of the UE is not wanted", true⟩, ⟨"RequestLocInfo", "reqCurrentLoc", "the current location of the UE is wanted", "the current location of the UE is not wanted", true⟩,
  ⟨"RequestLocInfo", "reqRatType", "the RAT type of the UE is wanted", "the RAT type of the UE is not wanted", true⟩, ⟨"RequestLocInfo", "reqTimeZone", "the local time zone of the UE is wanted", "the local time zone of the UE is not wanted", true⟩,
  ⟨"ProvideLocInfo", "currentLoc", "the location is the current one", "the location is the last known one", false⟩] ++ ["ProvidePosInfo", "ProvidePosInfoExt", "ProblemDetailsProvidePosInfo"].flatMap (fun t => [
  ⟨t, "directReportInd", "the LMF sends the location to the GMLC directly", "the LMF does not send the location to the GMLC directly", true⟩]) ++ ["ProvidePosInfo", "ProvidePosInfoExt", "ProblemDetailsProvidePosInfo", "NotifiedPosInfo", "NotifiedPosInfoExt"].map fun t =>
  ⟨t, "utranSrvccInd", "an IMS emergency call is handed over to UTRAN", "no IMS emergency call is handed over to UTRAN", false⟩
/-- Each flag is a flag in the table of its type. -/
example : locationFlags.all (fun f => (rowsIn locationObjects f.type).any fun r => r.name == f.field && r.form matches .flagValue) = true := by decide +kernel

/-- The sender who wants to say something with a flag on the location of a UE writes the value that means it, or leaves the attribute out where this means it (`(flagMeanings locationFlags)`). -/
abbrev flagsOfLocationsAreWrittenWithTheirMeaning : Rule (CommonValue "flags of locations are written with their meaning") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (flagMeanings locationFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings locationFlags) x
  respected := { type := "ProvideLocInfo", value := readJson "{\"currentLoc\":false}", known := [("meaning of currentLoc", "the location is the last known one")] }
  broken := { type := "ProvideLocInfo", value := readJson "{\"currentLoc\":true}", known := [("meaning of currentLoc", "the location is the last known one")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfLocationsAreWrittenWithTheirMeaning.watch : Watch flagsOfLocationsAreWrittenWithTheirMeaning where read := locationValues "flags of locations are written with their meaning"

/-- The receiver takes from a flag on the location of a UE what the table says, from its absence too where the table gives it a meaning (`(flagMeanings locationFlags)`). -/
abbrev flagsOfLocationsAreReadWithTheirMeaning : Rule (CommonConclusion "flags of locations are read with their meaning") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.6"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (flagMeanings locationFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings locationFlags) x).any fun m => x.result == m.says
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\"}", field := "reliableLocReq", result := "reliable location information of the UE is not required" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\"}", field := "reliableLocReq", result := "reliable location information of the UE is required" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfLocationsAreReadWithTheirMeaning.watch : Watch flagsOfLocationsAreReadWithTheirMeaning where read := commonConclusions "flags of locations are read with their meaning"

/-- The values that a case asks for. -/
def locationCases : List CommonCase := [
  ⟨"RequestPosInfo", "reliableLocReq", ["reliable location information of the UE is required"], ["true"]⟩,
  ⟨"RequestPosInfo", "intermediateLocationInd", ["the consumer accepts intermediate locations in a procedure of multiple locations for the regulatory service"], ["true"]⟩,
  ⟨"RequestPosInfo", "ueUnawareInd", ["the UE has to stay unaware of the positioning"], ["true"]⟩, ⟨"RequestPosInfo", "lpHapType", ["positioning with low power and high accuracy is wanted"], ["LOW_POW_HIGH_ACCU_POS"]⟩,
  ⟨"RequestLocInfo", "req5gsLoc", [locationAsked], ["true"]⟩, ⟨"RequestLocInfo", "reqRatType", ["the consumer asks for the RAT type"], ["true"]⟩, ⟨"RequestLocInfo", "reqTimeZone", ["the consumer asks for the local time zone"], ["true"]⟩] ++
  ["ProvidePosInfo", "ProvidePosInfoExt", "ProblemDetailsProvidePosInfo", "NotifiedPosInfo", "NotifiedPosInfoExt"].map fun t => ⟨t, "utranSrvccInd", [emergencyToUtran], ["true"]⟩

/-- In each case of `locationCases` the attribute has the value that the case asks for: true for a flag of a request whose condition holds, and for `utranSrvccInd` when an IMS emergency call goes to UTRAN; `LOW_POW_HIGH_ACCU_POS` for positioning with low power and high accuracy. -/
abbrev valuesDueOnLocationsAreGiven : Rule (CommonValue "values due on locations are given") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩, ⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.4"⟩, ⟨"29.518", "6.4.6.2.5"⟩, ⟨"29.518", "6.4.6.2.11"⟩, ⟨"29.518", "6.4.6.2.12"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(casesFor locationCases x).isEmpty
  demands x := (casesFor locationCases x).all fun c => x.value.has c.field && c.values.contains (x.text c.field)
  respected := { type := "RequestLocInfo", value := readJson "{\"reqRatType\":true}", told := [("the consumer asks for the RAT type", true)] }
  broken := { type := "RequestLocInfo", value := readJson "{\"reqRatType\":false}", told := [("the consumer asks for the RAT type", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesDueOnLocationsAreGiven.watch : Watch valuesDueOnLocationsAreGiven where read := locationValues "values due on locations are given"

def locationSilences : List NamfSilence := [⟨"RequestPosInfo", "reportingInd", [has "evtRptAllowedAreas"], "the UE reports events inside the areas"⟩]

/-- When a request has areas where the UE may report events and no `reportingInd`, the UE reports inside these areas. -/
abbrev reportsAreInsideTheAreasByDefault : Rule (CommonConclusion "reports are inside the areas by default") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(silencesRead locationSilences x).isEmpty
  demands x := (silencesRead locationSilences x).any fun s => x.result == s.says
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"evtRptAllowedAreas\":[{}]}", field := "reportingInd", result := "the UE reports events inside the areas" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"evtRptAllowedAreas\":[{}]}", field := "reportingInd", result := "the UE reports events outside the areas" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsAreInsideTheAreasByDefault.watch : Watch reportsAreInsideTheAreasByDefault where read := commonConclusions "reports are inside the areas by default"

/-- When the privacy class of the UE calls for a notification or a verification, a request for its position should have at least one of `lcsServiceType`, `externalClientIdentification`, `afID` and `codeWord`. -/
abbrev privateRequestShouldTellWhoAsks : Rule (CommonValue "private request should tell who asks") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.type == "RequestPosInfo" && x.holds ["the class of privacy for a call or a session that is not related calls for a notification or a verification of the UE"]
  demands x := ["lcsServiceType", "externalClientIdentification", "afID", "codeWord"].any x.value.has
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"codeWord\":\"w\"}", told := [("the class of privacy for a call or a session that is not related calls for a notification or a verification of the UE", true)] }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\"}", told := [("the class of privacy for a call or a session that is not related calls for a notification or a verification of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privateRequestShouldTellWhoAsks.watch : Watch privateRequestShouldTellWhoAsks where read := locationValues "private request should tell who asks"

/-- In a request with the location type `NOTIFICATION_VERIFICATION_ONLY`, the `lcsServiceAuthInfo` of `uePrivacyRequirements`, when it is there, is `NOTIFICATION_ONLY` or `NOTIFICATION_AND_VERIFICATION_ONLY`. -/
abbrev verificationOnlyHasItsAuthorization : Rule (CommonValue "verification only has its authorization") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "RequestPosInfo" && x.text "lcsLocation" == "NOTIFICATION_VERIFICATION_ONLY" && hasAlong ["uePrivacyRequirements", "lcsServiceAuthInfo"] x.value
  demands x := ((valuesAlong ["uePrivacyRequirements", "lcsServiceAuthInfo"] x.value).map plainText).all fun v => ["NOTIFICATION_ONLY", "NOTIFICATION_AND_VERIFICATION_ONLY"].contains v
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"NOTIFICATION_VERIFICATION_ONLY\",\"supi\":\"imsi-123450000000001\",\"uePrivacyRequirements\":{\"lcsServiceAuthInfo\":\"NOTIFICATION_ONLY\"}}" }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"NOTIFICATION_VERIFICATION_ONLY\",\"supi\":\"imsi-123450000000001\",\"uePrivacyRequirements\":{\"lcsServiceAuthInfo\":\"LOCATION_ALLOWED_WITH_NOTIFICATION\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verificationOnlyHasItsAuthorization.watch : Watch verificationOnlyHasItsAuthorization where read := locationValues "verification only has its authorization"

/-- A request does not ask for the class `MULTIPLE_QOS` in `lcsQoS` when the AMF does not support the feature MUTIQOS. -/
abbrev severalQosClassesNeedTheFeature : Rule (CommonValue "several qos classes need the feature") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "RequestPosInfo" && x.value.has "lcsQoS" && x.told.contains (feature "MUTIQOS", false)
  demands x := (((valuesAlong ["lcsQoS", "lcsQosClass"] x.value).map plainText).contains "MULTIPLE_QOS") == false
  respected := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"lcsQoS\":{\"lcsQosClass\":\"ASSURED\"}}", told := [((feature "MUTIQOS"), false)] }
  broken := { type := "RequestPosInfo", value := readJson "{\"lcsClientType\":\"EMERGENCY_SERVICES\",\"lcsLocation\":\"CURRENT_LOCATION\",\"supi\":\"imsi-123450000000001\",\"lcsQoS\":{\"lcsQosClass\":\"MULTIPLE_QOS\"}}", told := [((feature "MUTIQOS"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalQosClassesNeedTheFeature.watch : Watch severalQosClassesNeedTheFeature where read := locationValues "several qos classes need the feature"

/-- How the AMF selects the LMF.
From: 29.518 6.4.6.2.2 -/
def lmfChoices : List CommonDuty := [
  ⟨"selects the LMF of lmfId", [["the request for a position has lmfId", "the AMF selects an LMF for the request"]]⟩]

/-- An AMF should select the LMF that `lmfId` of the request names. -/
abbrev namedLmfShouldBeSelected : Rule (AmfDeed "named lmf should be selected") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue lmfChoices
  demands x := x.done
  respected := { nfType := "AMF", deed := "selects the LMF of lmfId", told := [("the request for a position has lmfId", true), ("the AMF selects an LMF for the request", true)], done := true }
  broken := { nfType := "AMF", deed := "selects the LMF of lmfId", told := [("the request for a position has lmfId", true), ("the AMF selects an LMF for the request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedLmfShouldBeSelected.watch : Watch namedLmfShouldBeSelected where read := amfDeeds "named lmf should be selected"

/-- What the AMF may change in the request for the LMF.
From: 29.518 6.4.6.2.2 -/
def timesOverwritten : List CommonDuty := [
  ⟨"gives the LMF another response time than maxRespTime", [["the request for a position has maxRespTime", "the AMF passes the response time to the LMF"]]⟩]

/-- An AMF may give the LMF another greatest response time than the `maxRespTime` of the request, for example so that the HTTP request does not time out. -/
abbrev responseTimeMayBeOverwritten : Rule (AmfDeed "response time may be overwritten") where
  sources := [⟨"29.518", "6.4.6.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue timesOverwritten
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the LMF another response time than maxRespTime", told := [("the request for a position has maxRespTime", true), ("the AMF passes the response time to the LMF", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the LMF another response time than maxRespTime", told := [("the request for a position has maxRespTime", true), ("the AMF passes the response time to the LMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseTimeMayBeOverwritten.watch : Watch responseTimeMayBeOverwritten where read := amfDeeds "response time may be overwritten"

/-- When the AMF has no estimate made.
From: 29.518 6.4.6.3.3 -/
def estimatesForbidden : List CommonDuty := [
  ⟨"has an estimate of the location of the UE made", [["lcsLocation of the request is NOTIFICATION_VERIFICATION_ONLY"]]⟩]

/-- An AMF does not have an estimate of the location made for a request with the location type `NOTIFICATION_VERIFICATION_ONLY`. -/
abbrev noEstimateForAVerificationOnly : Rule (AmfDeed "no estimate for a verification only") where
  sources := [⟨"29.518", "6.4.6.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue estimatesForbidden
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "has an estimate of the location of the UE made", told := [("lcsLocation of the request is NOTIFICATION_VERIFICATION_ONLY", true)], done := false }
  broken := { nfType := "AMF", deed := "has an estimate of the location of the UE made", told := [("lcsLocation of the request is NOTIFICATION_VERIFICATION_ONLY", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEstimateForAVerificationOnly.watch : Watch noEstimateForAVerificationOnly where read := amfDeeds "no estimate for a verification only"

/-- The answer to a request of a GMLC that asked only for a notification and a verification of privacy may have `locationPrivacyVerResult`, how the UE answered. -/
abbrev privacyResultMayBeGiven : Rule (CommonValue "privacy result may be given") where
  sources := [⟨"29.518", "6.4.6.2.3"⟩, ⟨"29.518", "6.4.6.2.11"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["ProvidePosInfo", "ProvidePosInfoExt"].contains x.type && x.holds ["the request asked only for a notification and a verification of privacy"]
  demands x := x.value.has "locationPrivacyVerResult"
  respected := { type := "ProvidePosInfo", value := readJson "{\"locationPrivacyVerResult\":\"LOCATION_ALLOWED\"}", told := [("the request asked only for a notification and a verification of privacy", true)] }
  broken := { type := "ProvidePosInfo", value := readJson "{}", told := [("the request asked only for a notification and a verification of privacy", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyResultMayBeGiven.watch : Watch privacyResultMayBeGiven where read := locationValues "privacy result may be given"

/-- In an answer about the location of a UE, `location` has exactly one location: in E-UTRA, in NR, or over non-3GPP access. When `additionalLocation` is there too, this one is over non-3GPP access, and `location` is in E-UTRA or in NR. -/
abbrev givenLocationIsOfOneKind : Rule (CommonValue "given location is of one kind") where
  sources := [⟨"29.518", "6.4.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "ProvideLocInfo" && !(locationsGiven x).isEmpty
  demands x := (locationsGiven x).all fun (l, v) => l.any v.has && (["eutraLocation", "nrLocation", "n3gaLocation"].filter v.has).length == 1
  respected := { type := "ProvideLocInfo", value := readJson "{\"location\":{\"nrLocation\":{}}}" }
  broken := { type := "ProvideLocInfo", value := readJson "{\"location\":{\"nrLocation\":{},\"n3gaLocation\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givenLocationIsOfOneKind.watch : Watch givenLocationIsOfOneKind where read := locationValues "given location is of one kind"

/-- The places in `location` where a location over 3GPP access has this attribute. -/
def insideLocation (field : String) (j : Json) : Bool := ["eutraLocation", "nrLocation", "utraLocation", "geraLocation"].any fun k => hasAlong ["location", k, field] j

/-- The geographical information in an answer about the location of a UE stands in `geoInfo`, and no `geographicalInformation` stands in `location`. -/
abbrev geographicalInformationHasItsPlace : Rule (CommonValue "geographical information has its place") where
  sources := [⟨"29.518", "6.4.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "ProvideLocInfo" && (x.holds ["the AMF gives geographical information"] || insideLocation "geographicalInformation" x.value)
  demands x := x.value.has "geoInfo" && !insideLocation "geographicalInformation" x.value
  respected := { type := "ProvideLocInfo", value := readJson "{\"geoInfo\":{},\"location\":{\"nrLocation\":{}}}", told := [("the AMF gives geographical information", true)] }
  broken := { type := "ProvideLocInfo", value := readJson "{\"location\":{\"nrLocation\":{\"geographicalInformation\":\"00\"}}}", told := [("the AMF gives geographical information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def geographicalInformationHasItsPlace.watch : Watch geographicalInformationHasItsPlace where read := locationValues "geographical information has its place"

/-- An AMF that gives the age of the location may give it in `locationAge`, or in the `ageOfLocationInformation` in `location`. -/
abbrev ageOfALocationHasTwoPlaces : Rule (CommonValue "age of a location has two places") where
  sources := [⟨"29.518", "6.4.6.2.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.type == "ProvideLocInfo" && x.holds ["the AMF gives the age of the location"]
  demands x := x.value.has "locationAge" || insideLocation "ageOfLocationInformation" x.value
  respected := { type := "ProvideLocInfo", value := readJson "{\"location\":{\"nrLocation\":{\"ageOfLocationInformation\":5}}}", told := [("the AMF gives the age of the location", true)] }
  broken := { type := "ProvideLocInfo", value := readJson "{\"location\":{\"nrLocation\":{}}}", told := [("the AMF gives the age of the location", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ageOfALocationHasTwoPlaces.watch : Watch ageOfALocationHasTwoPlaces where read := locationValues "age of a location has two places"

/-- What a consumer gives in a cancellation with the identities of EPS.
From: 29.518 6.4.6.2.7 -/
def dummyValues : List CommonDuty := [
  ⟨"gives a dummy value for hgmlcCallBackURI", [["the cancellation has hgmlcAddr and epsLdrReference"]]⟩,
  ⟨"gives a dummy value for ldrReference", [["the cancellation has hgmlcAddr and epsLdrReference"]]⟩]

/-- A consumer that cancels a deferred location with `hgmlcAddr` and `epsLdrReference` gives dummy values for `hgmlcCallBackURI` and `ldrReference`. -/
abbrev cancellationForEpsHasDummyValues : Rule (AmfDeed "cancellation for eps has dummy values") where
  sources := [⟨"29.518", "6.4.6.2.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.nfType != "AMF" && x.isDue dummyValues
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives a dummy value for hgmlcCallBackURI", told := [("the cancellation has hgmlcAddr and epsLdrReference", true)], done := true }
  broken := { nfType := "SMF", deed := "gives a dummy value for hgmlcCallBackURI", told := [("the cancellation has hgmlcAddr and epsLdrReference", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationForEpsHasDummyValues.watch : Watch cancellationForEpsHasDummyValues where read := amfDeeds "cancellation for eps has dummy values"

/-- What the AMF does with them.
From: 29.518 6.4.6.2.7 -/
def valuesIgnored : List CommonDuty := [
  ⟨"uses hgmlcCallBackURI of the cancellation", [["the cancellation has hgmlcAddr and epsLdrReference"]]⟩,
  ⟨"uses ldrReference of the cancellation", [["the cancellation has hgmlcAddr and epsLdrReference"]]⟩]

/-- An AMF ignores `hgmlcCallBackURI` and `ldrReference` in a cancellation that has `hgmlcAddr` and `epsLdrReference`. -/
abbrev dummyValuesAreIgnored : Rule (AmfDeed "dummy values are ignored") where
  sources := [⟨"29.518", "6.4.6.2.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue valuesIgnored
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "uses hgmlcCallBackURI of the cancellation", told := [("the cancellation has hgmlcAddr and epsLdrReference", true)], done := false }
  broken := { nfType := "AMF", deed := "uses hgmlcCallBackURI of the cancellation", told := [("the cancellation has hgmlcAddr and epsLdrReference", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dummyValuesAreIgnored.watch : Watch dummyValuesAreIgnored where read := amfDeeds "dummy values are ignored"

end FiveG.Amf
