import FiveG.NrRrc.MeasReporting

/-! What a measurement report holds besides cells and relay UEs (38.331 5.5.5.1): the identity of a cell, the SFTD, the RSSI, the delays, the location, the sidelink pools, the interference and the Rx-Tx time difference. The course is written as in `MeasReporting.lean`; what the UE has to report is a fact, `measHas…`, with the names of the message. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-- The message has for these fields what the UE has, when they are due, and nothing when they are not. -/
def measCopied {l : List Act} (x : RrcDeed l) (has : RrcMessage) (due : Bool) (fields : List String) : Bool := fields.all fun f => x.sent.all f == if due then has.all f else []

/-! ## The identity of a cell -/

/-- Fact: what the UE has obtained of the cell of reportCGI. The entries of its two lists are numbered: `("plmn-IdentityInfoList", "1")`, `("cellIdentity of plmn 1", …)`, `("npn-IdentityInfoList", "1")`, `("cellIdentity of npn 1", …)`. -/
def measCgiKind := "what was obtained of the cell of reportCGI"
def measHasCgi (fields : List (String × String)) : Act := measHolds measCgiKind "" fields []
def measCgiHeld {l : List Act} (x : RrcDeed l) : RrcMessage := measHeld x measCgiKind ""
def measPlmnFields : List String := ["plmn-IdentityList", "trackingAreaCode", "trackingAreaList", "ranac", "cellIdentity", "cellReservedForOperatorUse", "gNB-ID-Length"]
def measNpnFields : List String := ["npn-IdentityList", "trackingAreaCode", "ranac", "cellIdentity", "cellReservedForOperatorUse", "gNB-ID-Length"]
def measEntryFields (m : RrcMessage) (list entry : String) (fields : List String) : List String := list :: (m.all list).flatMap fun n => fields.map (resumeEntryOf · (entry ++ " " ++ n))
def measNpnSupport := supporting "nr-CGI-Reporting-NPN"
def measHsdnSupport := supporting "nr-CGI-Reporting-HSDN"
def measLteHsdnSupport := supporting "eutra-CGI-Reporting-HSDN"
/-- Fact: the MIB of the cell says that SIB1 is not broadcast. -/
def measNoSib1 := fact "told by the MIB of the cell of reportCGI that SIB1 is not broadcast"
def measNoSib1Fields : List String := ["ssb-SubcarrierOffset of noSIB1", "pdcch-ConfigSIB1 of noSIB1"]
/-- The report is one for reportCGI, on an applicable cell of this kind. -/
def measCgiReport {l : List Act} (x : RrcDeed l) (kind : Act) : Bool := measIsReport x && measTypeIn (measR x) ["reportCGI"] && x.is kind && (kind == measCgiNr || x.isNot measCgiNr) && measHas x measCgiKind ""
/-- The report for an NR cell of reportCGI that was detected has, of what the UE obtained:
    if it has plmn-IdentityInfoList, this list, with for each entry plmn-IdentityList, cellIdentity and cellReservedForOperatorUse, and trackingAreaCode, trackingAreaList, ranac and gNB-ID-Length where there are any; and frequencyBandList if there is one;
    if the UE supports nr-CGI-Reporting-NPN and has npn-IdentityInfoList, this list, with for each entry npn-IdentityList, trackingAreaCode, cellIdentity and cellReservedForOperatorUse, and ranac and gNB-ID-Length where there are any; and cellReservedForOtherUse if there is one;
    if the UE supports nr-CGI-Reporting-HSDN and has hsdn-Cell, this one; otherwise, if the MIB says that SIB1 is not broadcast, noSIB1 with ssb-SubcarrierOffset and pdcch-ConfigSIB1 of the MIB. What a condition does not ask for is absent. -/
abbrev measReportCgiNr : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measCgiReport x measCgiNr
  demands x := (let h := measCgiHeld x; let hsdn := x.is measHsdnSupport && h.has "hsdn-Cell"; let npn := x.is measNpnSupport && h.has "npn-IdentityInfoList"
  measCopied x h (h.has "plmn-IdentityInfoList") ("frequencyBandList" :: measEntryFields h "plmn-IdentityInfoList" "plmn" measPlmnFields) && measCopied x h npn ("cellReservedForOtherUse" :: measEntryFields h "npn-IdentityInfoList" "npn" measNpnFields) &&
  measCopied x h hsdn ["hsdn-Cell"] && measCopied x h (!hsdn && x.is measNoSib1) measNoSib1Fields) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("plmn-IdentityInfoList", "1"), ("plmn-IdentityList of plmn 1", "00101"), ("cellIdentity of plmn 1", "12"), ("cellReservedForOperatorUse of plmn 1", "notReserved")] })
    [asSecurityOn, measCgiNr, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("plmn-IdentityInfoList", "1"), ("plmn-IdentityList of plmn 1", "00101"), ("cellIdentity of plmn 1", "12"), ("cellReservedForOperatorUse of plmn 1", "notReserved"), ("npn-IdentityInfoList", "1")]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("ssb-SubcarrierOffset of noSIB1", "4")] })
    [asSecurityOn, measCgiNr, measNoSib1, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("ssb-SubcarrierOffset of noSIB1", "4"), ("pdcch-ConfigSIB1 of noSIB1", "5")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportCgiNr.watch : Watch measReportCgiNr where read := rrcDeeds [submission measurementReport]

/-- Facts: the UE has all the mandatory fields of cgi-Info-EPC, of cgi-Info-5GC, of cgi-Info of the E-UTRA cell; it is capable of E-UTRA with 5GC. -/
def measHasAll (what : String) : Act := fact ("with all the mandatory fields obtained of " ++ what)
def measLte5gc := fact "E-UTRA/5GC capable"
/-- The report for an E-UTRA cell of reportCGI that was detected has, as SystemInformationBlockType1 of the cell broadcasts them: if the UE has all the mandatory fields of cgi-Info-EPC, the fields for EPC in it; if it is E-UTRA/5GC capable and has all those of cgi-Info-5GC, the fields for 5GC in it; if it has those of cgi-Info, freqBandIndicator, and multiBandInfoList and freqBandIndicatorPriority when the cell broadcasts them; if it supports eutra-CGI-Reporting-HSDN and has hsdn-Cell, this one. What a condition does not ask for is absent.
    The contents of cgi-Info-EPC and of cgi-Info-5GC are each one value here, the whole of the fields broadcast. -/
abbrev measReportCgiLte : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measCgiReport x measCgiEutra
  demands x := (let h := measCgiHeld x
  measCopied x h (x.is (measHasAll "cgi-Info-EPC")) ["cgi-Info-EPC"] && measCopied x h (x.is measLte5gc && x.is (measHasAll "cgi-Info-5GC")) ["cgi-Info-5GC"] &&
  measCopied x h (x.is (measHasAll "cgi-Info")) ["freqBandIndicator", "multiBandInfoList", "freqBandIndicatorPriority"] && measCopied x h (x.is measLteHsdnSupport) ["hsdn-Cell"]) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("cgi-Info-EPC", "a"), ("freqBandIndicator", "7")] })
    [asSecurityOn, measCgiEutra, measHasAll "cgi-Info-EPC", measHasAll "cgi-Info", reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("cgi-Info-EPC", "a"), ("freqBandIndicator", "7"), ("hsdn-Cell", "true")]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("freqBandIndicator", "7")] })
    [asSecurityOn, measCgiEutra, measHasAll "cgi-Info", reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("freqBandIndicator", "7"), ("multiBandInfoList", "3")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportCgiLte.watch : Watch measReportCgiLte where read := rrcDeeds [submission measurementReport]

/-! ## The SFTD -/

/-- Fact: the SFTD results with this cell: sfn-OffsetResult and frameBoundaryOffsetResult as lower layers give them, and the RSRP, on SSB for a cell of NR. The PSCell has the name "PSCell". -/
def measSftdKind := "SFTD results with a cell"
def measHasSftd (cell sfn boundary rsrp : String) : Act := measHolds measSftdKind cell [("sfn-OffsetResult", sfn), ("frameBoundaryOffsetResult", boundary), ("rsrp-Result", rsrp)] []
/-- The entry of the message on this cell, whose fields are named after it, is right. -/
def measSftdSaid {l : List Act} (x : RrcDeed l) (cell entry : String) : Bool :=
  let h := measHeld x measSftdKind cell
  ["sfn-OffsetResult", "frameBoundaryOffsetResult", "rsrp-Result"].all fun f => x.sent.get (resumeEntryOf f entry) == if f == "rsrp-Result" && !(measR x).says "reportRSRP" "true" then none else h.get f
/-- When the report configuration has reportSFTD-Meas true, the report has measResultSFTD-NR for an object of NR and measResultSFTD-EUTRA for one of E-UTRA: sfn-OffsetResult and frameBoundaryOffsetResult as lower layers give them, and, with reportRSRP true, the RSRP of the PSCell, on SSB for NR. Otherwise, with reportSFTD-NeighMeas and an object of NR, it has measResultCellListSFTD-NR, with an entry for each applicable cell with results: its PCI, the same two results, and, with reportRSRP true, its RSRP on SSB. Without reportRSRP there is no RSRP, and in the other cases none of these fields. -/
abbrev measReportSftd : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let r := measR x; let o := measO x; let own := r.says "reportSFTD-Meas" "true"; let near := measOnNr o && !own && r.has "reportSFTD-NeighMeas"; let nr := "measResultSFTD-NR"; let lte := "measResultSFTD-EUTRA"; let list := "measResultCellListSFTD-NR"
  let cells := if near then (measNamesOf x measSftdKind).filter (· != "PSCell") else []
  (x.sent.has nr == (own && measOnNr o)) && (x.sent.has lte == (own && measOnEutra o)) && (!x.sent.has nr || measSftdSaid x "PSCell" nr) && (!x.sent.has lte || measSftdSaid x "PSCell" lte) &&
  (x.sent.all list).length == cells.length && cells.all fun c => (x.sent.all list).contains c && measSftdSaid x c (resumeEntryOf list c)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultSFTD-NR", present), ("sfn-OffsetResult of measResultSFTD-NR", "12"), ("frameBoundaryOffsetResult of measResultSFTD-NR", "-40"), ("rsrp-Result of measResultSFTD-NR", "70")] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportSFTD"), ("reportSFTD-Meas", "true"), ("reportRSRP", "true")], measObject "MCG 2" [("measObject", "measObjectNR")], measHasSftd "PSCell" "12" "-40" "70"]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultCellListSFTD-NR", "17"), ("sfn-OffsetResult of measResultCellListSFTD-NR of 17", "12"), ("frameBoundaryOffsetResult of measResultCellListSFTD-NR of 17", "-40")] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "reportSFTD"), ("reportSFTD-NeighMeas", present)], measObject "MCG 2" [("measObject", "measObjectNR")], measHasSftd "17" "12" "-40" "70", measHasSftd "18" "13" "-40" "60"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportSftd.watch : Watch measReportSftd where read := rrcDeeds [submission measurementReport]

/-! ## The RSSI and the delays of PDCP -/

/-- Fact: the sample values of the RSSI that lower layers gave in the reportInterval, in the steps of the reported range. -/
def measSamples (values : List Nat) : Act := { verb := "has the RSSI samples of the reportInterval", about := pack values }
def measSamplesOf {l : List Act} (x : RrcDeed l) : List Nat := ((x.known.find? (·.verb == (measSamples []).verb)).map fun a => unpack a.about).getD []
/-- `n` is `part` divided by `whole`, rounded to a whole number. -/
def measRounded (n part whole : Nat) : Bool := 2 * part ≤ 2 * n * whole + whole && 2 * n * whole ≤ 2 * part + whole
/-- The power of a step of the reported range, which counts in steps of 1 dB, in billionths of the lowest one. -/
def measRssiPower (step : Nat) : Nat := ([1000000000, 1258925412, 1584893192, 1995262315, 2511886432, 3162277660, 3981071706, 5011872336, 6309573445, 7943282347].getD (step % 10) 0) * 10 ^ (step / 10)
/-- The mean of the powers of these samples is at the step `n`, or between it and the next one on either side. -/
def measLinearMean (n : Nat) (samples : List Nat) : Bool :=
  let sum := (samples.map measRssiPower).sum; decide (n = 0 ∨ measRssiPower (n - 1) * samples.length < sum) && decide (sum < measRssiPower (n + 1) * samples.length)
/-- With measRSSI-ReportConfig, and only then, the report has rssi-Result, the average of the sample values that lower layers gave in the reportInterval, taken on the powers themselves and not on their levels in dB and then put on the reported range, to the step, and channelOccupancy, the rounded percentage of these values that are beyond channelOccupancyThreshold. -/
abbrev measReportRssi : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ ((measR x).has "measRSSI-ReportConfig" = false ∨ measSamplesOf x ≠ [])
  demands x := (let all := measSamplesOf x; let t := ((measR x).number "channelOccupancyThreshold").getD 0; let said := [x.sent.number "rssi-Result", x.sent.number "channelOccupancy"]
  if (measR x).has "measRSSI-ReportConfig" then said.all (·.isSome) && measLinearMean ((x.sent.number "rssi-Result").getD 0) all && measRounded ((x.sent.number "channelOccupancy").getD 0) (100 * (all.filter (t < ·)).length) all.length else said.all (·.isNone)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3")], numbers := [("rssi-Result", 36), ("channelOccupancy", 67)] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("measRSSI-ReportConfig", present)] [("channelOccupancyThreshold", 25)], measSamples [20, 30, 40]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3")], numbers := [("rssi-Result", 30), ("channelOccupancy", 67)] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "periodical"), ("measRSSI-ReportConfig", present)] [("channelOccupancyThreshold", 25)], measSamples [20, 30, 40]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportRssi.watch : Watch measReportRssi where read := rrcDeeds [submission measurementReport]

/-- Fact: this average, or this excess, uplink PDCP delay is available for this DRB. -/
def measHasDelay (list drb value : String) : Act := reconfOn { verb := "has available for " ++ list, name := drb } value
def measDelayLists : List String := ["ul-PDCP-DelayValueResultList", "ul-PDCP-ExcessDelayResultList"]
/-- When average uplink PDCP delay values are available, the report has them in ul-PDCP-DelayValueResultList, each for its DRB; when PDCP excess delay measurements are available, it has them in ul-PDCP-ExcessDelayResultList. -/
abbrev measReportDelays : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ (measDelayLists.any fun f => x.known.any fun a => a.verb == (measHasDelay f "" "").verb) = true
  demands x := (measDelayLists.all fun f => (x.known.filter fun a => a.verb == (measHasDelay f "" "").verb).all fun a => x.sent.says f a.name && x.sent.says (resumeEntryOf f a.name) (word a.about)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("ul-PDCP-DelayValueResultList", "5"), ("ul-PDCP-DelayValueResultList of 5", "120")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measHasDelay "ul-PDCP-DelayValueResultList" "5" "120"]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("ul-PDCP-DelayValueResultList", "5"), ("ul-PDCP-DelayValueResultList of 5", "120")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measHasDelay "ul-PDCP-ExcessDelayResultList" "5" "120"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportDelays.watch : Watch measReportDelays where read := rrcDeeds [submission measurementReport]

/-! ## The location -/

/-- Fact: the UE has this to report on its location and its surroundings: for commonLocationInfo what it has not reported yet; for the two lists of access points and beacons, their RSSI. -/
def measPlaceKind (field : String) : String := "available for " ++ field
def measHasPlace (field : String) (fields : List (String × String)) (rssi : List (String × Nat) := []) : Act := measHolds (measPlaceKind field) "" fields rssi
/-- The fields of a location information that are copied, each group with the field of the report configuration that asks for it and the one of otherConfig that goes with it. -/
def measPlaces : List (String × String × String × List String) :=
  [("includeCommonLocationInfo", "obtainCommonLocation", "commonLocationInfo", ["locationTimestamp", "locationCoordinate", "velocityEstimate", "locationError", "locationSource", "gnss-TOD-msec"]),
   ("includeSensor-Meas", "sensorNameList", "sensor-LocationInfo", ["sensor-MeasurementInformation", "sensor-MotionInformation"]), ("includeWLAN-Meas", "wlanNameList", "wlan-LocationInfo", []), ("includeBT-Meas", "btNameList", "bt-LocationInfo", [])]
/-- When its report configuration has the field for it and the UE has something to give, the report has:
    with includeCommonLocationInfo, and detailed location information that has not been reported, commonLocationInfo with locationTimestamp, and locationCoordinate, velocityEstimate, locationError, locationSource and gnss-TOD-msec where they are available;
    with includeSensor-Meas, sensor-LocationInfo with sensor-MeasurementInformation and sensor-MotionInformation where they are available; with includeWLAN-Meas, wlan-LocationInfo with the results of the WLAN access points, and with includeBT-Meas, bt-LocationInfo with those of the Bluetooth beacons, both in decreasing order of the RSSI.
    Without the field of the report configuration, it does not have them, unless an otherConfig asks for them in this report. -/
abbrev measReportPlace : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (measPlaces.all fun (asks, other, field, parts) => let h := measHeld x (measPlaceKind field) ""; let there := measHas x (measPlaceKind field) ""
  if (measR x).has asks then !there || (x.sent.has field && measCopied x h true parts && (parts != [] || measTop h.numbers.length h.numbers (x.sent.all (resumeEntryOf "entry" field)))) else !x.sent.has field || x.is (otherReportAsks other)) = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("wlan-LocationInfo", present), ("entry of wlan-LocationInfo", "b"), ("entry of wlan-LocationInfo", "a")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("includeWLAN-Meas", setupValue)], measHasPlace "wlan-LocationInfo" [] [("a", 40), ("b", 60)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("commonLocationInfo", present), ("locationCoordinate", "c")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("includeCommonLocationInfo", "true")], measHasPlace "commonLocationInfo" [("locationTimestamp", "t"), ("locationCoordinate", "c")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportPlace.watch : Watch measReportPlace where read := rrcDeeds [submission measurementReport]

/-- Facts: the coarse location that the UE has available; its altitude. -/
def measCoarse (value : String) : Act := hasValue "coarse location available" value
def measAltitudeIs (value : String) : Act := hasValue "altitude of the UE" value
/-- With coarseLocationRequest true in the report configuration, the report has coarseLocationInfo if the UE has it available; with includeAltitudeUE true, it has in altitudeUE the altitude of the UE. Without these, it has neither. -/
abbrev measReportAltitude : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ ((measR x).says "includeAltitudeUE" "true" = false ∨ (x.value "altitude of the UE").isSome = true)
  demands x := x.sent.get "coarseLocationInfo" = (if (measR x).says "coarseLocationRequest" "true" then x.value "coarse location available" else none) ∧ x.sent.get "altitudeUE" = (if (measR x).says "includeAltitudeUE" "true" then x.value "altitude of the UE" else none)
  respected := siWithValues (siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("altitudeUE", "120")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("includeAltitudeUE", "true")]]) [("altitude of the UE", "120")]
  broken := siWithValues (siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("coarseLocationInfo", "c")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" []]) [("coarse location available", "c")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportAltitude.watch : Watch measReportAltitude where read := rrcDeeds [submission measurementReport]

/-! ## Pools, interference, time difference -/

/-- The report for the NR sidelink has in measResultsListSL: with an event, the resource pools of poolsTriggeredList; otherwise the applicable pools with new results since the last periodical report, or since the measurement began or was reset; and no other. Each has its identity in sl-poolReportIdentity, and in sl-CBR-ResultsNR the channel busy ratio on PSSCH and PSCCH that lower layers give, if it is available. Without such a pool, the list is absent. -/
abbrev measReportPools : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ (measR x).says "measured" "NR sidelink" ∧ measTypeIn (measR x) ["eventTriggered", "periodical"]
  demands x := (let said := x.sent.all "measResultsListSL"; let r := measR x; let e := measHeld x measEntryKind x.cause.value
  let pools := (measThings x).filter fun t => t.says "kind" measPoolKind && if r.says "reportType" "eventTriggered" then e.says "poolsTriggeredList" t.name else measCounted r (measO x) t == some true && t.has "new"
  said.length == pools.length && pools.all fun t => said.contains t.name && x.sent.get (resumeEntryOf "sl-poolReportIdentity" t.name) == t.get "pool" && x.sent.number (resumeEntryOf "sl-CBR-ResultsNR" t.name) == t.number "CBR") = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultsListSL", "p1"), ("sl-poolReportIdentity of p1", "7")], numbers := [("sl-CBR-ResultsNR of p1", 40)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("measured", "NR sidelink"), ("reportType", "eventTriggered"), ("eventId", "eventC1")], measEntry "MCG 3" [("poolsTriggeredList", "p1")], measThing "p1" [("kind", measPoolKind), ("pool", "7")] [("CBR", 40)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultsListSL", "p1"), ("sl-poolReportIdentity of p1", "7")], numbers := [("sl-CBR-ResultsNR of p1", 40)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measObject "MCG 2" [("tx-PoolMeasToAddModList", "7")], measReport "MCG 1" [("measured", "NR sidelink"), ("reportType", "periodical")], measThing "p1" [("kind", measPoolKind), ("pool", "7")] [("CBR", 40)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportPools.watch : Watch measReportPools where read := rrcDeeds [submission measurementReport]

/-- The quantity of a CLI report, each with the list of the message and the field of its identity. -/
def measCliLists : List (String × String) := [("srs-RSRP", "measResultListSRS-RSRP"), ("cli-RSSI", "measResultListCLI-RSSI")]
/-- A report for cli-EventTriggered or cli-Periodical has in measResultCLI the resources that interfere the most, up to maxReportCLI, in decreasing order of their filtered results, each with its identity, srs-ResourceId or rssi-ResourceId, and its result. With an event, they are the resources of cli-TriggeredList: SRS resources when i1-Threshold is an SRS-RSRP, CLI-RSSI resources when it is a CLI-RSSI. Otherwise they are the applicable ones with new results: SRS resources when reportQuantityCLI is the SRS-RSRP, otherwise CLI-RSSI resources. The other list is absent, and so are both in other reports.
    The quantity of i1-Threshold is the field `trigger quantity`; the field `quantity` of a resource says which kind it is. -/
abbrev measReportCli : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x
  demands x := (let r := measR x; let event := r.says "reportType" "cli-EventTriggered"; let on := event || r.says "reportType" "cli-Periodical"; let e := measHeld x measEntryKind x.cause.value
  let quantity := if event then (r.get "trigger quantity").getD "" else if r.says "reportQuantityCLI" "srs-RSRP" then "srs-RSRP" else "cli-RSSI"
  measCliLists.all fun (q, list) =>
    let all := if !on || q != quantity then [] else (measThings x).filter fun t => t.says "kind" measCliKind && t.says "quantity" q && if event then e.says "cli-TriggeredList" t.name else t.has "new"
    measTop ((r.number "maxReportCLI").getD 0) (measRanked all "result") (x.sent.all list) && (x.sent.all list).all fun t => x.sent.number (resumeEntryOf list t) == (measHeld x measThingKind t).number "result") = true
  respected := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultListSRS-RSRP", "s2"), ("measResultListSRS-RSRP", "s1")], numbers := [("measResultListSRS-RSRP of s1", 40), ("measResultListSRS-RSRP of s2", 50)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "cli-EventTriggered"), ("trigger quantity", "srs-RSRP")] [("maxReportCLI", 4)], measEntry "MCG 3" [("cli-TriggeredList", "s1"), ("cli-TriggeredList", "s2")],
     measThing "s1" [("kind", measCliKind), ("quantity", "srs-RSRP")] [("result", 40)], measThing "s2" [("kind", measCliKind), ("quantity", "srs-RSRP")] [("result", 50)]]
  broken := siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultListSRS-RSRP", "s1")], numbers := [("measResultListSRS-RSRP of s1", 40)] })
    [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "cli-Periodical"), ("reportQuantityCLI", "cli-RSSI")] [("maxReportCLI", 4)], measThing "s1" [("kind", measCliKind), ("quantity", "srs-RSRP"), ("new", present)] [("result", 40)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportCli.watch : Watch measReportCli where read := rrcDeeds [submission measurementReport]

/-- A report for rxTxPeriodical has in measResultRxTxTimeDiff the latest result of the Rx-Tx time difference, when there is an applicable one. -/
abbrev measReportRxTx : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measIsReport x ∧ measTypeIn (measR x) ["rxTxPeriodical"] ∧ (x.value "latest Rx-Tx time difference").isSome = true
  demands x := x.sent.get "measResultRxTxTimeDiff" = x.value "latest Rx-Tx time difference"
  respected := siWithValues (siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultRxTxTimeDiff", "812")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "rxTxPeriodical")]]) [("latest Rx-Tx time difference", "812")]
  broken := siWithValues (siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultRxTxTimeDiff", "790")] }) [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", "rxTxPeriodical")]]) [("latest Rx-Tx time difference", "812")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measReportRxTx.watch : Watch measReportRxTx where read := rrcDeeds [submission measurementReport]

/-! ## The subjects -/

/-- Three UEs report: the identity of an NR cell; that of an E-UTRA cell; the SFTD of the PSCell, with the RSSI, an uplink delay and the altitude. -/
def measPartsScenario : List Event :=
  let link := [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  siCourse
  [siPlain (measReportStarts "MCG 3") (link ++ [measCgiNr, measNpnSupport, measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("npn-IdentityInfoList", "1"), ("npn-IdentityList of npn 1", "a"), ("trackingAreaCode of npn 1", "b"), ("cellIdentity of npn 1", "c"), ("cellReservedForOperatorUse of npn 1", "d")]])
     [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("npn-IdentityInfoList", "1"), ("npn-IdentityList of npn 1", "a"), ("trackingAreaCode of npn 1", "b"), ("cellIdentity of npn 1", "c"), ("cellReservedForOperatorUse of npn 1", "d")] }],
   siPlain (measReportStarts "MCG 3") (link ++ [measCgiEutra, measHasAll "cgi-Info-EPC", measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi [("cgi-Info-EPC", "a")]]) [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("cgi-Info-EPC", "a")] }],
   siPlain (measReportStarts "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "reportSFTD"), ("reportSFTD-Meas", "true"), ("measRSSI-ReportConfig", present), ("includeAltitudeUE", "true"), ("includeCommonLocationInfo", "true")] [("channelOccupancyThreshold", 25)], measObject "MCG 2" [("measObject", "measObjectEUTRA")],
       measHasSftd "PSCell" "12" "-40" "70", measSamples [20, 30], measHasDelay "ul-PDCP-DelayValueResultList" "5" "120", measHasPlace "commonLocationInfo" [("locationTimestamp", "t")]])
     [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultSFTD-EUTRA", present), ("sfn-OffsetResult of measResultSFTD-EUTRA", "12"), ("frameBoundaryOffsetResult of measResultSFTD-EUTRA", "-40"), ("ul-PDCP-DelayValueResultList", "5"), ("ul-PDCP-DelayValueResultList of 5", "120"), ("commonLocationInfo", present), ("locationTimestamp", "t"), ("altitudeUE", "120")], numbers := [("rssi-Result", 27), ("channelOccupancy", 50)] }] [] [("altitude of the UE", "120")]]
def measPartsSubject : Subject where
  title := "Identities, times and places in a measurement report"
  members := [⟨measReportCgiNr.watch⟩, ⟨measReportCgiLte.watch⟩, ⟨measReportSftd.watch⟩, ⟨measReportRssi.watch⟩, ⟨measReportDelays.watch⟩, ⟨measReportPlace.watch⟩, ⟨measReportAltitude.watch⟩]
  scenario := measPartsScenario
  together := Or.inr (by decide +kernel)

/-- Three UEs report: a sidelink pool, an SRS resource, and an Rx-Tx time difference. -/
def measResourceScenario : List Event :=
  let link := [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2"]
  siCourse
  [siPlain (measReportStarts "MCG 3") (link ++ [measReport "MCG 1" [("measured", "NR sidelink"), ("reportType", "eventTriggered"), ("eventId", "eventC1")], measEntry "MCG 3" [("poolsTriggeredList", "p1")], measThing "p1" [("kind", measPoolKind), ("pool", "7")] [("CBR", 40)]])
     [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultsListSL", "p1"), ("sl-poolReportIdentity of p1", "7")], numbers := [("sl-CBR-ResultsNR of p1", 40)] }],
   siPlain (measReportStarts "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "cli-Periodical"), ("reportQuantityCLI", "srs-RSRP")] [("maxReportCLI", 1)], measThing "s1" [("kind", measCliKind), ("quantity", "srs-RSRP"), ("new", present)] [("result", 40)]]) [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultListSRS-RSRP", "s1")], numbers := [("measResultListSRS-RSRP of s1", 40)] }],
   siPlain (measReportStarts "MCG 3") (link ++ [measReport "MCG 1" [("reportType", "rxTxPeriodical")]]) [submitsRrc { name := measurementReport, fields := [("measId", "3"), ("measResultRxTxTimeDiff", "812")] }] [] [("latest Rx-Tx time difference", "812")]]
def measResourceSubject : Subject where
  title := "Pools, interference and time difference in a measurement report"
  members := [⟨measReportPools.watch⟩, ⟨measReportCli.watch⟩, ⟨measReportRxTx.watch⟩]
  scenario := measResourceScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
