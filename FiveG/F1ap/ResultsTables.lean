import FiveG.F1ap.Elements

/-! F1AP, results of positioning measurements: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.166 Positioning Measurement Result -/

/-- The table of 9.3.1.166. The element is this row: the message writes it once, under its own name for it. -/
def positioningMeasurementResultIeTable : List Row := [
  .list "Positioning Measured Result Item" .mandatory none "" none 1 16384 [
    .choice "Measured Results Value" .mandatory none [
      or_ "UL Angle of Arrival" (.elsewhere "38.473 9.3.1.167"),
      or_ "UL SRS-RSRP" (.integer [(0, 126)]),
      or_ "UL RTOA" (.elsewhere "38.473 9.3.1.168"),
      or_ "gNB Rx-Tx Time Difference" (.elsewhere "38.473 9.3.1.170"),
      or_ "Zenith Angle of Arrival Information" (.elsewhere "38.473 9.3.1.239") (some .reject),
      or_ "Multiple UL AoA" (.elsewhere "38.473 9.3.1.245") (some .reject),
      or_ "UL SRS-RSRPP" (.elsewhere "38.473 9.3.1.246") (some .reject),
      or_ "UL RSCP" (.elsewhere "38.473 9.3.1.335") (some .reject),
      or_ "UL SRS-TDCT" (.elsewhere "38.473 9.3.1.365") (some .reject)],
    must_ "Time Stamp" (.elsewhere "38.473 9.3.1.171"),
    may_ "Measurement Quality" (.elsewhere "38.473 9.3.1.172"),
    may_ "Measurement Beam Information" (.elsewhere "38.473 9.3.1.173"),
    may_ "ARP ID" (.elsewhere "38.473 9.3.1.244") (some .ignore),
    may_ "SRS Resource type" (.elsewhere "38.473 9.3.1.247") (some .ignore),
    may_ "LoS/NLoS Information" (.elsewhere "38.473 9.3.1.249") (some .ignore),
    may_ "Mobile TRP Location Information" (.elsewhere "38.473 9.3.1.304") (some .ignore),
    .list "Aggregated Positioning SRS Resource ID List" .optional (some .ignore) "Aggregated Positioning SRS Resource ID Item" none 2 3 [
      must_ "Positioning SRS Resource ID" (.integer [(0, 63)]),
      must_ "Point A" (.integer [(0, 3279165)]) (some .ignore),
      .group "SCS Specific Carrier" .mandatory (some .ignore) [
        must_ "Offset To Carrier" (.integer [(0, 2199)]),
        must_ "Subcarrier Spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz480", "kHz960"]),
        must_ "Carrier Bandwidth" (.integer [(1, 275)])],
      may_ "PCI" (.integer [(0, 1007)]) (some .ignore)],
    may_ "Measured Frequency Hops" (.words ["singleHop", "multiHop"]) (some .ignore),
    may_ "Measurement Based On Aggregated Resources" (.words ["true"]) (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def positioningMeasurementResultIePlaces : ElementPlaces := { ends := [["Positioning Measurement Result"]], shape := .listed "Positioning Measured Result Item" }

/-- What the sender says by the element of 9.3.1.166. -/
def positioningMeasurementResultIeMeanings : List MessageMeaning := [
    { ie := ["Positioning Measured Result Item"], written := .any, fact := "these are results of measurements" },
    { ie := ["Positioning Measured Result Item", "Aggregated Positioning SRS Resource ID List"], written := .any, fact := "these are the Positioning SRS resources used across the aggregated carriers" }]

/-- An example of this element, with what the sender of the message knows. -/
def positioningMeasurementResultIeExample : ElementSent "Positioning Measurement Result" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Positioning Measured Result Item" [[num "UL Angle of Arrival" 7, num "Time Stamp" 7, list "Aggregated Positioning SRS Resource ID List" [[num "Positioning SRS Resource ID" 1, num "Point A" 1, group "SCS Specific Carrier" [num "Offset To Carrier" 1, word "Subcarrier Spacing" "kHz15", num "Carrier Bandwidth" 1]], [num "Positioning SRS Resource ID" 1, num "Point A" 1, group "SCS Specific Carrier" [num "Offset To Carrier" 1, word "Subcarrier Spacing" "kHz15", num "Carrier Bandwidth" 1]]]]]]
  criticality := [("Positioning Measured Result Item > Zenith Angle of Arrival Information", .reject), ("Positioning Measured Result Item > Multiple UL AoA", .reject)]
  facts := [
    { what := "these are results of measurements", ie := ["Positioning Measured Result Item"] },
    { what := "these are the Positioning SRS resources used across the aggregated carriers", ie := ["Positioning Measured Result Item", "Aggregated Positioning SRS Resource ID List"], place := [1] }]

/-! ## 9.3.1.167 UL Angle of Arrival -/

/-- The table of 9.3.1.167. -/
def ulAngleOfArrivalIeTable : List Row := [
  must_ "Azimuth Angle of Arrival" (.integer [(0, 3599)]),
  may_ "Zenith Angle of Arrival" (.integer [(0, 1799)]),
  may_ "LCS to GCS Translation AoA" (.elsewhere "38.473 9.3.1.241")]

/-- The IEs of the messages that are this element. -/
def ulAngleOfArrivalIePlaces : ElementPlaces := { ends := [["UL Angle of Arrival"], ["Value Angle of Arrival NR"]] }

/-- What the sender says by the element of 9.3.1.167. -/
def ulAngleOfArrivalIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the measured angle of arrival in the uplink" },
    { ie := ["LCS to GCS Translation AoA"], written := .nothing, fact := "the azimuth and the zenith are in the global coordinate system" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulAngleOfArrivalIeExample : ElementSent "UL Angle of Arrival" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Azimuth Angle of Arrival" 1]
  facts := [
    { what := "this is the measured angle of arrival in the uplink" }]

/-! ## 9.3.1.168 UL RTOA Measurement -/

/-- The table of 9.3.1.168. -/
def ulRtoaMeasurementIeTable : List Row := [
  .choice "UL RTOA Measurement" .mandatory none [
    or_ "k0" (.integer [(0, 1970049)]),
    or_ "k1" (.integer [(0, 985025)]),
    or_ "k2" (.integer [(0, 492513)]),
    or_ "k3" (.integer [(0, 246257)]),
    or_ "k4" (.integer [(0, 123129)]),
    or_ "k5" (.integer [(0, 61565)]),
    or_ "kminus1" (.integer [(0, 3940097)]) (some .ignore),
    or_ "kminus2" (.integer [(0, 7880193)]) (some .ignore),
    or_ "kminus3" (.integer [(0, 15760385)]) (some .ignore),
    or_ "kminus4" (.integer [(0, 31520769)]) (some .ignore),
    or_ "kminus5" (.integer [(0, 63041537)]) (some .ignore),
    or_ "kminus6" (.integer [(0, 126083073)]) (some .ignore)],
  may_ "Additional Path List" (.elsewhere "38.473 9.3.1.169"),
  may_ "Extended Additional Path List" (.elsewhere "38.473 9.3.1.248") (some .ignore),
  may_ "TRP Rx TEG Information" (.elsewhere "38.473 9.3.1.280") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def ulRtoaMeasurementIePlaces : ElementPlaces := { ends := [["UL RTOA"]] }

/-- What the sender says by the element of 9.3.1.168. -/
def ulRtoaMeasurementIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the UL RTOA that was measured" }]

/-- What the receiver does with the element of 9.3.1.168, or with these IEs of it. -/
def ulRtoaMeasurementIeDuties : List ReceiverDuty := [
    { ie := ["Additional Path List"], deed := "uses the IE", when := (.has "Extended Additional Path List"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def ulRtoaMeasurementIeExample : ElementSent "UL RTOA Measurement" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "k0" 1, list "Additional Path List" [[num "k0" 1]], list "Extended Additional Path List" [[num "k0" 1]]]
  criticality := [("kminus1", .ignore), ("kminus2", .ignore)]
  facts := [
    { what := "this is the UL RTOA that was measured" }]

/-! ## 9.3.1.169 Additional Path List -/

/-- The table of 9.3.1.169. The element is this row: the message writes it once, under its own name for it. -/
def additionalPathListIeTable : List Row := [
  .list "Additional Path Item" .mandatory none "" none 1 2 [
    .choice "Relative Path Delay" .mandatory none [
      or_ "k0" (.integer [(0, 16351)]),
      or_ "k1" (.integer [(0, 8176)]),
      or_ "k2" (.integer [(0, 4088)]),
      or_ "k3" (.integer [(0, 2044)]),
      or_ "k4" (.integer [(0, 1022)]),
      or_ "k5" (.integer [(0, 511)]),
      or_ "kminus1" (.integer [(0, 32701)]) (some .ignore),
      or_ "kminus2" (.integer [(0, 65401)]) (some .ignore),
      or_ "kminus3" (.integer [(0, 130801)]) (some .ignore),
      or_ "kminus4" (.integer [(0, 261601)]) (some .ignore),
      or_ "kminus5" (.integer [(0, 523201)]) (some .ignore),
      or_ "kminus6" (.integer [(0, 1046401)]) (some .ignore)],
    may_ "Path Quality" (.elsewhere "38.473 9.3.1.172"),
    may_ "Multiple UL AoA" (.elsewhere "38.473 9.3.1.245") (some .ignore),
    may_ "Path Power" (.elsewhere "38.473 9.3.1.246") (some .ignore)]]

/-- The IEs of the messages that are this element. -/
def additionalPathListIePlaces : ElementPlaces := { ends := [["Additional Path List"]], shape := .listed "Additional Path Item" }

/-- What the sender says by the element of 9.3.1.169. -/
def additionalPathListIeMeanings : List MessageMeaning := [
    { ie := ["Additional Path Item"], written := .any, fact := "these are the results of the time measurement for additional paths" }]

/-- An example of this element, with what the sender of the message knows. -/
def additionalPathListIeExample : ElementSent "Additional Path List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Additional Path Item" [[num "k0" 1]]]
  criticality := [("Additional Path Item > kminus1", .ignore), ("Additional Path Item > kminus2", .ignore)]
  facts := [
    { what := "these are the results of the time measurement for additional paths", ie := ["Additional Path Item"] }]

/-! ## 9.3.1.170 gNB Rx-Tx Time Difference -/

/-- The table of 9.3.1.170. -/
def gnbRxTxTimeDifferenceIeTable : List Row := [
  .choice "gNB Rx-Tx Time Difference Measurement" .mandatory none [
    or_ "k0" (.integer [(0, 1970049)]),
    or_ "k1" (.integer [(0, 985025)]),
    or_ "k2" (.integer [(0, 492513)]),
    or_ "k3" (.integer [(0, 246257)]),
    or_ "k4" (.integer [(0, 123129)]),
    or_ "k5" (.integer [(0, 61565)]),
    or_ "kminus1" (.integer [(0, 3940097)]) (some .ignore),
    or_ "kminus2" (.integer [(0, 7880193)]) (some .ignore),
    or_ "kminus3" (.integer [(0, 15760385)]) (some .ignore),
    or_ "kminus4" (.integer [(0, 31520769)]) (some .ignore),
    or_ "kminus5" (.integer [(0, 63041537)]) (some .ignore),
    or_ "kminus6" (.integer [(0, 126083073)]) (some .ignore)],
  may_ "Additional Path List" (.elsewhere "38.473 9.3.1.169"),
  may_ "Extended Additional Path List" (.elsewhere "38.473 9.3.1.248") (some .ignore),
  may_ "TRP TEG Information" (.elsewhere "38.473 9.3.1.253") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def gnbRxTxTimeDifferenceIePlaces : ElementPlaces := { ends := [["gNB Rx-Tx Time Difference"]] }

/-- What the sender says by the element of 9.3.1.170. -/
def gnbRxTxTimeDifferenceIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the gNB Rx-Tx time difference that was measured" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbRxTxTimeDifferenceIeExample : ElementSent "gNB Rx-Tx Time Difference" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "k0" 1]
  criticality := [("kminus1", .ignore), ("kminus2", .ignore)]
  facts := [
    { what := "this is the gNB Rx-Tx time difference that was measured" }]

/-! ## 9.3.1.171 Time Stamp -/

/-- The table of 9.3.1.171. -/
def timeStampIeTable : List Row := [
  must_ "System Frame Number" (.integer [(0, 1023)]),
  .choice "Slot Index" .mandatory none [
    or_ "SCS-15" (.integer [(0, 9)]),
    or_ "SCS-30" (.integer [(0, 19)]),
    or_ "SCS-60" (.integer [(0, 39)]),
    or_ "SCS-120" (.integer [(0, 79)]),
    or_ "SCS-480" (.integer [(0, 319)]) (some .reject),
    or_ "SCS-960" (.integer [(0, 639)]) (some .reject)],
  may_ "Measurement Time" (.elsewhere "38.473 9.3.1.183"),
  may_ "Symbol Index" (.integer [(0, 13)]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def timeStampIePlaces : ElementPlaces := { ends := [["Time Stamp"], ["Location Time Stamp"]] }

/-- What the sender says by the element of 9.3.1.171. -/
def timeStampIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the time stamp of the measurement" }]

/-- What the receiver does with the element of 9.3.1.171, or with these IEs of it. -/
def timeStampIeDuties : List ReceiverDuty := [
    { ie := ["Symbol Index"], deed := "applies the IE though the measurement is not one of UL RSCP", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def timeStampIeExample : ElementSent "Time Stamp" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "System Frame Number" 1, num "SCS-15" 1, num "Symbol Index" 1]
  criticality := [("SCS-480", .reject), ("SCS-960", .reject)]
  facts := [
    { what := "this is the time stamp of the measurement" }]

/-! ## 9.3.1.172 TRP Measurement Quality -/

/-- The table of 9.3.1.172. -/
def trpMeasurementQualityIeTable : List Row := [
  .choice "TRP Measurement Quality" .mandatory none [
    .group "Timing Measurement Quality" .alternative none [
      must_ "Measurement Quality" (.integer [(0, 31)]),
      must_ "Resolution" (.words ["0.1m", "1m", "10m", "30m"])],
    .group "Angle Measurement Quality" .alternative none [
      must_ "Azimuth Quality" (.integer [(0, 255)]),
      may_ "Zenith Quality" (.integer [(0, 255)]),
      must_ "Resolution" (.words ["0.1deg"])],
    .group "Phase Quality" .alternative (some .ignore) [
      must_ "Phase Quality Index" (.integer [(0, 179)]),
      must_ "Phase Quality Resolution" (.words ["0.1deg", "1deg"])]]]

/-- The IEs of the messages that are this element. -/
def trpMeasurementQualityIePlaces : ElementPlaces := { ends := [["Path Quality"], ["Positioning Measurement Result", "Measurement Quality"], ["Value Angle of Arrival NR per TRP", "Measurement Quality"], ["Measured Results Associated Information List", "Measurement Quality"]] }

/-- What the sender says by the element of 9.3.1.172. -/
def trpMeasurementQualityIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how good the measurement is, as the TRP can best tell" },
    { ie := ["Phase Quality"], written := .any, fact := "it has the value of NR-PhaseQuality of TS 37.355" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpMeasurementQualityIeExample : ElementSent "TRP Measurement Quality" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Phase Quality" [num "Phase Quality Index" 1, word "Phase Quality Resolution" "0.1deg"]]
  criticality := [("Phase Quality", .ignore)]
  facts := [
    { what := "this is how good the measurement is, as the TRP can best tell" },
    { what := "it has the value of NR-PhaseQuality of TS 37.355", ie := ["Phase Quality"] }]

/-! ## 9.3.1.173 Measurement Beam Information -/

/-- The table of 9.3.1.173. -/
def measurementBeamInformationIeTable : List Row := [
  may_ "PRS Resource ID" (.integer [(0, 63)]),
  may_ "PRS Resource Set ID" (.integer [(0, 7)]),
  may_ "SSB Index" (.integer [(0, 63)])]

/-- The IEs of the messages that are this element. -/
def measurementBeamInformationIePlaces : ElementPlaces := { ends := [["Measurement Beam Information"]] }

/-- What the sender says by the element of 9.3.1.173. -/
def measurementBeamInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the beam that received when UL signals were measured" }]

/-- An example of this element, with what the sender of the message knows. -/
def measurementBeamInformationIeExample : ElementSent "Measurement Beam Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "PRS Resource ID" 1]
  facts := [
    { what := "this is the beam that received when UL signals were measured" }]

/-! ## 9.3.1.199 E-CID Measurement Result -/

/-- The table of 9.3.1.199. -/
def eCidMeasurementResultIeTable : List Row := [
  may_ "Geographical Coordinates" (.elsewhere "38.473 9.3.1.184"),
  .list "Measured Results List" .optional none "E-CID Measured Results Item" none 1 64 [
    .choice "Measured Results Value" .mandatory none [
      or_ "Value Angle of Arrival NR" (.elsewhere "38.473 9.3.1.167"),
      or_ "Value Timing Advance NR" (.integer [(0, 7690)]) (some .ignore),
      or_ "Value Angle of Arrival NR per TRP" (.elsewhere "38.473 9.3.1.352") (some .ignore)]],
  may_ "Mobile Access Point Location Information" (.elsewhere "38.473 9.3.1.304") (some .ignore),
  .list "Measured Results Associated Information List" .optional (some .ignore) "Measured Results Associated Information Item" none 1 64 [
    may_ "Time Stamp" (.elsewhere "38.473 9.3.1.171"),
    may_ "Measurement Quality" (.elsewhere "38.473 9.3.1.172")]]

/-- The IEs of the messages that are this element. -/
def eCidMeasurementResultIePlaces : ElementPlaces := { ends := [["E-CID Measurement Result"]] }

/-- What the sender says by the element of 9.3.1.199. -/
def eCidMeasurementResultIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the result of the E-CID measurement" },
    { ie := ["Geographical Coordinates"], written := .any, fact := "it is the configured estimate of where the antenna of the cell is" },
    { ie := ["Mobile Access Point Location Information"], written := .any, fact := "it is where the mobile access point of the cell that goes with the mobile TRP is" },
    { ie := ["Measured Results Associated Information List"], written := .any, fact := "its items are in the order of the measured results" },
    { ie := ["Measured Results Associated Information List", "Time Stamp"], written := .any, fact := "it is that of the measured result at the same place" },
    { ie := ["Measured Results Associated Information List", "Measurement Quality"], written := .any, fact := "it is that of the measured result at the same place" }]

/-- What the receiver does with the element of 9.3.1.199, or with these IEs of it. -/
def eCidMeasurementResultIeDuties : List ReceiverDuty := [
    { ie := ["Geographical Coordinates"], deed := "applies the IE though the measurements are per TRP", yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def eCidMeasurementResultIeExample : ElementSent "E-CID Measurement Result" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Geographical Coordinates" 7, num "Mobile Access Point Location Information" 7]
  criticality := [("Measured Results List > Value Timing Advance NR", .ignore), ("Measured Results List > Value Angle of Arrival NR per TRP", .ignore)]
  facts := [
    { what := "this is the result of the E-CID measurement" },
    { what := "it is the configured estimate of where the antenna of the cell is", ie := ["Geographical Coordinates"] },
    { what := "it is where the mobile access point of the cell that goes with the mobile TRP is", ie := ["Mobile Access Point Location Information"] }]

/-! ## 9.3.1.204 Search Window Information -/

/-- The table of 9.3.1.204. -/
def searchWindowInformationIeTable : List Row := [
  must_ "Expected Propagation Delay" (.integer [(-3841, 3841)]),
  must_ "Delay Uncertainty" (.integer [(1, 246)])]

/-- The IEs of the messages that are this element. -/
def searchWindowInformationIePlaces : ElementPlaces := { ends := [["Search Window Information"]] }

/-- What the sender says by the element of 9.3.1.204. -/
def searchWindowInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the search window of the TRP" },
    { ie := ["Expected Propagation Delay"], written := .any, fact := "it tells when the SRS is expected at the TRP, in units of 4 Ts from the UL RTOA reference time, with Ts one second over 15000 times 2048; that reference time is T0 plus 10 times the system frame number of the SRS plus its subframe number over 1000, with T0 the SFN initialisation time; it is the centre of the search window" },
    { ie := ["Delay Uncertainty"], written := .any, fact := "it tells how uncertain the expected arrival of the SRS at the TRP is, in units of 4 Ts, with Ts one second over 15000 times 2048; the search window has this length on each side of its centre" }]

/-- An example of this element, with what the sender of the message knows. -/
def searchWindowInformationIeExample : ElementSent "Search Window Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [below "Expected Propagation Delay" 3841, num "Delay Uncertainty" 1]
  facts := [
    { what := "it is the search window of the TRP" },
    { what := "it tells when the SRS is expected at the TRP, in units of 4 Ts from the UL RTOA reference time, with Ts one second over 15000 times 2048; that reference time is T0 plus 10 times the system frame number of the SRS plus its subframe number over 1000, with T0 the SFN initialisation time; it is the centre of the search window", ie := ["Expected Propagation Delay"] },
    { what := "it tells how uncertain the expected arrival of the SRS at the TRP is, in units of 4 Ts, with Ts one second over 15000 times 2048; the search window has this length on each side of its centre", ie := ["Delay Uncertainty"] }]

/-! ## 9.3.1.238 UL-AoA Assistance Information -/

/-- The table of 9.3.1.238. -/
def ulAoaAssistanceInformationIeTable : List Row := [
  .choice "AngleMeasurement" .mandatory none [
    .group "Expected UL Angle of Arrival" .alternative none [
      .group "Expected Azimuth AoA" .mandatory none [
        must_ "Expected Azimuth AoA Value" (.integer [(0, 3599)]),
        must_ "Expected Azimuth AoA Uncertainty Range" (.integer [(0, 3599)])],
      .group "Expected Zenith AoA" .optional none [
        must_ "Expected Zenith AoA Value" (.integer [(0, 1799)]),
        must_ "Expected Zenith AoA Uncertainty Range" (.integer [(0, 1799)])]],
    .group "Expected UL Angle of Arrival Zenith Only" .alternative none [
      must_ "Expected Zenith AoA Value" (.integer [(0, 1799)]),
      must_ "Expected Zenith AoA Uncertainty Range" (.integer [(0, 1799)])]],
  may_ "LCS to GCS Translation" (.elsewhere "38.473 9.3.1.241")]

/-- The IEs of the messages that are this element. -/
def ulAoaAssistanceInformationIePlaces : ElementPlaces := { ends := [["AoA Search Window Information"]] }

/-- What the sender says by the element of 9.3.1.238. -/
def ulAoaAssistanceInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the expected angle of arrival in the uplink, with the range of its uncertainty" },
    { ie := ["Expected UL Angle of Arrival", "Expected Azimuth AoA"], written := .any, fact := "the azimuth is expected within half the uncertainty range on each side of the value" },
    { ie := ["Expected UL Angle of Arrival", "Expected Azimuth AoA", "Expected Azimuth AoA Value"], written := .any, fact := "it is the middle of the range in which the azimuth is expected" },
    { ie := ["Expected UL Angle of Arrival", "Expected Azimuth AoA", "Expected Azimuth AoA Uncertainty Range"], written := .any, fact := "it is the width of the range in which the azimuth is expected" },
    { ie := ["Expected UL Angle of Arrival", "Expected Zenith AoA"], written := .any, fact := "the zenith is expected within half the uncertainty range on each side of the value" },
    { ie := ["Expected UL Angle of Arrival", "Expected Zenith AoA", "Expected Zenith AoA Value"], written := .any, fact := "it is the middle of the range in which the zenith is expected" },
    { ie := ["Expected UL Angle of Arrival Zenith Only", "Expected Zenith AoA Value"], written := .any, fact := "it is the middle of the range in which the zenith is expected" },
    { ie := ["Expected UL Angle of Arrival", "Expected Zenith AoA", "Expected Zenith AoA Uncertainty Range"], written := .any, fact := "it is the width of the range in which the zenith is expected" },
    { ie := ["Expected UL Angle of Arrival Zenith Only", "Expected Zenith AoA Uncertainty Range"], written := .any, fact := "it is the width of the range in which the zenith is expected" },
    { ie := ["Expected UL Angle of Arrival Zenith Only"], written := .any, fact := "the zenith is expected within half the uncertainty range on each side of the value" },
    { ie := ["LCS to GCS Translation"], written := .nothing, fact := "the azimuth and the zenith are in the global coordinate system" },
    { ie := ["LCS to GCS Translation"], written := .any, fact := "with the zenith alone, the z axis of the local coordinate system goes along the axis of the linear array" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulAoaAssistanceInformationIeExample : ElementSent "UL-AoA Assistance Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Expected UL Angle of Arrival" [group "Expected Azimuth AoA" [num "Expected Azimuth AoA Value" 1, num "Expected Azimuth AoA Uncertainty Range" 1]]]
  facts := [
    { what := "this is the expected angle of arrival in the uplink, with the range of its uncertainty" },
    { what := "the azimuth is expected within half the uncertainty range on each side of the value", ie := ["Expected UL Angle of Arrival", "Expected Azimuth AoA"] },
    { what := "it is the middle of the range in which the azimuth is expected", ie := ["Expected UL Angle of Arrival", "Expected Azimuth AoA", "Expected Azimuth AoA Value"] }]

/-! ## 9.3.1.239 Zenith Angle of Arrival Information -/

/-- The table of 9.3.1.239. -/
def zenithAngleOfArrivalInformationIeTable : List Row := [
  must_ "Zenith Angle of Arrival" (.integer [(0, 1799)]),
  may_ "LCS to GCS Translation" (.elsewhere "38.473 9.3.1.241")]

/-- The IEs of the messages that are this element. -/
def zenithAngleOfArrivalInformationIePlaces : ElementPlaces := { ends := [["Zenith Angle of Arrival Information"]] }

/-- What the sender says by the element of 9.3.1.239. -/
def zenithAngleOfArrivalInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the zenith angle of arrival, which can come from a measurement with a linear array" },
    { ie := ["LCS to GCS Translation"], written := .nothing, fact := "the zenith is in the global coordinate system" },
    { ie := ["LCS to GCS Translation"], written := .any, fact := "the z axis of the local coordinate system goes along the axis of the linear array" }]

/-- An example of this element, with what the sender of the message knows. -/
def zenithAngleOfArrivalInformationIeExample : ElementSent "Zenith Angle of Arrival Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Zenith Angle of Arrival" 1, num "LCS to GCS Translation" 7]
  facts := [
    { what := "this is the zenith angle of arrival, which can come from a measurement with a linear array" },
    { what := "the z axis of the local coordinate system goes along the axis of the linear array", ie := ["LCS to GCS Translation"] }]

/-! ## 9.3.1.241 LCS to GCS Translation -/

/-- The table of 9.3.1.241. -/
def lcsToGcsTranslationIeTable : List Row := [
  must_ "Alpha" (.integer [(0, 3599)]),
  must_ "Beta" (.integer [(0, 3599)]),
  must_ "Gamma" (.integer [(0, 3599)])]

/-- The IEs of the messages that are this element. -/
def lcsToGcsTranslationIePlaces : ElementPlaces := { ends := [["LCS to GCS Translation"], ["LCS to GCS Translation AoA"]] }

/-- What the sender says by the element of 9.3.1.241. -/
def lcsToGcsTranslationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this turns the local coordinate system into the global one" }]

/-- An example of this element, with what the sender of the message knows. -/
def lcsToGcsTranslationIeExample : ElementSent "LCS to GCS Translation" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Alpha" 1, num "Beta" 1, num "Gamma" 1]
  facts := [
    { what := "this turns the local coordinate system into the global one" }]

/-! ## 9.3.1.242 Response Time -/

/-- The table of 9.3.1.242. -/
def responseTimeIeTable : List Row := [
  must_ "Time" (.integer [(1, 128)]),
  must_ "Time Unit" (.words ["second", "ten-seconds", "ten-milliseconds"])]

/-- The IEs of the messages that are this element. -/
def responseTimeIePlaces : ElementPlaces := { ends := [["Response Time"]] }

/-- What the sender says by the element of 9.3.1.242. -/
def responseTimeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the results of the measurement are to be reported within this time" }]

/-- An example of this element, with what the sender of the message knows. -/
def responseTimeIeExample : ElementSent "Response Time" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Time" 1, word "Time Unit" "second"]
  facts := [
    { what := "the results of the measurement are to be reported within this time" }]

/-! ## 9.3.1.245 Multiple UL AoA -/

/-- The table of 9.3.1.245. The element is this row: the message writes it once, under its own name for it. -/
def multipleUlAoaIeTable : List Row := [
  .list "UL AoA List" .mandatory none "UL AoA item" none 1 8 [
    .choice "AngleMeasurement" .mandatory none [
      or_ "UL Angle of Arrival" (.elsewhere "38.473 9.3.1.167"),
      .group "UL Zenith Angle of Arrival" .alternative none [
        must_ "Zenith Angle of Arrival Information" (.elsewhere "38.473 9.3.1.239")]]]]

/-- The IEs of the messages that are this element. -/
def multipleUlAoaIePlaces : ElementPlaces := { ends := [["Multiple UL AoA"]], shape := .listed "UL AoA List" }

/-- What the sender says by the element of 9.3.1.245. -/
def multipleUlAoaIeMeanings : List MessageMeaning := [
    { ie := ["UL AoA List"], written := .any, fact := "these are the values of several angles of arrival in the uplink" }]

/-- An example of this element, with what the sender of the message knows. -/
def multipleUlAoaIeExample : ElementSent "Multiple UL AoA" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "UL AoA List" [[num "UL Angle of Arrival" 7]]]
  facts := [
    { what := "these are the values of several angles of arrival in the uplink", ie := ["UL AoA List"] }]

/-! ## 9.3.1.246 UL SRS-RSRPP -/

/-- The table of 9.3.1.246. The element is this row: the message writes it once, under its own name for it. -/
def ulSrsRsrppIeTable : List Row := [
  must_ "First Path RSRP Power" (.integer [(0, 126)])]

/-- The IEs of the messages that are this element. -/
def ulSrsRsrppIePlaces : ElementPlaces := { ends := [["Path Power"], ["UL SRS-RSRPP"]], shape := .single "First Path RSRP Power" }

/-- What the sender says by the element of 9.3.1.246. -/
def ulSrsRsrppIeMeanings : List MessageMeaning := [
    { ie := ["First Path RSRP Power"], written := .any, fact := "this is the measured UL SRS RSRPP" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulSrsRsrppIeExample : ElementSent "UL SRS-RSRPP" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "First Path RSRP Power" 1]
  facts := [
    { what := "this is the measured UL SRS RSRPP", ie := ["First Path RSRP Power"] }]

/-! ## 9.3.1.248 Extended Additional Path List -/

/-- The table of 9.3.1.248. The element is this row: the message writes it once, under its own name for it. -/
def extendedAdditionalPathListIeTable : List Row := [
  .list "Additional Path Item" .mandatory none "" none 1 8 [
    .choice "Relative Path Delay" .mandatory none [
      or_ "k0" (.integer [(0, 16351)]),
      or_ "k1" (.integer [(0, 8176)]),
      or_ "k2" (.integer [(0, 4088)]),
      or_ "k3" (.integer [(0, 2044)]),
      or_ "k4" (.integer [(0, 1022)]),
      or_ "k5" (.integer [(0, 511)]),
      or_ "kminus1" (.integer [(0, 32701)]) (some .ignore),
      or_ "kminus2" (.integer [(0, 65401)]) (some .ignore),
      or_ "kminus3" (.integer [(0, 130801)]) (some .ignore),
      or_ "kminus4" (.integer [(0, 261601)]) (some .ignore),
      or_ "kminus5" (.integer [(0, 523201)]) (some .ignore),
      or_ "kminus6" (.integer [(0, 1046401)]) (some .ignore)],
    may_ "Path Quality" (.elsewhere "38.473 9.3.1.172"),
    may_ "Multiple UL AoA" (.elsewhere "38.473 9.3.1.245"),
    may_ "Path Power" (.elsewhere "38.473 9.3.1.246")]]

/-- The IEs of the messages that are this element. -/
def extendedAdditionalPathListIePlaces : ElementPlaces := { ends := [["Extended Additional Path List"]], shape := .listed "Additional Path Item" }

/-- What the sender says by the element of 9.3.1.248. -/
def extendedAdditionalPathListIeMeanings : List MessageMeaning := [
    { ie := ["Additional Path Item"], written := .any, fact := "these are the results of the time measurement for further additional paths" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedAdditionalPathListIeExample : ElementSent "Extended Additional Path List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Additional Path Item" [[num "k0" 1]]]
  criticality := [("Additional Path Item > kminus1", .ignore), ("Additional Path Item > kminus2", .ignore)]
  facts := [
    { what := "these are the results of the time measurement for further additional paths", ie := ["Additional Path Item"] }]

/-! ## 9.3.1.249 LoS/NLoS Information -/

/-- The table of 9.3.1.249. -/
def losNlosInformationIeTable : List Row := [
  .choice "LoS/NLoS Indicator" .mandatory none [
    .group "Soft Indicator" .alternative none [
      must_ "LoS/NLoS Indicator Soft" (.integer [(0, 10)])],
    .group "Hard Indicator" .alternative none [
      must_ "LoS/NLoS Indicator Hard" (.words ["NLoS", "LoS"])]]]

/-- The IEs of the messages that are this element. -/
def losNlosInformationIePlaces : ElementPlaces := { ends := [["LoS/NLoS Information"]] }

/-- What the sender says by the element of 9.3.1.249. -/
def losNlosInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it tells for the UL measurement whether the path is a line of sight" },
    { ie := ["Soft Indicator", "LoS/NLoS Indicator Soft"], written := .any, fact := "it is how likely a line of sight is, in steps of 0.1 from 0 to 1" },
    { ie := ["Soft Indicator", "LoS/NLoS Indicator Soft"], written := (.number 0), fact := "the path is not a line of sight" },
    { ie := ["Soft Indicator", "LoS/NLoS Indicator Soft"], written := (.number 10), fact := "the path is a line of sight" }]

/-- An example of this element, with what the sender of the message knows. -/
def losNlosInformationIeExample : ElementSent "LoS/NLoS Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Soft Indicator" [num "LoS/NLoS Indicator Soft" 0]]
  facts := [
    { what := "it tells for the UL measurement whether the path is a line of sight" },
    { what := "it is how likely a line of sight is, in steps of 0.1 from 0 to 1", ie := ["Soft Indicator", "LoS/NLoS Indicator Soft"] },
    { what := "the path is not a line of sight", ie := ["Soft Indicator", "LoS/NLoS Indicator Soft"] }]

/-! ## 9.3.1.254 Measurement Characteristics Request Indicator -/

/-- The table of 9.3.1.254. The element is this row: the message writes it once, under its own name for it. -/
def measurementCharacteristicsRequestIndicatorIeTable : List Row := [
  must_ "Measurement characteristic request indicator" (.bits 16 16)]

/-- The IEs of the messages that are this element. -/
def measurementCharacteristicsRequestIndicatorIePlaces : ElementPlaces := { ends := [["Measurement Characteristics Request Indicator"]], shape := .single "Measurement characteristic request indicator" }

/-- What the sender says by the element of 9.3.1.254. -/
def measurementCharacteristicsRequestIndicatorIeMeanings : List MessageMeaning := [
    { ie := ["Measurement characteristic request indicator"], written := .any, fact := "the gNB-CU asks for these characteristics of the measurement" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 1 true), fact := "the Measurement Beam Information is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 1 false), fact := "the Measurement Beam Information is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 2 true), fact := "the Extended Additional Path List is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 2 false), fact := "the Extended Additional Path List is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 3 true), fact := "the power of the additional paths is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 3 false), fact := "the power of the additional paths is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 4 true), fact := "several UL AoAs of an additional path is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 4 false), fact := "several UL AoAs of an additional path is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 5 true), fact := "the LoS/NLoS Information is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 5 false), fact := "the LoS/NLoS Information is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 6 true), fact := "the TRP Rx TEG association for UL-TDOA is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 6 false), fact := "the TRP Rx TEG association for UL-TDOA is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 7 true), fact := "the TRP RxTx TEG ID for DL and UL positioning is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 7 false), fact := "the TRP RxTx TEG ID for DL and UL positioning is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 8 true), fact := "the SRS Resource Type is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 8 false), fact := "the SRS Resource Type is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 9 true), fact := "several instances of the measurement is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 9 false), fact := "several instances of the measurement is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 10 true), fact := "the location of the mobile TRP is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 10 false), fact := "the location of the mobile TRP is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 11 true), fact := "the aggregation of SRS bandwidth in the joint UL positioning measurement is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 11 false), fact := "the aggregation of SRS bandwidth in the joint UL positioning measurement is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 12 true), fact := "the IDs of the aggregated Positioning SRS resources in the joint UL positioning measurement is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 12 false), fact := "the IDs of the aggregated Positioning SRS resources in the joint UL positioning measurement is asked for", so := false },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 13 true), fact := "the UL SRS-TDCP in the UL SRS-TDCT is asked for" },
    { ie := ["Measurement characteristic request indicator"], written := (.bit 13 false), fact := "the UL SRS-TDCP in the UL SRS-TDCT is asked for", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def measurementCharacteristicsRequestIndicatorIeExample : ElementSent "Measurement Characteristics Request Indicator" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Measurement characteristic request indicator" "1100000000000000"]
  facts := [
    { what := "the gNB-CU asks for these characteristics of the measurement", ie := ["Measurement characteristic request indicator"] },
    { what := "the Measurement Beam Information is asked for", ie := ["Measurement characteristic request indicator"] },
    { what := "the Extended Additional Path List is asked for", ie := ["Measurement characteristic request indicator"] }]

/-! ## 9.3.1.255 UE Reporting Information -/

/-- The table of 9.3.1.255. -/
def ueReportingInformationIeTable : List Row := [
  must_ "Reporting Amount" (.words ["0", "1", "2", "4", "8", "16", "32", "64"]),
  must_ "Reporting Interval" (.words ["none", "1", "2", "4", "8", "10", "16", "20", "32", "64"]),
  may_ "Reporting IntervalIMs" (.integer [(1, 999)]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def ueReportingInformationIePlaces : ElementPlaces := { ends := [["UE Reporting Information"]] }

/-- What the sender says by the element of 9.3.1.255. -/
def ueReportingInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how the UE reports" },
    { ie := ["Reporting Amount"], written := (.number 0), fact := "the periodic reports go on without end" },
    { ie := ["Reporting Interval"], written := .any, fact := "it is in seconds" },
    { ie := ["Reporting IntervalIMs"], written := .any, fact := "it is the time between two reports of the location, and the response time asked for of the first one, in ms" }]

/-- What the receiver does with the element of 9.3.1.255, or with these IEs of it. -/
def ueReportingInformationIeDuties : List ReceiverDuty := [
    { ie := ["Reporting Interval"], deed := "uses the IE", when := (.has "Reporting IntervalIMs"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def ueReportingInformationIeExample : ElementSent "UE Reporting Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Reporting Amount" 0, word "Reporting Interval" "none", num "Reporting IntervalIMs" 1]
  criticality := [("Reporting IntervalIMs", .ignore)]
  facts := [
    { what := "this is how the UE reports" },
    { what := "the periodic reports go on without end", ie := ["Reporting Amount"] },
    { what := "it is in seconds", ie := ["Reporting Interval"] }]

/-! ## 9.3.1.335 UL RSCP -/

/-- The table of 9.3.1.335. The element is this row: the message writes it once, under its own name for it. -/
def ulRscpIeTable : List Row := [
  must_ "UL RSCP" (.integer [(0, 3599)])]

/-- The IEs of the messages that are this element. -/
def ulRscpIePlaces : ElementPlaces := { ends := [["UL RSCP"]], shape := .single "UL RSCP" }

/-- What the sender says by the element of 9.3.1.335. -/
def ulRscpIeMeanings : List MessageMeaning := [
    { ie := ["UL RSCP"], written := .any, fact := "this is the measured carrier phase of the UL reference signal" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulRscpIeExample : ElementSent "UL RSCP" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "UL RSCP" 1]
  facts := [
    { what := "this is the measured carrier phase of the UL reference signal", ie := ["UL RSCP"] }]

/-! ## 9.3.1.352 E-CID Angle of Arrival per TRP -/

/-- The table of 9.3.1.352. The element is this row: the message writes it once, under its own name for it. -/
def eCidAngleOfArrivalPerTrpIeTable : List Row := [
  .list "Angle of Arrival NR per TRP List" .mandatory none "Angle of Arrival NR per TRP Item" none 1 64 [
    must_ "TRP ID" (.elsewhere "38.473 9.3.1.197"),
    may_ "TRP Geographical Coordinates" (.elsewhere "38.473 9.3.1.184"),
    must_ "UL Angle of Arrival" (.elsewhere "38.473 9.3.1.167"),
    must_ "Time Stamp" (.elsewhere "38.473 9.3.1.171"),
    may_ "Measurement Quality" (.elsewhere "38.473 9.3.1.172")]]

/-- The IEs of the messages that are this element. -/
def eCidAngleOfArrivalPerTrpIePlaces : ElementPlaces := { ends := [["Value Angle of Arrival NR per TRP"]], shape := .listed "Angle of Arrival NR per TRP List" }

/-- What the sender says by the element of 9.3.1.352. -/
def eCidAngleOfArrivalPerTrpIeMeanings : List MessageMeaning := [
    { ie := ["Angle of Arrival NR per TRP List"], written := .any, fact := "this is the UL angle of arrival measured for each TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def eCidAngleOfArrivalPerTrpIeExample : ElementSent "E-CID Angle of Arrival per TRP" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Angle of Arrival NR per TRP List" [[num "TRP ID" 1, num "UL Angle of Arrival" 7, num "Time Stamp" 7]]]
  facts := [
    { what := "this is the UL angle of arrival measured for each TRP", ie := ["Angle of Arrival NR per TRP List"] }]

/-! ## 9.3.1.364 Channel Response Information -/

/-- The table of 9.3.1.364. -/
def channelResponseInformationIeTable : List Row := [
  must_ "Channel Response Window Size" (.words ["32", "64", "128"]),
  must_ "Channel Response Number" (.words ["8", "16", "24"])]

/-- The IEs of the messages that are this element. -/
def channelResponseInformationIePlaces : ElementPlaces := { ends := [["Channel Response Information"]] }

/-- What the sender says by the element of 9.3.1.364. -/
def channelResponseInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the UL SRS-TDCT measurement that is asked for" },
    { ie := ["Channel Response Window Size"], written := .any, fact := "the channel response values are selected in a window of this size" },
    { ie := ["Channel Response Number"], written := .any, fact := "this many channel responses are selected in the window" }]

/-- An example of this element, with what the sender of the message knows. -/
def channelResponseInformationIeExample : ElementSent "Channel Response Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Channel Response Window Size" "32", word "Channel Response Number" "8"]
  facts := [
    { what := "it is about the UL SRS-TDCT measurement that is asked for" },
    { what := "the channel response values are selected in a window of this size", ie := ["Channel Response Window Size"] },
    { what := "this many channel responses are selected in the window", ie := ["Channel Response Number"] }]

/-! ## 9.3.1.365 UL SRS-TDCT -/

/-- The table of 9.3.1.365. The element is this row: the message writes it once, under its own name for it. -/
def ulSrsTdctIeTable : List Row := [
  .list "UL SRS-TDCT List" .mandatory none "UL SRS-TDCT Item" none 1 24 [
    .choice "Timing Information" .mandatory none [
      or_ "k0" (.integer [(0, 1970049)]),
      or_ "k1" (.integer [(0, 985025)]),
      or_ "k2" (.integer [(0, 492513)]),
      or_ "k3" (.integer [(0, 246257)]),
      or_ "k4" (.integer [(0, 123129)]),
      or_ "k5" (.integer [(0, 61565)])],
    may_ "Power Information" (.elsewhere "38.473 9.3.1.366")]]

/-- The IEs of the messages that are this element. -/
def ulSrsTdctIePlaces : ElementPlaces := { ends := [["UL SRS-TDCT"]], shape := .listed "UL SRS-TDCT List" }

/-- What the sender says by the element of 9.3.1.365. -/
def ulSrsTdctIeMeanings : List MessageMeaning := [
    { ie := ["UL SRS-TDCT List"], written := .any, fact := "this is the timing of the channel in the time domain for the UL SRS" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulSrsTdctIeExample : ElementSent "UL SRS-TDCT" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "UL SRS-TDCT List" [[num "k0" 1]]]
  facts := [
    { what := "this is the timing of the channel in the time domain for the UL SRS", ie := ["UL SRS-TDCT List"] }]

/-! ## 9.3.1.366 UL SRS-TDCP Item -/

/-- The table of 9.3.1.366. The element is this row: the message writes it once, under its own name for it. -/
def ulSrsTdcpItemIeTable : List Row := [
  must_ "UL SRS-TDCP Item" (.integer [(0, 126)])]

/-- The IEs of the messages that are this element. -/
def ulSrsTdcpItemIePlaces : ElementPlaces := { ends := [["Power Information"]], shape := .single "UL SRS-TDCP Item" }

/-- What the sender says by the element of 9.3.1.366. -/
def ulSrsTdcpItemIeMeanings : List MessageMeaning := [
    { ie := ["UL SRS-TDCP Item"], written := .any, fact := "this is the power of the channel in the time domain for the UL SRS, for one channel response" }]

/-- An example of this element, with what the sender of the message knows. -/
def ulSrsTdcpItemIeExample : ElementSent "UL SRS-TDCP Item" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "UL SRS-TDCP Item" 1]
  facts := [
    { what := "this is the power of the channel in the time domain for the UL SRS, for one channel response", ie := ["UL SRS-TDCP Item"] }]

end FiveG.F1ap
