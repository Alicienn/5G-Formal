import FiveG.F1ap.Elements

/-! F1AP, places and times: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.174 NG-RAN Access Point Position -/

/-- The table of 9.3.1.174. -/
def ngRanAccessPointPositionIeTable : List Row := [
  must_ "Latitude Sign" (.words ["North", "South"]),
  must_ "Degrees Of Latitude" (.integer [(0, 8388607)]),
  must_ "Degrees Of Longitude" (.integer [(-8388608, 8388607)]),
  must_ "Direction of Altitude" (.words ["Height", "Depth"]),
  must_ "Altitude" (.integer [(0, 32767)]),
  must_ "Uncertainty semi-major" (.integer [(0, 127)]),
  must_ "Uncertainty semi-minor" (.integer [(0, 127)]),
  must_ "Orientation of major axis" (.integer [(0, 179)]),
  must_ "Uncertainty Altitude" (.integer [(0, 127)]),
  must_ "Confidence" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def ngRanAccessPointPositionIePlaces : ElementPlaces := { ends := [["TRP Position"], ["Reference Point Position"]] }

/-- What the sender says by the element of 9.3.1.174. -/
def ngRanAccessPointPositionIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is where an NG-RAN access point, a TRP or an antenna reference point of a TRP is: an ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it" },
    { ie := ["Degrees Of Latitude"], written := .any, fact := "with the latitude X in degrees, from 0 to 90, it is the whole part of 2 to the power of 23, times X, over 90" },
    { ie := ["Degrees Of Longitude"], written := .any, fact := "with the longitude X in degrees, from -180 to 180, it is the whole part, rounded down, of 2 to the power of 24, times X, over 360" },
    { ie := ["Altitude"], written := .any, fact := "it is the whole part of the altitude in metres; the greatest value stands for every higher altitude too" },
    { ie := ["Uncertainty semi-major"], written := .any, fact := "with the value k, the uncertainty is 10 times (1.1 to the power of k, minus 1)" },
    { ie := ["Uncertainty semi-minor"], written := .any, fact := "with the value k, the uncertainty is 10 times (1.1 to the power of k, minus 1)" },
    { ie := ["Uncertainty Altitude"], written := .any, fact := "with the value k, the uncertainty of the altitude in metres is 45 times (1.025 to the power of k, minus 1)" },
    { ie := ["Confidence"], written := .any, fact := "it is in percent" }]

/-- An example of this element, with what the sender of the message knows. -/
def ngRanAccessPointPositionIeExample : ElementSent "NG-RAN Access Point Position" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Latitude Sign" "North", num "Degrees Of Latitude" 1, below "Degrees Of Longitude" 8388608, word "Direction of Altitude" "Height", num "Altitude" 1, num "Uncertainty semi-major" 1, num "Uncertainty semi-minor" 1, num "Orientation of major axis" 1, num "Uncertainty Altitude" 1, num "Confidence" 1]
  facts := [
    { what := "this is where an NG-RAN access point, a TRP or an antenna reference point of a TRP is: an ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it" },
    { what := "with the latitude X in degrees, from 0 to 90, it is the whole part of 2 to the power of 23, times X, over 90", ie := ["Degrees Of Latitude"] },
    { what := "with the longitude X in degrees, from -180 to 180, it is the whole part, rounded down, of 2 to the power of 24, times X, over 360", ie := ["Degrees Of Longitude"] }]

/-! ## 9.3.1.183 Relative Time 1900 -/

/-- The table of 9.3.1.183. The element is this row: the message writes it once, under its own name for it. -/
def relativeTime1900IeTable : List Row := [
  must_ "Relative Time 1900" (.bits 64 64)]

/-- The IEs of the messages that are this element. -/
def relativeTime1900IePlaces : ElementPlaces := { ends := [["SFN Initialisation Time"], ["Measurement Time"], ["Activation Time"], ["Start Time"]], shape := .single "Relative Time 1900" }

/-- What the sender says by the element of 9.3.1.183. -/
def relativeTime1900IeMeanings : List MessageMeaning := [
    { ie := ["Relative Time 1900"], written := .any, fact := "it is a time at which something begins, such as the start of the SFN of a cell or the time asked for an action: seconds from 1 January 1900 at 00:00:00 on, without leap seconds and bound to a common time reference, the whole part in the first 32 bits and the fraction, in units of 2 to the power of -32 s, in the last 32" }]

/-- An example of this element, with what the sender of the message knows. -/
def relativeTime1900IeExample : ElementSent "Relative Time 1900" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Relative Time 1900" "0000000000000000000000000000000000000000000000000000000000000000"]
  facts := [
    { what := "it is a time at which something begins, such as the start of the SFN of a cell or the time asked for an action: seconds from 1 January 1900 at 00:00:00 on, without leap seconds and bound to a common time reference, the whole part in the first 32 bits and the fraction, in units of 2 to the power of -32 s, in the last 32", ie := ["Relative Time 1900"] }]

/-! ## 9.3.1.184 Geographical Coordinates -/

/-- The table of 9.3.1.184. -/
def geographicalCoordinatesIeTable : List Row := [
  .choice "TRP Position Definition Type" .mandatory none [
    .group "Direct" .alternative none [
      .choice "Accuracy" .mandatory none [
        .group "normal accuracy" .alternative none [
          must_ "TRP Position" (.elsewhere "38.473 9.3.1.174")],
        .group "high accuracy" .alternative none [
          must_ "TRP High Accuracy Access Position" (.elsewhere "38.473 9.3.1.190")]]],
    .group "Referenced" .alternative none [
      must_ "Reference Point" (.elsewhere "38.473 9.3.1.188"),
      .choice "Type" .mandatory none [
        .group "Geodetic" .alternative none [
          must_ "TRP Position Relative Geodetic" (.elsewhere "38.473 9.3.1.186")],
        .group "Cartesian" .alternative none [
          must_ "TRP Position Relative Cartesian" (.elsewhere "38.473 9.3.1.187")]]]],
  may_ "DL-PRS Resource Coordinates" (.elsewhere "38.473 9.3.1.185"),
  may_ "ARP Location Information" (.elsewhere "38.473 9.3.1.243") (some .ignore)]

/-- The IEs of the messages that are this element. -/
def geographicalCoordinatesIePlaces : ElementPlaces := { ends := [["Geographical Coordinates"], ["TRP Geographical Coordinates"]] }

/-- What the sender says by the element of 9.3.1.184. -/
def geographicalCoordinatesIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the geographical coordinates of the TRP and of the ARPs that go with it" },
    { ie := ["Direct", "normal accuracy", "TRP Position"], written := .any, fact := "it is the configured estimate of where the antenna of the cell or TRP is" },
    { ie := ["Direct", "high accuracy", "TRP High Accuracy Access Position"], written := .any, fact := "it is the configured estimate of where the antenna of the cell or TRP is, with high accuracy" },
    { ie := ["Referenced", "Reference Point"], written := .any, fact := "the position of the TRP is worked out from this reference point" },
    { ie := ["Referenced", "Geodetic", "TRP Position Relative Geodetic"], written := .any, fact := "it is the configured estimate of where the antenna of the cell or TRP is, in relative geodetic coordinates" },
    { ie := ["Referenced", "Cartesian", "TRP Position Relative Cartesian"], written := .any, fact := "it is the configured estimate of where the antenna of the cell or TRP is, in relative Cartesian coordinates" },
    { ie := ["DL-PRS Resource Coordinates"], written := .any, fact := "they are counted from the coordinates of the TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def geographicalCoordinatesIeExample : ElementSent "Geographical Coordinates" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Direct" [group "normal accuracy" [num "TRP Position" 7]], list "DL-PRS Resource Coordinates" [[num "DL-PRS Resource Set ID" 1, group "Geodetic" [num "Relative Geodetic Location" 7], list "DL-PRS Resource ARP List" [[num "DL-PRS Resource ID" 1, group "Geodetic" [num "Relative Geodetic Location" 7]]]]]]
  criticality := [("ARP Location Information", .ignore)]
  facts := [
    { what := "these are the geographical coordinates of the TRP and of the ARPs that go with it" },
    { what := "it is the configured estimate of where the antenna of the cell or TRP is", ie := ["Direct", "normal accuracy", "TRP Position"] },
    { what := "they are counted from the coordinates of the TRP", ie := ["DL-PRS Resource Coordinates"] }]

/-! ## 9.3.1.185 DL-PRS Resource Coordinates -/

/-- The table of 9.3.1.185. The element is this row: the message writes it once, under its own name for it. -/
def dlPrsResourceCoordinatesIeTable : List Row := [
  .list "DL-PRS Resource Set ARP List" .mandatory none "" none 1 2 [
    must_ "DL-PRS Resource Set ID" (.integer [(0, 7)]),
    .choice "DL-PRS Resource Set ARP Location" .mandatory none [
      .group "Geodetic" .alternative none [
        must_ "Relative Geodetic Location" (.elsewhere "38.473 9.3.1.186")],
      .group "Cartesian" .alternative none [
        must_ "Relative Cartesian Location" (.elsewhere "38.473 9.3.1.187")]],
    .list "DL-PRS Resource ARP List" .mandatory none "" none 1 64 [
      must_ "DL-PRS Resource ID" (.integer [(0, 63)]),
      .choice "DL-PRS Resource ARP Location" .mandatory none [
        .group "Geodetic" .alternative none [
          must_ "Relative Geodetic Location" (.elsewhere "38.473 9.3.1.186")],
        .group "Cartesian" .alternative none [
          must_ "Relative Cartesian Location" (.elsewhere "38.473 9.3.1.187")]]]]]

/-- The IEs of the messages that are this element. -/
def dlPrsResourceCoordinatesIePlaces : ElementPlaces := { ends := [["DL-PRS Resource Coordinates"]], shape := .listed "DL-PRS Resource Set ARP List" }

/-- What the sender says by the element of 9.3.1.185. -/
def dlPrsResourceCoordinatesIeMeanings : List MessageMeaning := [
    { ie := ["DL-PRS Resource Set ARP List"], written := .any, fact := "these are the geographical coordinates of the antenna reference points for the DL-PRS resources of a TRP" },
    { ie := ["DL-PRS Resource Set ARP List", "Geodetic"], written := .any, fact := "it is counted from the geographical coordinates of the TRP" },
    { ie := ["DL-PRS Resource Set ARP List", "DL-PRS Resource ARP List", "Geodetic"], written := .any, fact := "it is counted from the location of the ARP of the DL-PRS resource set" },
    { ie := ["DL-PRS Resource Set ARP List", "Cartesian"], written := .any, fact := "it is counted from the geographical coordinates of the TRP" },
    { ie := ["DL-PRS Resource Set ARP List", "DL-PRS Resource ARP List", "Cartesian"], written := .any, fact := "it is counted from the location of the ARP of the DL-PRS resource set" }]

/-- An example of this element, with what the sender of the message knows. -/
def dlPrsResourceCoordinatesIeExample : ElementSent "DL-PRS Resource Coordinates" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "DL-PRS Resource Set ARP List" [[num "DL-PRS Resource Set ID" 1, group "Geodetic" [num "Relative Geodetic Location" 7], list "DL-PRS Resource ARP List" [[num "DL-PRS Resource ID" 1, group "Geodetic" [num "Relative Geodetic Location" 7]]]]]]
  facts := [
    { what := "these are the geographical coordinates of the antenna reference points for the DL-PRS resources of a TRP", ie := ["DL-PRS Resource Set ARP List"] },
    { what := "it is counted from the geographical coordinates of the TRP", ie := ["DL-PRS Resource Set ARP List", "Geodetic"], place := [1] },
    { what := "it is counted from the location of the ARP of the DL-PRS resource set", ie := ["DL-PRS Resource Set ARP List", "DL-PRS Resource ARP List", "Geodetic"], place := [1, 1] }]

/-! ## 9.3.1.186 Relative Geodetic Location -/

/-- The table of 9.3.1.186. -/
def relativeGeodeticLocationIeTable : List Row := [
  must_ "Milli-Arc-Second Units" (.words ["0.03", "0.3", "3"]),
  must_ "Height Units" (.words ["mm", "cm", "m"]),
  must_ "Delta Latitude" (.integer [(-1024, 1023)]),
  must_ "Delta Longitude" (.integer [(-1024, 1023)]),
  must_ "Delta Height" (.integer [(-1024, 1023)]),
  must_ "Location uncertainty" (.elsewhere "38.473 9.3.1.189")]

/-- The IEs of the messages that are this element. -/
def relativeGeodeticLocationIePlaces : ElementPlaces := { ends := [["TRP Position Relative Geodetic"], ["Relative Geodetic Location"], ["ARP Position Relative Geodetic"]] }

/-- What the sender says by the element of 9.3.1.186. -/
def relativeGeodeticLocationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a location counted from a known one, in relative geodetic coordinates" },
    { ie := ["Milli-Arc-Second Units"], written := .any, fact := "it is the unit and the scale of the deltas of latitude and longitude, as TS 37.355 has it" },
    { ie := ["Height Units"], written := .any, fact := "it is the unit and the scale of the delta of height, as TS 37.355 has it" },
    { ie := ["Delta Latitude"], written := .any, fact := "it is the difference in latitude, in the Milli-Arc-Second Units" },
    { ie := ["Delta Longitude"], written := .any, fact := "it is the difference in longitude, in the Milli-Arc-Second Units" },
    { ie := ["Delta Height"], written := .any, fact := "it is the difference in ellipsoidal height, in the Height Units" }]

/-- An example of this element, with what the sender of the message knows. -/
def relativeGeodeticLocationIeExample : ElementSent "Relative Geodetic Location" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Milli-Arc-Second Units" "0.03", word "Height Units" "mm", below "Delta Latitude" 1024, below "Delta Longitude" 1024, below "Delta Height" 1024, num "Location uncertainty" 7]
  facts := [
    { what := "it is a location counted from a known one, in relative geodetic coordinates" },
    { what := "it is the unit and the scale of the deltas of latitude and longitude, as TS 37.355 has it", ie := ["Milli-Arc-Second Units"] },
    { what := "it is the unit and the scale of the delta of height, as TS 37.355 has it", ie := ["Height Units"] }]

/-! ## 9.3.1.187 Relative Cartesian Location -/

/-- The table of 9.3.1.187. -/
def relativeCartesianLocationIeTable : List Row := [
  must_ "XYZ unit" (.words ["mm", "cm", "dm"]),
  must_ "X value" (.integer [(-65536, 65535)]),
  must_ "Y value" (.integer [(-65536, 65535)]),
  must_ "Z value" (.integer [(-32768, 32767)]),
  must_ "Location uncertainty" (.elsewhere "38.473 9.3.1.189")]

/-- The IEs of the messages that are this element. -/
def relativeCartesianLocationIePlaces : ElementPlaces := { ends := [["TRP Position Relative Cartesian"], ["Relative Cartesian Location"], ["ARP Position Relative Cartesian"]] }

/-- What the sender says by the element of 9.3.1.187. -/
def relativeCartesianLocationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a location counted from a known one, in relative Cartesian coordinates" },
    { ie := ["X value"], written := .any, fact := "it is the distance from the reference point in the XYZ unit, positive towards the east" },
    { ie := ["Y value"], written := .any, fact := "it is the distance from the reference point in the XYZ unit, positive towards the north" },
    { ie := ["Z value"], written := .any, fact := "it is the height above the reference point in the XYZ unit; the XY plane is horizontal, and Z points up" }]

/-- An example of this element, with what the sender of the message knows. -/
def relativeCartesianLocationIeExample : ElementSent "Relative Cartesian Location" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "XYZ unit" "mm", below "X value" 65536, below "Y value" 65536, below "Z value" 32768, num "Location uncertainty" 7]
  facts := [
    { what := "it is a location counted from a known one, in relative Cartesian coordinates" },
    { what := "it is the distance from the reference point in the XYZ unit, positive towards the east", ie := ["X value"] },
    { what := "it is the distance from the reference point in the XYZ unit, positive towards the north", ie := ["Y value"] }]

/-! ## 9.3.1.188 Reference Point -/

/-- The table of 9.3.1.188. -/
def referencePointIeTable : List Row := [
  .choice "ReferencePoint" .mandatory none [
    or_ "Coordinate ID" (.integer [(0, 511)]),
    .group "Reference Point Coordinates" .alternative none [
      must_ "Reference Point Position" (.elsewhere "38.473 9.3.1.174")],
    .group "Reference Point Coordinates High Accuracy" .alternative none [
      must_ "Reference Point High Accuracy Access Position" (.elsewhere "38.473 9.3.1.190")],
    .group "LocalOrigin" .alternative (some .ignore) [
      must_ "Coordinate ID" (.integer [(0, 511)]),
      must_ "Horizontal Axes Orientation" (.integer [(0, 3599)]),
      may_ "Reference Point High Accuracy Access Position" (.elsewhere "38.473 9.3.1.190")]]]

/-- The IEs of the messages that are this element. -/
def referencePointIePlaces : ElementPlaces := { ends := [["Reference Point"]] }

/-- What the sender says by the element of 9.3.1.188. -/
def referencePointIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is the location of a reference point, to which relative locations refer" },
    { ie := ["Coordinate ID"], written := .any, fact := "it is a reference number that OAM maps" },
    { ie := ["LocalOrigin", "Coordinate ID"], written := .any, fact := "it is a reference number that OAM maps" },
    { ie := ["LocalOrigin", "Horizontal Axes Orientation"], written := .any, fact := "the horizontal axes of the local coordinate system are turned clockwise from the north by this many tenths of a degree" }]

/-- An example of this element, with what the sender of the message knows. -/
def referencePointIeExample : ElementSent "Reference Point" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Coordinate ID" 1]
  criticality := [("LocalOrigin", .ignore)]
  facts := [
    { what := "it is the location of a reference point, to which relative locations refer" },
    { what := "it is a reference number that OAM maps", ie := ["Coordinate ID"] }]

/-! ## 9.3.1.189 Location Uncertainty -/

/-- The table of 9.3.1.189. -/
def locationUncertaintyIeTable : List Row := [
  must_ "Horizontal Uncertainty" (.integer [(0, 255)]),
  must_ "Horizontal Confidence" (.integer [(0, 100)]),
  must_ "Vertical Uncertainty" (.integer [(0, 255)]),
  must_ "Vertical Confidence" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def locationUncertaintyIePlaces : ElementPlaces := { ends := [["Location uncertainty"]] }

/-- What the sender says by the element of 9.3.1.189. -/
def locationUncertaintyIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is how uncertain the location is" },
    { ie := ["Horizontal Uncertainty"], written := .any, fact := "it is how uncertain the latitude and longitude of the ARP is, coded as the high accuracy uncertainty of TS 23.032" },
    { ie := ["Vertical Uncertainty"], written := .any, fact := "it is how uncertain the altitude of the ARP is, coded as the high accuracy uncertainty of TS 23.032" },
    { ie := ["Horizontal Confidence"], written := .any, fact := "it has the value of confidence of TS 23.032" },
    { ie := ["Vertical Confidence"], written := .any, fact := "it has the value of confidence of TS 23.032" }]

/-- An example of this element, with what the sender of the message knows. -/
def locationUncertaintyIeExample : ElementSent "Location Uncertainty" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Horizontal Uncertainty" 1, num "Horizontal Confidence" 1, num "Vertical Uncertainty" 1, num "Vertical Confidence" 1]
  facts := [
    { what := "this is how uncertain the location is" },
    { what := "it is how uncertain the latitude and longitude of the ARP is, coded as the high accuracy uncertainty of TS 23.032", ie := ["Horizontal Uncertainty"] },
    { what := "it is how uncertain the altitude of the ARP is, coded as the high accuracy uncertainty of TS 23.032", ie := ["Vertical Uncertainty"] }]

/-! ## 9.3.1.190 NG-RAN High Accuracy Access Point Position -/

/-- The table of 9.3.1.190. -/
def ngRanHighAccuracyAccessPointPositionIeTable : List Row := [
  must_ "Degrees of Latitude" (.integer [(-2147483648, 2147483647)]),
  must_ "Degrees of Longitude" (.integer [(-2147483648, 2147483647)]),
  must_ "Altitude" (.integer [(-64000, 1280000)]),
  must_ "Uncertainty Semi Major" (.integer [(0, 255)]),
  must_ "Uncertainty Semi Minor" (.integer [(0, 255)]),
  must_ "Orientation Major Axis" (.integer [(0, 179)]),
  must_ "Horizontal Confidence" (.integer [(0, 100)]),
  must_ "Uncertainty Altitude" (.integer [(0, 255)]),
  must_ "Vertical Confidence" (.integer [(0, 100)])]

/-- The IEs of the messages that are this element. -/
def ngRanHighAccuracyAccessPointPositionIePlaces : ElementPlaces := { ends := [["TRP High Accuracy Access Position"], ["Reference Point High Accuracy Access Position"]] }

/-- What the sender says by the element of 9.3.1.190. -/
def ngRanHighAccuracyAccessPointPositionIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is where an NG-RAN access point is: a high accuracy ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def ngRanHighAccuracyAccessPointPositionIeExample : ElementSent "NG-RAN High Accuracy Access Point Position" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [below "Degrees of Latitude" 2147483648, below "Degrees of Longitude" 2147483648, below "Altitude" 64000, num "Uncertainty Semi Major" 1, num "Uncertainty Semi Minor" 1, num "Orientation Major Axis" 1, num "Horizontal Confidence" 1, num "Uncertainty Altitude" 1, num "Vertical Confidence" 1]
  facts := [
    { what := "this is where an NG-RAN access point is: a high accuracy ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it" }]

/-! ## 9.3.1.191 Positioning Broadcast Cells -/

/-- The table of 9.3.1.191. The element is this row: the message writes it once, under its own name for it. -/
def positioningBroadcastCellsIeTable : List Row := [
  .list "Positioning Broadcast Cells" .mandatory none "" none 1 16384 [
    must_ "NR CGI" (.elsewhere "38.473 9.3.1.12")]]

/-- The IEs of the messages that are this element. -/
def positioningBroadcastCellsIePlaces : ElementPlaces := { ends := [["Positioning Broadcast Cells"]], shape := .listed "Positioning Broadcast Cells" }

/-- What the sender says by the element of 9.3.1.191. -/
def positioningBroadcastCellsIeMeanings : List MessageMeaning := [
    { ie := ["Positioning Broadcast Cells"], written := .any, fact := "these cells are asked to broadcast the posSIBs in question, or failed to broadcast them" }]

/-- An example of this element, with what the sender of the message knows. -/
def positioningBroadcastCellsIeExample : ElementSent "Positioning Broadcast Cells" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Positioning Broadcast Cells" [[num "NR CGI" 7]]]
  facts := [
    { what := "these cells are asked to broadcast the posSIBs in question, or failed to broadcast them", ie := ["Positioning Broadcast Cells"] }]

/-! ## 9.3.1.197 TRP ID -/

/-- The table of 9.3.1.197. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/30 in problems.json. -/
def trpIdIeTable : List Row := [
  must_ "TRP Identifier" (.integer [(0, 65535)])]

/-- The IEs of the messages that are this element. -/
def trpIdIePlaces : ElementPlaces := { ends := [["TRP ID"], ["Associated TRP ID"]], shape := .single "TRP Identifier" }

/-- What the sender says by the element of 9.3.1.197. -/
def trpIdIeMeanings : List MessageMeaning := [
    { ie := ["TRP Identifier"], written := .any, fact := "it is the one number of this TRP within a gNB-CU" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpIdIeExample : ElementSent "TRP ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "TRP Identifier" 1]
  facts := [
    { what := "it is the one number of this TRP within a gNB-CU", ie := ["TRP Identifier"] }]

/-! ## 9.3.1.198 NR-PRS Beam Information -/

/-- The table of 9.3.1.198. -/
def nrPrsBeamInformationIeTable : List Row := [
  .list "NR-PRS Beam Information List" .mandatory none "NR-PRS Beam Information Item" none 1 2 [
    must_ "PRS Resource Set ID" (.integer [(0, 7)]),
    .list "PRS Angle List" .mandatory none "PRS Angle Item" none 1 64 [
      must_ "NR PRS Azimuth" (.integer [(0, 359)]),
      may_ "NR PRS Azimuth fine" (.integer [(0, 9)]),
      may_ "NR PRS Elevation" (.integer [(0, 180)]),
      may_ "NR PRS Elevation fine" (.integer [(0, 9)]),
      may_ "PRS Resource ID" (.integer [(0, 63)]) (some .ignore)]],
  .list "LCS to GCS Translation List" .optional none "LCS to GCS Translation" none 1 3 [
    must_ "Alpha" (.integer [(0, 359)]),
    may_ "Alpha-fine" (.integer [(0, 9)]),
    must_ "Beta" (.integer [(0, 359)]),
    may_ "Beta-fine" (.integer [(0, 9)]),
    must_ "Gamma" (.integer [(0, 359)]),
    may_ "Gamma-fine" (.integer [(0, 9)])]]

/-- The IEs of the messages that are this element. -/
def nrPrsBeamInformationIePlaces : ElementPlaces := { ends := [["Spatial Direction Information"]] }

/-- What the sender says by the element of 9.3.1.198. -/
def nrPrsBeamInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the spatial directions of the DL-PRS resources" },
    { ie := ["NR-PRS Beam Information List", "PRS Resource Set ID"], written := .any, fact := "the resources that go with the angles are of this resource set" },
    { ie := ["LCS to GCS Translation List"], written := .nothing, fact := "the azimuth and the elevation are in the global coordinate system" },
    { ie := ["NR-PRS Beam Information List", "PRS Angle List", "NR PRS Azimuth fine"], written := .any, fact := "it is the fine part of the angle" },
    { ie := ["NR-PRS Beam Information List", "PRS Angle List", "NR PRS Elevation fine"], written := .any, fact := "it is the fine part of the angle" },
    { ie := ["LCS to GCS Translation List", "Alpha-fine"], written := .any, fact := "it is the fine part of the angle" },
    { ie := ["LCS to GCS Translation List", "Beta-fine"], written := .any, fact := "it is the fine part of the angle" },
    { ie := ["LCS to GCS Translation List", "Gamma-fine"], written := .any, fact := "it is the fine part of the angle" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPrsBeamInformationIeExample : ElementSent "NR-PRS Beam Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "NR-PRS Beam Information List" [[num "PRS Resource Set ID" 1, list "PRS Angle List" [[num "NR PRS Azimuth" 1, num "NR PRS Azimuth fine" 1]]]]]
  criticality := [("NR-PRS Beam Information List > PRS Angle List > PRS Resource ID", .ignore)]
  facts := [
    { what := "these are the spatial directions of the DL-PRS resources" },
    { what := "the resources that go with the angles are of this resource set", ie := ["NR-PRS Beam Information List", "PRS Resource Set ID"], place := [1] },
    { what := "it is the fine part of the angle", ie := ["NR-PRS Beam Information List", "PRS Angle List", "NR PRS Azimuth fine"], place := [1, 1] }]

/-! ## 9.3.1.202 SSB Information -/

/-- The table of 9.3.1.202. The element is this row: the message writes it once, under its own name for it. -/
def ssbInformationIeTable : List Row := [
  .list "SSB Information List" .mandatory none "SSB Information Item" none 1 255 [
    must_ "SSB Configuration" (.elsewhere "38.473 9.3.1.203"),
    must_ "PCI" (.integer [(0, 1007)])]]

/-- The IEs of the messages that are this element. -/
def ssbInformationIePlaces : ElementPlaces := { ends := [["SSB Information"]], shape := .listed "SSB Information List" }

/-- What the sender says by the element of 9.3.1.202. -/
def ssbInformationIeMeanings : List MessageMeaning := [
    { ie := ["SSB Information List"], written := .any, fact := "this is the time and the frequency of the SSBs of the TRPs" }]

/-- An example of this element, with what the sender of the message knows. -/
def ssbInformationIeExample : ElementSent "SSB Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "SSB Information List" [[num "SSB Configuration" 7, num "PCI" 1]]]
  facts := [
    { what := "this is the time and the frequency of the SSBs of the TRPs", ie := ["SSB Information List"] }]

/-! ## 9.3.1.203 SSB Time/Frequency Configuration -/

/-- The table of 9.3.1.203. -/
def ssbTimeFrequencyConfigurationIeTable : List Row := [
  must_ "SSB frequency" (.integer [(0, 3279165)]),
  must_ "SSB subcarrier spacing" (.words ["kHz15", "kHz30", "kHz60", "kHz120", "kHz240", "kHz480", "kHz960"]),
  must_ "SSB Transmit power" (.integer [(-60, 50)]),
  must_ "SSB periodicity" (.words ["ms5", "ms10", "ms20", "ms40", "ms80", "ms160"]),
  must_ "SSB half frame index" (.integer [(0, 1)]),
  must_ "SSB SFN offset" (.integer [(0, 15)]),
  may_ "SSB Positions in Burst" (.elsewhere "38.473 9.3.1.138"),
  may_ "SFN Initialisation Time" (.elsewhere "38.473 9.3.1.183")]

/-- The IEs of the messages that are this element. -/
def ssbTimeFrequencyConfigurationIePlaces : ElementPlaces := { ends := [["SSB Configuration"]] }

/-- What these IEs of 9.3.1.203 have in them. -/
def ssbTimeFrequencyConfigurationIeContents : List Content := [
    { ie := ["SSB subcarrier spacing"], held := (.noneOf [.word "kHz60"]) }]

/-- What the sender says by the element of 9.3.1.203. -/
def ssbTimeFrequencyConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the configuration in time and frequency of an SSB" },
    { ie := ["SSB frequency"], written := .any, fact := "it is an ARFCN" },
    { ie := ["SSB Transmit power"], written := .any, fact := "it is the EPRE of the SSS" }]

/-- An example of this element, with what the sender of the message knows. -/
def ssbTimeFrequencyConfigurationIeExample : ElementSent "SSB Time/Frequency Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "SSB frequency" 1, word "SSB subcarrier spacing" "kHz15", below "SSB Transmit power" 60, word "SSB periodicity" "ms5", num "SSB half frame index" 1, num "SSB SFN offset" 1]
  facts := [
    { what := "this is the configuration in time and frequency of an SSB" },
    { what := "it is an ARFCN", ie := ["SSB frequency"] },
    { what := "it is the EPRE of the SSS", ie := ["SSB Transmit power"] }]

/-! ## 9.3.1.243 ARP Location Information -/

/-- The table of 9.3.1.243. The element is this row: the message writes it once, under its own name for it. -/
def arpLocationInformationIeTable : List Row := [
  .list "ARP Location Information" .mandatory none "ARP Location Information Item" none 1 16 [
    must_ "ARP ID" (.elsewhere "38.473 9.3.1.244"),
    .choice "ARP Location Type" .mandatory none [
      .group "geodetic" .alternative none [
        must_ "ARP Position Relative Geodetic" (.elsewhere "38.473 9.3.1.186")],
      .group "cartesian" .alternative none [
        must_ "ARP Position Relative Cartesian" (.elsewhere "38.473 9.3.1.187")]]]]

/-- The IEs of the messages that are this element. -/
def arpLocationInformationIePlaces : ElementPlaces := { ends := [["ARP Location Information"]], shape := .listed "ARP Location Information" }

/-- What the sender says by the element of 9.3.1.243. -/
def arpLocationInformationIeMeanings : List MessageMeaning := [
    { ie := ["ARP Location Information"], written := .any, fact := "this is where the ARPs are, counted from the TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def arpLocationInformationIeExample : ElementSent "ARP Location Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "ARP Location Information" [[num "ARP ID" 1, group "geodetic" [num "ARP Position Relative Geodetic" 7]]]]
  facts := [
    { what := "this is where the ARPs are, counted from the TRP", ie := ["ARP Location Information"] }]

/-! ## 9.3.1.244 ARP ID -/

/-- The table of 9.3.1.244. The element is this row: the message writes it once, under its own name for it. -/
def arpIdIeTable : List Row := [
  must_ "ARP Identifier" (.integer [(1, 16)])]

/-- The IEs of the messages that are this element. -/
def arpIdIePlaces : ElementPlaces := { ends := [["ARP ID"]], shape := .single "ARP Identifier" }

/-- What the sender says by the element of 9.3.1.244. -/
def arpIdIeMeanings : List MessageMeaning := [
    { ie := ["ARP Identifier"], written := .any, fact := "it is the one number of this ARP of a TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def arpIdIeExample : ElementSent "ARP ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "ARP Identifier" 1]
  facts := [
    { what := "it is the one number of this ARP of a TRP", ie := ["ARP Identifier"] }]

/-! ## 9.3.1.256 TRP Beam Antenna Information -/

/-- The table of 9.3.1.256. -/
def trpBeamAntennaInformationIeTable : List Row := [
  .choice "TRP Beam Antenna Info Item" .mandatory none [
    .group "Reference" .alternative none [
      must_ "Associated TRP ID" (.elsewhere "38.473 9.3.1.197")],
    .group "Explicit" .alternative none [
      must_ "TRP Beam Antenna Angles" (.elsewhere "38.473 9.3.1.257"),
      may_ "LCS to GCS Translation" (.elsewhere "38.473 9.3.1.241")],
    or_ "No Change" .parts]]

/-- The IEs of the messages that are this element. -/
def trpBeamAntennaInformationIePlaces : ElementPlaces := { ends := [["TRP Beam Antenna Information"]] }

/-- When these IEs of 9.3.1.256 are there. -/
def trpBeamAntennaInformationIeConditions : List PresenceCondition := [
    { ie := ["Explicit", "LCS to GCS Translation"], when := (.fact "the azimuth and the elevation are not in the global coordinate system") }]

/-- What the sender says by the element of 9.3.1.256. -/
def trpBeamAntennaInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the beam antenna of the TRP: the antenna itself, the configuration signalled for another TRP, or no change since the last one signalled" },
    { ie := ["Reference", "Associated TRP ID"], written := .any, fact := "the parameters of the beam are those of this other TRP, in the local coordinate system" },
    { ie := ["No Change"], written := .any, fact := "the configuration is the one signalled before for this TRP" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpBeamAntennaInformationIeExample : ElementSent "TRP Beam Antenna Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Explicit" [list "TRP Beam Antenna Angles" [[num "TRP Azimuth Angle" 1, list "TRP Elevation Angle List" [[num "TRP Elevation Angle" 1, list "TRP Beam Power List" [[num "PRS Resource Set ID" 1, num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1], [num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1]]]]]], num "LCS to GCS Translation" 7]]
  facts := [
    { what := "the azimuth and the elevation are not in the global coordinate system" },
    { what := "it is about the beam antenna of the TRP: the antenna itself, the configuration signalled for another TRP, or no change since the last one signalled" }]

/-! ## 9.3.1.257 TRP Beam Antenna Angles -/

/-- The table of 9.3.1.257. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/31 in problems.json. -/
def trpBeamAntennaAnglesIeTable : List Row := [
  .list "TRP Beam Antenna Angles Item" .mandatory none "" none 1 3600 [
    must_ "TRP Azimuth Angle" (.integer [(0, 359)]),
    may_ "TRP Azimuth Angle fine" (.integer [(0, 9)]),
    .list "TRP Elevation Angle List" .mandatory none "TRP Elevation Angle Item" none 1 1801 [
      must_ "TRP Elevation Angle" (.integer [(0, 180)]),
      may_ "TRP Elevation Angle fine" (.integer [(0, 9)]),
      .list "TRP Beam Power List" .mandatory none "TRP Beam Power Item" none 2 24 [
        may_ "PRS Resource Set ID" (.integer [(0, 7)]),
        must_ "PRS Resource ID" (.integer [(0, 63)]),
        must_ "TRP Beam Relative Power" (.integer [(0, 30)]),
        may_ "TRP Beam Relative Power \"fine\"" (.integer [(0, 9)])]]]]

/-- The IEs of the messages that are this element. -/
def trpBeamAntennaAnglesIePlaces : ElementPlaces := { ends := [["TRP Beam Antenna Angles"]], shape := .listed "TRP Beam Antenna Angles Item" }

/-- What the sender says by the element of 9.3.1.257. -/
def trpBeamAntennaAnglesIeMeanings : List MessageMeaning := [
    { ie := ["TRP Beam Antenna Angles Item"], written := .any, fact := "it is about the beam antenna of the TRP" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Azimuth Angle"], written := .any, fact := "it is counted counter-clockwise, in the global coordinate system from the geographical north, and in the local one from its x axis" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Elevation Angle"], written := .any, fact := "it is counted from the zenith in the global coordinate system, where 90 degrees is the horizon, and from the z axis in the local one, where 90 degrees is the x-y plane" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List"], written := .any, fact := "it is the relative power of the DL-PRS resources at this azimuth and elevation; the first one is the peak, 0 dB by definition, and the others are counted from it" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List", "PRS Resource Set ID"], written := .any, fact := "the relative power is that of a DL-PRS resource of this DL-PRS resource set" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List", "PRS Resource Set ID"], written := .nothing, fact := "the DL-PRS resource set is that of the item before in the list" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List", "PRS Resource ID"], written := .any, fact := "the relative power is that of this DL-PRS resource" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List", "TRP Beam Relative Power"], written := .any, fact := "it is from -30 to 0 dB" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List", "TRP Beam Relative Power \"fine\""], written := .any, fact := "it adds to the relative power in steps of 0.1 dB, from -0.9 to 0 dB" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Azimuth Angle fine"], written := .any, fact := "it is the fine part of the angle" },
    { ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Elevation Angle fine"], written := .any, fact := "it is the fine part of the angle" }]

/-- An example of this element, with what the sender of the message knows. -/
def trpBeamAntennaAnglesIeExample : ElementSent "TRP Beam Antenna Angles" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "TRP Beam Antenna Angles Item" [[num "TRP Azimuth Angle" 1, list "TRP Elevation Angle List" [[num "TRP Elevation Angle" 1, list "TRP Beam Power List" [[num "PRS Resource Set ID" 1, num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1], [num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1]]]]]]]
  facts := [
    { what := "it is about the beam antenna of the TRP", ie := ["TRP Beam Antenna Angles Item"] },
    { what := "it is counted counter-clockwise, in the global coordinate system from the geographical north, and in the local one from its x axis", ie := ["TRP Beam Antenna Angles Item", "TRP Azimuth Angle"], place := [1] },
    { what := "it is counted from the zenith in the global coordinate system, where 90 degrees is the horizon, and from the z axis in the local one, where 90 degrees is the x-y plane", ie := ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Elevation Angle"], place := [1, 1] }]

/-! ## 9.3.1.304 Mobile TRP Location Information -/

/-- The table of 9.3.1.304. -/
def mobileTrpLocationInformationIeTable : List Row := [
  must_ "Location Information" (.octets none),
  may_ "Velocity Information" (.octets none),
  may_ "Location Time Stamp" (.elsewhere "38.473 9.3.1.171")]

/-- The IEs of the messages that are this element. -/
def mobileTrpLocationInformationIePlaces : ElementPlaces := { ends := [["Mobile TRP Location Information"], ["Mobile Access Point Location Information"]] }

/-- What these IEs of 9.3.1.304 have in them. -/
def mobileTrpLocationInformationIeContents : List Content := [
    { ie := ["Location Information"], held := (.holds ["locationEstimate"]) },
    { ie := ["Velocity Information"], held := (.holds ["velocityEstimate"]) }]

/-- What the sender says by the element of 9.3.1.304. -/
def mobileTrpLocationInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about where a mobile TRP is" },
    { ie := ["Location Information"], written := .any, fact := "it is where the mobile TRP is" },
    { ie := ["Velocity Information"], written := .any, fact := "it is how the mobile TRP moves" },
    { ie := ["Location Time Stamp"], written := .any, fact := "the information on the location of the mobile TRP was made at this time" }]

/-- An example of this element, with what the sender of the message knows. -/
def mobileTrpLocationInformationIeExample : ElementSent "Mobile TRP Location Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [group "Location Information" [group "locationEstimate" []], group "Velocity Information" [group "velocityEstimate" []]]
  facts := [
    { what := "it is about where a mobile TRP is" },
    { what := "it is where the mobile TRP is", ie := ["Location Information"] },
    { what := "it is how the mobile TRP moves", ie := ["Velocity Information"] }]

end FiveG.F1ap
