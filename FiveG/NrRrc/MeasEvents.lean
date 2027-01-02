import FiveG.NrRrc.MeasWords

/-! The events of a measurement (38.331 5.5.4.2 to 5.5.4.28): what each one compares to decide that its entering and its leaving conditions are satisfied, where each value comes from, and in which unit it is.

An event is the value of the cause `measWeighs`, by its name without the prefix: "A3" stands for event A3, and for CondEvent A3, which has the same definition; "T1" for CondEvent T1. The values are facts of the same turn, `measTerm "Ms" (-9000)`, in hundredths of the unit of the rule `measEventUnits`: a hundredth of a dBm, of a dB, of a metre or of a millisecond. The channel busy ratio, which goes from 0 to 1 by steps of 0.01, is then a whole number of steps. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-! ## The table -/

/-- An inequality as the text writes it: the terms added and the terms subtracted on its left side; whether it says that this side is above the right one, or below; the terms added on its right side.
From: 38.331 5.5.4.2 -/
structure MeasInequality where
  plus : List String
  minus : List String
  above : Bool
  right : List String
  deriving DecidableEq
/-- "M – Hys > T" and "M + Hys < T", where M and T are sums. -/
def measAbove (m : List String) (hys : String) (t : List String) : MeasInequality := ⟨m, [hys], true, t⟩
def measBelow (m : List String) (hys : String) (t : List String) : MeasInequality := ⟨m ++ [hys], [], false, t⟩
/-- An event: its entering condition asks for all the inequalities of the first list, its leaving condition for at least one of the second.
From: 38.331 5.5.4.2 -/
structure MeasEventRow where
  event : String
  entering : List MeasInequality
  leaving : List MeasInequality
  deriving DecidableEq
def measNeighbour : List String := ["Mn", "Ofn", "Ocn"]
def measSpCellSum : List String := ["Mp", "Ofp", "Ocp", "Off"]
def measEventTable : List MeasEventRow :=
  [⟨"A1", [measAbove ["Ms"] "Hys" ["Thresh"]], [measBelow ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"A2", [measBelow ["Ms"] "Hys" ["Thresh"]], [measAbove ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"A3", [measAbove measNeighbour "Hys" measSpCellSum], [measBelow measNeighbour "Hys" measSpCellSum]⟩,
   ⟨"A4", [measAbove measNeighbour "Hys" ["Thresh"]], [measBelow measNeighbour "Hys" ["Thresh"]]⟩,
   ⟨"A5", [measBelow ["Mp"] "Hys" ["Thresh1"], measAbove measNeighbour "Hys" ["Thresh2"]], [measAbove ["Mp"] "Hys" ["Thresh1"], measBelow measNeighbour "Hys" ["Thresh2"]]⟩,
   ⟨"A6", [measAbove ["Mn", "Ocn"] "Hys" ["Ms", "Ocs", "Off"]], [measBelow ["Mn", "Ocn"] "Hys" ["Ms", "Ocs", "Off"]]⟩,
   ⟨"B1", [measAbove measNeighbour "Hys" ["Thresh"]], [measBelow measNeighbour "Hys" ["Thresh"]]⟩,
   ⟨"B2", [measBelow ["Mp"] "Hys" ["Thresh1"], measAbove measNeighbour "Hys" ["Thresh2"]], [measAbove ["Mp"] "Hys" ["Thresh1"], measBelow measNeighbour "Hys" ["Thresh2"]]⟩,
   ⟨"I1", [measAbove ["Mi"] "Hys" ["Thresh"]], [measBelow ["Mi"] "Hys" ["Thresh"]]⟩,
   ⟨"C1", [measAbove ["Ms"] "Hys" ["Thresh"]], [measBelow ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"C2", [measBelow ["Ms"] "Hys" ["Thresh"]], [measAbove ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"D1", [measAbove ["Ml1"] "Hys" ["Thresh1"], measBelow ["Ml2"] "Hys" ["Thresh2"]], [measBelow ["Ml1"] "Hys" ["Thresh1"], measAbove ["Ml2"] "Hys" ["Thresh2"]]⟩,
   ⟨"D2", [measAbove ["Ml1"] "Hys" ["Thresh1"], measBelow ["Ml2"] "Hys" ["Thresh2"]], [measBelow ["Ml1"] "Hys" ["Thresh1"], measAbove ["Ml2"] "Hys" ["Thresh2"]]⟩,
   ⟨"T1", [⟨["Mt"], [], true, ["Thresh1"]⟩], [⟨["Mt"], [], true, ["Thresh1", "Duration"]⟩]⟩,
   ⟨"X1", [measBelow ["Mr"] "Hys" ["Thresh1"], measAbove measNeighbour "Hys" ["Thresh2"]], [measAbove ["Mr"] "Hys" ["Thresh1"], measBelow measNeighbour "Hys" ["Thresh2"]]⟩,
   ⟨"X2", [measBelow ["Mr"] "Hys" ["Thresh"]], [measAbove ["Mr"] "Hys" ["Thresh"]]⟩,
   ⟨"Y1", [measBelow ["Mp"] "Hys" ["Thresh1"], measAbove ["Mr"] "Hys" ["Thresh2"]], [measAbove ["Mp"] "Hys" ["Thresh1"], measBelow ["Mr"] "Hys" ["Thresh2"]]⟩,
   ⟨"Y2", [measAbove ["Mr"] "Hys" ["Thresh"]], [measBelow ["Mr"] "Hys" ["Thresh"]]⟩,
   ⟨"Z1", [measBelow ["Mr"] "Hys" ["Thresh1"], measAbove ["Mn"] "Hys" ["Thresh2"]], [measAbove ["Mr"] "Hys" ["Thresh1"], measBelow ["Mn"] "Hys" ["Thresh2"]]⟩,
   ⟨"H1", [measAbove ["Ms"] "Hys" ["Thresh"]], [measBelow ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"H2", [measBelow ["Ms"] "Hys" ["Thresh"]], [measAbove ["Ms"] "Hys" ["Thresh"]]⟩,
   ⟨"A3H1", [measAbove measNeighbour "Hys1" measSpCellSum, measAbove ["Ms"] "Hys2" ["Thresh"]], [measBelow measNeighbour "Hys1" measSpCellSum, measBelow ["Ms"] "Hys2" ["Thresh"]]⟩,
   ⟨"A3H2", [measAbove measNeighbour "Hys1" measSpCellSum, measBelow ["Ms"] "Hys2" ["Thresh"]], [measBelow measNeighbour "Hys1" measSpCellSum, measAbove ["Ms"] "Hys2" ["Thresh"]]⟩,
   ⟨"A4H1", [measAbove measNeighbour "Hys1" ["Thresh1"], measAbove ["Ms"] "Hys2" ["Thresh2"]], [measBelow measNeighbour "Hys1" ["Thresh1"], measBelow ["Ms"] "Hys2" ["Thresh2"]]⟩,
   ⟨"A4H2", [measAbove measNeighbour "Hys1" ["Thresh1"], measBelow ["Ms"] "Hys2" ["Thresh2"]], [measBelow measNeighbour "Hys1" ["Thresh1"], measAbove ["Ms"] "Hys2" ["Thresh2"]]⟩,
   ⟨"A5H1", [measBelow ["Mp"] "Hys1" ["Thresh1"], measAbove measNeighbour "Hys1" ["Thresh2"], measAbove ["Ms"] "Hys2" ["Thresh3"]], [measAbove ["Mp"] "Hys1" ["Thresh1"], measBelow measNeighbour "Hys1" ["Thresh2"], measBelow ["Ms"] "Hys2" ["Thresh3"]]⟩,
   ⟨"A5H2", [measBelow ["Mp"] "Hys1" ["Thresh1"], measAbove measNeighbour "Hys1" ["Thresh2"], measBelow ["Ms"] "Hys2" ["Thresh3"]], [measAbove ["Mp"] "Hys1" ["Thresh1"], measBelow measNeighbour "Hys1" ["Thresh2"], measAbove ["Ms"] "Hys2" ["Thresh3"]]⟩]

/-! ## The two conditions -/

/-- Cause: the UE has measurement results for this event, and looks at its conditions. -/
def measWeighs (event : String) : Act := meetsInRrc "measurement results for the conditions of an event" event
/-- Fact: the value of this variable of the event, in hundredths of its unit. -/
def measTerm (name : String) (hundredths : Int) : Act := { verb := "has for the variable of the event", name := name, about := pack hundredths }
def measTermOf {l : List Act} (x : RrcDeed l) (name : String) : Option Int := (x.known.find? fun a => a.verb == (measTerm "" 0).verb && a.name == name).map fun a => unpack a.about
/-- The offsets of a cell, which count as zero when they are not configured. -/
def measZeroable : List String := ["Ocn", "Ocp", "Ocs"]
def measSum {l : List Act} (x : RrcDeed l) (names : List String) : Int := names.foldl (fun n s => n + (measTermOf x s).getD 0) 0
def measHoldsTrue {l : List Act} (x : RrcDeed l) (i : MeasInequality) : Bool :=
  if i.above then measSum x i.plus - measSum x i.minus > measSum x i.right else measSum x i.plus - measSum x i.minus < measSum x i.right
/-- All the values that the inequality needs are there. -/
def measKnows {l : List Act} (x : RrcDeed l) (i : MeasInequality) : Bool := (i.plus ++ i.minus ++ i.right).all fun s => measZeroable.contains s || (measTermOf x s).isSome
def measEventOf {l : List Act} (x : RrcDeed l) : Option MeasEventRow := if x.after (measWeighs x.cause.value) then measEventTable.find? (·.event == x.cause.value) else none
def measEnters := considering "entering condition of the event" "satisfied"
def measLeaves := considering "leaving condition of the event" "satisfied"
/-- The UE considers the entering condition of an event satisfied when all its entering inequalities hold, and the leaving condition when at least one of its leaving inequalities holds; it does not otherwise. The inequalities of each event are in `measEventTable`, all strict: with equal sides, neither holds.
    A cell individual offset Ocn, Ocp or Ocs that is not configured counts as zero. The rule judges only when the UE has all the other values. -/
abbrev measEventConditions : Rule (RrcDeed [measEnters, measLeaves]) where
  sources := [⟨"38.331", "5.5.4.2"⟩, ⟨"38.331", "5.5.4.3"⟩, ⟨"38.331", "5.5.4.4"⟩, ⟨"38.331", "5.5.4.5"⟩, ⟨"38.331", "5.5.4.6"⟩, ⟨"38.331", "5.5.4.7"⟩, ⟨"38.331", "5.5.4.8"⟩, ⟨"38.331", "5.5.4.9"⟩, ⟨"38.331", "5.5.4.10"⟩, ⟨"38.331", "5.5.4.11"⟩, ⟨"38.331", "5.5.4.12"⟩, ⟨"38.331", "5.5.4.15"⟩, ⟨"38.331", "5.5.4.15a"⟩, ⟨"38.331", "5.5.4.16"⟩, ⟨"38.331", "5.5.4.17"⟩, ⟨"38.331", "5.5.4.18"⟩, ⟨"38.331", "5.5.4.19"⟩, ⟨"38.331", "5.5.4.20"⟩, ⟨"38.331", "5.5.4.20b"⟩, ⟨"38.331", "5.5.4.21"⟩, ⟨"38.331", "5.5.4.22"⟩, ⟨"38.331", "5.5.4.23"⟩, ⟨"38.331", "5.5.4.24"⟩, ⟨"38.331", "5.5.4.25"⟩, ⟨"38.331", "5.5.4.26"⟩, ⟨"38.331", "5.5.4.27"⟩, ⟨"38.331", "5.5.4.28"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (measEventOf x).any (fun e => (if x.deed == measEnters then e.entering else e.leaving).all (measKnows x)) = true
  demands x := x.done = (measEventOf x).any fun e => if x.deed == measEnters then e.entering.all (measHoldsTrue x) else e.leaving.any (measHoldsTrue x)
  respected := siOn (measWeighs "A3") measEnters [measTerm "Mn" (-9000), measTerm "Ofn" 0, measTerm "Ocn" 200, measTerm "Hys" 100, measTerm "Mp" (-9500), measTerm "Ofp" 0, measTerm "Off" 300]
  broken := siOn (measWeighs "A5") measEnters [measTerm "Mp" (-11000), measTerm "Hys" 100, measTerm "Thresh1" (-10500), measTerm "Mn" (-9800), measTerm "Ofn" 0, measTerm "Thresh2" (-9800)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measEventConditions.watch : Watch measEventConditions where read := rrcDeeds [measEnters, measLeaves]

/-! ## Where the values come from -/

/-- Deed: the UE takes the value of this variable of the event from there. -/
def measTaking := "choice of the source of a variable of the event"
def measTakes (term source : String) : Act := rcfAct measTaking term [("source", source)]
/-- Fact: no cell individual offset is configured for the cell of this variable. Fact: the UE measures this quantity of a relay UE, SL-RSRP or SD-RSRP. -/
def measNoOffset (term : String) : Act := configuredWith "no cell individual offset for the cell of the variable" term
def measRelayBy (quantity : String) : Act := configuredWith "relay UE measured by" quantity
/-- Fact: in a CHO with candidate SCGs, the serving PSCell is a candidate PSCell for the CondEvent A4, and this evaluation is about it. -/
def measPsCellIsCandidate := configuredWith "the serving PSCell as the candidate PSCell of this CondEvent A4, in a CHO with candidate SCGs"
/-! The places. A result is always the one without any offset. -/
def measResult (of : String) : String := "measurement result, without offset, of " ++ of
def measNrReport (f : String) : String := f ++ " of reportConfigNR"
def measRatReport (f : String) : String := f ++ " of reportConfigInterRAT"
def measSlReport (f : String) : String := f ++ " of reportConfigNR-SL"
def measCsiReport (f : String) : String := f ++ " of csi-LoggedMeasurementEventTriggerConfig"
def measNrObject (f cell : String) : String := f ++ " of the measObjectNR of " ++ cell
def measZero := "zero"
def measNeighbourCell := "the neighbour cell"
/-- Some variables of some events, each with the places that its value may come from.
From: 38.331 5.5.4.2 -/
abbrev MeasSources := List (List String × String × List String)
def measNrEvents : List String := ["A3", "A4", "A5", "A3H1", "A3H2", "A4H1", "A4H2", "A5H1", "A5H2"]
def measRatOffsets : List String := ["eutra-Q-OffsetRange of the measObjectEUTRA of the neighbour cell", "utra-FDD-Q-OffsetRange of the measObjectUTRA-FDD of the neighbour cell"]
def measResultSources : MeasSources :=
  [(["A1"], "Ms", [measResult "the NR serving cell of the measObjectNR", measResult "the NR serving cell of the csi-LoggedMeasurementEventTriggerConfig"]), (["A2"], "Ms", [measResult "the NR serving cell of the measObjectNR", measResult "the NR serving cell of the csi-LoggedMeasurementEventTriggerConfig"]),
   (["A3", "A5", "A6", "A3H1", "A3H2", "A4H1", "A4H2", "A5H1", "A5H2"], "Mn", [measResult measNeighbourCell]), (["A4"], "Mn", [measResult measNeighbourCell]),
   (["A3", "A5", "A3H1", "A3H2", "A5H1", "A5H2"], "Mp", [measResult "the SpCell"]), (["A6"], "Ms", [measResult "the SCell of the measObjectNR"]), (["B1", "B2"], "Mn", [measResult "the inter-RAT neighbour cell"]), (["B2", "Y1"], "Mp", [measResult "the PCell"]),
   (["I1"], "Mi", [measResult "the interference"]), (["C1", "C2"], "Ms", [measResult "the channel busy ratio of the transmission resource pool"]), (["X1", "X2", "Z1"], "Mr", [measResult "the serving L2 U2N Relay UE"]), (["X1"], "Mn", [measResult "the NR cell"]),
   (["Y1", "Y2"], "Mr", [measResult "the candidate L2 U2N Relay UE"]), (["Z1"], "Mn", [measResult "the candidate L2 U2N Relay UE"]), (["H1", "H2", "A3H1", "A3H2", "A4H1", "A4H2", "A5H1", "A5H2"], "Ms", ["altitude of the Aerial UE relative to the sea level"]),
   (["D1"], "Ml1", ["distance to referenceLocation1 of reportConfigNR"]), (["D1"], "Ml2", ["distance to referenceLocation2 of reportConfigNR"]), (["T1"], "Mt", ["time measured at the UE"]),
   (["D2"], "Ml1", ["distance to the moving location that movingReferenceLocation, the epoch time and the ephemeris of the serving cell in SIB19 give"]),
   (["D2"], "Ml2", ["distance to the moving location that eventD2PhysCellId, if present, and the referenceLocation, the epoch time and the ephemeris of the measObjectNR give"])]
def measOffsetSources : MeasSources :=
  [(measNrEvents, "Ofn", [measNrObject "offsetMO" measNeighbourCell]), (["X1"], "Ofn", [measNrObject "offsetMO" measNeighbourCell]), (["B1", "B2"], "Ofn", measRatOffsets), (["A3", "A3H1", "A3H2"], "Ofp", [measNrObject "offsetMO" "the SpCell"]),
   ("A6" :: "X1" :: measNrEvents, "Ocn", [measNrObject "cellIndividualOffset" measNeighbourCell, measNrReport "cellIndividualOffset"]), (["B1", "B2"], "Ocn", ["cellIndividualOffset of the measObjectEUTRA of the neighbour cell", measRatReport "cellIndividualOffset"]),
   (["A3", "A3H1", "A3H2"], "Ocp", [measNrObject "cellIndividualOffset" "the SpCell"]), (["A6"], "Ocs", [measNrObject "cellIndividualOffset" "the serving cell"]),
   (["A3", "A3H1", "A3H2"], "Off", [measNrReport "a3-Offset"]), (["A6"], "Off", [measNrReport "a6-Offset"])]
def measHysteresisSources : MeasSources :=
  [(["A1", "A2"], "Hys", [measNrReport "hysteresis", measCsiReport "hysteresis"]), (["A3", "A4", "A5", "A6", "I1", "X1", "X2"], "Hys", [measNrReport "hysteresis"]), (["B1", "B2", "Y1", "Y2", "Z1"], "Hys", [measRatReport "hysteresis"]), (["C1", "C2"], "Hys", [measSlReport "hysteresis"]),
   (["D1", "D2"], "Hys", [measNrReport "hysteresisLocation"]), (["H1"], "Hys", [measNrReport "h1-Hysteresis"]), (["H2"], "Hys", [measNrReport "h2-Hysteresis"]), (["A3H1", "A4H1", "A5H1"], "Hys2", [measNrReport "h1-Hysteresis"]), (["A3H2", "A4H2", "A5H2"], "Hys2", [measNrReport "h2-Hysteresis"]),
   (["A3H1", "A3H2"], "Hys1", [measNrReport "a3-Hysteresis"]), (["A4H1", "A4H2"], "Hys1", [measNrReport "a4-Hysteresis"]), (["A5H1", "A5H2"], "Hys1", [measNrReport "a5-Hysteresis"])]
def measThresholdSources : MeasSources :=
  [(["A1"], "Thresh", [measNrReport "a1-Threshold", measCsiReport "a1-Threshold"]), (["A2"], "Thresh", [measNrReport "a2-Threshold", measCsiReport "a2-Threshold"]), (["A4"], "Thresh", [measNrReport "a4-Threshold"]), (["A4H1", "A4H2"], "Thresh1", [measNrReport "a4-Threshold"]),
   (["A5", "A5H1", "A5H2"], "Thresh1", [measNrReport "a5-Threshold1"]), (["A5", "A5H1", "A5H2"], "Thresh2", [measNrReport "a5-Threshold2"]), (["B1"], "Thresh", [measRatReport "b1-ThresholdEUTRA", measRatReport "b1-ThresholdUTRA-FDD"]),
   (["B2"], "Thresh1", [measRatReport "b2-Threshold1"]), (["B2"], "Thresh2", [measRatReport "b2-Threshold2EUTRA", measRatReport "b2-Threshold2UTRA-FDD"]), (["I1"], "Thresh", [measNrReport "i1-Threshold"]), (["C1"], "Thresh", [measSlReport "c1-Threshold"]), (["C2"], "Thresh", [measSlReport "c2-Threshold"]),
   (["D1", "D2"], "Thresh1", [measNrReport "distanceThreshFromReference1"]), (["D1", "D2"], "Thresh2", [measNrReport "distanceThreshFromReference2"]), (["T1"], "Thresh1", [measNrReport "t1-Threshold"]), (["T1"], "Duration", [measNrReport "duration"]),
   (["X1"], "Thresh1", [measNrReport "x1-Threshold1-Relay", measNrReport "eventX1-SD-Threshold1"]), (["X1"], "Thresh2", [measNrReport "x1-Threshold2"]), (["X2"], "Thresh", [measNrReport "x2-Threshold-Relay", measNrReport "eventX2-SD-Threshold"]),
   (["Y1"], "Thresh1", [measRatReport "y1-Threshold1"]), (["Y1"], "Thresh2", [measRatReport "y1-Threshold2-Relay"]), (["Y2"], "Thresh", [measRatReport "y2-Threshold-Relay"]), (["Z1"], "Thresh2", [measRatReport "z1-Threshold2-Relay"]),
   (["H1", "A3H1"], "Thresh", [measNrReport "h1-Threshold"]), (["H2", "A3H2"], "Thresh", [measNrReport "h2-Threshold"]), (["A4H1"], "Thresh2", [measNrReport "h1-Threshold"]), (["A4H2"], "Thresh2", [measNrReport "h2-Threshold"]),
   (["A5H1"], "Thresh3", [measNrReport "h1-Threshold"]), (["A5H2"], "Thresh3", [measNrReport "h2-Threshold"])]
def measSourceTable : MeasSources := measResultSources ++ measOffsetSources ++ measHysteresisSources ++ measThresholdSources
/-- The places for a variable of an event in this situation. -/
def measSourcesOf {l : List Act} (x : RrcDeed l) (event term : String) : List String :=
  if event == "Z1" && term == "Thresh1" then ["SL-RSRP", "SD-RSRP"].filterMap fun q => if x.is (measRelayBy q) then some (measRatReport ((if q == "SL-RSRP" then "sl-RSRP" else "sd-RSRP") ++ " in z1-Threshold1-Relay")) else none
  else if measZeroable.contains term && x.is (measNoOffset term) then [measZero]
  else if event == "A4" && term == "Mn" && x.is measPsCellIsCandidate then [measResult "the serving PSCell"]
  else (measSourceTable.find? fun (es, v, _) => v == term && es.contains event).map (·.2.2) |>.getD []
/-- For each variable of an event, the UE takes the value from the place that the clause of the event gives, listed in `measSourceTable`, and from no other. Where the clause gives several places, as the measurement object and the report configuration for the cell individual offset of a neighbour, one of them is taken, and which one is not judged.
    The SpCell serves for Mp, Ofp and Ocp in A3, A3H1 and A3H2, and for Mp in A5, A5H1 and A5H2. The serving cell of A1 and A2 is that of the measurement object or of the CSI logged measurement; the one of A6 is the SCell of the measurement object.
    A cell individual offset that is not configured for the cell is zero. For Z1, Thresh1 is the sl-RSRP of z1-Threshold1-Relay when the UE measures the SL-RSRP, and its sd-RSRP when it measures the SD-RSRP. For A4, Mn is the result of the neighbour cell; only where the evaluation is about the serving PSCell, itself a candidate PSCell of a CHO with candidate SCGs, is it the result of this PSCell. -/
abbrev measEventSources : Rule (RrcDeed [rcfKind measTaking]) where
  sources := [⟨"38.331", "5.5.4.2"⟩, ⟨"38.331", "5.5.4.3"⟩, ⟨"38.331", "5.5.4.4"⟩, ⟨"38.331", "5.5.4.5"⟩, ⟨"38.331", "5.5.4.6"⟩, ⟨"38.331", "5.5.4.7"⟩, ⟨"38.331", "5.5.4.8"⟩, ⟨"38.331", "5.5.4.9"⟩, ⟨"38.331", "5.5.4.10"⟩, ⟨"38.331", "5.5.4.11"⟩, ⟨"38.331", "5.5.4.12"⟩, ⟨"38.331", "5.5.4.15"⟩, ⟨"38.331", "5.5.4.15a"⟩, ⟨"38.331", "5.5.4.16"⟩, ⟨"38.331", "5.5.4.17"⟩, ⟨"38.331", "5.5.4.18"⟩, ⟨"38.331", "5.5.4.19"⟩, ⟨"38.331", "5.5.4.20"⟩, ⟨"38.331", "5.5.4.20b"⟩, ⟨"38.331", "5.5.4.21"⟩, ⟨"38.331", "5.5.4.22"⟩, ⟨"38.331", "5.5.4.23"⟩, ⟨"38.331", "5.5.4.24"⟩, ⟨"38.331", "5.5.4.25"⟩, ⟨"38.331", "5.5.4.26"⟩, ⟨"38.331", "5.5.4.27"⟩, ⟨"38.331", "5.5.4.28"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measWeighs x.cause.value) ∧ measSourcesOf x x.cause.value (rcfEntry x).name ≠ []
  demands x := if (measSourcesOf x x.cause.value (rcfEntry x).name).any ((rcfEntry x).says "source") then x.done = true ∨ 1 < (measSourcesOf x x.cause.value (rcfEntry x).name).length else x.done = false
  respected := siOn (measWeighs "A3") (measTakes "Mp" (measResult "the SpCell"))
  broken := siOn (measWeighs "A6") (measTakes "Ocn" measZero)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measEventSources.watch : Watch measEventSources where read := rrcDeeds [rcfKind measTaking]

/-! ## Units -/

/-- Deed: the UE expresses this variable of the event in this unit; for a result or a threshold on a signal, of this quantity. -/
def measExpressing := "expression of a variable of the event in a unit"
def measExpresses (term unit : String) (quantity : String := "") : Act := rcfAct measExpressing term [("unit", unit), ("quantity", quantity)]
def measPower : List String := ["RSRP", "RSCP", "SL-RSRP", "SD-RSRP", "SRS-RSRP", "CLI-RSSI"]
def measRatio : List String := ["RSRQ", "SINR", "RS-SINR", "EcN0"]
def measMetres : List (List String × List String) :=
  [(["D1", "D2"], ["Ml1", "Ml2", "Hys", "Thresh1", "Thresh2"]), (["H1", "H2"], ["Ms", "Hys", "Thresh"]), (["A3H1", "A3H2"], ["Ms", "Hys2", "Thresh"]), (["A4H1", "A4H2"], ["Ms", "Hys2", "Thresh2"]), (["A5H1", "A5H2"], ["Ms", "Hys2", "Thresh3"])]
/-- The unit of this variable of this event; none when the quantity does not decide it. -/
def measUnit (event term quantity : String) : Option String :=
  if measMetres.any fun (es, vs) => es.contains event && vs.contains term then some "m"
  else if event == "C1" || event == "C2" then some "ratio from 0 to 1, by steps of 0.01"
  else if event == "T1" then some "ms"
  else if ["Hys", "Hys1", "Ofn", "Ocn", "Ofp", "Ocp", "Ocs", "Off"].contains term then some "dB"
  else if event == "I1" || ["X1", "X2"].contains event && ["Mr", "Thresh", "Thresh1"].contains term && !(event == "X1" && term == "Thresh") then some "dBm"
  else if measPower.contains quantity then some "dBm" else if measRatio.contains quantity then some "dB" else none
/-- The variables of an event are in these units and in no other:
    a result or a threshold on a cell, or on a relay UE of Y1, Y2 and Z1, in dBm for a power such as the RSRP, in dB for a ratio such as the RSRQ or the SINR, the threshold in the unit of the result that it is compared with; the interference and the serving relay UE of X1 and X2 in dBm, with their thresholds; the hysteresis and the offsets of these in dB;
    distances, altitudes, and their hysteresis and thresholds, in metres; the time, its threshold and its duration in ms; for C1 and C2, the channel busy ratio, its hysteresis and its threshold as a number from 0 to 1 by steps of 0.01. -/
abbrev measEventUnits : Rule (RrcDeed [rcfKind measExpressing]) where
  sources := [⟨"38.331", "5.5.4.2"⟩, ⟨"38.331", "5.5.4.3"⟩, ⟨"38.331", "5.5.4.4"⟩, ⟨"38.331", "5.5.4.5"⟩, ⟨"38.331", "5.5.4.6"⟩, ⟨"38.331", "5.5.4.7"⟩, ⟨"38.331", "5.5.4.8"⟩, ⟨"38.331", "5.5.4.9"⟩, ⟨"38.331", "5.5.4.10"⟩, ⟨"38.331", "5.5.4.11"⟩, ⟨"38.331", "5.5.4.12"⟩, ⟨"38.331", "5.5.4.15"⟩, ⟨"38.331", "5.5.4.15a"⟩, ⟨"38.331", "5.5.4.16"⟩, ⟨"38.331", "5.5.4.17"⟩, ⟨"38.331", "5.5.4.18"⟩, ⟨"38.331", "5.5.4.19"⟩, ⟨"38.331", "5.5.4.20"⟩, ⟨"38.331", "5.5.4.20b"⟩, ⟨"38.331", "5.5.4.21"⟩, ⟨"38.331", "5.5.4.22"⟩, ⟨"38.331", "5.5.4.23"⟩, ⟨"38.331", "5.5.4.24"⟩, ⟨"38.331", "5.5.4.25"⟩, ⟨"38.331", "5.5.4.26"⟩, ⟨"38.331", "5.5.4.27"⟩, ⟨"38.331", "5.5.4.28"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measWeighs x.cause.value) ∧ (measEventTable.any fun e => e.event == x.cause.value && (e.entering ++ e.leaving).any fun i => (i.plus ++ i.minus ++ i.right).contains (rcfEntry x).name) = true ∧ (measUnit x.cause.value (rcfEntry x).name (((rcfEntry x).get "quantity").getD "")).isSome = true
  demands x := x.done = (measUnit x.cause.value (rcfEntry x).name (((rcfEntry x).get "quantity").getD "") == (rcfEntry x).get "unit")
  respected := siOn (measWeighs "A5") (measExpresses "Thresh1" "dB" "RSRQ")
  broken := siOn (measWeighs "D1") (measExpresses "Hys" "dB")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measEventUnits.watch : Watch measEventUnits where read := rrcDeeds [rcfKind measExpressing]

/-- A UE weighs event A3 for a neighbour cell, which enters it; then a CondEvent T1 whose duration is over; a third weighs Z1 on two relay UEs, which leave it. -/
def measEventScenario : List Event := siCourse
  [siPlain (measWeighs "A3") [measTerm "Mn" (-9000), measTerm "Ofn" 0, measTerm "Hys" 100, measTerm "Mp" (-9500), measTerm "Ofp" 0, measTerm "Ocp" 50, measTerm "Off" 300, measNoOffset "Ocn"] [measTakes "Mp" (measResult "the SpCell"), measTakes "Ocn" measZero, measExpresses "Mn" "dBm" "RSRP", measExpresses "Off" "dB", measEnters] [measLeaves, measTakes "Off" (measNrReport "a6-Offset")],
   siPlain (measWeighs "T1") [measTerm "Mt" 90000, measTerm "Thresh1" 50000, measTerm "Duration" 20000] [measEnters, measLeaves] [measExpresses "Mt" "m"],
   siPlain (measWeighs "Z1") [measTerm "Mr" (-9500), measTerm "Hys" 200, measTerm "Thresh1" (-10000), measTerm "Mn" (-9000), measTerm "Thresh2" (-9500), measRelayBy "SD-RSRP"] [measTakes "Thresh1" (measRatReport "sd-RSRP in z1-Threshold1-Relay"), measLeaves] [measEnters]]
def measEventSubject : Subject where
  title := "The conditions of the measurement events"
  members := [⟨measEventConditions.watch⟩, ⟨measEventSources.watch⟩, ⟨measEventUnits.watch⟩]
  scenario := measEventScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
