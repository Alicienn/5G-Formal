import FiveG.F1ap.PlacesTables

/-! F1AP, places and times: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.174 NG-RAN Access Point Position -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ngRanAccessPointPositionIeComposition : Rule (ElementSent "NG-RAN Access Point Position") where
  sources := [⟨"38.473", "9.3.1.174"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ngRanAccessPointPositionIeTable x.ies = [] ∧ outsideIn ngRanAccessPointPositionIeTable x.ies = [] ∧ invalidIn ngRanAccessPointPositionIeTable x.ies = [] ∧ misassignedIn ngRanAccessPointPositionIeTable x.criticality = []
  respected := ngRanAccessPointPositionIeExample
  broken := { ngRanAccessPointPositionIeExample with ies := ngRanAccessPointPositionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAccessPointPositionIeComposition.watch : Watch ngRanAccessPointPositionIeComposition where read := elements "NG-RAN Access Point Position" ngRanAccessPointPositionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ngRanAccessPointPositionIeSaysWhatIsSo : Rule (ElementSent "NG-RAN Access Point Position") where
  sources := [⟨"38.473", "9.3.1.174"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ngRanAccessPointPositionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanAccessPointPositionIeMeanings, s.2 = s.1
  respected := ngRanAccessPointPositionIeExample
  broken := { ngRanAccessPointPositionIeExample with facts := [{ what := "this is where an NG-RAN access point, a TRP or an antenna reference point of a TRP is: an ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAccessPointPositionIeSaysWhatIsSo.watch : Watch ngRanAccessPointPositionIeSaysWhatIsSo where read := elements "NG-RAN Access Point Position" ngRanAccessPointPositionIePlaces

/-! ## 9.3.1.183 Relative Time 1900 -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev relativeTime1900IeComposition : Rule (ElementSent "Relative Time 1900") where
  sources := [⟨"38.473", "9.3.1.183"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn relativeTime1900IeTable x.ies = [] ∧ outsideIn relativeTime1900IeTable x.ies = [] ∧ invalidIn relativeTime1900IeTable x.ies = [] ∧ misassignedIn relativeTime1900IeTable x.criticality = []
  respected := relativeTime1900IeExample
  broken := { relativeTime1900IeExample with ies := relativeTime1900IeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeTime1900IeComposition.watch : Watch relativeTime1900IeComposition where read := elements "Relative Time 1900" relativeTime1900IePlaces

/-- What the element says is so for the sender of the message. -/
abbrev relativeTime1900IeSaysWhatIsSo : Rule (ElementSent "Relative Time 1900") where
  sources := [⟨"38.473", "9.3.1.183"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said relativeTime1900IeMeanings ≠ []
  demands x := ∀ s ∈ x.said relativeTime1900IeMeanings, s.2 = s.1
  respected := relativeTime1900IeExample
  broken := { relativeTime1900IeExample with facts := [{ what := "it is a time at which something begins, such as the start of the SFN of a cell or the time asked for an action: seconds from 1 January 1900 at 00:00:00 on, without leap seconds and bound to a common time reference, the whole part in the first 32 bits and the fraction, in units of 2 to the power of -32 s, in the last 32", yes := false, ie := ["Relative Time 1900"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeTime1900IeSaysWhatIsSo.watch : Watch relativeTime1900IeSaysWhatIsSo where read := elements "Relative Time 1900" relativeTime1900IePlaces

/-! ## 9.3.1.184 Geographical Coordinates -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev geographicalCoordinatesIeComposition : Rule (ElementSent "Geographical Coordinates") where
  sources := [⟨"38.473", "9.3.1.184"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn geographicalCoordinatesIeTable x.ies = [] ∧ outsideIn geographicalCoordinatesIeTable x.ies = [] ∧ invalidIn geographicalCoordinatesIeTable x.ies = [] ∧ misassignedIn geographicalCoordinatesIeTable x.criticality = []
  respected := geographicalCoordinatesIeExample
  broken := { geographicalCoordinatesIeExample with ies := geographicalCoordinatesIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def geographicalCoordinatesIeComposition.watch : Watch geographicalCoordinatesIeComposition where read := elements "Geographical Coordinates" geographicalCoordinatesIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev geographicalCoordinatesIeSaysWhatIsSo : Rule (ElementSent "Geographical Coordinates") where
  sources := [⟨"38.473", "9.3.1.184"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said geographicalCoordinatesIeMeanings ≠ []
  demands x := ∀ s ∈ x.said geographicalCoordinatesIeMeanings, s.2 = s.1
  respected := geographicalCoordinatesIeExample
  broken := { geographicalCoordinatesIeExample with facts := [{ what := "these are the geographical coordinates of the TRP and of the ARPs that go with it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def geographicalCoordinatesIeSaysWhatIsSo.watch : Watch geographicalCoordinatesIeSaysWhatIsSo where read := elements "Geographical Coordinates" geographicalCoordinatesIePlaces

/-! ## 9.3.1.185 DL-PRS Resource Coordinates -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev dlPrsResourceCoordinatesIeComposition : Rule (ElementSent "DL-PRS Resource Coordinates") where
  sources := [⟨"38.473", "9.3.1.185"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn dlPrsResourceCoordinatesIeTable x.ies = [] ∧ outsideIn dlPrsResourceCoordinatesIeTable x.ies = [] ∧ invalidIn dlPrsResourceCoordinatesIeTable x.ies = [] ∧ misassignedIn dlPrsResourceCoordinatesIeTable x.criticality = []
  respected := dlPrsResourceCoordinatesIeExample
  broken := { dlPrsResourceCoordinatesIeExample with ies := dlPrsResourceCoordinatesIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlPrsResourceCoordinatesIeComposition.watch : Watch dlPrsResourceCoordinatesIeComposition where read := elements "DL-PRS Resource Coordinates" dlPrsResourceCoordinatesIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev dlPrsResourceCoordinatesIeSaysWhatIsSo : Rule (ElementSent "DL-PRS Resource Coordinates") where
  sources := [⟨"38.473", "9.3.1.185"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said dlPrsResourceCoordinatesIeMeanings ≠ []
  demands x := ∀ s ∈ x.said dlPrsResourceCoordinatesIeMeanings, s.2 = s.1
  respected := dlPrsResourceCoordinatesIeExample
  broken := { dlPrsResourceCoordinatesIeExample with facts := [{ what := "these are the geographical coordinates of the antenna reference points for the DL-PRS resources of a TRP", yes := false, ie := ["DL-PRS Resource Set ARP List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlPrsResourceCoordinatesIeSaysWhatIsSo.watch : Watch dlPrsResourceCoordinatesIeSaysWhatIsSo where read := elements "DL-PRS Resource Coordinates" dlPrsResourceCoordinatesIePlaces

/-! ## 9.3.1.186 Relative Geodetic Location -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev relativeGeodeticLocationIeComposition : Rule (ElementSent "Relative Geodetic Location") where
  sources := [⟨"38.473", "9.3.1.186"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn relativeGeodeticLocationIeTable x.ies = [] ∧ outsideIn relativeGeodeticLocationIeTable x.ies = [] ∧ invalidIn relativeGeodeticLocationIeTable x.ies = [] ∧ misassignedIn relativeGeodeticLocationIeTable x.criticality = []
  respected := relativeGeodeticLocationIeExample
  broken := { relativeGeodeticLocationIeExample with ies := relativeGeodeticLocationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeGeodeticLocationIeComposition.watch : Watch relativeGeodeticLocationIeComposition where read := elements "Relative Geodetic Location" relativeGeodeticLocationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev relativeGeodeticLocationIeSaysWhatIsSo : Rule (ElementSent "Relative Geodetic Location") where
  sources := [⟨"38.473", "9.3.1.186"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said relativeGeodeticLocationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said relativeGeodeticLocationIeMeanings, s.2 = s.1
  respected := relativeGeodeticLocationIeExample
  broken := { relativeGeodeticLocationIeExample with facts := [{ what := "it is a location counted from a known one, in relative geodetic coordinates", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeGeodeticLocationIeSaysWhatIsSo.watch : Watch relativeGeodeticLocationIeSaysWhatIsSo where read := elements "Relative Geodetic Location" relativeGeodeticLocationIePlaces

/-! ## 9.3.1.187 Relative Cartesian Location -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev relativeCartesianLocationIeComposition : Rule (ElementSent "Relative Cartesian Location") where
  sources := [⟨"38.473", "9.3.1.187"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn relativeCartesianLocationIeTable x.ies = [] ∧ outsideIn relativeCartesianLocationIeTable x.ies = [] ∧ invalidIn relativeCartesianLocationIeTable x.ies = [] ∧ misassignedIn relativeCartesianLocationIeTable x.criticality = []
  respected := relativeCartesianLocationIeExample
  broken := { relativeCartesianLocationIeExample with ies := relativeCartesianLocationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeCartesianLocationIeComposition.watch : Watch relativeCartesianLocationIeComposition where read := elements "Relative Cartesian Location" relativeCartesianLocationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev relativeCartesianLocationIeSaysWhatIsSo : Rule (ElementSent "Relative Cartesian Location") where
  sources := [⟨"38.473", "9.3.1.187"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said relativeCartesianLocationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said relativeCartesianLocationIeMeanings, s.2 = s.1
  respected := relativeCartesianLocationIeExample
  broken := { relativeCartesianLocationIeExample with facts := [{ what := "it is a location counted from a known one, in relative Cartesian coordinates", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relativeCartesianLocationIeSaysWhatIsSo.watch : Watch relativeCartesianLocationIeSaysWhatIsSo where read := elements "Relative Cartesian Location" relativeCartesianLocationIePlaces

/-! ## 9.3.1.188 Reference Point -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev referencePointIeComposition : Rule (ElementSent "Reference Point") where
  sources := [⟨"38.473", "9.3.1.188"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn referencePointIeTable x.ies = [] ∧ outsideIn referencePointIeTable x.ies = [] ∧ invalidIn referencePointIeTable x.ies = [] ∧ misassignedIn referencePointIeTable x.criticality = []
  respected := referencePointIeExample
  broken := { referencePointIeExample with ies := referencePointIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referencePointIeComposition.watch : Watch referencePointIeComposition where read := elements "Reference Point" referencePointIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev referencePointIeSaysWhatIsSo : Rule (ElementSent "Reference Point") where
  sources := [⟨"38.473", "9.3.1.188"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said referencePointIeMeanings ≠ []
  demands x := ∀ s ∈ x.said referencePointIeMeanings, s.2 = s.1
  respected := referencePointIeExample
  broken := { referencePointIeExample with facts := [{ what := "it is the location of a reference point, to which relative locations refer", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referencePointIeSaysWhatIsSo.watch : Watch referencePointIeSaysWhatIsSo where read := elements "Reference Point" referencePointIePlaces

/-! ## 9.3.1.189 Location Uncertainty -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev locationUncertaintyIeComposition : Rule (ElementSent "Location Uncertainty") where
  sources := [⟨"38.473", "9.3.1.189"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn locationUncertaintyIeTable x.ies = [] ∧ outsideIn locationUncertaintyIeTable x.ies = [] ∧ invalidIn locationUncertaintyIeTable x.ies = [] ∧ misassignedIn locationUncertaintyIeTable x.criticality = []
  respected := locationUncertaintyIeExample
  broken := { locationUncertaintyIeExample with ies := locationUncertaintyIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationUncertaintyIeComposition.watch : Watch locationUncertaintyIeComposition where read := elements "Location Uncertainty" locationUncertaintyIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev locationUncertaintyIeSaysWhatIsSo : Rule (ElementSent "Location Uncertainty") where
  sources := [⟨"38.473", "9.3.1.189"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said locationUncertaintyIeMeanings ≠ []
  demands x := ∀ s ∈ x.said locationUncertaintyIeMeanings, s.2 = s.1
  respected := locationUncertaintyIeExample
  broken := { locationUncertaintyIeExample with facts := [{ what := "this is how uncertain the location is", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationUncertaintyIeSaysWhatIsSo.watch : Watch locationUncertaintyIeSaysWhatIsSo where read := elements "Location Uncertainty" locationUncertaintyIePlaces

/-! ## 9.3.1.190 NG-RAN High Accuracy Access Point Position -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ngRanHighAccuracyAccessPointPositionIeComposition : Rule (ElementSent "NG-RAN High Accuracy Access Point Position") where
  sources := [⟨"38.473", "9.3.1.190"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ngRanHighAccuracyAccessPointPositionIeTable x.ies = [] ∧ outsideIn ngRanHighAccuracyAccessPointPositionIeTable x.ies = [] ∧ invalidIn ngRanHighAccuracyAccessPointPositionIeTable x.ies = [] ∧ misassignedIn ngRanHighAccuracyAccessPointPositionIeTable x.criticality = []
  respected := ngRanHighAccuracyAccessPointPositionIeExample
  broken := { ngRanHighAccuracyAccessPointPositionIeExample with ies := ngRanHighAccuracyAccessPointPositionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanHighAccuracyAccessPointPositionIeComposition.watch : Watch ngRanHighAccuracyAccessPointPositionIeComposition where read := elements "NG-RAN High Accuracy Access Point Position" ngRanHighAccuracyAccessPointPositionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ngRanHighAccuracyAccessPointPositionIeSaysWhatIsSo : Rule (ElementSent "NG-RAN High Accuracy Access Point Position") where
  sources := [⟨"38.473", "9.3.1.190"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ngRanHighAccuracyAccessPointPositionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanHighAccuracyAccessPointPositionIeMeanings, s.2 = s.1
  respected := ngRanHighAccuracyAccessPointPositionIeExample
  broken := { ngRanHighAccuracyAccessPointPositionIeExample with facts := [{ what := "this is where an NG-RAN access point is: a high accuracy ellipsoid point with altitude and uncertainty ellipsoid, as TS 23.032 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanHighAccuracyAccessPointPositionIeSaysWhatIsSo.watch : Watch ngRanHighAccuracyAccessPointPositionIeSaysWhatIsSo where read := elements "NG-RAN High Accuracy Access Point Position" ngRanHighAccuracyAccessPointPositionIePlaces

/-! ## 9.3.1.191 Positioning Broadcast Cells -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev positioningBroadcastCellsIeComposition : Rule (ElementSent "Positioning Broadcast Cells") where
  sources := [⟨"38.473", "9.3.1.191"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn positioningBroadcastCellsIeTable x.ies = [] ∧ outsideIn positioningBroadcastCellsIeTable x.ies = [] ∧ invalidIn positioningBroadcastCellsIeTable x.ies = [] ∧ misassignedIn positioningBroadcastCellsIeTable x.criticality = []
  respected := positioningBroadcastCellsIeExample
  broken := { positioningBroadcastCellsIeExample with ies := positioningBroadcastCellsIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningBroadcastCellsIeComposition.watch : Watch positioningBroadcastCellsIeComposition where read := elements "Positioning Broadcast Cells" positioningBroadcastCellsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev positioningBroadcastCellsIeSaysWhatIsSo : Rule (ElementSent "Positioning Broadcast Cells") where
  sources := [⟨"38.473", "9.3.1.191"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said positioningBroadcastCellsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningBroadcastCellsIeMeanings, s.2 = s.1
  respected := positioningBroadcastCellsIeExample
  broken := { positioningBroadcastCellsIeExample with facts := [{ what := "these cells are asked to broadcast the posSIBs in question, or failed to broadcast them", yes := false, ie := ["Positioning Broadcast Cells"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningBroadcastCellsIeSaysWhatIsSo.watch : Watch positioningBroadcastCellsIeSaysWhatIsSo where read := elements "Positioning Broadcast Cells" positioningBroadcastCellsIePlaces

/-! ## 9.3.1.197 TRP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/30 in problems.json. -/
abbrev trpIdIeComposition : Rule (ElementSent "TRP ID") where
  sources := [⟨"38.473", "9.3.1.197"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn trpIdIeTable x.ies = [] ∧ outsideIn trpIdIeTable x.ies = [] ∧ invalidIn trpIdIeTable x.ies = [] ∧ misassignedIn trpIdIeTable x.criticality = []
  respected := trpIdIeExample
  broken := { trpIdIeExample with ies := trpIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpIdIeComposition.watch : Watch trpIdIeComposition where read := elements "TRP ID" trpIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpIdIeSaysWhatIsSo : Rule (ElementSent "TRP ID") where
  sources := [⟨"38.473", "9.3.1.197"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said trpIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpIdIeMeanings, s.2 = s.1
  respected := trpIdIeExample
  broken := { trpIdIeExample with facts := [{ what := "it is the one number of this TRP within a gNB-CU", yes := false, ie := ["TRP Identifier"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpIdIeSaysWhatIsSo.watch : Watch trpIdIeSaysWhatIsSo where read := elements "TRP ID" trpIdIePlaces

/-! ## 9.3.1.198 NR-PRS Beam Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPrsBeamInformationIeComposition : Rule (ElementSent "NR-PRS Beam Information") where
  sources := [⟨"38.473", "9.3.1.198"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn nrPrsBeamInformationIeTable x.ies = [] ∧ outsideIn nrPrsBeamInformationIeTable x.ies = [] ∧ invalidIn nrPrsBeamInformationIeTable x.ies = [] ∧ misassignedIn nrPrsBeamInformationIeTable x.criticality = []
  respected := nrPrsBeamInformationIeExample
  broken := { nrPrsBeamInformationIeExample with ies := nrPrsBeamInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrsBeamInformationIeComposition.watch : Watch nrPrsBeamInformationIeComposition where read := elements "NR-PRS Beam Information" nrPrsBeamInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPrsBeamInformationIeSaysWhatIsSo : Rule (ElementSent "NR-PRS Beam Information") where
  sources := [⟨"38.473", "9.3.1.198"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said nrPrsBeamInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPrsBeamInformationIeMeanings, s.2 = s.1
  respected := nrPrsBeamInformationIeExample
  broken := { nrPrsBeamInformationIeExample with facts := [{ what := "these are the spatial directions of the DL-PRS resources", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrsBeamInformationIeSaysWhatIsSo.watch : Watch nrPrsBeamInformationIeSaysWhatIsSo where read := elements "NR-PRS Beam Information" nrPrsBeamInformationIePlaces

/-! ## 9.3.1.202 SSB Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ssbInformationIeComposition : Rule (ElementSent "SSB Information") where
  sources := [⟨"38.473", "9.3.1.202"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn ssbInformationIeTable x.ies = [] ∧ outsideIn ssbInformationIeTable x.ies = [] ∧ invalidIn ssbInformationIeTable x.ies = [] ∧ misassignedIn ssbInformationIeTable x.criticality = []
  respected := ssbInformationIeExample
  broken := { ssbInformationIeExample with ies := ssbInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbInformationIeComposition.watch : Watch ssbInformationIeComposition where read := elements "SSB Information" ssbInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ssbInformationIeSaysWhatIsSo : Rule (ElementSent "SSB Information") where
  sources := [⟨"38.473", "9.3.1.202"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said ssbInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ssbInformationIeMeanings, s.2 = s.1
  respected := ssbInformationIeExample
  broken := { ssbInformationIeExample with facts := [{ what := "this is the time and the frequency of the SSBs of the TRPs", yes := false, ie := ["SSB Information List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbInformationIeSaysWhatIsSo.watch : Watch ssbInformationIeSaysWhatIsSo where read := elements "SSB Information" ssbInformationIePlaces

/-! ## 9.3.1.203 SSB Time/Frequency Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ssbTimeFrequencyConfigurationIeComposition : Rule (ElementSent "SSB Time/Frequency Configuration") where
  sources := [⟨"38.473", "9.3.1.203"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn ssbTimeFrequencyConfigurationIeTable x.ies = [] ∧ outsideIn ssbTimeFrequencyConfigurationIeTable x.ies = [] ∧ invalidIn ssbTimeFrequencyConfigurationIeTable x.ies = [] ∧ misassignedIn ssbTimeFrequencyConfigurationIeTable x.criticality = []
  respected := ssbTimeFrequencyConfigurationIeExample
  broken := { ssbTimeFrequencyConfigurationIeExample with ies := ssbTimeFrequencyConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbTimeFrequencyConfigurationIeComposition.watch : Watch ssbTimeFrequencyConfigurationIeComposition where read := elements "SSB Time/Frequency Configuration" ssbTimeFrequencyConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev ssbTimeFrequencyConfigurationIeContentAsSaid : Rule (ElementSent "SSB Time/Frequency Configuration") where
  sources := [⟨"38.473", "9.3.1.203"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ ssbTimeFrequencyConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled ssbTimeFrequencyConfigurationIeContents = []
  respected := ssbTimeFrequencyConfigurationIeExample
  broken := { ssbTimeFrequencyConfigurationIeExample with ies := [num "SSB frequency" 1, word "SSB subcarrier spacing" "kHz60", below "SSB Transmit power" 60, word "SSB periodicity" "ms5", num "SSB half frame index" 1, num "SSB SFN offset" 1], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbTimeFrequencyConfigurationIeContentAsSaid.watch : Watch ssbTimeFrequencyConfigurationIeContentAsSaid where read := elements "SSB Time/Frequency Configuration" ssbTimeFrequencyConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ssbTimeFrequencyConfigurationIeSaysWhatIsSo : Rule (ElementSent "SSB Time/Frequency Configuration") where
  sources := [⟨"38.473", "9.3.1.203"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said ssbTimeFrequencyConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ssbTimeFrequencyConfigurationIeMeanings, s.2 = s.1
  respected := ssbTimeFrequencyConfigurationIeExample
  broken := { ssbTimeFrequencyConfigurationIeExample with facts := [{ what := "this is the configuration in time and frequency of an SSB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbTimeFrequencyConfigurationIeSaysWhatIsSo.watch : Watch ssbTimeFrequencyConfigurationIeSaysWhatIsSo where read := elements "SSB Time/Frequency Configuration" ssbTimeFrequencyConfigurationIePlaces

/-! ## 9.3.1.243 ARP Location Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev arpLocationInformationIeComposition : Rule (ElementSent "ARP Location Information") where
  sources := [⟨"38.473", "9.3.1.243"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn arpLocationInformationIeTable x.ies = [] ∧ outsideIn arpLocationInformationIeTable x.ies = [] ∧ invalidIn arpLocationInformationIeTable x.ies = [] ∧ misassignedIn arpLocationInformationIeTable x.criticality = []
  respected := arpLocationInformationIeExample
  broken := { arpLocationInformationIeExample with ies := arpLocationInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arpLocationInformationIeComposition.watch : Watch arpLocationInformationIeComposition where read := elements "ARP Location Information" arpLocationInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev arpLocationInformationIeSaysWhatIsSo : Rule (ElementSent "ARP Location Information") where
  sources := [⟨"38.473", "9.3.1.243"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said arpLocationInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said arpLocationInformationIeMeanings, s.2 = s.1
  respected := arpLocationInformationIeExample
  broken := { arpLocationInformationIeExample with facts := [{ what := "this is where the ARPs are, counted from the TRP", yes := false, ie := ["ARP Location Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arpLocationInformationIeSaysWhatIsSo.watch : Watch arpLocationInformationIeSaysWhatIsSo where read := elements "ARP Location Information" arpLocationInformationIePlaces

/-! ## 9.3.1.244 ARP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev arpIdIeComposition : Rule (ElementSent "ARP ID") where
  sources := [⟨"38.473", "9.3.1.244"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn arpIdIeTable x.ies = [] ∧ outsideIn arpIdIeTable x.ies = [] ∧ invalidIn arpIdIeTable x.ies = [] ∧ misassignedIn arpIdIeTable x.criticality = []
  respected := arpIdIeExample
  broken := { arpIdIeExample with ies := arpIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arpIdIeComposition.watch : Watch arpIdIeComposition where read := elements "ARP ID" arpIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev arpIdIeSaysWhatIsSo : Rule (ElementSent "ARP ID") where
  sources := [⟨"38.473", "9.3.1.244"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said arpIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said arpIdIeMeanings, s.2 = s.1
  respected := arpIdIeExample
  broken := { arpIdIeExample with facts := [{ what := "it is the one number of this ARP of a TRP", yes := false, ie := ["ARP Identifier"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arpIdIeSaysWhatIsSo.watch : Watch arpIdIeSaysWhatIsSo where read := elements "ARP ID" arpIdIePlaces

/-! ## 9.3.1.256 TRP Beam Antenna Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpBeamAntennaInformationIeComposition : Rule (ElementSent "TRP Beam Antenna Information") where
  sources := [⟨"38.473", "9.3.1.256"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpBeamAntennaInformationIeTable x.ies = [] ∧ outsideIn trpBeamAntennaInformationIeTable x.ies = [] ∧ invalidIn trpBeamAntennaInformationIeTable x.ies = [] ∧ misassignedIn trpBeamAntennaInformationIeTable x.criticality = []
  respected := trpBeamAntennaInformationIeExample
  broken := { trpBeamAntennaInformationIeExample with ies := trpBeamAntennaInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaInformationIeComposition.watch : Watch trpBeamAntennaInformationIeComposition where read := elements "TRP Beam Antenna Information" trpBeamAntennaInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev trpBeamAntennaInformationIeIesInTheirCase : Rule (ElementSent "TRP Beam Antenna Information") where
  sources := [⟨"38.473", "9.3.1.256"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ trpBeamAntennaInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld trpBeamAntennaInformationIeConditions = [] ∧ x.uncalled trpBeamAntennaInformationIeConditions = []
  respected := trpBeamAntennaInformationIeExample
  broken := { trpBeamAntennaInformationIeExample with ies := [group "Explicit" [list "TRP Beam Antenna Angles" [[num "TRP Azimuth Angle" 1, list "TRP Elevation Angle List" [[num "TRP Elevation Angle" 1, list "TRP Beam Power List" [[num "PRS Resource Set ID" 1, num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1], [num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1]]]]]]]], facts := [{ what := "the azimuth and the elevation are not in the global coordinate system" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaInformationIeIesInTheirCase.watch : Watch trpBeamAntennaInformationIeIesInTheirCase where read := elements "TRP Beam Antenna Information" trpBeamAntennaInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpBeamAntennaInformationIeSaysWhatIsSo : Rule (ElementSent "TRP Beam Antenna Information") where
  sources := [⟨"38.473", "9.3.1.256"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpBeamAntennaInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpBeamAntennaInformationIeMeanings, s.2 = s.1
  respected := trpBeamAntennaInformationIeExample
  broken := { trpBeamAntennaInformationIeExample with facts := [{ what := "it is about the beam antenna of the TRP: the antenna itself, the configuration signalled for another TRP, or no change since the last one signalled", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaInformationIeSaysWhatIsSo.watch : Watch trpBeamAntennaInformationIeSaysWhatIsSo where read := elements "TRP Beam Antenna Information" trpBeamAntennaInformationIePlaces

/-! ## 9.3.1.257 TRP Beam Antenna Angles -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/31 in problems.json. -/
abbrev trpBeamAntennaAnglesIeComposition : Rule (ElementSent "TRP Beam Antenna Angles") where
  sources := [⟨"38.473", "9.3.1.257"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpBeamAntennaAnglesIeTable x.ies = [] ∧ outsideIn trpBeamAntennaAnglesIeTable x.ies = [] ∧ invalidIn trpBeamAntennaAnglesIeTable x.ies = [] ∧ misassignedIn trpBeamAntennaAnglesIeTable x.criticality = []
  respected := trpBeamAntennaAnglesIeExample
  broken := { trpBeamAntennaAnglesIeExample with ies := trpBeamAntennaAnglesIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaAnglesIeComposition.watch : Watch trpBeamAntennaAnglesIeComposition where read := elements "TRP Beam Antenna Angles" trpBeamAntennaAnglesIePlaces

/-- The first item of the list has the PRS Resource Set ID. -/
abbrev trpBeamAntennaAnglesIeFirstItemHas : Rule (ElementSent "TRP Beam Antenna Angles") where
  sources := [⟨"38.473", "9.3.1.257"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.firsts ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List"] "PRS Resource Set ID" ≠ []
  demands x := x.firsts ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List"] "PRS Resource Set ID" = (x.firsts ["TRP Beam Antenna Angles Item", "TRP Elevation Angle List", "TRP Beam Power List"] "PRS Resource Set ID").map fun _ => true
  respected := trpBeamAntennaAnglesIeExample
  broken := { trpBeamAntennaAnglesIeExample with ies := [list "TRP Beam Antenna Angles Item" [[num "TRP Azimuth Angle" 1, list "TRP Elevation Angle List" [[num "TRP Elevation Angle" 1, list "TRP Beam Power List" [[num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1], [num "PRS Resource ID" 1, num "TRP Beam Relative Power" 1]]]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaAnglesIeFirstItemHas.watch : Watch trpBeamAntennaAnglesIeFirstItemHas where read := elements "TRP Beam Antenna Angles" trpBeamAntennaAnglesIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpBeamAntennaAnglesIeSaysWhatIsSo : Rule (ElementSent "TRP Beam Antenna Angles") where
  sources := [⟨"38.473", "9.3.1.257"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpBeamAntennaAnglesIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpBeamAntennaAnglesIeMeanings, s.2 = s.1
  respected := trpBeamAntennaAnglesIeExample
  broken := { trpBeamAntennaAnglesIeExample with facts := [{ what := "it is about the beam antenna of the TRP", yes := false, ie := ["TRP Beam Antenna Angles Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpBeamAntennaAnglesIeSaysWhatIsSo.watch : Watch trpBeamAntennaAnglesIeSaysWhatIsSo where read := elements "TRP Beam Antenna Angles" trpBeamAntennaAnglesIePlaces

/-! ## 9.3.1.304 Mobile TRP Location Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mobileTrpLocationInformationIeComposition : Rule (ElementSent "Mobile TRP Location Information") where
  sources := [⟨"38.473", "9.3.1.304"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn mobileTrpLocationInformationIeTable x.ies = [] ∧ outsideIn mobileTrpLocationInformationIeTable x.ies = [] ∧ invalidIn mobileTrpLocationInformationIeTable x.ies = [] ∧ misassignedIn mobileTrpLocationInformationIeTable x.criticality = []
  respected := mobileTrpLocationInformationIeExample
  broken := { mobileTrpLocationInformationIeExample with ies := mobileTrpLocationInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileTrpLocationInformationIeComposition.watch : Watch mobileTrpLocationInformationIeComposition where read := elements "Mobile TRP Location Information" mobileTrpLocationInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev mobileTrpLocationInformationIeContentAsSaid : Rule (ElementSent "Mobile TRP Location Information") where
  sources := [⟨"38.473", "9.3.1.304"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ mobileTrpLocationInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled mobileTrpLocationInformationIeContents = []
  respected := mobileTrpLocationInformationIeExample
  broken := { mobileTrpLocationInformationIeExample with ies := [group "Location Information" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileTrpLocationInformationIeContentAsSaid.watch : Watch mobileTrpLocationInformationIeContentAsSaid where read := elements "Mobile TRP Location Information" mobileTrpLocationInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mobileTrpLocationInformationIeSaysWhatIsSo : Rule (ElementSent "Mobile TRP Location Information") where
  sources := [⟨"38.473", "9.3.1.304"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said mobileTrpLocationInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mobileTrpLocationInformationIeMeanings, s.2 = s.1
  respected := mobileTrpLocationInformationIeExample
  broken := { mobileTrpLocationInformationIeExample with facts := [{ what := "it is about where a mobile TRP is", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileTrpLocationInformationIeSaysWhatIsSo.watch : Watch mobileTrpLocationInformationIeSaysWhatIsSo where read := elements "Mobile TRP Location Information" mobileTrpLocationInformationIePlaces

end FiveG.F1ap
