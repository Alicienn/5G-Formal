import FiveG.F1ap.ResultsTables

/-! F1AP, results of positioning measurements: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.166 Positioning Measurement Result -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev positioningMeasurementResultIeComposition : Rule (ElementSent "Positioning Measurement Result") where
  sources := [⟨"38.473", "9.3.1.166"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn positioningMeasurementResultIeTable x.ies = [] ∧ outsideIn positioningMeasurementResultIeTable x.ies = [] ∧ invalidIn positioningMeasurementResultIeTable x.ies = [] ∧ misassignedIn positioningMeasurementResultIeTable x.criticality = []
  respected := positioningMeasurementResultIeExample
  broken := { positioningMeasurementResultIeExample with ies := positioningMeasurementResultIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResultIeComposition.watch : Watch positioningMeasurementResultIeComposition where read := elements "Positioning Measurement Result" positioningMeasurementResultIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev positioningMeasurementResultIeSaysWhatIsSo : Rule (ElementSent "Positioning Measurement Result") where
  sources := [⟨"38.473", "9.3.1.166"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementResultIeMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementResultIeMeanings, s.2 = s.1
  respected := positioningMeasurementResultIeExample
  broken := { positioningMeasurementResultIeExample with facts := [{ what := "these are results of measurements", yes := false, ie := ["Positioning Measured Result Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResultIeSaysWhatIsSo.watch : Watch positioningMeasurementResultIeSaysWhatIsSo where read := elements "Positioning Measurement Result" positioningMeasurementResultIePlaces

/-! ## 9.3.1.167 UL Angle of Arrival -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulAngleOfArrivalIeComposition : Rule (ElementSent "UL Angle of Arrival") where
  sources := [⟨"38.473", "9.3.1.167"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulAngleOfArrivalIeTable x.ies = [] ∧ outsideIn ulAngleOfArrivalIeTable x.ies = [] ∧ invalidIn ulAngleOfArrivalIeTable x.ies = [] ∧ misassignedIn ulAngleOfArrivalIeTable x.criticality = []
  respected := ulAngleOfArrivalIeExample
  broken := { ulAngleOfArrivalIeExample with ies := ulAngleOfArrivalIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulAngleOfArrivalIeComposition.watch : Watch ulAngleOfArrivalIeComposition where read := elements "UL Angle of Arrival" ulAngleOfArrivalIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulAngleOfArrivalIeSaysWhatIsSo : Rule (ElementSent "UL Angle of Arrival") where
  sources := [⟨"38.473", "9.3.1.167"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulAngleOfArrivalIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulAngleOfArrivalIeMeanings, s.2 = s.1
  respected := ulAngleOfArrivalIeExample
  broken := { ulAngleOfArrivalIeExample with facts := [{ what := "this is the measured angle of arrival in the uplink", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulAngleOfArrivalIeSaysWhatIsSo.watch : Watch ulAngleOfArrivalIeSaysWhatIsSo where read := elements "UL Angle of Arrival" ulAngleOfArrivalIePlaces

/-! ## 9.3.1.168 UL RTOA Measurement -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulRtoaMeasurementIeComposition : Rule (ElementSent "UL RTOA Measurement") where
  sources := [⟨"38.473", "9.3.1.168"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulRtoaMeasurementIeTable x.ies = [] ∧ outsideIn ulRtoaMeasurementIeTable x.ies = [] ∧ invalidIn ulRtoaMeasurementIeTable x.ies = [] ∧ misassignedIn ulRtoaMeasurementIeTable x.criticality = []
  respected := ulRtoaMeasurementIeExample
  broken := { ulRtoaMeasurementIeExample with ies := ulRtoaMeasurementIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRtoaMeasurementIeComposition.watch : Watch ulRtoaMeasurementIeComposition where read := elements "UL RTOA Measurement" ulRtoaMeasurementIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulRtoaMeasurementIeSaysWhatIsSo : Rule (ElementSent "UL RTOA Measurement") where
  sources := [⟨"38.473", "9.3.1.168"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulRtoaMeasurementIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulRtoaMeasurementIeMeanings, s.2 = s.1
  respected := ulRtoaMeasurementIeExample
  broken := { ulRtoaMeasurementIeExample with facts := [{ what := "this is the UL RTOA that was measured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRtoaMeasurementIeSaysWhatIsSo.watch : Watch ulRtoaMeasurementIeSaysWhatIsSo where read := elements "UL RTOA Measurement" ulRtoaMeasurementIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev ulRtoaMeasurementIeUse : Rule (ElementHandled "UL RTOA Measurement") where
  sources := [⟨"38.473", "9.3.1.168"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due ulRtoaMeasurementIeDuties ≠ []
  demands x := ∀ yes ∈ x.due ulRtoaMeasurementIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := ulRtoaMeasurementIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Additional Path List"] } }
  broken := { receiver := "gNB-CU", ies := ulRtoaMeasurementIeExample.ies, deed := { what := "uses the IE", ie := ["Additional Path List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRtoaMeasurementIeUse.watch : Watch ulRtoaMeasurementIeUse where read := elementsHandled "UL RTOA Measurement" ulRtoaMeasurementIePlaces

/-! ## 9.3.1.169 Additional Path List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev additionalPathListIeComposition : Rule (ElementSent "Additional Path List") where
  sources := [⟨"38.473", "9.3.1.169"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn additionalPathListIeTable x.ies = [] ∧ outsideIn additionalPathListIeTable x.ies = [] ∧ invalidIn additionalPathListIeTable x.ies = [] ∧ misassignedIn additionalPathListIeTable x.criticality = []
  respected := additionalPathListIeExample
  broken := { additionalPathListIeExample with ies := additionalPathListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalPathListIeComposition.watch : Watch additionalPathListIeComposition where read := elements "Additional Path List" additionalPathListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev additionalPathListIeSaysWhatIsSo : Rule (ElementSent "Additional Path List") where
  sources := [⟨"38.473", "9.3.1.169"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said additionalPathListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said additionalPathListIeMeanings, s.2 = s.1
  respected := additionalPathListIeExample
  broken := { additionalPathListIeExample with facts := [{ what := "these are the results of the time measurement for additional paths", yes := false, ie := ["Additional Path Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalPathListIeSaysWhatIsSo.watch : Watch additionalPathListIeSaysWhatIsSo where read := elements "Additional Path List" additionalPathListIePlaces

/-! ## 9.3.1.170 gNB Rx-Tx Time Difference -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbRxTxTimeDifferenceIeComposition : Rule (ElementSent "gNB Rx-Tx Time Difference") where
  sources := [⟨"38.473", "9.3.1.170"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn gnbRxTxTimeDifferenceIeTable x.ies = [] ∧ outsideIn gnbRxTxTimeDifferenceIeTable x.ies = [] ∧ invalidIn gnbRxTxTimeDifferenceIeTable x.ies = [] ∧ misassignedIn gnbRxTxTimeDifferenceIeTable x.criticality = []
  respected := gnbRxTxTimeDifferenceIeExample
  broken := { gnbRxTxTimeDifferenceIeExample with ies := gnbRxTxTimeDifferenceIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbRxTxTimeDifferenceIeComposition.watch : Watch gnbRxTxTimeDifferenceIeComposition where read := elements "gNB Rx-Tx Time Difference" gnbRxTxTimeDifferenceIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbRxTxTimeDifferenceIeSaysWhatIsSo : Rule (ElementSent "gNB Rx-Tx Time Difference") where
  sources := [⟨"38.473", "9.3.1.170"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbRxTxTimeDifferenceIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbRxTxTimeDifferenceIeMeanings, s.2 = s.1
  respected := gnbRxTxTimeDifferenceIeExample
  broken := { gnbRxTxTimeDifferenceIeExample with facts := [{ what := "this is the gNB Rx-Tx time difference that was measured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbRxTxTimeDifferenceIeSaysWhatIsSo.watch : Watch gnbRxTxTimeDifferenceIeSaysWhatIsSo where read := elements "gNB Rx-Tx Time Difference" gnbRxTxTimeDifferenceIePlaces

/-! ## 9.3.1.171 Time Stamp -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timeStampIeComposition : Rule (ElementSent "Time Stamp") where
  sources := [⟨"38.473", "9.3.1.171"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn timeStampIeTable x.ies = [] ∧ outsideIn timeStampIeTable x.ies = [] ∧ invalidIn timeStampIeTable x.ies = [] ∧ misassignedIn timeStampIeTable x.criticality = []
  respected := timeStampIeExample
  broken := { timeStampIeExample with ies := timeStampIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeStampIeComposition.watch : Watch timeStampIeComposition where read := elements "Time Stamp" timeStampIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timeStampIeSaysWhatIsSo : Rule (ElementSent "Time Stamp") where
  sources := [⟨"38.473", "9.3.1.171"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timeStampIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timeStampIeMeanings, s.2 = s.1
  respected := timeStampIeExample
  broken := { timeStampIeExample with facts := [{ what := "this is the time stamp of the measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeStampIeSaysWhatIsSo.watch : Watch timeStampIeSaysWhatIsSo where read := elements "Time Stamp" timeStampIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev timeStampIeUse : Rule (ElementHandled "Time Stamp") where
  sources := [⟨"38.473", "9.3.1.171"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due timeStampIeDuties ≠ []
  demands x := ∀ yes ∈ x.due timeStampIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := timeStampIeExample.ies, deed := { what := "applies the IE though the measurement is not one of UL RSCP", yes := false, ie := ["Symbol Index"] } }
  broken := { receiver := "gNB-CU", ies := timeStampIeExample.ies, deed := { what := "applies the IE though the measurement is not one of UL RSCP", ie := ["Symbol Index"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeStampIeUse.watch : Watch timeStampIeUse where read := elementsHandled "Time Stamp" timeStampIePlaces

/-! ## 9.3.1.172 TRP Measurement Quality -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpMeasurementQualityIeComposition : Rule (ElementSent "TRP Measurement Quality") where
  sources := [⟨"38.473", "9.3.1.172"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpMeasurementQualityIeTable x.ies = [] ∧ outsideIn trpMeasurementQualityIeTable x.ies = [] ∧ invalidIn trpMeasurementQualityIeTable x.ies = [] ∧ misassignedIn trpMeasurementQualityIeTable x.criticality = []
  respected := trpMeasurementQualityIeExample
  broken := { trpMeasurementQualityIeExample with ies := trpMeasurementQualityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpMeasurementQualityIeComposition.watch : Watch trpMeasurementQualityIeComposition where read := elements "TRP Measurement Quality" trpMeasurementQualityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpMeasurementQualityIeSaysWhatIsSo : Rule (ElementSent "TRP Measurement Quality") where
  sources := [⟨"38.473", "9.3.1.172"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpMeasurementQualityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpMeasurementQualityIeMeanings, s.2 = s.1
  respected := trpMeasurementQualityIeExample
  broken := { trpMeasurementQualityIeExample with facts := [{ what := "this is how good the measurement is, as the TRP can best tell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpMeasurementQualityIeSaysWhatIsSo.watch : Watch trpMeasurementQualityIeSaysWhatIsSo where read := elements "TRP Measurement Quality" trpMeasurementQualityIePlaces

/-! ## 9.3.1.173 Measurement Beam Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev measurementBeamInformationIeComposition : Rule (ElementSent "Measurement Beam Information") where
  sources := [⟨"38.473", "9.3.1.173"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn measurementBeamInformationIeTable x.ies = [] ∧ outsideIn measurementBeamInformationIeTable x.ies = [] ∧ invalidIn measurementBeamInformationIeTable x.ies = [] ∧ misassignedIn measurementBeamInformationIeTable x.criticality = []
  respected := measurementBeamInformationIeExample
  broken := { measurementBeamInformationIeExample with ies := measurementBeamInformationIeExample.ies ++ measurementBeamInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementBeamInformationIeComposition.watch : Watch measurementBeamInformationIeComposition where read := elements "Measurement Beam Information" measurementBeamInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev measurementBeamInformationIeSaysWhatIsSo : Rule (ElementSent "Measurement Beam Information") where
  sources := [⟨"38.473", "9.3.1.173"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said measurementBeamInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementBeamInformationIeMeanings, s.2 = s.1
  respected := measurementBeamInformationIeExample
  broken := { measurementBeamInformationIeExample with facts := [{ what := "this is the beam that received when UL signals were measured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementBeamInformationIeSaysWhatIsSo.watch : Watch measurementBeamInformationIeSaysWhatIsSo where read := elements "Measurement Beam Information" measurementBeamInformationIePlaces

/-! ## 9.3.1.199 E-CID Measurement Result -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev eCidMeasurementResultIeComposition : Rule (ElementSent "E-CID Measurement Result") where
  sources := [⟨"38.473", "9.3.1.199"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn eCidMeasurementResultIeTable x.ies = [] ∧ outsideIn eCidMeasurementResultIeTable x.ies = [] ∧ invalidIn eCidMeasurementResultIeTable x.ies = [] ∧ misassignedIn eCidMeasurementResultIeTable x.criticality = []
  respected := eCidMeasurementResultIeExample
  broken := { eCidMeasurementResultIeExample with ies := eCidMeasurementResultIeExample.ies ++ eCidMeasurementResultIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementResultIeComposition.watch : Watch eCidMeasurementResultIeComposition where read := elements "E-CID Measurement Result" eCidMeasurementResultIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev eCidMeasurementResultIeSaysWhatIsSo : Rule (ElementSent "E-CID Measurement Result") where
  sources := [⟨"38.473", "9.3.1.199"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidMeasurementResultIeMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementResultIeMeanings, s.2 = s.1
  respected := eCidMeasurementResultIeExample
  broken := { eCidMeasurementResultIeExample with facts := [{ what := "this is the result of the E-CID measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementResultIeSaysWhatIsSo.watch : Watch eCidMeasurementResultIeSaysWhatIsSo where read := elements "E-CID Measurement Result" eCidMeasurementResultIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev eCidMeasurementResultIeUse : Rule (ElementHandled "E-CID Measurement Result") where
  sources := [⟨"38.473", "9.3.1.199"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due eCidMeasurementResultIeDuties ≠ []
  demands x := ∀ yes ∈ x.due eCidMeasurementResultIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := eCidMeasurementResultIeExample.ies, deed := { what := "applies the IE though the measurements are per TRP", yes := false, ie := ["Geographical Coordinates"] } }
  broken := { receiver := "gNB-CU", ies := eCidMeasurementResultIeExample.ies, deed := { what := "applies the IE though the measurements are per TRP", ie := ["Geographical Coordinates"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementResultIeUse.watch : Watch eCidMeasurementResultIeUse where read := elementsHandled "E-CID Measurement Result" eCidMeasurementResultIePlaces

/-! ## 9.3.1.204 Search Window Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev searchWindowInformationIeComposition : Rule (ElementSent "Search Window Information") where
  sources := [⟨"38.473", "9.3.1.204"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn searchWindowInformationIeTable x.ies = [] ∧ outsideIn searchWindowInformationIeTable x.ies = [] ∧ invalidIn searchWindowInformationIeTable x.ies = [] ∧ misassignedIn searchWindowInformationIeTable x.criticality = []
  respected := searchWindowInformationIeExample
  broken := { searchWindowInformationIeExample with ies := searchWindowInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchWindowInformationIeComposition.watch : Watch searchWindowInformationIeComposition where read := elements "Search Window Information" searchWindowInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev searchWindowInformationIeSaysWhatIsSo : Rule (ElementSent "Search Window Information") where
  sources := [⟨"38.473", "9.3.1.204"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said searchWindowInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said searchWindowInformationIeMeanings, s.2 = s.1
  respected := searchWindowInformationIeExample
  broken := { searchWindowInformationIeExample with facts := [{ what := "it is the search window of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchWindowInformationIeSaysWhatIsSo.watch : Watch searchWindowInformationIeSaysWhatIsSo where read := elements "Search Window Information" searchWindowInformationIePlaces

/-! ## 9.3.1.238 UL-AoA Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulAoaAssistanceInformationIeComposition : Rule (ElementSent "UL-AoA Assistance Information") where
  sources := [⟨"38.473", "9.3.1.238"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ulAoaAssistanceInformationIeTable x.ies = [] ∧ outsideIn ulAoaAssistanceInformationIeTable x.ies = [] ∧ invalidIn ulAoaAssistanceInformationIeTable x.ies = [] ∧ misassignedIn ulAoaAssistanceInformationIeTable x.criticality = []
  respected := ulAoaAssistanceInformationIeExample
  broken := { ulAoaAssistanceInformationIeExample with ies := ulAoaAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulAoaAssistanceInformationIeComposition.watch : Watch ulAoaAssistanceInformationIeComposition where read := elements "UL-AoA Assistance Information" ulAoaAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulAoaAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "UL-AoA Assistance Information") where
  sources := [⟨"38.473", "9.3.1.238"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ulAoaAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulAoaAssistanceInformationIeMeanings, s.2 = s.1
  respected := ulAoaAssistanceInformationIeExample
  broken := { ulAoaAssistanceInformationIeExample with facts := [{ what := "this is the expected angle of arrival in the uplink, with the range of its uncertainty", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulAoaAssistanceInformationIeSaysWhatIsSo.watch : Watch ulAoaAssistanceInformationIeSaysWhatIsSo where read := elements "UL-AoA Assistance Information" ulAoaAssistanceInformationIePlaces

/-! ## 9.3.1.239 Zenith Angle of Arrival Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev zenithAngleOfArrivalInformationIeComposition : Rule (ElementSent "Zenith Angle of Arrival Information") where
  sources := [⟨"38.473", "9.3.1.239"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn zenithAngleOfArrivalInformationIeTable x.ies = [] ∧ outsideIn zenithAngleOfArrivalInformationIeTable x.ies = [] ∧ invalidIn zenithAngleOfArrivalInformationIeTable x.ies = [] ∧ misassignedIn zenithAngleOfArrivalInformationIeTable x.criticality = []
  respected := zenithAngleOfArrivalInformationIeExample
  broken := { zenithAngleOfArrivalInformationIeExample with ies := zenithAngleOfArrivalInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zenithAngleOfArrivalInformationIeComposition.watch : Watch zenithAngleOfArrivalInformationIeComposition where read := elements "Zenith Angle of Arrival Information" zenithAngleOfArrivalInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev zenithAngleOfArrivalInformationIeSaysWhatIsSo : Rule (ElementSent "Zenith Angle of Arrival Information") where
  sources := [⟨"38.473", "9.3.1.239"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said zenithAngleOfArrivalInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said zenithAngleOfArrivalInformationIeMeanings, s.2 = s.1
  respected := zenithAngleOfArrivalInformationIeExample
  broken := { zenithAngleOfArrivalInformationIeExample with facts := [{ what := "this is the zenith angle of arrival, which can come from a measurement with a linear array", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zenithAngleOfArrivalInformationIeSaysWhatIsSo.watch : Watch zenithAngleOfArrivalInformationIeSaysWhatIsSo where read := elements "Zenith Angle of Arrival Information" zenithAngleOfArrivalInformationIePlaces

/-! ## 9.3.1.241 LCS to GCS Translation -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lcsToGcsTranslationIeComposition : Rule (ElementSent "LCS to GCS Translation") where
  sources := [⟨"38.473", "9.3.1.241"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn lcsToGcsTranslationIeTable x.ies = [] ∧ outsideIn lcsToGcsTranslationIeTable x.ies = [] ∧ invalidIn lcsToGcsTranslationIeTable x.ies = [] ∧ misassignedIn lcsToGcsTranslationIeTable x.criticality = []
  respected := lcsToGcsTranslationIeExample
  broken := { lcsToGcsTranslationIeExample with ies := lcsToGcsTranslationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lcsToGcsTranslationIeComposition.watch : Watch lcsToGcsTranslationIeComposition where read := elements "LCS to GCS Translation" lcsToGcsTranslationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lcsToGcsTranslationIeSaysWhatIsSo : Rule (ElementSent "LCS to GCS Translation") where
  sources := [⟨"38.473", "9.3.1.241"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said lcsToGcsTranslationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lcsToGcsTranslationIeMeanings, s.2 = s.1
  respected := lcsToGcsTranslationIeExample
  broken := { lcsToGcsTranslationIeExample with facts := [{ what := "this turns the local coordinate system into the global one", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lcsToGcsTranslationIeSaysWhatIsSo.watch : Watch lcsToGcsTranslationIeSaysWhatIsSo where read := elements "LCS to GCS Translation" lcsToGcsTranslationIePlaces

/-! ## 9.3.1.242 Response Time -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev responseTimeIeComposition : Rule (ElementSent "Response Time") where
  sources := [⟨"38.473", "9.3.1.242"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn responseTimeIeTable x.ies = [] ∧ outsideIn responseTimeIeTable x.ies = [] ∧ invalidIn responseTimeIeTable x.ies = [] ∧ misassignedIn responseTimeIeTable x.criticality = []
  respected := responseTimeIeExample
  broken := { responseTimeIeExample with ies := responseTimeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseTimeIeComposition.watch : Watch responseTimeIeComposition where read := elements "Response Time" responseTimeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev responseTimeIeSaysWhatIsSo : Rule (ElementSent "Response Time") where
  sources := [⟨"38.473", "9.3.1.242"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said responseTimeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said responseTimeIeMeanings, s.2 = s.1
  respected := responseTimeIeExample
  broken := { responseTimeIeExample with facts := [{ what := "the results of the measurement are to be reported within this time", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseTimeIeSaysWhatIsSo.watch : Watch responseTimeIeSaysWhatIsSo where read := elements "Response Time" responseTimeIePlaces

/-! ## 9.3.1.245 Multiple UL AoA -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multipleUlAoaIeComposition : Rule (ElementSent "Multiple UL AoA") where
  sources := [⟨"38.473", "9.3.1.245"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn multipleUlAoaIeTable x.ies = [] ∧ outsideIn multipleUlAoaIeTable x.ies = [] ∧ invalidIn multipleUlAoaIeTable x.ies = [] ∧ misassignedIn multipleUlAoaIeTable x.criticality = []
  respected := multipleUlAoaIeExample
  broken := { multipleUlAoaIeExample with ies := multipleUlAoaIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipleUlAoaIeComposition.watch : Watch multipleUlAoaIeComposition where read := elements "Multiple UL AoA" multipleUlAoaIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multipleUlAoaIeSaysWhatIsSo : Rule (ElementSent "Multiple UL AoA") where
  sources := [⟨"38.473", "9.3.1.245"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multipleUlAoaIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multipleUlAoaIeMeanings, s.2 = s.1
  respected := multipleUlAoaIeExample
  broken := { multipleUlAoaIeExample with facts := [{ what := "these are the values of several angles of arrival in the uplink", yes := false, ie := ["UL AoA List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipleUlAoaIeSaysWhatIsSo.watch : Watch multipleUlAoaIeSaysWhatIsSo where read := elements "Multiple UL AoA" multipleUlAoaIePlaces

/-! ## 9.3.1.246 UL SRS-RSRPP -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulSrsRsrppIeComposition : Rule (ElementSent "UL SRS-RSRPP") where
  sources := [⟨"38.473", "9.3.1.246"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulSrsRsrppIeTable x.ies = [] ∧ outsideIn ulSrsRsrppIeTable x.ies = [] ∧ invalidIn ulSrsRsrppIeTable x.ies = [] ∧ misassignedIn ulSrsRsrppIeTable x.criticality = []
  respected := ulSrsRsrppIeExample
  broken := { ulSrsRsrppIeExample with ies := ulSrsRsrppIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsRsrppIeComposition.watch : Watch ulSrsRsrppIeComposition where read := elements "UL SRS-RSRPP" ulSrsRsrppIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulSrsRsrppIeSaysWhatIsSo : Rule (ElementSent "UL SRS-RSRPP") where
  sources := [⟨"38.473", "9.3.1.246"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulSrsRsrppIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulSrsRsrppIeMeanings, s.2 = s.1
  respected := ulSrsRsrppIeExample
  broken := { ulSrsRsrppIeExample with facts := [{ what := "this is the measured UL SRS RSRPP", yes := false, ie := ["First Path RSRP Power"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsRsrppIeSaysWhatIsSo.watch : Watch ulSrsRsrppIeSaysWhatIsSo where read := elements "UL SRS-RSRPP" ulSrsRsrppIePlaces

/-! ## 9.3.1.248 Extended Additional Path List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedAdditionalPathListIeComposition : Rule (ElementSent "Extended Additional Path List") where
  sources := [⟨"38.473", "9.3.1.248"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn extendedAdditionalPathListIeTable x.ies = [] ∧ outsideIn extendedAdditionalPathListIeTable x.ies = [] ∧ invalidIn extendedAdditionalPathListIeTable x.ies = [] ∧ misassignedIn extendedAdditionalPathListIeTable x.criticality = []
  respected := extendedAdditionalPathListIeExample
  broken := { extendedAdditionalPathListIeExample with ies := extendedAdditionalPathListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedAdditionalPathListIeComposition.watch : Watch extendedAdditionalPathListIeComposition where read := elements "Extended Additional Path List" extendedAdditionalPathListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedAdditionalPathListIeSaysWhatIsSo : Rule (ElementSent "Extended Additional Path List") where
  sources := [⟨"38.473", "9.3.1.248"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said extendedAdditionalPathListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedAdditionalPathListIeMeanings, s.2 = s.1
  respected := extendedAdditionalPathListIeExample
  broken := { extendedAdditionalPathListIeExample with facts := [{ what := "these are the results of the time measurement for further additional paths", yes := false, ie := ["Additional Path Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedAdditionalPathListIeSaysWhatIsSo.watch : Watch extendedAdditionalPathListIeSaysWhatIsSo where read := elements "Extended Additional Path List" extendedAdditionalPathListIePlaces

/-! ## 9.3.1.249 LoS/NLoS Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev losNlosInformationIeComposition : Rule (ElementSent "LoS/NLoS Information") where
  sources := [⟨"38.473", "9.3.1.249"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn losNlosInformationIeTable x.ies = [] ∧ outsideIn losNlosInformationIeTable x.ies = [] ∧ invalidIn losNlosInformationIeTable x.ies = [] ∧ misassignedIn losNlosInformationIeTable x.criticality = []
  respected := losNlosInformationIeExample
  broken := { losNlosInformationIeExample with ies := losNlosInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def losNlosInformationIeComposition.watch : Watch losNlosInformationIeComposition where read := elements "LoS/NLoS Information" losNlosInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev losNlosInformationIeSaysWhatIsSo : Rule (ElementSent "LoS/NLoS Information") where
  sources := [⟨"38.473", "9.3.1.249"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said losNlosInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said losNlosInformationIeMeanings, s.2 = s.1
  respected := losNlosInformationIeExample
  broken := { losNlosInformationIeExample with facts := [{ what := "it tells for the UL measurement whether the path is a line of sight", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def losNlosInformationIeSaysWhatIsSo.watch : Watch losNlosInformationIeSaysWhatIsSo where read := elements "LoS/NLoS Information" losNlosInformationIePlaces

/-! ## 9.3.1.254 Measurement Characteristics Request Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev measurementCharacteristicsRequestIndicatorIeComposition : Rule (ElementSent "Measurement Characteristics Request Indicator") where
  sources := [⟨"38.473", "9.3.1.254"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn measurementCharacteristicsRequestIndicatorIeTable x.ies = [] ∧ outsideIn measurementCharacteristicsRequestIndicatorIeTable x.ies = [] ∧ invalidIn measurementCharacteristicsRequestIndicatorIeTable x.ies = [] ∧ misassignedIn measurementCharacteristicsRequestIndicatorIeTable x.criticality = []
  respected := measurementCharacteristicsRequestIndicatorIeExample
  broken := { measurementCharacteristicsRequestIndicatorIeExample with ies := measurementCharacteristicsRequestIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementCharacteristicsRequestIndicatorIeComposition.watch : Watch measurementCharacteristicsRequestIndicatorIeComposition where read := elements "Measurement Characteristics Request Indicator" measurementCharacteristicsRequestIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev measurementCharacteristicsRequestIndicatorIeSaysWhatIsSo : Rule (ElementSent "Measurement Characteristics Request Indicator") where
  sources := [⟨"38.473", "9.3.1.254"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said measurementCharacteristicsRequestIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementCharacteristicsRequestIndicatorIeMeanings, s.2 = s.1
  respected := measurementCharacteristicsRequestIndicatorIeExample
  broken := { measurementCharacteristicsRequestIndicatorIeExample with facts := [{ what := "the gNB-CU asks for these characteristics of the measurement", yes := false, ie := ["Measurement characteristic request indicator"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementCharacteristicsRequestIndicatorIeSaysWhatIsSo.watch : Watch measurementCharacteristicsRequestIndicatorIeSaysWhatIsSo where read := elements "Measurement Characteristics Request Indicator" measurementCharacteristicsRequestIndicatorIePlaces

/-! ## 9.3.1.255 UE Reporting Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ueReportingInformationIeComposition : Rule (ElementSent "UE Reporting Information") where
  sources := [⟨"38.473", "9.3.1.255"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ueReportingInformationIeTable x.ies = [] ∧ outsideIn ueReportingInformationIeTable x.ies = [] ∧ invalidIn ueReportingInformationIeTable x.ies = [] ∧ misassignedIn ueReportingInformationIeTable x.criticality = []
  respected := ueReportingInformationIeExample
  broken := { ueReportingInformationIeExample with ies := ueReportingInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReportingInformationIeComposition.watch : Watch ueReportingInformationIeComposition where read := elements "UE Reporting Information" ueReportingInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ueReportingInformationIeSaysWhatIsSo : Rule (ElementSent "UE Reporting Information") where
  sources := [⟨"38.473", "9.3.1.255"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueReportingInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ueReportingInformationIeMeanings, s.2 = s.1
  respected := ueReportingInformationIeExample
  broken := { ueReportingInformationIeExample with facts := [{ what := "this is how the UE reports", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReportingInformationIeSaysWhatIsSo.watch : Watch ueReportingInformationIeSaysWhatIsSo where read := elements "UE Reporting Information" ueReportingInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev ueReportingInformationIeUse : Rule (ElementHandled "UE Reporting Information") where
  sources := [⟨"38.473", "9.3.1.255"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueReportingInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due ueReportingInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := ueReportingInformationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Reporting Interval"] } }
  broken := { receiver := "gNB-DU", ies := ueReportingInformationIeExample.ies, deed := { what := "uses the IE", ie := ["Reporting Interval"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReportingInformationIeUse.watch : Watch ueReportingInformationIeUse where read := elementsHandled "UE Reporting Information" ueReportingInformationIePlaces

/-! ## 9.3.1.335 UL RSCP -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulRscpIeComposition : Rule (ElementSent "UL RSCP") where
  sources := [⟨"38.473", "9.3.1.335"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulRscpIeTable x.ies = [] ∧ outsideIn ulRscpIeTable x.ies = [] ∧ invalidIn ulRscpIeTable x.ies = [] ∧ misassignedIn ulRscpIeTable x.criticality = []
  respected := ulRscpIeExample
  broken := { ulRscpIeExample with ies := ulRscpIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRscpIeComposition.watch : Watch ulRscpIeComposition where read := elements "UL RSCP" ulRscpIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulRscpIeSaysWhatIsSo : Rule (ElementSent "UL RSCP") where
  sources := [⟨"38.473", "9.3.1.335"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulRscpIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulRscpIeMeanings, s.2 = s.1
  respected := ulRscpIeExample
  broken := { ulRscpIeExample with facts := [{ what := "this is the measured carrier phase of the UL reference signal", yes := false, ie := ["UL RSCP"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRscpIeSaysWhatIsSo.watch : Watch ulRscpIeSaysWhatIsSo where read := elements "UL RSCP" ulRscpIePlaces

/-! ## 9.3.1.352 E-CID Angle of Arrival per TRP -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev eCidAngleOfArrivalPerTrpIeComposition : Rule (ElementSent "E-CID Angle of Arrival per TRP") where
  sources := [⟨"38.473", "9.3.1.352"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn eCidAngleOfArrivalPerTrpIeTable x.ies = [] ∧ outsideIn eCidAngleOfArrivalPerTrpIeTable x.ies = [] ∧ invalidIn eCidAngleOfArrivalPerTrpIeTable x.ies = [] ∧ misassignedIn eCidAngleOfArrivalPerTrpIeTable x.criticality = []
  respected := eCidAngleOfArrivalPerTrpIeExample
  broken := { eCidAngleOfArrivalPerTrpIeExample with ies := eCidAngleOfArrivalPerTrpIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidAngleOfArrivalPerTrpIeComposition.watch : Watch eCidAngleOfArrivalPerTrpIeComposition where read := elements "E-CID Angle of Arrival per TRP" eCidAngleOfArrivalPerTrpIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev eCidAngleOfArrivalPerTrpIeSaysWhatIsSo : Rule (ElementSent "E-CID Angle of Arrival per TRP") where
  sources := [⟨"38.473", "9.3.1.352"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said eCidAngleOfArrivalPerTrpIeMeanings ≠ []
  demands x := ∀ s ∈ x.said eCidAngleOfArrivalPerTrpIeMeanings, s.2 = s.1
  respected := eCidAngleOfArrivalPerTrpIeExample
  broken := { eCidAngleOfArrivalPerTrpIeExample with facts := [{ what := "this is the UL angle of arrival measured for each TRP", yes := false, ie := ["Angle of Arrival NR per TRP List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidAngleOfArrivalPerTrpIeSaysWhatIsSo.watch : Watch eCidAngleOfArrivalPerTrpIeSaysWhatIsSo where read := elements "E-CID Angle of Arrival per TRP" eCidAngleOfArrivalPerTrpIePlaces

/-! ## 9.3.1.364 Channel Response Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev channelResponseInformationIeComposition : Rule (ElementSent "Channel Response Information") where
  sources := [⟨"38.473", "9.3.1.364"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn channelResponseInformationIeTable x.ies = [] ∧ outsideIn channelResponseInformationIeTable x.ies = [] ∧ invalidIn channelResponseInformationIeTable x.ies = [] ∧ misassignedIn channelResponseInformationIeTable x.criticality = []
  respected := channelResponseInformationIeExample
  broken := { channelResponseInformationIeExample with ies := channelResponseInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelResponseInformationIeComposition.watch : Watch channelResponseInformationIeComposition where read := elements "Channel Response Information" channelResponseInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev channelResponseInformationIeSaysWhatIsSo : Rule (ElementSent "Channel Response Information") where
  sources := [⟨"38.473", "9.3.1.364"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said channelResponseInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said channelResponseInformationIeMeanings, s.2 = s.1
  respected := channelResponseInformationIeExample
  broken := { channelResponseInformationIeExample with facts := [{ what := "it is about the UL SRS-TDCT measurement that is asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelResponseInformationIeSaysWhatIsSo.watch : Watch channelResponseInformationIeSaysWhatIsSo where read := elements "Channel Response Information" channelResponseInformationIePlaces

/-! ## 9.3.1.365 UL SRS-TDCT -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulSrsTdctIeComposition : Rule (ElementSent "UL SRS-TDCT") where
  sources := [⟨"38.473", "9.3.1.365"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulSrsTdctIeTable x.ies = [] ∧ outsideIn ulSrsTdctIeTable x.ies = [] ∧ invalidIn ulSrsTdctIeTable x.ies = [] ∧ misassignedIn ulSrsTdctIeTable x.criticality = []
  respected := ulSrsTdctIeExample
  broken := { ulSrsTdctIeExample with ies := ulSrsTdctIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsTdctIeComposition.watch : Watch ulSrsTdctIeComposition where read := elements "UL SRS-TDCT" ulSrsTdctIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulSrsTdctIeSaysWhatIsSo : Rule (ElementSent "UL SRS-TDCT") where
  sources := [⟨"38.473", "9.3.1.365"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulSrsTdctIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulSrsTdctIeMeanings, s.2 = s.1
  respected := ulSrsTdctIeExample
  broken := { ulSrsTdctIeExample with facts := [{ what := "this is the timing of the channel in the time domain for the UL SRS", yes := false, ie := ["UL SRS-TDCT List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsTdctIeSaysWhatIsSo.watch : Watch ulSrsTdctIeSaysWhatIsSo where read := elements "UL SRS-TDCT" ulSrsTdctIePlaces

/-! ## 9.3.1.366 UL SRS-TDCP Item -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ulSrsTdcpItemIeComposition : Rule (ElementSent "UL SRS-TDCP Item") where
  sources := [⟨"38.473", "9.3.1.366"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ulSrsTdcpItemIeTable x.ies = [] ∧ outsideIn ulSrsTdcpItemIeTable x.ies = [] ∧ invalidIn ulSrsTdcpItemIeTable x.ies = [] ∧ misassignedIn ulSrsTdcpItemIeTable x.criticality = []
  respected := ulSrsTdcpItemIeExample
  broken := { ulSrsTdcpItemIeExample with ies := ulSrsTdcpItemIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsTdcpItemIeComposition.watch : Watch ulSrsTdcpItemIeComposition where read := elements "UL SRS-TDCP Item" ulSrsTdcpItemIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ulSrsTdcpItemIeSaysWhatIsSo : Rule (ElementSent "UL SRS-TDCP Item") where
  sources := [⟨"38.473", "9.3.1.366"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulSrsTdcpItemIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ulSrsTdcpItemIeMeanings, s.2 = s.1
  respected := ulSrsTdcpItemIeExample
  broken := { ulSrsTdcpItemIeExample with facts := [{ what := "this is the power of the channel in the time domain for the UL SRS, for one channel response", yes := false, ie := ["UL SRS-TDCP Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSrsTdcpItemIeSaysWhatIsSo.watch : Watch ulSrsTdcpItemIeSaysWhatIsSo where read := elements "UL SRS-TDCP Item" ulSrsTdcpItemIePlaces

end FiveG.F1ap
