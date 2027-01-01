import FiveG.F1ap.LoadTables

/-! F1AP, load, capacity, coverage and SON: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.128 TNL Capacity Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev tnlCapacityIndicatorIeComposition : Rule (ElementSent "TNL Capacity Indicator") where
  sources := [⟨"38.473", "9.3.1.128"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn tnlCapacityIndicatorIeTable x.ies = [] ∧ outsideIn tnlCapacityIndicatorIeTable x.ies = [] ∧ invalidIn tnlCapacityIndicatorIeTable x.ies = [] ∧ misassignedIn tnlCapacityIndicatorIeTable x.criticality = []
  respected := tnlCapacityIndicatorIeExample
  broken := { tnlCapacityIndicatorIeExample with ies := tnlCapacityIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tnlCapacityIndicatorIeComposition.watch : Watch tnlCapacityIndicatorIeComposition where read := elements "TNL Capacity Indicator" tnlCapacityIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev tnlCapacityIndicatorIeSaysWhatIsSo : Rule (ElementSent "TNL Capacity Indicator") where
  sources := [⟨"38.473", "9.3.1.128"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said tnlCapacityIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said tnlCapacityIndicatorIeMeanings, s.2 = s.1
  respected := tnlCapacityIndicatorIeExample
  broken := { tnlCapacityIndicatorIeExample with facts := [{ what := "this is the capacity of the transport network as the gNB-DU sees it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tnlCapacityIndicatorIeSaysWhatIsSo.watch : Watch tnlCapacityIndicatorIeSaysWhatIsSo where read := elements "TNL Capacity Indicator" tnlCapacityIndicatorIePlaces

/-! ## 9.3.1.129 Radio Resource Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev radioResourceStatusIeComposition : Rule (ElementSent "Radio Resource Status") where
  sources := [⟨"38.473", "9.3.1.129"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn radioResourceStatusIeTable x.ies = [] ∧ outsideIn radioResourceStatusIeTable x.ies = [] ∧ invalidIn radioResourceStatusIeTable x.ies = [] ∧ misassignedIn radioResourceStatusIeTable x.criticality = []
  respected := radioResourceStatusIeExample
  broken := { radioResourceStatusIeExample with ies := radioResourceStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioResourceStatusIeComposition.watch : Watch radioResourceStatusIeComposition where read := elements "Radio Resource Status" radioResourceStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev radioResourceStatusIeSaysWhatIsSo : Rule (ElementSent "Radio Resource Status") where
  sources := [⟨"38.473", "9.3.1.129"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said radioResourceStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said radioResourceStatusIeMeanings, s.2 = s.1
  respected := radioResourceStatusIeExample
  broken := { radioResourceStatusIeExample with facts := [{ what := "it is how far the PRBs are used, per cell for MIMO, per SSB area and per slice, and the PDCCH CCEs for scheduling, in both directions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioResourceStatusIeSaysWhatIsSo.watch : Watch radioResourceStatusIeSaysWhatIsSo where read := elements "Radio Resource Status" radioResourceStatusIePlaces

/-! ## 9.3.1.130 Composite Available Capacity Group -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev compositeAvailableCapacityGroupIeComposition : Rule (ElementSent "Composite Available Capacity Group") where
  sources := [⟨"38.473", "9.3.1.130"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn compositeAvailableCapacityGroupIeTable x.ies = [] ∧ outsideIn compositeAvailableCapacityGroupIeTable x.ies = [] ∧ invalidIn compositeAvailableCapacityGroupIeTable x.ies = [] ∧ misassignedIn compositeAvailableCapacityGroupIeTable x.criticality = []
  respected := compositeAvailableCapacityGroupIeExample
  broken := { compositeAvailableCapacityGroupIeExample with ies := compositeAvailableCapacityGroupIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compositeAvailableCapacityGroupIeComposition.watch : Watch compositeAvailableCapacityGroupIeComposition where read := elements "Composite Available Capacity Group" compositeAvailableCapacityGroupIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev compositeAvailableCapacityGroupIeSaysWhatIsSo : Rule (ElementSent "Composite Available Capacity Group") where
  sources := [⟨"38.473", "9.3.1.130"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said compositeAvailableCapacityGroupIeMeanings ≠ []
  demands x := ∀ s ∈ x.said compositeAvailableCapacityGroupIeMeanings, s.2 = s.1
  respected := compositeAvailableCapacityGroupIeExample
  broken := { compositeAvailableCapacityGroupIeExample with facts := [{ what := "this is the level of all the resources available, per cell and per SSB area", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compositeAvailableCapacityGroupIeSaysWhatIsSo.watch : Watch compositeAvailableCapacityGroupIeSaysWhatIsSo where read := elements "Composite Available Capacity Group" compositeAvailableCapacityGroupIePlaces

/-! ## 9.3.1.131 Composite Available Capacity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev compositeAvailableCapacityIeComposition : Rule (ElementSent "Composite Available Capacity") where
  sources := [⟨"38.473", "9.3.1.131"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn compositeAvailableCapacityIeTable x.ies = [] ∧ outsideIn compositeAvailableCapacityIeTable x.ies = [] ∧ invalidIn compositeAvailableCapacityIeTable x.ies = [] ∧ misassignedIn compositeAvailableCapacityIeTable x.criticality = []
  respected := compositeAvailableCapacityIeExample
  broken := { compositeAvailableCapacityIeExample with ies := compositeAvailableCapacityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compositeAvailableCapacityIeComposition.watch : Watch compositeAvailableCapacityIeComposition where read := elements "Composite Available Capacity" compositeAvailableCapacityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev compositeAvailableCapacityIeSaysWhatIsSo : Rule (ElementSent "Composite Available Capacity") where
  sources := [⟨"38.473", "9.3.1.131"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said compositeAvailableCapacityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said compositeAvailableCapacityIeMeanings, s.2 = s.1
  respected := compositeAvailableCapacityIeExample
  broken := { compositeAvailableCapacityIeExample with facts := [{ what := "this is the level of all the resources available in the cell, in one direction", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compositeAvailableCapacityIeSaysWhatIsSo.watch : Watch compositeAvailableCapacityIeSaysWhatIsSo where read := elements "Composite Available Capacity" compositeAvailableCapacityIePlaces

/-! ## 9.3.1.132 Cell Capacity Class Value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellCapacityClassValueIeComposition : Rule (ElementSent "Cell Capacity Class Value") where
  sources := [⟨"38.473", "9.3.1.132"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn cellCapacityClassValueIeTable x.ies = [] ∧ outsideIn cellCapacityClassValueIeTable x.ies = [] ∧ invalidIn cellCapacityClassValueIeTable x.ies = [] ∧ misassignedIn cellCapacityClassValueIeTable x.criticality = []
  respected := cellCapacityClassValueIeExample
  broken := { cellCapacityClassValueIeExample with ies := cellCapacityClassValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellCapacityClassValueIeComposition.watch : Watch cellCapacityClassValueIeComposition where read := elements "Cell Capacity Class Value" cellCapacityClassValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellCapacityClassValueIeSaysWhatIsSo : Rule (ElementSent "Cell Capacity Class Value") where
  sources := [⟨"38.473", "9.3.1.132"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellCapacityClassValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellCapacityClassValueIeMeanings, s.2 = s.1
  respected := cellCapacityClassValueIeExample
  broken := { cellCapacityClassValueIeExample with facts := [{ what := "it ranks the capacity of the cell among the other cells, with the resources configured for traffic only", yes := false, ie := ["Capacity Class Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellCapacityClassValueIeSaysWhatIsSo.watch : Watch cellCapacityClassValueIeSaysWhatIsSo where read := elements "Cell Capacity Class Value" cellCapacityClassValueIePlaces

/-- What the clause recommends of the value is so. -/
abbrev cellCapacityClassValueIeSaysWhatIsAdvised : Rule (ElementSent "Cell Capacity Class Value") where
  sources := [⟨"38.473", "9.3.1.132"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.said cellCapacityClassValueIeAims ≠ []
  demands x := ∀ s ∈ x.said cellCapacityClassValueIeAims, s.2 = s.1
  respected := cellCapacityClassValueIeExample
  broken := { cellCapacityClassValueIeExample with facts := [{ what := "it grows linearly with the capacity of the cell", yes := false, ie := ["Capacity Class Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellCapacityClassValueIeSaysWhatIsAdvised.watch : Watch cellCapacityClassValueIeSaysWhatIsAdvised where read := elements "Cell Capacity Class Value" cellCapacityClassValueIePlaces

/-! ## 9.3.1.133 Capacity Value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev capacityValueIeComposition : Rule (ElementSent "Capacity Value") where
  sources := [⟨"38.473", "9.3.1.133"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn capacityValueIeTable x.ies = [] ∧ outsideIn capacityValueIeTable x.ies = [] ∧ invalidIn capacityValueIeTable x.ies = [] ∧ misassignedIn capacityValueIeTable x.criticality = []
  respected := capacityValueIeExample
  broken := { capacityValueIeExample with ies := capacityValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capacityValueIeComposition.watch : Watch capacityValueIeComposition where read := elements "Capacity Value" capacityValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev capacityValueIeSaysWhatIsSo : Rule (ElementSent "Capacity Value") where
  sources := [⟨"38.473", "9.3.1.133"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said capacityValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said capacityValueIeMeanings, s.2 = s.1
  respected := capacityValueIeExample
  broken := { capacityValueIeExample with facts := [{ what := "these are the resources available, per cell and per SSB area, as a part of all those of the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capacityValueIeSaysWhatIsSo.watch : Watch capacityValueIeSaysWhatIsSo where read := elements "Capacity Value" capacityValueIePlaces

/-- What the clause recommends of the value is so. -/
abbrev capacityValueIeSaysWhatIsAdvised : Rule (ElementSent "Capacity Value") where
  sources := [⟨"38.473", "9.3.1.133"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.said capacityValueIeAims ≠ []
  demands x := ∀ s ∈ x.said capacityValueIeAims, s.2 = s.1
  respected := capacityValueIeExample
  broken := { capacityValueIeExample with facts := [{ what := "it is measured and reported so that the least resources that the services present need from the gNB-DU stay reserved", yes := false, ie := ["Capacity Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capacityValueIeSaysWhatIsAdvised.watch : Watch capacityValueIeSaysWhatIsAdvised where read := elements "Capacity Value" capacityValueIePlaces

/-- What the clause allows of the value is so. -/
abbrev capacityValueIeSaysWhatIsAllowed : Rule (ElementSent "Capacity Value") where
  sources := [⟨"38.473", "9.3.1.133"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.said capacityValueIeOptions ≠ []
  demands x := ∃ s ∈ x.said capacityValueIeOptions, s.2 = s.1
  respected := capacityValueIeExample
  broken := { capacityValueIeExample with facts := [{ what := "it is weighted by the ratio of the cell capacity class values", yes := false, ie := ["Capacity Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capacityValueIeSaysWhatIsAllowed.watch : Watch capacityValueIeSaysWhatIsAllowed where read := elements "Capacity Value" capacityValueIePlaces

/-! ## 9.3.1.134 Slice Available Capacity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sliceAvailableCapacityIeComposition : Rule (ElementSent "Slice Available Capacity") where
  sources := [⟨"38.473", "9.3.1.134"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sliceAvailableCapacityIeTable x.ies = [] ∧ outsideIn sliceAvailableCapacityIeTable x.ies = [] ∧ invalidIn sliceAvailableCapacityIeTable x.ies = [] ∧ misassignedIn sliceAvailableCapacityIeTable x.criticality = []
  respected := sliceAvailableCapacityIeExample
  broken := { sliceAvailableCapacityIeExample with ies := sliceAvailableCapacityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAvailableCapacityIeComposition.watch : Watch sliceAvailableCapacityIeComposition where read := elements "Slice Available Capacity" sliceAvailableCapacityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sliceAvailableCapacityIeSaysWhatIsSo : Rule (ElementSent "Slice Available Capacity") where
  sources := [⟨"38.473", "9.3.1.134"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sliceAvailableCapacityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sliceAvailableCapacityIeMeanings, s.2 = s.1
  respected := sliceAvailableCapacityIeExample
  broken := { sliceAvailableCapacityIeExample with facts := [{ what := "these are the resources available in the cell to each slice, as a part of all those of the gNB-DU in the cell", yes := false, ie := ["Slice Available Capacity List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAvailableCapacityIeSaysWhatIsSo.watch : Watch sliceAvailableCapacityIeSaysWhatIsSo where read := elements "Slice Available Capacity" sliceAvailableCapacityIePlaces

/-- What the clause recommends of the value is so. -/
abbrev sliceAvailableCapacityIeSaysWhatIsAdvised : Rule (ElementSent "Slice Available Capacity") where
  sources := [⟨"38.473", "9.3.1.134"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.said sliceAvailableCapacityIeAims ≠ []
  demands x := ∀ s ∈ x.said sliceAvailableCapacityIeAims, s.2 = s.1
  respected := sliceAvailableCapacityIeExample
  broken := { sliceAvailableCapacityIeExample with facts := [{ what := "it is measured on a linear scale", yes := false, ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], place := [1, 1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAvailableCapacityIeSaysWhatIsAdvised.watch : Watch sliceAvailableCapacityIeSaysWhatIsAdvised where read := elements "Slice Available Capacity" sliceAvailableCapacityIePlaces

/-- What the clause allows of the value is so. -/
abbrev sliceAvailableCapacityIeSaysWhatIsAllowed : Rule (ElementSent "Slice Available Capacity") where
  sources := [⟨"38.473", "9.3.1.134"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.said sliceAvailableCapacityIeOptions ≠ []
  demands x := ∃ s ∈ x.said sliceAvailableCapacityIeOptions, s.2 = s.1
  respected := sliceAvailableCapacityIeExample
  broken := { sliceAvailableCapacityIeExample with facts := [{ what := "it is weighted by the ratio of the cell capacity class values of the Composite Available Capacity Group", yes := false, ie := ["Slice Available Capacity List", "S-NSSAI Available Capacity List", "Slice Available Capacity Value Downlink"], place := [1, 1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAvailableCapacityIeSaysWhatIsAllowed.watch : Watch sliceAvailableCapacityIeSaysWhatIsAllowed where read := elements "Slice Available Capacity" sliceAvailableCapacityIePlaces

/-! ## 9.3.1.135 Number of Active UEs -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev numberOfActiveUesIeComposition : Rule (ElementSent "Number of Active UEs") where
  sources := [⟨"38.473", "9.3.1.135"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn numberOfActiveUesIeTable x.ies = [] ∧ outsideIn numberOfActiveUesIeTable x.ies = [] ∧ invalidIn numberOfActiveUesIeTable x.ies = [] ∧ misassignedIn numberOfActiveUesIeTable x.criticality = []
  respected := numberOfActiveUesIeExample
  broken := { numberOfActiveUesIeExample with ies := numberOfActiveUesIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberOfActiveUesIeComposition.watch : Watch numberOfActiveUesIeComposition where read := elements "Number of Active UEs" numberOfActiveUesIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev numberOfActiveUesIeSaysWhatIsSo : Rule (ElementSent "Number of Active UEs") where
  sources := [⟨"38.473", "9.3.1.135"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said numberOfActiveUesIeMeanings ≠ []
  demands x := ∀ s ∈ x.said numberOfActiveUesIeMeanings, s.2 = s.1
  respected := numberOfActiveUesIeExample
  broken := { numberOfActiveUesIeExample with facts := [{ what := "it is the mean number of active UEs of TS 38.314", yes := false, ie := ["Mean number of Active UEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberOfActiveUesIeSaysWhatIsSo.watch : Watch numberOfActiveUesIeSaysWhatIsSo where read := elements "Number of Active UEs" numberOfActiveUesIePlaces

/-! ## 9.3.1.136 Hardware Load Indicator -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev hardwareLoadIndicatorIeComposition : Rule (ElementSent "Hardware Load Indicator") where
  sources := [⟨"38.473", "9.3.1.136"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn hardwareLoadIndicatorIeTable x.ies = [] ∧ outsideIn hardwareLoadIndicatorIeTable x.ies = [] ∧ invalidIn hardwareLoadIndicatorIeTable x.ies = [] ∧ misassignedIn hardwareLoadIndicatorIeTable x.criticality = []
  respected := hardwareLoadIndicatorIeExample
  broken := { hardwareLoadIndicatorIeExample with ies := hardwareLoadIndicatorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hardwareLoadIndicatorIeComposition.watch : Watch hardwareLoadIndicatorIeComposition where read := elements "Hardware Load Indicator" hardwareLoadIndicatorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev hardwareLoadIndicatorIeSaysWhatIsSo : Rule (ElementSent "Hardware Load Indicator") where
  sources := [⟨"38.473", "9.3.1.136"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said hardwareLoadIndicatorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said hardwareLoadIndicatorIeMeanings, s.2 = s.1
  respected := hardwareLoadIndicatorIeExample
  broken := { hardwareLoadIndicatorIeExample with facts := [{ what := "this is the load of the hardware", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hardwareLoadIndicatorIeSaysWhatIsSo.watch : Watch hardwareLoadIndicatorIeSaysWhatIsSo where read := elements "Hardware Load Indicator" hardwareLoadIndicatorIePlaces

/-! ## 9.3.1.211 CCO Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ccoAssistanceInformationIeComposition : Rule (ElementSent "CCO Assistance Information") where
  sources := [⟨"38.473", "9.3.1.211"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ccoAssistanceInformationIeTable x.ies = [] ∧ outsideIn ccoAssistanceInformationIeTable x.ies = [] ∧ invalidIn ccoAssistanceInformationIeTable x.ies = [] ∧ misassignedIn ccoAssistanceInformationIeTable x.criticality = []
  respected := ccoAssistanceInformationIeExample
  broken := { ccoAssistanceInformationIeExample with ies := ccoAssistanceInformationIeExample.ies ++ ccoAssistanceInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ccoAssistanceInformationIeComposition.watch : Watch ccoAssistanceInformationIeComposition where read := elements "CCO Assistance Information" ccoAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ccoAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "CCO Assistance Information") where
  sources := [⟨"38.473", "9.3.1.211"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ccoAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ccoAssistanceInformationIeMeanings, s.2 = s.1
  respected := ccoAssistanceInformationIeExample
  broken := { ccoAssistanceInformationIeExample with facts := [{ what := "it assists CCO against the issues detected, and network energy saving", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ccoAssistanceInformationIeSaysWhatIsSo.watch : Watch ccoAssistanceInformationIeSaysWhatIsSo where read := elements "CCO Assistance Information" ccoAssistanceInformationIePlaces

/-! ## 9.3.1.212 Affected Cells and Beams -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev affectedCellsAndBeamsIeComposition : Rule (ElementSent "Affected Cells and Beams") where
  sources := [⟨"38.473", "9.3.1.212"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn affectedCellsAndBeamsIeTable x.ies = [] ∧ outsideIn affectedCellsAndBeamsIeTable x.ies = [] ∧ invalidIn affectedCellsAndBeamsIeTable x.ies = [] ∧ misassignedIn affectedCellsAndBeamsIeTable x.criticality = []
  respected := affectedCellsAndBeamsIeExample
  broken := { affectedCellsAndBeamsIeExample with ies := affectedCellsAndBeamsIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def affectedCellsAndBeamsIeComposition.watch : Watch affectedCellsAndBeamsIeComposition where read := elements "Affected Cells and Beams" affectedCellsAndBeamsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev affectedCellsAndBeamsIeSaysWhatIsSo : Rule (ElementSent "Affected Cells and Beams") where
  sources := [⟨"38.473", "9.3.1.212"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said affectedCellsAndBeamsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said affectedCellsAndBeamsIeMeanings, s.2 = s.1
  respected := affectedCellsAndBeamsIeExample
  broken := { affectedCellsAndBeamsIeExample with facts := [{ what := "the CCO issue that was detected affects these cells and SS/PBCH blocks, or the one that was predicted is expected to affect them", yes := false, ie := ["Affected Cell List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def affectedCellsAndBeamsIeSaysWhatIsSo.watch : Watch affectedCellsAndBeamsIeSaysWhatIsSo where read := elements "Affected Cells and Beams" affectedCellsAndBeamsIePlaces

/-! ## 9.3.1.213 Coverage Modification Notification -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev coverageModificationNotificationIeComposition : Rule (ElementSent "Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.213"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn coverageModificationNotificationIeTable x.ies = [] ∧ outsideIn coverageModificationNotificationIeTable x.ies = [] ∧ invalidIn coverageModificationNotificationIeTable x.ies = [] ∧ misassignedIn coverageModificationNotificationIeTable x.criticality = []
  respected := coverageModificationNotificationIeExample
  broken := { coverageModificationNotificationIeExample with ies := coverageModificationNotificationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coverageModificationNotificationIeComposition.watch : Watch coverageModificationNotificationIeComposition where read := elements "Coverage Modification Notification" coverageModificationNotificationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev coverageModificationNotificationIeSaysWhatIsSo : Rule (ElementSent "Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.213"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said coverageModificationNotificationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said coverageModificationNotificationIeMeanings, s.2 = s.1
  respected := coverageModificationNotificationIeExample
  broken := { coverageModificationNotificationIeExample with facts := [{ what := "the gNB-DU chose these coverage configurations for these cells and SS/PBCH blocks", yes := false, ie := ["Coverage Modification List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coverageModificationNotificationIeSaysWhatIsSo.watch : Watch coverageModificationNotificationIeSaysWhatIsSo where read := elements "Coverage Modification Notification" coverageModificationNotificationIePlaces

/-! ## 9.3.1.214 Cells for SON List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellsForSonListIeComposition : Rule (ElementSent "Cells for SON List") where
  sources := [⟨"38.473", "9.3.1.214"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cellsForSonListIeTable x.ies = [] ∧ outsideIn cellsForSonListIeTable x.ies = [] ∧ invalidIn cellsForSonListIeTable x.ies = [] ∧ misassignedIn cellsForSonListIeTable x.criticality = []
  respected := cellsForSonListIeExample
  broken := { cellsForSonListIeExample with ies := cellsForSonListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellsForSonListIeComposition.watch : Watch cellsForSonListIeComposition where read := elements "Cells for SON List" cellsForSonListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellsForSonListIeSaysWhatIsSo : Rule (ElementSent "Cells for SON List") where
  sources := [⟨"38.473", "9.3.1.214"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cellsForSonListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellsForSonListIeMeanings, s.2 = s.1
  respected := cellsForSonListIeExample
  broken := { cellsForSonListIeExample with facts := [{ what := "these served cells may have a PRACH conflict, and the PRACH configuration of neighbour cells can be with them", yes := false, ie := ["Cells for SON Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellsForSonListIeSaysWhatIsSo.watch : Watch cellsForSonListIeSaysWhatIsSo where read := elements "Cells for SON List" cellsForSonListIePlaces

/-! ## 9.3.1.215 Neighbour NR Cells for SON List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev neighbourNrCellsForSonListIeComposition : Rule (ElementSent "Neighbour NR Cells for SON List") where
  sources := [⟨"38.473", "9.3.1.215"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn neighbourNrCellsForSonListIeTable x.ies = [] ∧ outsideIn neighbourNrCellsForSonListIeTable x.ies = [] ∧ invalidIn neighbourNrCellsForSonListIeTable x.ies = [] ∧ misassignedIn neighbourNrCellsForSonListIeTable x.criticality = []
  respected := neighbourNrCellsForSonListIeExample
  broken := { neighbourNrCellsForSonListIeExample with ies := neighbourNrCellsForSonListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourNrCellsForSonListIeComposition.watch : Watch neighbourNrCellsForSonListIeComposition where read := elements "Neighbour NR Cells for SON List" neighbourNrCellsForSonListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev neighbourNrCellsForSonListIeSaysWhatIsSo : Rule (ElementSent "Neighbour NR Cells for SON List") where
  sources := [⟨"38.473", "9.3.1.215"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said neighbourNrCellsForSonListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said neighbourNrCellsForSonListIeMeanings, s.2 = s.1
  respected := neighbourNrCellsForSonListIeExample
  broken := { neighbourNrCellsForSonListIeExample with facts := [{ what := "these are configurations of NR neighbour cells", yes := false, ie := ["Neighbour NR Cells for SON Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourNrCellsForSonListIeSaysWhatIsSo.watch : Watch neighbourNrCellsForSonListIeSaysWhatIsSo where read := elements "Neighbour NR Cells for SON List" neighbourNrCellsForSonListIePlaces

/-- What the clause allows the receiver to do. -/
abbrev neighbourNrCellsForSonListIeUseAllowed : Rule (ElementHandled "Neighbour NR Cells for SON List") where
  sources := [⟨"38.473", "9.3.1.215"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.due neighbourNrCellsForSonListIeLiberties ≠ []
  demands x := ∀ yes ∈ x.due neighbourNrCellsForSonListIeLiberties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := neighbourNrCellsForSonListIeExample.ies, deed := { what := "takes the configuration of these neighbour cells into account for SON", ie := ["Neighbour NR Cells for SON Item"] } }
  broken := { receiver := "gNB-DU", ies := neighbourNrCellsForSonListIeExample.ies, deed := { what := "takes the configuration of these neighbour cells into account for SON", yes := false, ie := ["Neighbour NR Cells for SON Item"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourNrCellsForSonListIeUseAllowed.watch : Watch neighbourNrCellsForSonListIeUseAllowed where read := elementsHandled "Neighbour NR Cells for SON List" neighbourNrCellsForSonListIePlaces

/-! ## 9.3.1.295 Radio Resource Status NR-U -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev radioResourceStatusNrUIeComposition : Rule (ElementSent "Radio Resource Status NR-U") where
  sources := [⟨"38.473", "9.3.1.295"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn radioResourceStatusNrUIeTable x.ies = [] ∧ outsideIn radioResourceStatusNrUIeTable x.ies = [] ∧ invalidIn radioResourceStatusNrUIeTable x.ies = [] ∧ misassignedIn radioResourceStatusNrUIeTable x.criticality = []
  respected := radioResourceStatusNrUIeExample
  broken := { radioResourceStatusNrUIeExample with ies := radioResourceStatusNrUIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioResourceStatusNrUIeComposition.watch : Watch radioResourceStatusNrUIeComposition where read := elements "Radio Resource Status NR-U" radioResourceStatusNrUIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev radioResourceStatusNrUIeSaysWhatIsSo : Rule (ElementSent "Radio Resource Status NR-U") where
  sources := [⟨"38.473", "9.3.1.295"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said radioResourceStatusNrUIeMeanings ≠ []
  demands x := ∀ s ∈ x.said radioResourceStatusNrUIeMeanings, s.2 = s.1
  respected := radioResourceStatusNrUIeExample
  broken := { radioResourceStatusNrUIeExample with facts := [{ what := "this is how far the PRBs of each NR-U channel are used, for all the traffic", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioResourceStatusNrUIeSaysWhatIsSo.watch : Watch radioResourceStatusNrUIeSaysWhatIsSo where read := elements "Radio Resource Status NR-U" radioResourceStatusNrUIePlaces

/-! ## 9.3.1.367 Predicted CCO Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev predictedCcoAssistanceInformationIeComposition : Rule (ElementSent "Predicted CCO Assistance Information") where
  sources := [⟨"38.473", "9.3.1.367"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn predictedCcoAssistanceInformationIeTable x.ies = [] ∧ outsideIn predictedCcoAssistanceInformationIeTable x.ies = [] ∧ invalidIn predictedCcoAssistanceInformationIeTable x.ies = [] ∧ misassignedIn predictedCcoAssistanceInformationIeTable x.criticality = []
  respected := predictedCcoAssistanceInformationIeExample
  broken := { predictedCcoAssistanceInformationIeExample with ies := predictedCcoAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predictedCcoAssistanceInformationIeComposition.watch : Watch predictedCcoAssistanceInformationIeComposition where read := elements "Predicted CCO Assistance Information" predictedCcoAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev predictedCcoAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "Predicted CCO Assistance Information") where
  sources := [⟨"38.473", "9.3.1.367"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said predictedCcoAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said predictedCcoAssistanceInformationIeMeanings, s.2 = s.1
  respected := predictedCcoAssistanceInformationIeExample
  broken := { predictedCcoAssistanceInformationIeExample with facts := [{ what := "it assists by prediction the CCO actions to come, against predicted CCO issues", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predictedCcoAssistanceInformationIeSaysWhatIsSo.watch : Watch predictedCcoAssistanceInformationIeSaysWhatIsSo where read := elements "Predicted CCO Assistance Information" predictedCcoAssistanceInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev predictedCcoAssistanceInformationIeUse : Rule (ElementHandled "Predicted CCO Assistance Information") where
  sources := [⟨"38.473", "9.3.1.367"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due predictedCcoAssistanceInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due predictedCcoAssistanceInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := predictedCcoAssistanceInformationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Time for Predicted CCO Issue"] } }
  broken := { receiver := "gNB-DU", ies := predictedCcoAssistanceInformationIeExample.ies, deed := { what := "uses the IE", ie := ["Time for Predicted CCO Issue"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predictedCcoAssistanceInformationIeUse.watch : Watch predictedCcoAssistanceInformationIeUse where read := elementsHandled "Predicted CCO Assistance Information" predictedCcoAssistanceInformationIePlaces

/-! ## 9.3.1.368 Future Coverage Modification Notification -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev futureCoverageModificationNotificationIeComposition : Rule (ElementSent "Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.368"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn futureCoverageModificationNotificationIeTable x.ies = [] ∧ outsideIn futureCoverageModificationNotificationIeTable x.ies = [] ∧ invalidIn futureCoverageModificationNotificationIeTable x.ies = [] ∧ misassignedIn futureCoverageModificationNotificationIeTable x.criticality = []
  respected := futureCoverageModificationNotificationIeExample
  broken := { futureCoverageModificationNotificationIeExample with ies := futureCoverageModificationNotificationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def futureCoverageModificationNotificationIeComposition.watch : Watch futureCoverageModificationNotificationIeComposition where read := elements "Future Coverage Modification Notification" futureCoverageModificationNotificationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev futureCoverageModificationNotificationIeSaysWhatIsSo : Rule (ElementSent "Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.368"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said futureCoverageModificationNotificationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said futureCoverageModificationNotificationIeMeanings, s.2 = s.1
  respected := futureCoverageModificationNotificationIeExample
  broken := { futureCoverageModificationNotificationIeExample with facts := [{ what := "a gNB-DU chose these coverage configurations to come for these cells and SS/PBCH blocks", yes := false, ie := ["Future Coverage Modification Notification List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def futureCoverageModificationNotificationIeSaysWhatIsSo.watch : Watch futureCoverageModificationNotificationIeSaysWhatIsSo where read := elements "Future Coverage Modification Notification" futureCoverageModificationNotificationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev futureCoverageModificationNotificationIeUse : Rule (ElementHandled "Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.368"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due futureCoverageModificationNotificationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due futureCoverageModificationNotificationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := futureCoverageModificationNotificationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Future Coverage Modification Notification List", "Time for Future Coverage Modification"], place := [1] } }
  broken := { receiver := "gNB-CU", ies := futureCoverageModificationNotificationIeExample.ies, deed := { what := "uses the IE", ie := ["Future Coverage Modification Notification List", "Time for Future Coverage Modification"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def futureCoverageModificationNotificationIeUse.watch : Watch futureCoverageModificationNotificationIeUse where read := elementsHandled "Future Coverage Modification Notification" futureCoverageModificationNotificationIePlaces

/-! ## 9.3.1.369 Neighbour Future Coverage Modification Notification -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27, 38.473/28 in problems.json. -/
abbrev neighbourFutureCoverageModificationNotificationIeComposition : Rule (ElementSent "Neighbour Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.369"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn neighbourFutureCoverageModificationNotificationIeTable x.ies = [] ∧ outsideIn neighbourFutureCoverageModificationNotificationIeTable x.ies = [] ∧ invalidIn neighbourFutureCoverageModificationNotificationIeTable x.ies = [] ∧ misassignedIn neighbourFutureCoverageModificationNotificationIeTable x.criticality = []
  respected := neighbourFutureCoverageModificationNotificationIeExample
  broken := { neighbourFutureCoverageModificationNotificationIeExample with ies := neighbourFutureCoverageModificationNotificationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourFutureCoverageModificationNotificationIeComposition.watch : Watch neighbourFutureCoverageModificationNotificationIeComposition where read := elements "Neighbour Future Coverage Modification Notification" neighbourFutureCoverageModificationNotificationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev neighbourFutureCoverageModificationNotificationIeIesInTheirCase : Rule (ElementSent "Neighbour Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.369"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ neighbourFutureCoverageModificationNotificationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld neighbourFutureCoverageModificationNotificationIeConditions = [] ∧ x.uncalled neighbourFutureCoverageModificationNotificationIeConditions = []
  respected := neighbourFutureCoverageModificationNotificationIeExample
  broken := { neighbourFutureCoverageModificationNotificationIeExample with ies := [list "Neighbour Future Coverage Modification Notification List" [[num "NR CGI" 7, num "Neighbour Future Cell Coverage State" 1]], word "Future Coverage Modification Cause" "coverage"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourFutureCoverageModificationNotificationIeIesInTheirCase.watch : Watch neighbourFutureCoverageModificationNotificationIeIesInTheirCase where read := elements "Neighbour Future Coverage Modification Notification" neighbourFutureCoverageModificationNotificationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev neighbourFutureCoverageModificationNotificationIeSaysWhatIsSo : Rule (ElementSent "Neighbour Future Coverage Modification Notification") where
  sources := [⟨"38.473", "9.3.1.369"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said neighbourFutureCoverageModificationNotificationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said neighbourFutureCoverageModificationNotificationIeMeanings, s.2 = s.1
  respected := neighbourFutureCoverageModificationNotificationIeExample
  broken := { neighbourFutureCoverageModificationNotificationIeExample with facts := [{ what := "one or more neighbour nodes chose these coverage configurations to come for these cells and SS/PBCH blocks", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neighbourFutureCoverageModificationNotificationIeSaysWhatIsSo.watch : Watch neighbourFutureCoverageModificationNotificationIeSaysWhatIsSo where read := elements "Neighbour Future Coverage Modification Notification" neighbourFutureCoverageModificationNotificationIePlaces

end FiveG.F1ap
