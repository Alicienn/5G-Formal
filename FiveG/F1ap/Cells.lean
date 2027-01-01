import FiveG.F1ap.CellsTables

/-! F1AP, served cells, their carriers and their slices: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.10 Served Cell Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev servedCellInformationIeComposition : Rule (ElementSent "Served Cell Information") where
  sources := [⟨"38.473", "9.3.1.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn servedCellInformationIeTable x.ies = [] ∧ outsideIn servedCellInformationIeTable x.ies = [] ∧ invalidIn servedCellInformationIeTable x.ies = [] ∧ misassignedIn servedCellInformationIeTable x.criticality = []
  respected := servedCellInformationIeExample
  broken := { servedCellInformationIeExample with ies := servedCellInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedCellInformationIeComposition.watch : Watch servedCellInformationIeComposition where read := elements "Served Cell Information" servedCellInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev servedCellInformationIeIesInTheirCase : Rule (ElementSent "Served Cell Information") where
  sources := [⟨"38.473", "9.3.1.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ servedCellInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld servedCellInformationIeConditions = [] ∧ x.uncalled servedCellInformationIeConditions = []
  respected := servedCellInformationIeExample
  broken := { servedCellInformationIeExample with ies := [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1]], facts := [{ what := "there are more than 6 Served PLMNs to signal" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedCellInformationIeIesInTheirCase.watch : Watch servedCellInformationIeIesInTheirCase where read := elements "Served Cell Information" servedCellInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev servedCellInformationIeContentAsSaid : Rule (ElementSent "Served Cell Information") where
  sources := [⟨"38.473", "9.3.1.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ servedCellInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled servedCellInformationIeContents = []
  respected := servedCellInformationIeExample
  broken := { servedCellInformationIeExample with ies := [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], group "Measurement Timing Configuration" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedCellInformationIeContentAsSaid.watch : Watch servedCellInformationIeContentAsSaid where read := elements "Served Cell Information" servedCellInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev servedCellInformationIeSaysWhatIsSo : Rule (ElementSent "Served Cell Information") where
  sources := [⟨"38.473", "9.3.1.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said servedCellInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said servedCellInformationIeMeanings, s.2 = s.1
  respected := servedCellInformationIeExample
  broken := { servedCellInformationIeExample with facts := [{ what := "it is about the configuration of a cell of the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedCellInformationIeSaysWhatIsSo.watch : Watch servedCellInformationIeSaysWhatIsSo where read := elements "Served Cell Information" servedCellInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev servedCellInformationIeUse : Rule (ElementHandled "Served Cell Information") where
  sources := [⟨"38.473", "9.3.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due servedCellInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due servedCellInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := servedCellInformationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["TDD", "TDD Info", "Transmission Bandwidth"] } }
  broken := { receiver := "gNB-CU", ies := servedCellInformationIeExample.ies, deed := { what := "uses the IE", ie := ["TDD", "TDD Info", "Transmission Bandwidth"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedCellInformationIeUse.watch : Watch servedCellInformationIeUse where read := elementsHandled "Served Cell Information" servedCellInformationIePlaces

/-! ## 9.3.1.15 Transmission Bandwidth -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transmissionBandwidthIeComposition : Rule (ElementSent "Transmission Bandwidth") where
  sources := [⟨"38.473", "9.3.1.15"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn transmissionBandwidthIeTable x.ies = [] ∧ outsideIn transmissionBandwidthIeTable x.ies = [] ∧ invalidIn transmissionBandwidthIeTable x.ies = [] ∧ misassignedIn transmissionBandwidthIeTable x.criticality = []
  respected := transmissionBandwidthIeExample
  broken := { transmissionBandwidthIeExample with ies := transmissionBandwidthIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionBandwidthIeComposition.watch : Watch transmissionBandwidthIeComposition where read := elements "Transmission Bandwidth" transmissionBandwidthIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transmissionBandwidthIeSaysWhatIsSo : Rule (ElementSent "Transmission Bandwidth") where
  sources := [⟨"38.473", "9.3.1.15"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said transmissionBandwidthIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transmissionBandwidthIeMeanings, s.2 = s.1
  respected := transmissionBandwidthIeExample
  broken := { transmissionBandwidthIeExample with facts := [{ what := "this is the UL or the DL transmission bandwidth", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionBandwidthIeSaysWhatIsSo.watch : Watch transmissionBandwidthIeSaysWhatIsSo where read := elements "Transmission Bandwidth" transmissionBandwidthIePlaces

/-! ## 9.3.1.17 NR Frequency Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrFrequencyInfoIeComposition : Rule (ElementSent "NR Frequency Info") where
  sources := [⟨"38.473", "9.3.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nrFrequencyInfoIeTable x.ies = [] ∧ outsideIn nrFrequencyInfoIeTable x.ies = [] ∧ invalidIn nrFrequencyInfoIeTable x.ies = [] ∧ misassignedIn nrFrequencyInfoIeTable x.criticality = []
  respected := nrFrequencyInfoIeExample
  broken := { nrFrequencyInfoIeExample with ies := nrFrequencyInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrFrequencyInfoIeComposition.watch : Watch nrFrequencyInfoIeComposition where read := elements "NR Frequency Info" nrFrequencyInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrFrequencyInfoIeSaysWhatIsSo : Rule (ElementSent "NR Frequency Info") where
  sources := [⟨"38.473", "9.3.1.17"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrFrequencyInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrFrequencyInfoIeMeanings, s.2 = s.1
  respected := nrFrequencyInfoIeExample
  broken := { nrFrequencyInfoIeExample with facts := [{ what := "this is the carrier frequency of the cell, for UL or DL in FDD, for both in TDD, or for an SUL carrier", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrFrequencyInfoIeSaysWhatIsSo.watch : Watch nrFrequencyInfoIeSaysWhatIsSo where read := elements "NR Frequency Info" nrFrequencyInfoIePlaces

/-! ## 9.3.1.28 SUL Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sulInformationIeComposition : Rule (ElementSent "SUL Information") where
  sources := [⟨"38.473", "9.3.1.28"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn sulInformationIeTable x.ies = [] ∧ outsideIn sulInformationIeTable x.ies = [] ∧ invalidIn sulInformationIeTable x.ies = [] ∧ misassignedIn sulInformationIeTable x.criticality = []
  respected := sulInformationIeExample
  broken := { sulInformationIeExample with ies := sulInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulInformationIeComposition.watch : Watch sulInformationIeComposition where read := elements "SUL Information" sulInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sulInformationIeSaysWhatIsSo : Rule (ElementSent "SUL Information") where
  sources := [⟨"38.473", "9.3.1.28"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said sulInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sulInformationIeMeanings, s.2 = s.1
  respected := sulInformationIeExample
  broken := { sulInformationIeExample with facts := [{ what := "it is about the SUL carrier", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulInformationIeSaysWhatIsSo.watch : Watch sulInformationIeSaysWhatIsSo where read := elements "SUL Information" sulInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev sulInformationIeUse : Rule (ElementHandled "SUL Information") where
  sources := [⟨"38.473", "9.3.1.28"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due sulInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due sulInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := sulInformationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["SUL Transmission Bandwidth"] } }
  broken := { receiver := "gNB-DU", ies := sulInformationIeExample.ies, deed := { what := "uses the IE", ie := ["SUL Transmission Bandwidth"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulInformationIeUse.watch : Watch sulInformationIeUse where read := elementsHandled "SUL Information" sulInformationIePlaces

/-! ## 9.3.1.33 Cell UL Configured -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellUlConfiguredIeComposition : Rule (ElementSent "Cell UL Configured") where
  sources := [⟨"38.473", "9.3.1.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cellUlConfiguredIeTable x.ies = [] ∧ outsideIn cellUlConfiguredIeTable x.ies = [] ∧ invalidIn cellUlConfiguredIeTable x.ies = [] ∧ misassignedIn cellUlConfiguredIeTable x.criticality = []
  respected := cellUlConfiguredIeExample
  broken := { cellUlConfiguredIeExample with ies := cellUlConfiguredIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellUlConfiguredIeComposition.watch : Watch cellUlConfiguredIeComposition where read := elements "Cell UL Configured" cellUlConfiguredIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellUlConfiguredIeSaysWhatIsSo : Rule (ElementSent "Cell UL Configured") where
  sources := [⟨"38.473", "9.3.1.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cellUlConfiguredIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellUlConfiguredIeMeanings, s.2 = s.1
  respected := cellUlConfiguredIeExample
  broken := { cellUlConfiguredIeExample with facts := [{ what := "this is the uplink that the gNB-CU asks the gNB-DU to configure for this UE in this cell: none, UL, SUL or both", yes := false, ie := ["Cell UL Configured"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellUlConfiguredIeSaysWhatIsSo.watch : Watch cellUlConfiguredIeSaysWhatIsSo where read := elements "Cell UL Configured" cellUlConfiguredIePlaces

/-! ## 9.3.1.37 Slice Support List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sliceSupportListIeComposition : Rule (ElementSent "Slice Support List") where
  sources := [⟨"38.473", "9.3.1.37"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sliceSupportListIeTable x.ies = [] ∧ outsideIn sliceSupportListIeTable x.ies = [] ∧ invalidIn sliceSupportListIeTable x.ies = [] ∧ misassignedIn sliceSupportListIeTable x.criticality = []
  respected := sliceSupportListIeExample
  broken := { sliceSupportListIeExample with ies := sliceSupportListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceSupportListIeComposition.watch : Watch sliceSupportListIeComposition where read := elements "Slice Support List" sliceSupportListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sliceSupportListIeSaysWhatIsSo : Rule (ElementSent "Slice Support List") where
  sources := [⟨"38.473", "9.3.1.37"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sliceSupportListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sliceSupportListIeMeanings, s.2 = s.1
  respected := sliceSupportListIeExample
  broken := { sliceSupportListIeExample with facts := [{ what := "these slices are supported", yes := false, ie := ["Slice Support Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceSupportListIeSaysWhatIsSo.watch : Watch sliceSupportListIeSaysWhatIsSo where read := elements "Slice Support List" sliceSupportListIePlaces

/-! ## 9.3.1.38 S-NSSAI -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sNssaiIeComposition : Rule (ElementSent "S-NSSAI") where
  sources := [⟨"38.473", "9.3.1.38"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn sNssaiIeTable x.ies = [] ∧ outsideIn sNssaiIeTable x.ies = [] ∧ invalidIn sNssaiIeTable x.ies = [] ∧ misassignedIn sNssaiIeTable x.criticality = []
  respected := sNssaiIeExample
  broken := { sNssaiIeExample with ies := sNssaiIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNssaiIeComposition.watch : Watch sNssaiIeComposition where read := elements "S-NSSAI" sNssaiIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sNssaiIeSaysWhatIsSo : Rule (ElementSent "S-NSSAI") where
  sources := [⟨"38.473", "9.3.1.38"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said sNssaiIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sNssaiIeMeanings, s.2 = s.1
  respected := sNssaiIeExample
  broken := { sNssaiIeExample with facts := [{ what := "this is an S-NSSAI of TS 23.003", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sNssaiIeSaysWhatIsSo.watch : Watch sNssaiIeSaysWhatIsSo where read := elements "S-NSSAI" sNssaiIePlaces

/-! ## 9.3.1.65 Available PLMN List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev availablePlmnListIeComposition : Rule (ElementSent "Available PLMN List") where
  sources := [⟨"38.473", "9.3.1.65"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn availablePlmnListIeTable x.ies = [] ∧ outsideIn availablePlmnListIeTable x.ies = [] ∧ invalidIn availablePlmnListIeTable x.ies = [] ∧ misassignedIn availablePlmnListIeTable x.criticality = []
  respected := availablePlmnListIeExample
  broken := { availablePlmnListIeExample with ies := availablePlmnListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availablePlmnListIeComposition.watch : Watch availablePlmnListIeComposition where read := elements "Available PLMN List" availablePlmnListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev availablePlmnListIeSaysWhatIsSo : Rule (ElementSent "Available PLMN List") where
  sources := [⟨"38.473", "9.3.1.65"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said availablePlmnListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said availablePlmnListIeMeanings, s.2 = s.1
  respected := availablePlmnListIeExample
  broken := { availablePlmnListIeExample with facts := [{ what := "these PLMNs are available", yes := false, ie := ["Available PLMN Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availablePlmnListIeSaysWhatIsSo.watch : Watch availablePlmnListIeSaysWhatIsSo where read := elements "Available PLMN List" availablePlmnListIePlaces

/-! ## 9.3.1.68 Service Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev serviceStatusIeComposition : Rule (ElementSent "Service Status") where
  sources := [⟨"38.473", "9.3.1.68"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn serviceStatusIeTable x.ies = [] ∧ outsideIn serviceStatusIeTable x.ies = [] ∧ invalidIn serviceStatusIeTable x.ies = [] ∧ misassignedIn serviceStatusIeTable x.criticality = []
  respected := serviceStatusIeExample
  broken := { serviceStatusIeExample with ies := serviceStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceStatusIeComposition.watch : Watch serviceStatusIeComposition where read := elements "Service Status" serviceStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev serviceStatusIeSaysWhatIsSo : Rule (ElementSent "Service Status") where
  sources := [⟨"38.473", "9.3.1.68"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said serviceStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said serviceStatusIeMeanings, s.2 = s.1
  respected := serviceStatusIeExample
  broken := { serviceStatusIeExample with facts := [{ what := "the gNB-DU tells the service status of a cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceStatusIeSaysWhatIsSo.watch : Watch serviceStatusIeSaysWhatIsSo where read := elements "Service Status" serviceStatusIePlaces

/-! ## 9.3.1.76 Extended Available PLMN List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedAvailablePlmnListIeComposition : Rule (ElementSent "Extended Available PLMN List") where
  sources := [⟨"38.473", "9.3.1.76"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn extendedAvailablePlmnListIeTable x.ies = [] ∧ outsideIn extendedAvailablePlmnListIeTable x.ies = [] ∧ invalidIn extendedAvailablePlmnListIeTable x.ies = [] ∧ misassignedIn extendedAvailablePlmnListIeTable x.criticality = []
  respected := extendedAvailablePlmnListIeExample
  broken := { extendedAvailablePlmnListIeExample with ies := extendedAvailablePlmnListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedAvailablePlmnListIeComposition.watch : Watch extendedAvailablePlmnListIeComposition where read := elements "Extended Available PLMN List" extendedAvailablePlmnListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedAvailablePlmnListIeSaysWhatIsSo : Rule (ElementSent "Extended Available PLMN List") where
  sources := [⟨"38.473", "9.3.1.76"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said extendedAvailablePlmnListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedAvailablePlmnListIeMeanings, s.2 = s.1
  respected := extendedAvailablePlmnListIeExample
  broken := { extendedAvailablePlmnListIeExample with facts := [{ what := "these PLMNs are available", yes := false, ie := ["Extended Available PLMN Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedAvailablePlmnListIeSaysWhatIsSo.watch : Watch extendedAvailablePlmnListIeSaysWhatIsSo where read := elements "Extended Available PLMN List" extendedAvailablePlmnListIePlaces

/-! ## 9.3.1.78 Cell Direction -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellDirectionIeComposition : Rule (ElementSent "Cell Direction") where
  sources := [⟨"38.473", "9.3.1.78"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn cellDirectionIeTable x.ies = [] ∧ outsideIn cellDirectionIeTable x.ies = [] ∧ invalidIn cellDirectionIeTable x.ies = [] ∧ misassignedIn cellDirectionIeTable x.criticality = []
  respected := cellDirectionIeExample
  broken := { cellDirectionIeExample with ies := cellDirectionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDirectionIeComposition.watch : Watch cellDirectionIeComposition where read := elements "Cell Direction" cellDirectionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellDirectionIeSaysWhatIsSo : Rule (ElementSent "Cell Direction") where
  sources := [⟨"38.473", "9.3.1.78"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellDirectionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellDirectionIeMeanings, s.2 = s.1
  respected := cellDirectionIeExample
  broken := { cellDirectionIeExample with facts := [{ what := "the cell is DL only", yes := false, ie := ["Cell Direction"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDirectionIeSaysWhatIsSo.watch : Watch cellDirectionIeSaysWhatIsSo where read := elements "Cell Direction" cellDirectionIePlaces

/-! ## 9.3.1.87 Cell Type -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellTypeIeComposition : Rule (ElementSent "Cell Type") where
  sources := [⟨"38.473", "9.3.1.87"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn cellTypeIeTable x.ies = [] ∧ outsideIn cellTypeIeTable x.ies = [] ∧ invalidIn cellTypeIeTable x.ies = [] ∧ misassignedIn cellTypeIeTable x.criticality = []
  respected := cellTypeIeExample
  broken := { cellTypeIeExample with ies := cellTypeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTypeIeComposition.watch : Watch cellTypeIeComposition where read := elements "Cell Type" cellTypeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellTypeIeSaysWhatIsSo : Rule (ElementSent "Cell Type") where
  sources := [⟨"38.473", "9.3.1.87"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellTypeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellTypeIeMeanings, s.2 = s.1
  respected := cellTypeIeExample
  broken := { cellTypeIeExample with facts := [{ what := "it tells how large the coverage area of the cell is", yes := false, ie := ["Cell Size"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTypeIeSaysWhatIsSo.watch : Watch cellTypeIeSaysWhatIsSo where read := elements "Cell Type" cellTypeIePlaces

/-! ## 9.3.1.89 Intended TDD DL-UL Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev intendedTddDlUlConfigurationIeComposition : Rule (ElementSent "Intended TDD DL-UL Configuration") where
  sources := [⟨"38.473", "9.3.1.89"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn intendedTddDlUlConfigurationIeTable x.ies = [] ∧ outsideIn intendedTddDlUlConfigurationIeTable x.ies = [] ∧ invalidIn intendedTddDlUlConfigurationIeTable x.ies = [] ∧ misassignedIn intendedTddDlUlConfigurationIeTable x.criticality = []
  respected := intendedTddDlUlConfigurationIeExample
  broken := { intendedTddDlUlConfigurationIeExample with ies := intendedTddDlUlConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intendedTddDlUlConfigurationIeComposition.watch : Watch intendedTddDlUlConfigurationIeComposition where read := elements "Intended TDD DL-UL Configuration" intendedTddDlUlConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev intendedTddDlUlConfigurationIeContentAsSaid : Rule (ElementSent "Intended TDD DL-UL Configuration") where
  sources := [⟨"38.473", "9.3.1.89"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ intendedTddDlUlConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled intendedTddDlUlConfigurationIeContents = []
  respected := intendedTddDlUlConfigurationIeExample
  broken := { intendedTddDlUlConfigurationIeExample with ies := [word "NR SCS" "scs15", word "NR Cyclic Prefix" "Extended", word "NR DL-UL Transmission Periodicity" "ms0p5", list "Slot Configuration List" [[num "Slot Index" 1, group "Both DL and UL" [num "Number of DL Symbols" 12, num "Number of UL Symbols" 1]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intendedTddDlUlConfigurationIeContentAsSaid.watch : Watch intendedTddDlUlConfigurationIeContentAsSaid where read := elements "Intended TDD DL-UL Configuration" intendedTddDlUlConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev intendedTddDlUlConfigurationIeSaysWhatIsSo : Rule (ElementSent "Intended TDD DL-UL Configuration") where
  sources := [⟨"38.473", "9.3.1.89"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said intendedTddDlUlConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said intendedTddDlUlConfigurationIeMeanings, s.2 = s.1
  respected := intendedTddDlUlConfigurationIeExample
  broken := { intendedTddDlUlConfigurationIeExample with facts := [{ what := "the gNB that receives it needs to take it into account, when it operates its own cells, to mitigate cross-link interference, to coordinate the power for NR-DC, or both", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intendedTddDlUlConfigurationIeSaysWhatIsSo.watch : Watch intendedTddDlUlConfigurationIeSaysWhatIsSo where read := elements "Intended TDD DL-UL Configuration" intendedTddDlUlConfigurationIePlaces

/-! ## 9.3.1.137 NR Carrier List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/30 in problems.json. -/
abbrev nrCarrierListIeComposition : Rule (ElementSent "NR Carrier List") where
  sources := [⟨"38.473", "9.3.1.137"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nrCarrierListIeTable x.ies = [] ∧ outsideIn nrCarrierListIeTable x.ies = [] ∧ invalidIn nrCarrierListIeTable x.ies = [] ∧ misassignedIn nrCarrierListIeTable x.criticality = []
  respected := nrCarrierListIeExample
  broken := { nrCarrierListIeExample with ies := nrCarrierListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrCarrierListIeComposition.watch : Watch nrCarrierListIeComposition where read := elements "NR Carrier List" nrCarrierListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrCarrierListIeSaysWhatIsSo : Rule (ElementSent "NR Carrier List") where
  sources := [⟨"38.473", "9.3.1.137"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrCarrierListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrCarrierListIeMeanings, s.2 = s.1
  respected := nrCarrierListIeExample
  broken := { nrCarrierListIeExample with facts := [{ what := "these are the carriers of the NR cell for its subcarrier spacings, for TDD, DL, UL or SUL", yes := false, ie := ["NR Carrier Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrCarrierListIeSaysWhatIsSo.watch : Watch nrCarrierListIeSaysWhatIsSo where read := elements "NR Carrier List" nrCarrierListIePlaces

/-! ## 9.3.1.138 SSB Positions In Burst -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ssbPositionsInBurstIeComposition : Rule (ElementSent "SSB Positions In Burst") where
  sources := [⟨"38.473", "9.3.1.138"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn ssbPositionsInBurstIeTable x.ies = [] ∧ outsideIn ssbPositionsInBurstIeTable x.ies = [] ∧ invalidIn ssbPositionsInBurstIeTable x.ies = [] ∧ misassignedIn ssbPositionsInBurstIeTable x.criticality = []
  respected := ssbPositionsInBurstIeExample
  broken := { ssbPositionsInBurstIeExample with ies := ssbPositionsInBurstIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbPositionsInBurstIeComposition.watch : Watch ssbPositionsInBurstIeComposition where read := elements "SSB Positions In Burst" ssbPositionsInBurstIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ssbPositionsInBurstIeSaysWhatIsSo : Rule (ElementSent "SSB Positions In Burst") where
  sources := [⟨"38.473", "9.3.1.138"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said ssbPositionsInBurstIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ssbPositionsInBurstIeMeanings, s.2 = s.1
  respected := ssbPositionsInBurstIeExample
  broken := { ssbPositionsInBurstIeExample with facts := [{ what := "it tells when in a half frame the SS/PBCH blocks are sent, as TS 38.213 4.1 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbPositionsInBurstIeSaysWhatIsSo.watch : Watch ssbPositionsInBurstIeSaysWhatIsSo where read := elements "SSB Positions In Burst" ssbPositionsInBurstIePlaces

/-! ## 9.3.1.139 NR PRACH Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPrachConfigurationIeComposition : Rule (ElementSent "NR PRACH Configuration") where
  sources := [⟨"38.473", "9.3.1.139"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nrPrachConfigurationIeTable x.ies = [] ∧ outsideIn nrPrachConfigurationIeTable x.ies = [] ∧ invalidIn nrPrachConfigurationIeTable x.ies = [] ∧ misassignedIn nrPrachConfigurationIeTable x.criticality = []
  respected := nrPrachConfigurationIeExample
  broken := { nrPrachConfigurationIeExample with ies := nrPrachConfigurationIeExample.ies ++ nrPrachConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationIeComposition.watch : Watch nrPrachConfigurationIeComposition where read := elements "NR PRACH Configuration" nrPrachConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPrachConfigurationIeSaysWhatIsSo : Rule (ElementSent "NR PRACH Configuration") where
  sources := [⟨"38.473", "9.3.1.139"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrPrachConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPrachConfigurationIeMeanings, s.2 = s.1
  respected := nrPrachConfigurationIeExample
  broken := { nrPrachConfigurationIeExample with facts := [{ what := "these are the PRACH resources of an NR cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationIeSaysWhatIsSo.watch : Watch nrPrachConfigurationIeSaysWhatIsSo where read := elements "NR PRACH Configuration" nrPrachConfigurationIePlaces

/-! ## 9.3.1.140 NR PRACH Configuration List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPrachConfigurationListIeComposition : Rule (ElementSent "NR PRACH Configuration List") where
  sources := [⟨"38.473", "9.3.1.140"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nrPrachConfigurationListIeTable x.ies = [] ∧ outsideIn nrPrachConfigurationListIeTable x.ies = [] ∧ invalidIn nrPrachConfigurationListIeTable x.ies = [] ∧ misassignedIn nrPrachConfigurationListIeTable x.criticality = []
  respected := nrPrachConfigurationListIeExample
  broken := { nrPrachConfigurationListIeExample with ies := nrPrachConfigurationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationListIeComposition.watch : Watch nrPrachConfigurationListIeComposition where read := elements "NR PRACH Configuration List" nrPrachConfigurationListIePlaces

/-- The IE is there when the clause calls for it; of the other cases the clause says nothing. -/
abbrev nrPrachConfigurationListIeIesWhenCalled : Rule (ElementSent "NR PRACH Configuration List") where
  sources := [⟨"38.473", "9.3.1.140"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ nrPrachConfigurationListIeCalled, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := x.withheld nrPrachConfigurationListIeCalled = []
  respected := nrPrachConfigurationListIeExample
  broken := { nrPrachConfigurationListIeExample with ies := [list "NR PRACH Configuration Item" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", num "Zero Correlation Zone Config" 1]]], facts := [{ what := "the PRACH resources are reserved for BFR or for an SI request with MSG1" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationListIeIesWhenCalled.watch : Watch nrPrachConfigurationListIeIesWhenCalled where read := elements "NR PRACH Configuration List" nrPrachConfigurationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPrachConfigurationListIeSaysWhatIsSo : Rule (ElementSent "NR PRACH Configuration List") where
  sources := [⟨"38.473", "9.3.1.140"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrPrachConfigurationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPrachConfigurationListIeMeanings, s.2 = s.1
  respected := nrPrachConfigurationListIeExample
  broken := { nrPrachConfigurationListIeExample with facts := [{ what := "these PRACH resources are used or reserved in the UL or the SUL carriers of the NR cell; without an item, all the NR PRACH configuration items of this UL or SUL are released", yes := false, ie := ["NR PRACH Configuration Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationListIeSaysWhatIsSo.watch : Watch nrPrachConfigurationListIeSaysWhatIsSo where read := elements "NR PRACH Configuration List" nrPrachConfigurationListIePlaces

/-- What the clause allows of the value is so. -/
abbrev nrPrachConfigurationListIeSaysWhatIsAllowed : Rule (ElementSent "NR PRACH Configuration List") where
  sources := [⟨"38.473", "9.3.1.140"⟩]
  strength := .may
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrPrachConfigurationListIeOptions ≠ []
  demands x := ∃ s ∈ x.said nrPrachConfigurationListIeOptions, s.2 = s.1
  respected := nrPrachConfigurationListIeExample
  broken := { nrPrachConfigurationListIeExample with facts := [{ what := "it is another subcarrier spacing than that of the PRACH", yes := false, ie := ["NR PRACH Configuration Item", "NR SCS"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPrachConfigurationListIeSaysWhatIsAllowed.watch : Watch nrPrachConfigurationListIeSaysWhatIsAllowed where read := elements "NR PRACH Configuration List" nrPrachConfigurationListIePlaces

/-! ## 9.3.1.165 Extended Slice Support List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedSliceSupportListIeComposition : Rule (ElementSent "Extended Slice Support List") where
  sources := [⟨"38.473", "9.3.1.165"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn extendedSliceSupportListIeTable x.ies = [] ∧ outsideIn extendedSliceSupportListIeTable x.ies = [] ∧ invalidIn extendedSliceSupportListIeTable x.ies = [] ∧ misassignedIn extendedSliceSupportListIeTable x.criticality = []
  respected := extendedSliceSupportListIeExample
  broken := { extendedSliceSupportListIeExample with ies := extendedSliceSupportListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedSliceSupportListIeComposition.watch : Watch extendedSliceSupportListIeComposition where read := elements "Extended Slice Support List" extendedSliceSupportListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedSliceSupportListIeSaysWhatIsSo : Rule (ElementSent "Extended Slice Support List") where
  sources := [⟨"38.473", "9.3.1.165"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said extendedSliceSupportListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedSliceSupportListIeMeanings, s.2 = s.1
  respected := extendedSliceSupportListIeExample
  broken := { extendedSliceSupportListIeExample with facts := [{ what := "these slices are supported", yes := false, ie := ["Slice Support Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedSliceSupportListIeSaysWhatIsSo.watch : Watch extendedSliceSupportListIeSaysWhatIsSo where read := elements "Extended Slice Support List" extendedSliceSupportListIePlaces

/-! ## 9.3.1.216 NR Mode Info Rel16 -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrModeInfoRel16IeComposition : Rule (ElementSent "NR Mode Info Rel16") where
  sources := [⟨"38.473", "9.3.1.216"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrModeInfoRel16IeTable x.ies = [] ∧ outsideIn nrModeInfoRel16IeTable x.ies = [] ∧ invalidIn nrModeInfoRel16IeTable x.ies = [] ∧ misassignedIn nrModeInfoRel16IeTable x.criticality = []
  respected := nrModeInfoRel16IeExample
  broken := { nrModeInfoRel16IeExample with ies := nrModeInfoRel16IeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrModeInfoRel16IeComposition.watch : Watch nrModeInfoRel16IeComposition where read := elements "NR Mode Info Rel16" nrModeInfoRel16IePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev nrModeInfoRel16IeContentAsSaid : Rule (ElementSent "NR Mode Info Rel16") where
  sources := [⟨"38.473", "9.3.1.216"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ nrModeInfoRel16IeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled nrModeInfoRel16IeContents = []
  respected := nrModeInfoRel16IeExample
  broken := { nrModeInfoRel16IeExample with ies := [group "TDD" [group "TDD Info Rel16" [group "TDD DL-UL Configuration Common NR" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrModeInfoRel16IeContentAsSaid.watch : Watch nrModeInfoRel16IeContentAsSaid where read := elements "NR Mode Info Rel16" nrModeInfoRel16IePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrModeInfoRel16IeSaysWhatIsSo : Rule (ElementSent "NR Mode Info Rel16") where
  sources := [⟨"38.473", "9.3.1.216"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrModeInfoRel16IeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrModeInfoRel16IeMeanings, s.2 = s.1
  respected := nrModeInfoRel16IeExample
  broken := { nrModeInfoRel16IeExample with facts := [{ what := "it is what is coded differently for FDD and for TDD about an NR cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrModeInfoRel16IeSaysWhatIsSo.watch : Watch nrModeInfoRel16IeSaysWhatIsSo where read := elements "NR Mode Info Rel16" nrModeInfoRel16IePlaces

/-! ## 9.3.1.217 Frequency Info Rel16 -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev frequencyInfoRel16IeComposition : Rule (ElementSent "Frequency Info Rel16") where
  sources := [⟨"38.473", "9.3.1.217"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn frequencyInfoRel16IeTable x.ies = [] ∧ outsideIn frequencyInfoRel16IeTable x.ies = [] ∧ invalidIn frequencyInfoRel16IeTable x.ies = [] ∧ misassignedIn frequencyInfoRel16IeTable x.criticality = []
  respected := frequencyInfoRel16IeExample
  broken := { frequencyInfoRel16IeExample with ies := frequencyInfoRel16IeExample.ies ++ frequencyInfoRel16IeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frequencyInfoRel16IeComposition.watch : Watch frequencyInfoRel16IeComposition where read := elements "Frequency Info Rel16" frequencyInfoRel16IePlaces

/-- What the element says is so for the sender of the message. -/
abbrev frequencyInfoRel16IeSaysWhatIsSo : Rule (ElementSent "Frequency Info Rel16") where
  sources := [⟨"38.473", "9.3.1.217"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said frequencyInfoRel16IeMeanings ≠ []
  demands x := ∀ s ∈ x.said frequencyInfoRel16IeMeanings, s.2 = s.1
  respected := frequencyInfoRel16IeExample
  broken := { frequencyInfoRel16IeExample with facts := [{ what := "it is what is coded apart for FDD NDL, FDD NUL, TDD NDL and NUL together, and SUL about an NR cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frequencyInfoRel16IeSaysWhatIsSo.watch : Watch frequencyInfoRel16IeSaysWhatIsSo where read := elements "Frequency Info Rel16" frequencyInfoRel16IePlaces

/-! ## 9.3.1.273 TAI NSAG Support List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev taiNsagSupportListIeComposition : Rule (ElementSent "TAI NSAG Support List") where
  sources := [⟨"38.473", "9.3.1.273"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn taiNsagSupportListIeTable x.ies = [] ∧ outsideIn taiNsagSupportListIeTable x.ies = [] ∧ invalidIn taiNsagSupportListIeTable x.ies = [] ∧ misassignedIn taiNsagSupportListIeTable x.criticality = []
  respected := taiNsagSupportListIeExample
  broken := { taiNsagSupportListIeExample with ies := taiNsagSupportListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiNsagSupportListIeComposition.watch : Watch taiNsagSupportListIeComposition where read := elements "TAI NSAG Support List" taiNsagSupportListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev taiNsagSupportListIeSaysWhatIsSo : Rule (ElementSent "TAI NSAG Support List") where
  sources := [⟨"38.473", "9.3.1.273"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said taiNsagSupportListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said taiNsagSupportListIeMeanings, s.2 = s.1
  respected := taiNsagSupportListIeExample
  broken := { taiNsagSupportListIeExample with facts := [{ what := "these NSAGs are configured at the gNB-DU, each with the S-NSSAIs that go with it, as TS 23.501 has it", yes := false, ie := ["NSAG Support Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiNsagSupportListIeSaysWhatIsSo.watch : Watch taiNsagSupportListIeSaysWhatIsSo where read := elements "TAI NSAG Support List" taiNsagSupportListIePlaces

/-! ## 9.3.1.326 SSBs within the cell to be Activated List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ssbsWithinTheCellToBeActivatedListIeComposition : Rule (ElementSent "SSBs within the cell to be Activated List") where
  sources := [⟨"38.473", "9.3.1.326"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ssbsWithinTheCellToBeActivatedListIeTable x.ies = [] ∧ outsideIn ssbsWithinTheCellToBeActivatedListIeTable x.ies = [] ∧ invalidIn ssbsWithinTheCellToBeActivatedListIeTable x.ies = [] ∧ misassignedIn ssbsWithinTheCellToBeActivatedListIeTable x.criticality = []
  respected := ssbsWithinTheCellToBeActivatedListIeExample
  broken := { ssbsWithinTheCellToBeActivatedListIeExample with ies := ssbsWithinTheCellToBeActivatedListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbsWithinTheCellToBeActivatedListIeComposition.watch : Watch ssbsWithinTheCellToBeActivatedListIeComposition where read := elements "SSBs within the cell to be Activated List" ssbsWithinTheCellToBeActivatedListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ssbsWithinTheCellToBeActivatedListIeSaysWhatIsSo : Rule (ElementSent "SSBs within the cell to be Activated List") where
  sources := [⟨"38.473", "9.3.1.326"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ssbsWithinTheCellToBeActivatedListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ssbsWithinTheCellToBeActivatedListIeMeanings, s.2 = s.1
  respected := ssbsWithinTheCellToBeActivatedListIeExample
  broken := { ssbsWithinTheCellToBeActivatedListIeExample with facts := [{ what := "these SSBs of the cell are asked to be activated", yes := false, ie := ["SSBs within the cell to be Activated List Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbsWithinTheCellToBeActivatedListIeSaysWhatIsSo.watch : Watch ssbsWithinTheCellToBeActivatedListIeSaysWhatIsSo where read := elements "SSBs within the cell to be Activated List" ssbsWithinTheCellToBeActivatedListIePlaces

end FiveG.F1ap
