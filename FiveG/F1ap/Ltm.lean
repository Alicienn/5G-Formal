import FiveG.F1ap.LtmTables

/-! F1AP, LTM and what it measures: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.291 LTM Cells To Be Released List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/28 in problems.json. -/
abbrev ltmCellsToBeReleasedListIeComposition : Rule (ElementSent "LTM Cells To Be Released List") where
  sources := [⟨"38.473", "9.3.1.291"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn ltmCellsToBeReleasedListIeTable x.ies = [] ∧ outsideIn ltmCellsToBeReleasedListIeTable x.ies = [] ∧ invalidIn ltmCellsToBeReleasedListIeTable x.ies = [] ∧ misassignedIn ltmCellsToBeReleasedListIeTable x.criticality = []
  respected := ltmCellsToBeReleasedListIeExample
  broken := { ltmCellsToBeReleasedListIeExample with ies := ltmCellsToBeReleasedListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCellsToBeReleasedListIeComposition.watch : Watch ltmCellsToBeReleasedListIeComposition where read := elements "LTM Cells To Be Released List" ltmCellsToBeReleasedListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ltmCellsToBeReleasedListIeSaysWhatIsSo : Rule (ElementSent "LTM Cells To Be Released List") where
  sources := [⟨"38.473", "9.3.1.291"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said ltmCellsToBeReleasedListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmCellsToBeReleasedListIeMeanings, s.2 = s.1
  respected := ltmCellsToBeReleasedListIeExample
  broken := { ltmCellsToBeReleasedListIeExample with facts := [{ what := "these LTM cells are to be released", yes := false, ie := ["LTM Cells To Be Released Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCellsToBeReleasedListIeSaysWhatIsSo.watch : Watch ltmCellsToBeReleasedListIeSaysWhatIsSo where read := elements "LTM Cells To Be Released List" ltmCellsToBeReleasedListIePlaces

/-! ## 9.3.1.292 Reference Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev referenceConfigurationIeComposition : Rule (ElementSent "Reference Configuration") where
  sources := [⟨"38.473", "9.3.1.292"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn referenceConfigurationIeTable x.ies = [] ∧ outsideIn referenceConfigurationIeTable x.ies = [] ∧ invalidIn referenceConfigurationIeTable x.ies = [] ∧ misassignedIn referenceConfigurationIeTable x.criticality = []
  respected := referenceConfigurationIeExample
  broken := { referenceConfigurationIeExample with ies := referenceConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceConfigurationIeComposition.watch : Watch referenceConfigurationIeComposition where read := elements "Reference Configuration" referenceConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev referenceConfigurationIeContentAsSaid : Rule (ElementSent "Reference Configuration") where
  sources := [⟨"38.473", "9.3.1.292"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ referenceConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled referenceConfigurationIeContents = []
  respected := referenceConfigurationIeExample
  broken := { referenceConfigurationIeExample with ies := [group "Reference Configuration Information" [group "LTM Reference Configuration" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceConfigurationIeContentAsSaid.watch : Watch referenceConfigurationIeContentAsSaid where read := elements "Reference Configuration" referenceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev referenceConfigurationIeSaysWhatIsSo : Rule (ElementSent "Reference Configuration") where
  sources := [⟨"38.473", "9.3.1.292"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said referenceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said referenceConfigurationIeMeanings, s.2 = s.1
  respected := referenceConfigurationIeExample
  broken := { referenceConfigurationIeExample with facts := [{ what := "it is for the preparation of LTM: the lower layer reference configuration is asked for, or it is the one that was made", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceConfigurationIeSaysWhatIsSo.watch : Watch referenceConfigurationIeSaysWhatIsSo where read := elements "Reference Configuration" referenceConfigurationIePlaces

/-! ## 9.3.1.294 LTM Configuration ID Mapping List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ltmConfigurationIdMappingListIeComposition : Rule (ElementSent "LTM Configuration ID Mapping List") where
  sources := [⟨"38.473", "9.3.1.294"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ltmConfigurationIdMappingListIeTable x.ies = [] ∧ outsideIn ltmConfigurationIdMappingListIeTable x.ies = [] ∧ invalidIn ltmConfigurationIdMappingListIeTable x.ies = [] ∧ misassignedIn ltmConfigurationIdMappingListIeTable x.criticality = []
  respected := ltmConfigurationIdMappingListIeExample
  broken := { ltmConfigurationIdMappingListIeExample with ies := ltmConfigurationIdMappingListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationIdMappingListIeComposition.watch : Watch ltmConfigurationIdMappingListIeComposition where read := elements "LTM Configuration ID Mapping List" ltmConfigurationIdMappingListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ltmConfigurationIdMappingListIeSaysWhatIsSo : Rule (ElementSent "LTM Configuration ID Mapping List") where
  sources := [⟨"38.473", "9.3.1.294"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ltmConfigurationIdMappingListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmConfigurationIdMappingListIeMeanings, s.2 = s.1
  respected := ltmConfigurationIdMappingListIeExample
  broken := { ltmConfigurationIdMappingListIeExample with facts := [{ what := "these are the LTM cells, each with its configuration ID", yes := false, ie := ["Configuration ID Mapping Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationIdMappingListIeSaysWhatIsSo.watch : Watch ltmConfigurationIdMappingListIeSaysWhatIsSo where read := elements "LTM Configuration ID Mapping List" ltmConfigurationIdMappingListIePlaces

/-! ## 9.3.1.328 Early UL Sync Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev earlyUlSyncConfigurationIeComposition : Rule (ElementSent "Early UL Sync Configuration") where
  sources := [⟨"38.473", "9.3.1.328"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn earlyUlSyncConfigurationIeTable x.ies = [] ∧ outsideIn earlyUlSyncConfigurationIeTable x.ies = [] ∧ invalidIn earlyUlSyncConfigurationIeTable x.ies = [] ∧ misassignedIn earlyUlSyncConfigurationIeTable x.criticality = []
  respected := earlyUlSyncConfigurationIeExample
  broken := { earlyUlSyncConfigurationIeExample with ies := earlyUlSyncConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyUlSyncConfigurationIeComposition.watch : Watch earlyUlSyncConfigurationIeComposition where read := elements "Early UL Sync Configuration" earlyUlSyncConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev earlyUlSyncConfigurationIeContentAsSaid : Rule (ElementSent "Early UL Sync Configuration") where
  sources := [⟨"38.473", "9.3.1.328"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ earlyUlSyncConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled earlyUlSyncConfigurationIeContents = []
  respected := earlyUlSyncConfigurationIeExample
  broken := { earlyUlSyncConfigurationIeExample with ies := [group "RACH Configuration" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyUlSyncConfigurationIeContentAsSaid.watch : Watch earlyUlSyncConfigurationIeContentAsSaid where read := elements "Early UL Sync Configuration" earlyUlSyncConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev earlyUlSyncConfigurationIeSaysWhatIsSo : Rule (ElementSent "Early UL Sync Configuration") where
  sources := [⟨"38.473", "9.3.1.328"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said earlyUlSyncConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said earlyUlSyncConfigurationIeMeanings, s.2 = s.1
  respected := earlyUlSyncConfigurationIeExample
  broken := { earlyUlSyncConfigurationIeExample with facts := [{ what := "these are the configurations of the early UL synchronisation for the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyUlSyncConfigurationIeSaysWhatIsSo.watch : Watch earlyUlSyncConfigurationIeSaysWhatIsSo where read := elements "Early UL Sync Configuration" earlyUlSyncConfigurationIePlaces

/-! ## 9.3.1.329 Preamble Index List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev preambleIndexListIeComposition : Rule (ElementSent "Preamble Index List") where
  sources := [⟨"38.473", "9.3.1.329"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn preambleIndexListIeTable x.ies = [] ∧ outsideIn preambleIndexListIeTable x.ies = [] ∧ invalidIn preambleIndexListIeTable x.ies = [] ∧ misassignedIn preambleIndexListIeTable x.criticality = []
  respected := preambleIndexListIeExample
  broken := { preambleIndexListIeExample with ies := preambleIndexListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preambleIndexListIeComposition.watch : Watch preambleIndexListIeComposition where read := elements "Preamble Index List" preambleIndexListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev preambleIndexListIeSaysWhatIsSo : Rule (ElementSent "Preamble Index List") where
  sources := [⟨"38.473", "9.3.1.329"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said preambleIndexListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said preambleIndexListIeMeanings, s.2 = s.1
  respected := preambleIndexListIeExample
  broken := { preambleIndexListIeExample with facts := [{ what := "these preamble indexes are to be used for the UE", yes := false, ie := ["Preamble Index Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preambleIndexListIeSaysWhatIsSo.watch : Watch preambleIndexListIeSaysWhatIsSo where read := elements "Preamble Index List" preambleIndexListIePlaces

/-! ## 9.3.1.330 CSI Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev csiResourceConfigurationIeComposition : Rule (ElementSent "CSI Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.330"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn csiResourceConfigurationIeTable x.ies = [] ∧ outsideIn csiResourceConfigurationIeTable x.ies = [] ∧ invalidIn csiResourceConfigurationIeTable x.ies = [] ∧ misassignedIn csiResourceConfigurationIeTable x.criticality = []
  respected := csiResourceConfigurationIeExample
  broken := { csiResourceConfigurationIeExample with ies := csiResourceConfigurationIeExample.ies ++ csiResourceConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiResourceConfigurationIeComposition.watch : Watch csiResourceConfigurationIeComposition where read := elements "CSI Resource Configuration" csiResourceConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev csiResourceConfigurationIeContentAsSaid : Rule (ElementSent "CSI Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.330"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ csiResourceConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled csiResourceConfigurationIeContents = []
  respected := csiResourceConfigurationIeExample
  broken := { csiResourceConfigurationIeExample with ies := [group "CSI Resource Configuration To AddMod List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiResourceConfigurationIeContentAsSaid.watch : Watch csiResourceConfigurationIeContentAsSaid where read := elements "CSI Resource Configuration" csiResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev csiResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "CSI Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.330"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said csiResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said csiResourceConfigurationIeMeanings, s.2 = s.1
  respected := csiResourceConfigurationIeExample
  broken := { csiResourceConfigurationIeExample with facts := [{ what := "this is the CSI resource configuration for LTM", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiResourceConfigurationIeSaysWhatIsSo.watch : Watch csiResourceConfigurationIeSaysWhatIsSo where read := elements "CSI Resource Configuration" csiResourceConfigurationIePlaces

/-! ## 9.3.1.346 LTM Reset Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ltmResetInformationIeComposition : Rule (ElementSent "LTM Reset Information") where
  sources := [⟨"38.473", "9.3.1.346"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ltmResetInformationIeTable x.ies = [] ∧ outsideIn ltmResetInformationIeTable x.ies = [] ∧ invalidIn ltmResetInformationIeTable x.ies = [] ∧ misassignedIn ltmResetInformationIeTable x.criticality = []
  respected := ltmResetInformationIeExample
  broken := { ltmResetInformationIeExample with ies := ltmResetInformationIeExample.ies ++ ltmResetInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResetInformationIeComposition.watch : Watch ltmResetInformationIeComposition where read := elements "LTM Reset Information" ltmResetInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev ltmResetInformationIeContentAsSaid : Rule (ElementSent "LTM Reset Information") where
  sources := [⟨"38.473", "9.3.1.346"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ltmResetInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled ltmResetInformationIeContents = []
  respected := ltmResetInformationIeExample
  broken := { ltmResetInformationIeExample with ies := [group "Serving Cell L2 Reset Configuration" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResetInformationIeContentAsSaid.watch : Watch ltmResetInformationIeContentAsSaid where read := elements "LTM Reset Information" ltmResetInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ltmResetInformationIeSaysWhatIsSo : Rule (ElementSent "LTM Reset Information") where
  sources := [⟨"38.473", "9.3.1.346"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ltmResetInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmResetInformationIeMeanings, s.2 = s.1
  respected := ltmResetInformationIeExample
  broken := { ltmResetInformationIeExample with facts := [{ what := "this is the configuration of the L2 reset for the serving cell and the LTM candidate cells", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResetInformationIeSaysWhatIsSo.watch : Watch ltmResetInformationIeSaysWhatIsSo where read := elements "LTM Reset Information" ltmResetInformationIePlaces

/-! ## 9.3.1.348 Candidate Cell with Beam Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev candidateCellWithBeamInformationIeComposition : Rule (ElementSent "Candidate Cell with Beam Information") where
  sources := [⟨"38.473", "9.3.1.348"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn candidateCellWithBeamInformationIeTable x.ies = [] ∧ outsideIn candidateCellWithBeamInformationIeTable x.ies = [] ∧ invalidIn candidateCellWithBeamInformationIeTable x.ies = [] ∧ misassignedIn candidateCellWithBeamInformationIeTable x.criticality = []
  respected := candidateCellWithBeamInformationIeExample
  broken := { candidateCellWithBeamInformationIeExample with ies := candidateCellWithBeamInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateCellWithBeamInformationIeComposition.watch : Watch candidateCellWithBeamInformationIeComposition where read := elements "Candidate Cell with Beam Information" candidateCellWithBeamInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev candidateCellWithBeamInformationIeSaysWhatIsSo : Rule (ElementSent "Candidate Cell with Beam Information") where
  sources := [⟨"38.473", "9.3.1.348"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said candidateCellWithBeamInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said candidateCellWithBeamInformationIeMeanings, s.2 = s.1
  respected := candidateCellWithBeamInformationIeExample
  broken := { candidateCellWithBeamInformationIeExample with facts := [{ what := "it is a candidate cell with the SSB index that goes with it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateCellWithBeamInformationIeSaysWhatIsSo.watch : Watch candidateCellWithBeamInformationIeSaysWhatIsSo where read := elements "Candidate Cell with Beam Information" candidateCellWithBeamInformationIePlaces

/-! ## 9.3.1.349 Candidate Cell with Beam Information List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev candidateCellWithBeamInformationListIeComposition : Rule (ElementSent "Candidate Cell with Beam Information List") where
  sources := [⟨"38.473", "9.3.1.349"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn candidateCellWithBeamInformationListIeTable x.ies = [] ∧ outsideIn candidateCellWithBeamInformationListIeTable x.ies = [] ∧ invalidIn candidateCellWithBeamInformationListIeTable x.ies = [] ∧ misassignedIn candidateCellWithBeamInformationListIeTable x.criticality = []
  respected := candidateCellWithBeamInformationListIeExample
  broken := { candidateCellWithBeamInformationListIeExample with ies := candidateCellWithBeamInformationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateCellWithBeamInformationListIeComposition.watch : Watch candidateCellWithBeamInformationListIeComposition where read := elements "Candidate Cell with Beam Information List" candidateCellWithBeamInformationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev candidateCellWithBeamInformationListIeSaysWhatIsSo : Rule (ElementSent "Candidate Cell with Beam Information List") where
  sources := [⟨"38.473", "9.3.1.349"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said candidateCellWithBeamInformationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said candidateCellWithBeamInformationListIeMeanings, s.2 = s.1
  respected := candidateCellWithBeamInformationListIeExample
  broken := { candidateCellWithBeamInformationListIeExample with facts := [{ what := "these are candidate cells with the SSB indexes that go with them", yes := false, ie := ["Candidate Cell with Beam Information Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateCellWithBeamInformationListIeSaysWhatIsSo.watch : Watch candidateCellWithBeamInformationListIeSaysWhatIsSo where read := elements "Candidate Cell with Beam Information List" candidateCellWithBeamInformationListIePlaces

/-! ## 9.3.1.350 Measurement Quantities -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev measurementQuantitiesIeComposition : Rule (ElementSent "Measurement Quantities") where
  sources := [⟨"38.473", "9.3.1.350"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn measurementQuantitiesIeTable x.ies = [] ∧ outsideIn measurementQuantitiesIeTable x.ies = [] ∧ invalidIn measurementQuantitiesIeTable x.ies = [] ∧ misassignedIn measurementQuantitiesIeTable x.criticality = []
  respected := measurementQuantitiesIeExample
  broken := { measurementQuantitiesIeExample with ies := measurementQuantitiesIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementQuantitiesIeComposition.watch : Watch measurementQuantitiesIeComposition where read := elements "Measurement Quantities" measurementQuantitiesIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev measurementQuantitiesIeSaysWhatIsSo : Rule (ElementSent "Measurement Quantities") where
  sources := [⟨"38.473", "9.3.1.350"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said measurementQuantitiesIeMeanings ≠ []
  demands x := ∀ s ∈ x.said measurementQuantitiesIeMeanings, s.2 = s.1
  respected := measurementQuantitiesIeExample
  broken := { measurementQuantitiesIeExample with facts := [{ what := "it has the value of RSRP-Range of TS 38.331", yes := false, ie := ["RSRP"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementQuantitiesIeSaysWhatIsSo.watch : Watch measurementQuantitiesIeSaysWhatIsSo where read := elements "Measurement Quantities" measurementQuantitiesIePlaces

/-! ## 9.3.1.356 NZP CSI-RS Resources Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nzpCsiRsResourcesConfigurationIeComposition : Rule (ElementSent "NZP CSI-RS Resources Configuration") where
  sources := [⟨"38.473", "9.3.1.356"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nzpCsiRsResourcesConfigurationIeTable x.ies = [] ∧ outsideIn nzpCsiRsResourcesConfigurationIeTable x.ies = [] ∧ invalidIn nzpCsiRsResourcesConfigurationIeTable x.ies = [] ∧ misassignedIn nzpCsiRsResourcesConfigurationIeTable x.criticality = []
  respected := nzpCsiRsResourcesConfigurationIeExample
  broken := { nzpCsiRsResourcesConfigurationIeExample with ies := nzpCsiRsResourcesConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourcesConfigurationIeComposition.watch : Watch nzpCsiRsResourcesConfigurationIeComposition where read := elements "NZP CSI-RS Resources Configuration" nzpCsiRsResourcesConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev nzpCsiRsResourcesConfigurationIeContentAsSaid : Rule (ElementSent "NZP CSI-RS Resources Configuration") where
  sources := [⟨"38.473", "9.3.1.356"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ nzpCsiRsResourcesConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled nzpCsiRsResourcesConfigurationIeContents = []
  respected := nzpCsiRsResourcesConfigurationIeExample
  broken := { nzpCsiRsResourcesConfigurationIeExample with ies := [group "NZP-CSI-RS-ResourceSet" [group "something else" []], list "NZP-CSI-RS-Resource List" [[raw "NZP-CSI-RS-Resource" [1]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourcesConfigurationIeContentAsSaid.watch : Watch nzpCsiRsResourcesConfigurationIeContentAsSaid where read := elements "NZP CSI-RS Resources Configuration" nzpCsiRsResourcesConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nzpCsiRsResourcesConfigurationIeSaysWhatIsSo : Rule (ElementSent "NZP CSI-RS Resources Configuration") where
  sources := [⟨"38.473", "9.3.1.356"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nzpCsiRsResourcesConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nzpCsiRsResourcesConfigurationIeMeanings, s.2 = s.1
  respected := nzpCsiRsResourcesConfigurationIeExample
  broken := { nzpCsiRsResourcesConfigurationIeExample with facts := [{ what := "this is the configuration of the NZP CSI-RS resources of an NR cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourcesConfigurationIeSaysWhatIsSo.watch : Watch nzpCsiRsResourcesConfigurationIeSaysWhatIsSo where read := elements "NZP CSI-RS Resources Configuration" nzpCsiRsResourcesConfigurationIePlaces

/-! ## 9.3.1.357 SRS Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceConfigurationIeComposition : Rule (ElementSent "SRS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.357"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srsResourceConfigurationIeTable x.ies = [] ∧ outsideIn srsResourceConfigurationIeTable x.ies = [] ∧ invalidIn srsResourceConfigurationIeTable x.ies = [] ∧ misassignedIn srsResourceConfigurationIeTable x.criticality = []
  respected := srsResourceConfigurationIeExample
  broken := { srsResourceConfigurationIeExample with ies := srsResourceConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceConfigurationIeComposition.watch : Watch srsResourceConfigurationIeComposition where read := elements "SRS Resource Configuration" srsResourceConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev srsResourceConfigurationIeContentAsSaid : Rule (ElementSent "SRS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.357"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ srsResourceConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled srsResourceConfigurationIeContents = []
  respected := srsResourceConfigurationIeExample
  broken := { srsResourceConfigurationIeExample with ies := [list "SRS Resource Configuration List" [[group "SRS Resource" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceConfigurationIeContentAsSaid.watch : Watch srsResourceConfigurationIeContentAsSaid where read := elements "SRS Resource Configuration" srsResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "SRS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.357"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srsResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceConfigurationIeMeanings, s.2 = s.1
  respected := srsResourceConfigurationIeExample
  broken := { srsResourceConfigurationIeExample with facts := [{ what := "these are SRS resources of UEs in the present cell", yes := false, ie := ["SRS Resource Configuration List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceConfigurationIeSaysWhatIsSo.watch : Watch srsResourceConfigurationIeSaysWhatIsSo where read := elements "SRS Resource Configuration" srsResourceConfigurationIePlaces

/-! ## 9.3.1.358 Last visited LTM Cells -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lastVisitedLtmCellsIeComposition : Rule (ElementSent "Last visited LTM Cells") where
  sources := [⟨"38.473", "9.3.1.358"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lastVisitedLtmCellsIeTable x.ies = [] ∧ outsideIn lastVisitedLtmCellsIeTable x.ies = [] ∧ invalidIn lastVisitedLtmCellsIeTable x.ies = [] ∧ misassignedIn lastVisitedLtmCellsIeTable x.criticality = []
  respected := lastVisitedLtmCellsIeExample
  broken := { lastVisitedLtmCellsIeExample with ies := lastVisitedLtmCellsIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastVisitedLtmCellsIeComposition.watch : Watch lastVisitedLtmCellsIeComposition where read := elements "Last visited LTM Cells" lastVisitedLtmCellsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lastVisitedLtmCellsIeSaysWhatIsSo : Rule (ElementSent "Last visited LTM Cells") where
  sources := [⟨"38.473", "9.3.1.358"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lastVisitedLtmCellsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lastVisitedLtmCellsIeMeanings, s.2 = s.1
  respected := lastVisitedLtmCellsIeExample
  broken := { lastVisitedLtmCellsIeExample with facts := [{ what := "these are the last LTM cell switches in a row: each time a cell that served the UE began an LTM cell switch", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastVisitedLtmCellsIeSaysWhatIsSo.watch : Watch lastVisitedLtmCellsIeSaysWhatIsSo where read := elements "Last visited LTM Cells" lastVisitedLtmCellsIePlaces

/-! ## 9.3.1.359 LTM Security Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ltmSecurityInformationIeComposition : Rule (ElementSent "LTM Security Information") where
  sources := [⟨"38.473", "9.3.1.359"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ltmSecurityInformationIeTable x.ies = [] ∧ outsideIn ltmSecurityInformationIeTable x.ies = [] ∧ invalidIn ltmSecurityInformationIeTable x.ies = [] ∧ misassignedIn ltmSecurityInformationIeTable x.criticality = []
  respected := ltmSecurityInformationIeExample
  broken := { ltmSecurityInformationIeExample with ies := ltmSecurityInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSecurityInformationIeComposition.watch : Watch ltmSecurityInformationIeComposition where read := elements "LTM Security Information" ltmSecurityInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev ltmSecurityInformationIeContentAsSaid : Rule (ElementSent "LTM Security Information") where
  sources := [⟨"38.473", "9.3.1.359"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ltmSecurityInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled ltmSecurityInformationIeContents = []
  respected := ltmSecurityInformationIeExample
  broken := { ltmSecurityInformationIeExample with ies := [num "Next Hop Chaining Count" 1, group "Serving Cell No Security Change ID" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSecurityInformationIeContentAsSaid.watch : Watch ltmSecurityInformationIeContentAsSaid where read := elements "LTM Security Information" ltmSecurityInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ltmSecurityInformationIeSaysWhatIsSo : Rule (ElementSent "LTM Security Information") where
  sources := [⟨"38.473", "9.3.1.359"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ltmSecurityInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmSecurityInformationIeMeanings, s.2 = s.1
  respected := ltmSecurityInformationIeExample
  broken := { ltmSecurityInformationIeExample with facts := [{ what := "it helps the UE to make the keys of the AS security during an LTM cell switch to one of the candidate cells", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSecurityInformationIeSaysWhatIsSo.watch : Watch ltmSecurityInformationIeSaysWhatIsSo where read := elements "LTM Security Information" ltmSecurityInformationIePlaces

/-! ## 9.3.1.360 CSI-RS Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev csiRsResourceConfigurationIeComposition : Rule (ElementSent "CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.360"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn csiRsResourceConfigurationIeTable x.ies = [] ∧ outsideIn csiRsResourceConfigurationIeTable x.ies = [] ∧ invalidIn csiRsResourceConfigurationIeTable x.ies = [] ∧ misassignedIn csiRsResourceConfigurationIeTable x.criticality = []
  respected := csiRsResourceConfigurationIeExample
  broken := { csiRsResourceConfigurationIeExample with ies := csiRsResourceConfigurationIeExample.ies ++ csiRsResourceConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsResourceConfigurationIeComposition.watch : Watch csiRsResourceConfigurationIeComposition where read := elements "CSI-RS Resource Configuration" csiRsResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev csiRsResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.360"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said csiRsResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said csiRsResourceConfigurationIeMeanings, s.2 = s.1
  respected := csiRsResourceConfigurationIeExample
  broken := { csiRsResourceConfigurationIeExample with facts := [{ what := "this is the CSI-RS resource configuration for LTM", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsResourceConfigurationIeSaysWhatIsSo.watch : Watch csiRsResourceConfigurationIeSaysWhatIsSo where read := elements "CSI-RS Resource Configuration" csiRsResourceConfigurationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev csiRsResourceConfigurationIeUse : Rule (ElementHandled "CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.360"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due csiRsResourceConfigurationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due csiRsResourceConfigurationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := csiRsResourceConfigurationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["CSI-RS Resource Configuration To Release List"] } }
  broken := { receiver := "gNB-CU", ies := csiRsResourceConfigurationIeExample.ies, deed := { what := "uses the IE", ie := ["CSI-RS Resource Configuration To Release List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsResourceConfigurationIeUse.watch : Watch csiRsResourceConfigurationIeUse where read := elementsHandled "CSI-RS Resource Configuration" csiRsResourceConfigurationIePlaces

/-! ## 9.3.1.361 Request for L1 Execution Condition -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev requestForL1ExecutionConditionIeComposition : Rule (ElementSent "Request for L1 Execution Condition") where
  sources := [⟨"38.473", "9.3.1.361"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn requestForL1ExecutionConditionIeTable x.ies = [] ∧ outsideIn requestForL1ExecutionConditionIeTable x.ies = [] ∧ invalidIn requestForL1ExecutionConditionIeTable x.ies = [] ∧ misassignedIn requestForL1ExecutionConditionIeTable x.criticality = []
  respected := requestForL1ExecutionConditionIeExample
  broken := { requestForL1ExecutionConditionIeExample with ies := requestForL1ExecutionConditionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestForL1ExecutionConditionIeComposition.watch : Watch requestForL1ExecutionConditionIeComposition where read := elements "Request for L1 Execution Condition" requestForL1ExecutionConditionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev requestForL1ExecutionConditionIeSaysWhatIsSo : Rule (ElementSent "Request for L1 Execution Condition") where
  sources := [⟨"38.473", "9.3.1.361"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said requestForL1ExecutionConditionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said requestForL1ExecutionConditionIeMeanings, s.2 = s.1
  respected := requestForL1ExecutionConditionIeExample
  broken := { requestForL1ExecutionConditionIeExample with facts := [{ what := "the L1 execution conditions of conditional LTM are asked for, for these LTM candidate cells", yes := false, ie := ["Request for L1 Execution Condition Candidate Cell List Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestForL1ExecutionConditionIeSaysWhatIsSo.watch : Watch requestForL1ExecutionConditionIeSaysWhatIsSo where read := elements "Request for L1 Execution Condition" requestForL1ExecutionConditionIePlaces

/-! ## 9.3.1.362 L1 Execution Condition List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev l1ExecutionConditionListIeComposition : Rule (ElementSent "L1 Execution Condition List") where
  sources := [⟨"38.473", "9.3.1.362"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn l1ExecutionConditionListIeTable x.ies = [] ∧ outsideIn l1ExecutionConditionListIeTable x.ies = [] ∧ invalidIn l1ExecutionConditionListIeTable x.ies = [] ∧ misassignedIn l1ExecutionConditionListIeTable x.criticality = []
  respected := l1ExecutionConditionListIeExample
  broken := { l1ExecutionConditionListIeExample with ies := l1ExecutionConditionListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ExecutionConditionListIeComposition.watch : Watch l1ExecutionConditionListIeComposition where read := elements "L1 Execution Condition List" l1ExecutionConditionListIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev l1ExecutionConditionListIeContentAsSaid : Rule (ElementSent "L1 Execution Condition List") where
  sources := [⟨"38.473", "9.3.1.362"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ l1ExecutionConditionListIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled l1ExecutionConditionListIeContents = []
  respected := l1ExecutionConditionListIeExample
  broken := { l1ExecutionConditionListIeExample with ies := [list "L1 Execution Condition Item IEs" [[num "LTM Cell ID" 7, group "Execution Condition" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ExecutionConditionListIeContentAsSaid.watch : Watch l1ExecutionConditionListIeContentAsSaid where read := elements "L1 Execution Condition List" l1ExecutionConditionListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev l1ExecutionConditionListIeSaysWhatIsSo : Rule (ElementSent "L1 Execution Condition List") where
  sources := [⟨"38.473", "9.3.1.362"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said l1ExecutionConditionListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said l1ExecutionConditionListIeMeanings, s.2 = s.1
  respected := l1ExecutionConditionListIeExample
  broken := { l1ExecutionConditionListIeExample with facts := [{ what := "the UE is to use these L1 execution conditions of conditional LTM", yes := false, ie := ["L1 Execution Condition Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ExecutionConditionListIeSaysWhatIsSo.watch : Watch l1ExecutionConditionListIeSaysWhatIsSo where read := elements "L1 Execution Condition List" l1ExecutionConditionListIePlaces

/-! ## 9.3.1.363 LTM Residual TA Information List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ltmResidualTaInformationListIeComposition : Rule (ElementSent "LTM Residual TA Information List") where
  sources := [⟨"38.473", "9.3.1.363"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn ltmResidualTaInformationListIeTable x.ies = [] ∧ outsideIn ltmResidualTaInformationListIeTable x.ies = [] ∧ invalidIn ltmResidualTaInformationListIeTable x.ies = [] ∧ misassignedIn ltmResidualTaInformationListIeTable x.criticality = []
  respected := ltmResidualTaInformationListIeExample
  broken := { ltmResidualTaInformationListIeExample with ies := ltmResidualTaInformationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResidualTaInformationListIeComposition.watch : Watch ltmResidualTaInformationListIeComposition where read := elements "LTM Residual TA Information List" ltmResidualTaInformationListIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev ltmResidualTaInformationListIeContentAsSaid : Rule (ElementSent "LTM Residual TA Information List") where
  sources := [⟨"38.473", "9.3.1.363"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ ltmResidualTaInformationListIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled ltmResidualTaInformationListIeContents = []
  respected := ltmResidualTaInformationListIeExample
  broken := { ltmResidualTaInformationListIeExample with ies := [list "TAT Information Item" [[num "TA Value" 1, num "TAT Remaining Time" 1, group "TAG ID Pointer" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResidualTaInformationListIeContentAsSaid.watch : Watch ltmResidualTaInformationListIeContentAsSaid where read := elements "LTM Residual TA Information List" ltmResidualTaInformationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ltmResidualTaInformationListIeSaysWhatIsSo : Rule (ElementSent "LTM Residual TA Information List") where
  sources := [⟨"38.473", "9.3.1.363"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said ltmResidualTaInformationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ltmResidualTaInformationListIeMeanings, s.2 = s.1
  respected := ltmResidualTaInformationListIeExample
  broken := { ltmResidualTaInformationListIeExample with facts := [{ what := "it is about the residual TA for LTM", yes := false, ie := ["TAT Information Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmResidualTaInformationListIeSaysWhatIsSo.watch : Watch ltmResidualTaInformationListIeSaysWhatIsSo where read := elements "LTM Residual TA Information List" ltmResidualTaInformationListIePlaces

/-! ## 9.3.1.373 NZP CSI-RS Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nzpCsiRsResourceConfigurationIeComposition : Rule (ElementSent "NZP CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.373"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn nzpCsiRsResourceConfigurationIeTable x.ies = [] ∧ outsideIn nzpCsiRsResourceConfigurationIeTable x.ies = [] ∧ invalidIn nzpCsiRsResourceConfigurationIeTable x.ies = [] ∧ misassignedIn nzpCsiRsResourceConfigurationIeTable x.criticality = []
  respected := nzpCsiRsResourceConfigurationIeExample
  broken := { nzpCsiRsResourceConfigurationIeExample with ies := nzpCsiRsResourceConfigurationIeExample.ies ++ nzpCsiRsResourceConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceConfigurationIeComposition.watch : Watch nzpCsiRsResourceConfigurationIeComposition where read := elements "NZP CSI-RS Resource Configuration" nzpCsiRsResourceConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev nzpCsiRsResourceConfigurationIeContentAsSaid : Rule (ElementSent "NZP CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.373"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ nzpCsiRsResourceConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled nzpCsiRsResourceConfigurationIeContents = []
  respected := nzpCsiRsResourceConfigurationIeExample
  broken := { nzpCsiRsResourceConfigurationIeExample with ies := [group "CSI-RS Resource to AddMod List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceConfigurationIeContentAsSaid.watch : Watch nzpCsiRsResourceConfigurationIeContentAsSaid where read := elements "NZP CSI-RS Resource Configuration" nzpCsiRsResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nzpCsiRsResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "NZP CSI-RS Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.373"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said nzpCsiRsResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nzpCsiRsResourceConfigurationIeMeanings, s.2 = s.1
  respected := nzpCsiRsResourceConfigurationIeExample
  broken := { nzpCsiRsResourceConfigurationIeExample with facts := [{ what := "this is the CSI-RS resource configuration for LTM", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceConfigurationIeSaysWhatIsSo.watch : Watch nzpCsiRsResourceConfigurationIeSaysWhatIsSo where read := elements "NZP CSI-RS Resource Configuration" nzpCsiRsResourceConfigurationIePlaces

/-! ## 9.3.1.374 NZP CSI-RS Resource Set Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nzpCsiRsResourceSetConfigurationIeComposition : Rule (ElementSent "NZP CSI-RS Resource Set Configuration") where
  sources := [⟨"38.473", "9.3.1.374"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn nzpCsiRsResourceSetConfigurationIeTable x.ies = [] ∧ outsideIn nzpCsiRsResourceSetConfigurationIeTable x.ies = [] ∧ invalidIn nzpCsiRsResourceSetConfigurationIeTable x.ies = [] ∧ misassignedIn nzpCsiRsResourceSetConfigurationIeTable x.criticality = []
  respected := nzpCsiRsResourceSetConfigurationIeExample
  broken := { nzpCsiRsResourceSetConfigurationIeExample with ies := nzpCsiRsResourceSetConfigurationIeExample.ies ++ nzpCsiRsResourceSetConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceSetConfigurationIeComposition.watch : Watch nzpCsiRsResourceSetConfigurationIeComposition where read := elements "NZP CSI-RS Resource Set Configuration" nzpCsiRsResourceSetConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev nzpCsiRsResourceSetConfigurationIeContentAsSaid : Rule (ElementSent "NZP CSI-RS Resource Set Configuration") where
  sources := [⟨"38.473", "9.3.1.374"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ nzpCsiRsResourceSetConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled nzpCsiRsResourceSetConfigurationIeContents = []
  respected := nzpCsiRsResourceSetConfigurationIeExample
  broken := { nzpCsiRsResourceSetConfigurationIeExample with ies := [group "CSI-RS Resource Set to AddMod List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceSetConfigurationIeContentAsSaid.watch : Watch nzpCsiRsResourceSetConfigurationIeContentAsSaid where read := elements "NZP CSI-RS Resource Set Configuration" nzpCsiRsResourceSetConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nzpCsiRsResourceSetConfigurationIeSaysWhatIsSo : Rule (ElementSent "NZP CSI-RS Resource Set Configuration") where
  sources := [⟨"38.473", "9.3.1.374"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said nzpCsiRsResourceSetConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nzpCsiRsResourceSetConfigurationIeMeanings, s.2 = s.1
  respected := nzpCsiRsResourceSetConfigurationIeExample
  broken := { nzpCsiRsResourceSetConfigurationIeExample with facts := [{ what := "this is the CSI-RS resource set configuration for LTM", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nzpCsiRsResourceSetConfigurationIeSaysWhatIsSo.watch : Watch nzpCsiRsResourceSetConfigurationIeSaysWhatIsSo where read := elements "NZP CSI-RS Resource Set Configuration" nzpCsiRsResourceSetConfigurationIePlaces

/-! ## 9.3.1.375 CSI-IM Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev csiImResourceConfigurationIeComposition : Rule (ElementSent "CSI-IM Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.375"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn csiImResourceConfigurationIeTable x.ies = [] ∧ outsideIn csiImResourceConfigurationIeTable x.ies = [] ∧ invalidIn csiImResourceConfigurationIeTable x.ies = [] ∧ misassignedIn csiImResourceConfigurationIeTable x.criticality = []
  respected := csiImResourceConfigurationIeExample
  broken := { csiImResourceConfigurationIeExample with ies := csiImResourceConfigurationIeExample.ies ++ csiImResourceConfigurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiImResourceConfigurationIeComposition.watch : Watch csiImResourceConfigurationIeComposition where read := elements "CSI-IM Resource Configuration" csiImResourceConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev csiImResourceConfigurationIeContentAsSaid : Rule (ElementSent "CSI-IM Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.375"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ csiImResourceConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled csiImResourceConfigurationIeContents = []
  respected := csiImResourceConfigurationIeExample
  broken := { csiImResourceConfigurationIeExample with ies := [group "CSI-IM Resource to AddMod List" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiImResourceConfigurationIeContentAsSaid.watch : Watch csiImResourceConfigurationIeContentAsSaid where read := elements "CSI-IM Resource Configuration" csiImResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev csiImResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "CSI-IM Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.375"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said csiImResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said csiImResourceConfigurationIeMeanings, s.2 = s.1
  respected := csiImResourceConfigurationIeExample
  broken := { csiImResourceConfigurationIeExample with facts := [{ what := "this is the CSI-IM resource configuration for LTM", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiImResourceConfigurationIeSaysWhatIsSo.watch : Watch csiImResourceConfigurationIeSaysWhatIsSo where read := elements "CSI-IM Resource Configuration" csiImResourceConfigurationIePlaces

/-! ## 9.3.1.377 Early Sync Information Release -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev earlySyncInformationReleaseIeComposition : Rule (ElementSent "Early Sync Information Release") where
  sources := [⟨"38.473", "9.3.1.377"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn earlySyncInformationReleaseIeTable x.ies = [] ∧ outsideIn earlySyncInformationReleaseIeTable x.ies = [] ∧ invalidIn earlySyncInformationReleaseIeTable x.ies = [] ∧ misassignedIn earlySyncInformationReleaseIeTable x.criticality = []
  respected := earlySyncInformationReleaseIeExample
  broken := { earlySyncInformationReleaseIeExample with ies := earlySyncInformationReleaseIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlySyncInformationReleaseIeComposition.watch : Watch earlySyncInformationReleaseIeComposition where read := elements "Early Sync Information Release" earlySyncInformationReleaseIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev earlySyncInformationReleaseIeSaysWhatIsSo : Rule (ElementSent "Early Sync Information Release") where
  sources := [⟨"38.473", "9.3.1.377"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said earlySyncInformationReleaseIeMeanings ≠ []
  demands x := ∀ s ∈ x.said earlySyncInformationReleaseIeMeanings, s.2 = s.1
  respected := earlySyncInformationReleaseIeExample
  broken := { earlySyncInformationReleaseIeExample with facts := [{ what := "the early synchronisation resources of these candidate gNB-DUs are to be released", yes := false, ie := ["Candidate gNB-DUs To Be Released List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlySyncInformationReleaseIeSaysWhatIsSo.watch : Watch earlySyncInformationReleaseIeSaysWhatIsSo where read := elements "Early Sync Information Release" earlySyncInformationReleaseIePlaces

end FiveG.F1ap
