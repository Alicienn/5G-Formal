import FiveG.F1ap.RelayCellsTables

/-! F1AP, the cells of IAB: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.107 gNB-DU Cell Resource Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/28 in problems.json. -/
abbrev gnbDuCellResourceConfigurationIeComposition : Rule (ElementSent "gNB-DU Cell Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.107"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn gnbDuCellResourceConfigurationIeTable x.ies = [] ∧ outsideIn gnbDuCellResourceConfigurationIeTable x.ies = [] ∧ invalidIn gnbDuCellResourceConfigurationIeTable x.ies = [] ∧ misassignedIn gnbDuCellResourceConfigurationIeTable x.criticality = []
  respected := gnbDuCellResourceConfigurationIeExample
  broken := { gnbDuCellResourceConfigurationIeExample with ies := gnbDuCellResourceConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuCellResourceConfigurationIeComposition.watch : Watch gnbDuCellResourceConfigurationIeComposition where read := elements "gNB-DU Cell Resource Configuration" gnbDuCellResourceConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuCellResourceConfigurationIeSaysWhatIsSo : Rule (ElementSent "gNB-DU Cell Resource Configuration") where
  sources := [⟨"38.473", "9.3.1.107"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuCellResourceConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuCellResourceConfigurationIeMeanings, s.2 = s.1
  respected := gnbDuCellResourceConfigurationIeExample
  broken := { gnbDuCellResourceConfigurationIeExample with facts := [{ what := "these are the TDD or FDD resource parameters of the cells activated at the gNB-DU, as TS 38.213 11.1.1 has them", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuCellResourceConfigurationIeSaysWhatIsSo.watch : Watch gnbDuCellResourceConfigurationIeSaysWhatIsSo where read := elements "gNB-DU Cell Resource Configuration" gnbDuCellResourceConfigurationIePlaces

/-! ## 9.3.1.108 Multiplexing Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev multiplexingInfoIeComposition : Rule (ElementSent "Multiplexing Info") where
  sources := [⟨"38.473", "9.3.1.108"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn multiplexingInfoIeTable x.ies = [] ∧ outsideIn multiplexingInfoIeTable x.ies = [] ∧ invalidIn multiplexingInfoIeTable x.ies = [] ∧ misassignedIn multiplexingInfoIeTable x.criticality = []
  respected := multiplexingInfoIeExample
  broken := { multiplexingInfoIeExample with ies := multiplexingInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexingInfoIeComposition.watch : Watch multiplexingInfoIeComposition where read := elements "Multiplexing Info" multiplexingInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev multiplexingInfoIeSaysWhatIsSo : Rule (ElementSent "Multiplexing Info") where
  sources := [⟨"38.473", "9.3.1.108"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said multiplexingInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said multiplexingInfoIeMeanings, s.2 = s.1
  respected := multiplexingInfoIeExample
  broken := { multiplexingInfoIeExample with facts := [{ what := "it is about what can be multiplexed between the cell of the gNB-DU and the cells configured on the IAB-MT beside it", yes := false, ie := ["IAB-MT Cell List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexingInfoIeSaysWhatIsSo.watch : Watch multiplexingInfoIeSaysWhatIsSo where read := elements "Multiplexing Info" multiplexingInfoIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev multiplexingInfoIeUse : Rule (ElementHandled "Multiplexing Info") where
  sources := [⟨"38.473", "9.3.1.108"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due multiplexingInfoIeDuties ≠ []
  demands x := ∀ yes ∈ x.due multiplexingInfoIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := multiplexingInfoIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], place := [1] } }
  broken := { receiver := "gNB-DU", ies := multiplexingInfoIeExample.ies, deed := { what := "uses the IE", ie := ["IAB-MT Cell List", "DU_RX/MT_RX"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexingInfoIeUse.watch : Watch multiplexingInfoIeUse where read := elementsHandled "Multiplexing Info" multiplexingInfoIePlaces

/-! ## 9.3.1.109 IAB STC Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/29 in problems.json. -/
abbrev iabStcInfoIeComposition : Rule (ElementSent "IAB STC Info") where
  sources := [⟨"38.473", "9.3.1.109"⟩, ⟨"38.473", "9.4.7"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn iabStcInfoIeTable x.ies = [] ∧ outsideIn iabStcInfoIeTable x.ies = [] ∧ invalidIn iabStcInfoIeTable x.ies = [] ∧ misassignedIn iabStcInfoIeTable x.criticality = []
  respected := iabStcInfoIeExample
  broken := { iabStcInfoIeExample with ies := iabStcInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabStcInfoIeComposition.watch : Watch iabStcInfoIeComposition where read := elements "IAB STC Info" iabStcInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabStcInfoIeSaysWhatIsSo : Rule (ElementSent "IAB STC Info") where
  sources := [⟨"38.473", "9.3.1.109"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said iabStcInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabStcInfoIeMeanings, s.2 = s.1
  respected := iabStcInfoIeExample
  broken := { iabStcInfoIeExample with facts := [{ what := "this is how a cell of an IAB-DU or of an IAB-donor-DU sends its SSBs; neighbour IAB-MTs find and measure it by this", yes := false, ie := ["IAB STC-Info List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabStcInfoIeSaysWhatIsSo.watch : Watch iabStcInfoIeSaysWhatIsSo where read := elements "IAB STC Info" iabStcInfoIePlaces

/-! ## 9.3.1.230 RB Set Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rbSetConfigurationIeComposition : Rule (ElementSent "RB Set Configuration") where
  sources := [⟨"38.473", "9.3.1.230"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rbSetConfigurationIeTable x.ies = [] ∧ outsideIn rbSetConfigurationIeTable x.ies = [] ∧ invalidIn rbSetConfigurationIeTable x.ies = [] ∧ misassignedIn rbSetConfigurationIeTable x.criticality = []
  respected := rbSetConfigurationIeExample
  broken := { rbSetConfigurationIeExample with ies := rbSetConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rbSetConfigurationIeComposition.watch : Watch rbSetConfigurationIeComposition where read := elements "RB Set Configuration" rbSetConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rbSetConfigurationIeSaysWhatIsSo : Rule (ElementSent "RB Set Configuration") where
  sources := [⟨"38.473", "9.3.1.230"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rbSetConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rbSetConfigurationIeMeanings, s.2 = s.1
  respected := rbSetConfigurationIeExample
  broken := { rbSetConfigurationIeExample with facts := [{ what := "this is the configuration of the RB sets", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rbSetConfigurationIeSaysWhatIsSo.watch : Watch rbSetConfigurationIeSaysWhatIsSo where read := elements "RB Set Configuration" rbSetConfigurationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev rbSetConfigurationIeUse : Rule (ElementHandled "RB Set Configuration") where
  sources := [⟨"38.473", "9.3.1.230"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due rbSetConfigurationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due rbSetConfigurationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := rbSetConfigurationIeExample.ies, deed := { what := "applies the IE though the gNB-DU is not an IAB-DU", yes := false } }
  broken := { receiver := "gNB-DU", ies := rbSetConfigurationIeExample.ies, deed := { what := "applies the IE though the gNB-DU is not an IAB-DU" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rbSetConfigurationIeUse.watch : Watch rbSetConfigurationIeUse where read := elementsHandled "RB Set Configuration" rbSetConfigurationIePlaces

/-! ## 9.3.1.279 IAB-DU Cell Resource Configuration-Mode-Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabDuCellResourceConfigurationModeInfoIeComposition : Rule (ElementSent "IAB-DU Cell Resource Configuration-Mode-Info") where
  sources := [⟨"38.473", "9.3.1.279"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn iabDuCellResourceConfigurationModeInfoIeTable x.ies = [] ∧ outsideIn iabDuCellResourceConfigurationModeInfoIeTable x.ies = [] ∧ invalidIn iabDuCellResourceConfigurationModeInfoIeTable x.ies = [] ∧ misassignedIn iabDuCellResourceConfigurationModeInfoIeTable x.criticality = []
  respected := iabDuCellResourceConfigurationModeInfoIeExample
  broken := { iabDuCellResourceConfigurationModeInfoIeExample with ies := iabDuCellResourceConfigurationModeInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabDuCellResourceConfigurationModeInfoIeComposition.watch : Watch iabDuCellResourceConfigurationModeInfoIeComposition where read := elements "IAB-DU Cell Resource Configuration-Mode-Info" iabDuCellResourceConfigurationModeInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabDuCellResourceConfigurationModeInfoIeSaysWhatIsSo : Rule (ElementSent "IAB-DU Cell Resource Configuration-Mode-Info") where
  sources := [⟨"38.473", "9.3.1.279"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabDuCellResourceConfigurationModeInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabDuCellResourceConfigurationModeInfoIeMeanings, s.2 = s.1
  respected := iabDuCellResourceConfigurationModeInfoIeExample
  broken := { iabDuCellResourceConfigurationModeInfoIeExample with facts := [{ what := "it is about the resources of the cell of the IAB-DU, for FDD or for TDD", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabDuCellResourceConfigurationModeInfoIeSaysWhatIsSo.watch : Watch iabDuCellResourceConfigurationModeInfoIeSaysWhatIsSo where read := elements "IAB-DU Cell Resource Configuration-Mode-Info" iabDuCellResourceConfigurationModeInfoIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev iabDuCellResourceConfigurationModeInfoIeUse : Rule (ElementHandled "IAB-DU Cell Resource Configuration-Mode-Info") where
  sources := [⟨"38.473", "9.3.1.279"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due iabDuCellResourceConfigurationModeInfoIeDuties ≠ []
  demands x := ∀ yes ∈ x.due iabDuCellResourceConfigurationModeInfoIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := iabDuCellResourceConfigurationModeInfoIeExample.ies, deed := { what := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false, ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-UL"] } }
  broken := { receiver := "gNB-DU", ies := iabDuCellResourceConfigurationModeInfoIeExample.ies, deed := { what := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", ie := ["FDD", "FDD Info", "gNB-DU Cell Resource Configuration-FDD-UL"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabDuCellResourceConfigurationModeInfoIeUse.watch : Watch iabDuCellResourceConfigurationModeInfoIeUse where read := elementsHandled "IAB-DU Cell Resource Configuration-Mode-Info" iabDuCellResourceConfigurationModeInfoIePlaces

end FiveG.F1ap
