import FiveG.F1ap.NpnTables

/-! F1AP, non-public networks, traces and MDT: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.88 Trace Activation -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev traceActivationIeComposition : Rule (ElementSent "Trace Activation") where
  sources := [⟨"38.473", "9.3.1.88"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn traceActivationIeTable x.ies = [] ∧ outsideIn traceActivationIeTable x.ies = [] ∧ invalidIn traceActivationIeTable x.ies = [] ∧ misassignedIn traceActivationIeTable x.criticality = []
  respected := traceActivationIeExample
  broken := { traceActivationIeExample with ies := traceActivationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceActivationIeComposition.watch : Watch traceActivationIeComposition where read := elements "Trace Activation" traceActivationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev traceActivationIeSaysWhatIsSo : Rule (ElementSent "Trace Activation") where
  sources := [⟨"38.473", "9.3.1.88"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said traceActivationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said traceActivationIeMeanings, s.2 = s.1
  respected := traceActivationIeExample
  broken := { traceActivationIeExample with facts := [{ what := "it is for the activation of a trace session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceActivationIeSaysWhatIsSo.watch : Watch traceActivationIeSaysWhatIsSo where read := elements "Trace Activation" traceActivationIePlaces

/-- What the receiver should do with the element, or should not do. -/
abbrev traceActivationIeUseAdvised : Rule (ElementHandled "Trace Activation") where
  sources := [⟨"38.473", "9.3.1.88"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.due traceActivationIeAdvice ≠ []
  demands x := ∀ yes ∈ x.due traceActivationIeAdvice, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := traceActivationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Trace Collection Entity IP Address"] } }
  broken := { receiver := "gNB-DU", ies := traceActivationIeExample.ies, deed := { what := "uses the IE", ie := ["Trace Collection Entity IP Address"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceActivationIeUseAdvised.watch : Watch traceActivationIeUseAdvised where read := elementsHandled "Trace Activation" traceActivationIePlaces

/-! ## 9.3.1.150 MDT Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mdtConfigurationIeComposition : Rule (ElementSent "MDT Configuration") where
  sources := [⟨"38.473", "9.3.1.150"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mdtConfigurationIeTable x.ies = [] ∧ outsideIn mdtConfigurationIeTable x.ies = [] ∧ invalidIn mdtConfigurationIeTable x.ies = [] ∧ misassignedIn mdtConfigurationIeTable x.criticality = []
  respected := mdtConfigurationIeExample
  broken := { mdtConfigurationIeExample with ies := mdtConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtConfigurationIeComposition.watch : Watch mdtConfigurationIeComposition where read := elements "MDT Configuration" mdtConfigurationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev mdtConfigurationIeIesInTheirCase : Rule (ElementSent "MDT Configuration") where
  sources := [⟨"38.473", "9.3.1.150"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ mdtConfigurationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld mdtConfigurationIeConditions = [] ∧ x.uncalled mdtConfigurationIeConditions = []
  respected := mdtConfigurationIeExample
  broken := { mdtConfigurationIeExample with ies := [word "MDT Activation" "Immediate MDT only", word "Measurements to Activate" "01000000"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtConfigurationIeIesInTheirCase.watch : Watch mdtConfigurationIeIesInTheirCase where read := elements "MDT Configuration" mdtConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mdtConfigurationIeSaysWhatIsSo : Rule (ElementSent "MDT Configuration") where
  sources := [⟨"38.473", "9.3.1.150"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mdtConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mdtConfigurationIeMeanings, s.2 = s.1
  respected := mdtConfigurationIeExample
  broken := { mdtConfigurationIeExample with facts := [{ what := "these are the parameters of the MDT configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtConfigurationIeSaysWhatIsSo.watch : Watch mdtConfigurationIeSaysWhatIsSo where read := elements "MDT Configuration" mdtConfigurationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev mdtConfigurationIeUse : Rule (ElementHandled "MDT Configuration") where
  sources := [⟨"38.473", "9.3.1.150"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due mdtConfigurationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due mdtConfigurationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := mdtConfigurationIeExample.ies, deed := { what := "uses bit 1, 3, 4 or 6 of the IE", yes := false, ie := ["Measurements to Activate"] } }
  broken := { receiver := "gNB-DU", ies := mdtConfigurationIeExample.ies, deed := { what := "uses bit 1, 3, 4 or 6 of the IE", ie := ["Measurements to Activate"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtConfigurationIeUse.watch : Watch mdtConfigurationIeUse where read := elementsHandled "MDT Configuration" mdtConfigurationIePlaces

/-! ## 9.3.1.151 MDT PLMN List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mdtPlmnListIeComposition : Rule (ElementSent "MDT PLMN List") where
  sources := [⟨"38.473", "9.3.1.151"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mdtPlmnListIeTable x.ies = [] ∧ outsideIn mdtPlmnListIeTable x.ies = [] ∧ invalidIn mdtPlmnListIeTable x.ies = [] ∧ misassignedIn mdtPlmnListIeTable x.criticality = []
  respected := mdtPlmnListIeExample
  broken := { mdtPlmnListIeExample with ies := mdtPlmnListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtPlmnListIeComposition.watch : Watch mdtPlmnListIeComposition where read := elements "MDT PLMN List" mdtPlmnListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mdtPlmnListIeSaysWhatIsSo : Rule (ElementSent "MDT PLMN List") where
  sources := [⟨"38.473", "9.3.1.151"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mdtPlmnListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mdtPlmnListIeMeanings, s.2 = s.1
  respected := mdtPlmnListIeExample
  broken := { mdtPlmnListIeExample with facts := [{ what := "MDT is allowed for these PLMNs", yes := false, ie := ["MDT PLMN List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtPlmnListIeSaysWhatIsSo.watch : Watch mdtPlmnListIeSaysWhatIsSo where read := elements "MDT PLMN List" mdtPlmnListIePlaces

/-! ## 9.3.1.152 M5 Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev m5ConfigurationIeComposition : Rule (ElementSent "M5 Configuration") where
  sources := [⟨"38.473", "9.3.1.152"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn m5ConfigurationIeTable x.ies = [] ∧ outsideIn m5ConfigurationIeTable x.ies = [] ∧ invalidIn m5ConfigurationIeTable x.ies = [] ∧ misassignedIn m5ConfigurationIeTable x.criticality = []
  respected := m5ConfigurationIeExample
  broken := { m5ConfigurationIeExample with ies := m5ConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m5ConfigurationIeComposition.watch : Watch m5ConfigurationIeComposition where read := elements "M5 Configuration" m5ConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev m5ConfigurationIeSaysWhatIsSo : Rule (ElementSent "M5 Configuration") where
  sources := [⟨"38.473", "9.3.1.152"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said m5ConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said m5ConfigurationIeMeanings, s.2 = s.1
  respected := m5ConfigurationIeExample
  broken := { m5ConfigurationIeExample with facts := [{ what := "these are the parameters for collecting the M5 measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m5ConfigurationIeSaysWhatIsSo.watch : Watch m5ConfigurationIeSaysWhatIsSo where read := elements "M5 Configuration" m5ConfigurationIePlaces

/-! ## 9.3.1.153 M6 Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev m6ConfigurationIeComposition : Rule (ElementSent "M6 Configuration") where
  sources := [⟨"38.473", "9.3.1.153"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn m6ConfigurationIeTable x.ies = [] ∧ outsideIn m6ConfigurationIeTable x.ies = [] ∧ invalidIn m6ConfigurationIeTable x.ies = [] ∧ misassignedIn m6ConfigurationIeTable x.criticality = []
  respected := m6ConfigurationIeExample
  broken := { m6ConfigurationIeExample with ies := m6ConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m6ConfigurationIeComposition.watch : Watch m6ConfigurationIeComposition where read := elements "M6 Configuration" m6ConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev m6ConfigurationIeSaysWhatIsSo : Rule (ElementSent "M6 Configuration") where
  sources := [⟨"38.473", "9.3.1.153"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said m6ConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said m6ConfigurationIeMeanings, s.2 = s.1
  respected := m6ConfigurationIeExample
  broken := { m6ConfigurationIeExample with facts := [{ what := "these are the parameters for collecting the M6 measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m6ConfigurationIeSaysWhatIsSo.watch : Watch m6ConfigurationIeSaysWhatIsSo where read := elements "M6 Configuration" m6ConfigurationIePlaces

/-! ## 9.3.1.154 M7 Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev m7ConfigurationIeComposition : Rule (ElementSent "M7 Configuration") where
  sources := [⟨"38.473", "9.3.1.154"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn m7ConfigurationIeTable x.ies = [] ∧ outsideIn m7ConfigurationIeTable x.ies = [] ∧ invalidIn m7ConfigurationIeTable x.ies = [] ∧ misassignedIn m7ConfigurationIeTable x.criticality = []
  respected := m7ConfigurationIeExample
  broken := { m7ConfigurationIeExample with ies := m7ConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m7ConfigurationIeComposition.watch : Watch m7ConfigurationIeComposition where read := elements "M7 Configuration" m7ConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev m7ConfigurationIeSaysWhatIsSo : Rule (ElementSent "M7 Configuration") where
  sources := [⟨"38.473", "9.3.1.154"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said m7ConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said m7ConfigurationIeMeanings, s.2 = s.1
  respected := m7ConfigurationIeExample
  broken := { m7ConfigurationIeExample with facts := [{ what := "these are the parameters for collecting the M7 measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def m7ConfigurationIeSaysWhatIsSo.watch : Watch m7ConfigurationIeSaysWhatIsSo where read := elements "M7 Configuration" m7ConfigurationIePlaces

/-! ## 9.3.1.155 NID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nidIeComposition : Rule (ElementSent "NID") where
  sources := [⟨"38.473", "9.3.1.155"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nidIeTable x.ies = [] ∧ outsideIn nidIeTable x.ies = [] ∧ invalidIn nidIeTable x.ies = [] ∧ misassignedIn nidIeTable x.criticality = []
  respected := nidIeExample
  broken := { nidIeExample with ies := nidIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nidIeComposition.watch : Watch nidIeComposition where read := elements "NID" nidIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nidIeSaysWhatIsSo : Rule (ElementSent "NID") where
  sources := [⟨"38.473", "9.3.1.155"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nidIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nidIeMeanings, s.2 = s.1
  respected := nidIeExample
  broken := { nidIeExample with facts := [{ what := "with the identifier of a PLMN, it identifies a stand-alone non-public network, as TS 23.003 has it", yes := false, ie := ["NID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nidIeSaysWhatIsSo.watch : Watch nidIeSaysWhatIsSo where read := elements "NID" nidIePlaces

/-! ## 9.3.1.156 NPN Support Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev npnSupportInformationIeComposition : Rule (ElementSent "NPN Support Information") where
  sources := [⟨"38.473", "9.3.1.156"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn npnSupportInformationIeTable x.ies = [] ∧ outsideIn npnSupportInformationIeTable x.ies = [] ∧ invalidIn npnSupportInformationIeTable x.ies = [] ∧ misassignedIn npnSupportInformationIeTable x.criticality = []
  respected := npnSupportInformationIeExample
  broken := { npnSupportInformationIeExample with ies := npnSupportInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def npnSupportInformationIeComposition.watch : Watch npnSupportInformationIeComposition where read := elements "NPN Support Information" npnSupportInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev npnSupportInformationIeSaysWhatIsSo : Rule (ElementSent "NPN Support Information") where
  sources := [⟨"38.473", "9.3.1.156"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said npnSupportInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said npnSupportInformationIeMeanings, s.2 = s.1
  respected := npnSupportInformationIeExample
  broken := { npnSupportInformationIeExample with facts := [{ what := "it is about the NPN that goes with the network slicing information", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def npnSupportInformationIeSaysWhatIsSo.watch : Watch npnSupportInformationIeSaysWhatIsSo where read := elements "NPN Support Information" npnSupportInformationIePlaces

/-! ## 9.3.1.157 NPN Broadcast Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev npnBroadcastInformationIeComposition : Rule (ElementSent "NPN Broadcast Information") where
  sources := [⟨"38.473", "9.3.1.157"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn npnBroadcastInformationIeTable x.ies = [] ∧ outsideIn npnBroadcastInformationIeTable x.ies = [] ∧ invalidIn npnBroadcastInformationIeTable x.ies = [] ∧ misassignedIn npnBroadcastInformationIeTable x.criticality = []
  respected := npnBroadcastInformationIeExample
  broken := { npnBroadcastInformationIeExample with ies := npnBroadcastInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def npnBroadcastInformationIeComposition.watch : Watch npnBroadcastInformationIeComposition where read := elements "NPN Broadcast Information" npnBroadcastInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev npnBroadcastInformationIeSaysWhatIsSo : Rule (ElementSent "NPN Broadcast Information") where
  sources := [⟨"38.473", "9.3.1.157"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said npnBroadcastInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said npnBroadcastInformationIeMeanings, s.2 = s.1
  respected := npnBroadcastInformationIeExample
  broken := { npnBroadcastInformationIeExample with facts := [{ what := "it is what is broadcast about NPNs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def npnBroadcastInformationIeSaysWhatIsSo.watch : Watch npnBroadcastInformationIeSaysWhatIsSo where read := elements "NPN Broadcast Information" npnBroadcastInformationIePlaces

/-! ## 9.3.1.158 Broadcast SNPN ID List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev broadcastSnpnIdListIeComposition : Rule (ElementSent "Broadcast SNPN ID List") where
  sources := [⟨"38.473", "9.3.1.158"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn broadcastSnpnIdListIeTable x.ies = [] ∧ outsideIn broadcastSnpnIdListIeTable x.ies = [] ∧ invalidIn broadcastSnpnIdListIeTable x.ies = [] ∧ misassignedIn broadcastSnpnIdListIeTable x.criticality = []
  respected := broadcastSnpnIdListIeExample
  broken := { broadcastSnpnIdListIeExample with ies := broadcastSnpnIdListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastSnpnIdListIeComposition.watch : Watch broadcastSnpnIdListIeComposition where read := elements "Broadcast SNPN ID List" broadcastSnpnIdListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev broadcastSnpnIdListIeSaysWhatIsSo : Rule (ElementSent "Broadcast SNPN ID List") where
  sources := [⟨"38.473", "9.3.1.158"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastSnpnIdListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastSnpnIdListIeMeanings, s.2 = s.1
  respected := broadcastSnpnIdListIeExample
  broken := { broadcastSnpnIdListIeExample with facts := [{ what := "these SNPNs are broadcast, with the PLMNs that they go with", yes := false, ie := ["Broadcast SNPN ID List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastSnpnIdListIeSaysWhatIsSo.watch : Watch broadcastSnpnIdListIeSaysWhatIsSo where read := elements "Broadcast SNPN ID List" broadcastSnpnIdListIePlaces

/-! ## 9.3.1.159 Broadcast NID List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev broadcastNidListIeComposition : Rule (ElementSent "Broadcast NID List") where
  sources := [⟨"38.473", "9.3.1.159"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn broadcastNidListIeTable x.ies = [] ∧ outsideIn broadcastNidListIeTable x.ies = [] ∧ invalidIn broadcastNidListIeTable x.ies = [] ∧ misassignedIn broadcastNidListIeTable x.criticality = []
  respected := broadcastNidListIeExample
  broken := { broadcastNidListIeExample with ies := broadcastNidListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastNidListIeComposition.watch : Watch broadcastNidListIeComposition where read := elements "Broadcast NID List" broadcastNidListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev broadcastNidListIeSaysWhatIsSo : Rule (ElementSent "Broadcast NID List") where
  sources := [⟨"38.473", "9.3.1.159"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said broadcastNidListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastNidListIeMeanings, s.2 = s.1
  respected := broadcastNidListIeExample
  broken := { broadcastNidListIeExample with facts := [{ what := "these are NIDs", yes := false, ie := ["Broadcast NID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastNidListIeSaysWhatIsSo.watch : Watch broadcastNidListIeSaysWhatIsSo where read := elements "Broadcast NID List" broadcastNidListIePlaces

/-! ## 9.3.1.160 Broadcast CAG-Identifier List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev broadcastCagIdentifierListIeComposition : Rule (ElementSent "Broadcast CAG-Identifier List") where
  sources := [⟨"38.473", "9.3.1.160"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn broadcastCagIdentifierListIeTable x.ies = [] ∧ outsideIn broadcastCagIdentifierListIeTable x.ies = [] ∧ invalidIn broadcastCagIdentifierListIeTable x.ies = [] ∧ misassignedIn broadcastCagIdentifierListIeTable x.criticality = []
  respected := broadcastCagIdentifierListIeExample
  broken := { broadcastCagIdentifierListIeExample with ies := broadcastCagIdentifierListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastCagIdentifierListIeComposition.watch : Watch broadcastCagIdentifierListIeComposition where read := elements "Broadcast CAG-Identifier List" broadcastCagIdentifierListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev broadcastCagIdentifierListIeSaysWhatIsSo : Rule (ElementSent "Broadcast CAG-Identifier List") where
  sources := [⟨"38.473", "9.3.1.160"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastCagIdentifierListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastCagIdentifierListIeMeanings, s.2 = s.1
  respected := broadcastCagIdentifierListIeExample
  broken := { broadcastCagIdentifierListIeExample with facts := [{ what := "these are CAG-Identifiers", yes := false, ie := ["Broadcast CAG-Identifier List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastCagIdentifierListIeSaysWhatIsSo.watch : Watch broadcastCagIdentifierListIeSaysWhatIsSo where read := elements "Broadcast CAG-Identifier List" broadcastCagIdentifierListIePlaces

/-! ## 9.3.1.161 CAG ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cagIdIeComposition : Rule (ElementSent "CAG ID") where
  sources := [⟨"38.473", "9.3.1.161"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn cagIdIeTable x.ies = [] ∧ outsideIn cagIdIeTable x.ies = [] ∧ invalidIn cagIdIeTable x.ies = [] ∧ misassignedIn cagIdIeTable x.criticality = []
  respected := cagIdIeExample
  broken := { cagIdIeExample with ies := cagIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagIdIeComposition.watch : Watch cagIdIeComposition where read := elements "CAG ID" cagIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cagIdIeSaysWhatIsSo : Rule (ElementSent "CAG ID") where
  sources := [⟨"38.473", "9.3.1.161"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cagIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cagIdIeMeanings, s.2 = s.1
  respected := cagIdIeExample
  broken := { cagIdIeExample with facts := [{ what := "with the identifier of a PLMN, it identifies a public network integrated NPN, as TS 23.003 has it: it is a Closed Access Group ID of NR", yes := false, ie := ["CAG ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagIdIeSaysWhatIsSo.watch : Watch cagIdIeSaysWhatIsSo where read := elements "CAG ID" cagIdIePlaces

/-! ## 9.3.1.162 Broadcast PNI-NPN ID Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev broadcastPniNpnIdInformationIeComposition : Rule (ElementSent "Broadcast PNI-NPN ID Information") where
  sources := [⟨"38.473", "9.3.1.162"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn broadcastPniNpnIdInformationIeTable x.ies = [] ∧ outsideIn broadcastPniNpnIdInformationIeTable x.ies = [] ∧ invalidIn broadcastPniNpnIdInformationIeTable x.ies = [] ∧ misassignedIn broadcastPniNpnIdInformationIeTable x.criticality = []
  respected := broadcastPniNpnIdInformationIeExample
  broken := { broadcastPniNpnIdInformationIeExample with ies := broadcastPniNpnIdInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastPniNpnIdInformationIeComposition.watch : Watch broadcastPniNpnIdInformationIeComposition where read := elements "Broadcast PNI-NPN ID Information" broadcastPniNpnIdInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev broadcastPniNpnIdInformationIeSaysWhatIsSo : Rule (ElementSent "Broadcast PNI-NPN ID Information") where
  sources := [⟨"38.473", "9.3.1.162"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastPniNpnIdInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said broadcastPniNpnIdInformationIeMeanings, s.2 = s.1
  respected := broadcastPniNpnIdInformationIeExample
  broken := { broadcastPniNpnIdInformationIeExample with facts := [{ what := "these are PNI-NPN IDs, with the PLMNs that are broadcast", yes := false, ie := ["Broadcast PNI-NPN ID Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastPniNpnIdInformationIeSaysWhatIsSo.watch : Watch broadcastPniNpnIdInformationIeSaysWhatIsSo where read := elements "Broadcast PNI-NPN ID Information" broadcastPniNpnIdInformationIePlaces

/-! ## 9.3.1.163 Available SNPN ID List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev availableSnpnIdListIeComposition : Rule (ElementSent "Available SNPN ID List") where
  sources := [⟨"38.473", "9.3.1.163"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn availableSnpnIdListIeTable x.ies = [] ∧ outsideIn availableSnpnIdListIeTable x.ies = [] ∧ invalidIn availableSnpnIdListIeTable x.ies = [] ∧ misassignedIn availableSnpnIdListIeTable x.criticality = []
  respected := availableSnpnIdListIeExample
  broken := { availableSnpnIdListIeExample with ies := availableSnpnIdListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableSnpnIdListIeComposition.watch : Watch availableSnpnIdListIeComposition where read := elements "Available SNPN ID List" availableSnpnIdListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev availableSnpnIdListIeSaysWhatIsSo : Rule (ElementSent "Available SNPN ID List") where
  sources := [⟨"38.473", "9.3.1.163"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said availableSnpnIdListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said availableSnpnIdListIeMeanings, s.2 = s.1
  respected := availableSnpnIdListIeExample
  broken := { availableSnpnIdListIeExample with facts := [{ what := "these SNPN IDs are available", yes := false, ie := ["Available SNPN ID List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableSnpnIdListIeSaysWhatIsSo.watch : Watch availableSnpnIdListIeSaysWhatIsSo where read := elements "Available SNPN ID List" availableSnpnIdListIePlaces

/-! ## 9.3.1.274 MDT PLMN Modification List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mdtPlmnModificationListIeComposition : Rule (ElementSent "MDT PLMN Modification List") where
  sources := [⟨"38.473", "9.3.1.274"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mdtPlmnModificationListIeTable x.ies = [] ∧ outsideIn mdtPlmnModificationListIeTable x.ies = [] ∧ invalidIn mdtPlmnModificationListIeTable x.ies = [] ∧ misassignedIn mdtPlmnModificationListIeTable x.criticality = []
  respected := mdtPlmnModificationListIeExample
  broken := { mdtPlmnModificationListIeExample with ies := mdtPlmnModificationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtPlmnModificationListIeComposition.watch : Watch mdtPlmnModificationListIeComposition where read := elements "MDT PLMN Modification List" mdtPlmnModificationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mdtPlmnModificationListIeSaysWhatIsSo : Rule (ElementSent "MDT PLMN Modification List") where
  sources := [⟨"38.473", "9.3.1.274"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mdtPlmnModificationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mdtPlmnModificationListIeMeanings, s.2 = s.1
  respected := mdtPlmnModificationListIeExample
  broken := { mdtPlmnModificationListIeExample with facts := [{ what := "these are from now on the PLMNs for which MDT is allowed", yes := false, ie := ["MDT PLMN Modification List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtPlmnModificationListIeSaysWhatIsSo.watch : Watch mdtPlmnModificationListIeSaysWhatIsSo where read := elements "MDT PLMN Modification List" mdtPlmnModificationListIePlaces

end FiveG.F1ap
