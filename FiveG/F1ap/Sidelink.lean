import FiveG.F1ap.SidelinkTables

/-! F1AP, sidelink, ProSe, A2X and relaying between UEs: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.116 NR V2X Services Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrV2xServicesAuthorizedIeComposition : Rule (ElementSent "NR V2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.116"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrV2xServicesAuthorizedIeTable x.ies = [] ∧ outsideIn nrV2xServicesAuthorizedIeTable x.ies = [] ∧ invalidIn nrV2xServicesAuthorizedIeTable x.ies = [] ∧ misassignedIn nrV2xServicesAuthorizedIeTable x.criticality = []
  respected := nrV2xServicesAuthorizedIeExample
  broken := { nrV2xServicesAuthorizedIeExample with ies := nrV2xServicesAuthorizedIeExample.ies ++ nrV2xServicesAuthorizedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrV2xServicesAuthorizedIeComposition.watch : Watch nrV2xServicesAuthorizedIeComposition where read := elements "NR V2X Services Authorized" nrV2xServicesAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrV2xServicesAuthorizedIeSaysWhatIsSo : Rule (ElementSent "NR V2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.116"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrV2xServicesAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrV2xServicesAuthorizedIeMeanings, s.2 = s.1
  respected := nrV2xServicesAuthorizedIeExample
  broken := { nrV2xServicesAuthorizedIeExample with facts := [{ what := "it is about what the UE may do on the NR sidelink for V2X services", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrV2xServicesAuthorizedIeSaysWhatIsSo.watch : Watch nrV2xServicesAuthorizedIeSaysWhatIsSo where read := elements "NR V2X Services Authorized" nrV2xServicesAuthorizedIePlaces

/-! ## 9.3.1.117 LTE V2X Services Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lteV2xServicesAuthorizedIeComposition : Rule (ElementSent "LTE V2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.117"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lteV2xServicesAuthorizedIeTable x.ies = [] ∧ outsideIn lteV2xServicesAuthorizedIeTable x.ies = [] ∧ invalidIn lteV2xServicesAuthorizedIeTable x.ies = [] ∧ misassignedIn lteV2xServicesAuthorizedIeTable x.criticality = []
  respected := lteV2xServicesAuthorizedIeExample
  broken := { lteV2xServicesAuthorizedIeExample with ies := lteV2xServicesAuthorizedIeExample.ies ++ lteV2xServicesAuthorizedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteV2xServicesAuthorizedIeComposition.watch : Watch lteV2xServicesAuthorizedIeComposition where read := elements "LTE V2X Services Authorized" lteV2xServicesAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lteV2xServicesAuthorizedIeSaysWhatIsSo : Rule (ElementSent "LTE V2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.117"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lteV2xServicesAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lteV2xServicesAuthorizedIeMeanings, s.2 = s.1
  respected := lteV2xServicesAuthorizedIeExample
  broken := { lteV2xServicesAuthorizedIeExample with facts := [{ what := "it is about what the UE may do on the LTE sidelink for V2X services", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteV2xServicesAuthorizedIeSaysWhatIsSo.watch : Watch lteV2xServicesAuthorizedIeSaysWhatIsSo where read := elements "LTE V2X Services Authorized" lteV2xServicesAuthorizedIePlaces

/-! ## 9.3.1.118 LTE UE Sidelink Aggregate Maximum Bit Rate -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lteUeSidelinkAggregateMaximumBitRateIeComposition : Rule (ElementSent "LTE UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.118"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lteUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ outsideIn lteUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ invalidIn lteUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ misassignedIn lteUeSidelinkAggregateMaximumBitRateIeTable x.criticality = []
  respected := lteUeSidelinkAggregateMaximumBitRateIeExample
  broken := { lteUeSidelinkAggregateMaximumBitRateIeExample with ies := lteUeSidelinkAggregateMaximumBitRateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteUeSidelinkAggregateMaximumBitRateIeComposition.watch : Watch lteUeSidelinkAggregateMaximumBitRateIeComposition where read := elements "LTE UE Sidelink Aggregate Maximum Bit Rate" lteUeSidelinkAggregateMaximumBitRateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lteUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo : Rule (ElementSent "LTE UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.118"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lteUeSidelinkAggregateMaximumBitRateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lteUeSidelinkAggregateMaximumBitRateIeMeanings, s.2 = s.1
  respected := lteUeSidelinkAggregateMaximumBitRateIeExample
  broken := { lteUeSidelinkAggregateMaximumBitRateIeExample with facts := [{ what := "it is the aggregate maximum bit rate of what the UE sends and receives on the LTE sidelink", yes := false, ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo.watch : Watch lteUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo where read := elements "LTE UE Sidelink Aggregate Maximum Bit Rate" lteUeSidelinkAggregateMaximumBitRateIePlaces

/-- What the receiver does when an IE is a certain number. -/
abbrev lteUeSidelinkAggregateMaximumBitRateIeUseOfNumber : Rule (ElementHandled "LTE UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.118"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.dueByNumber lteUeSidelinkAggregateMaximumBitRateIeNumberDuties ≠ []
  demands x := ∀ yes ∈ x.dueByNumber lteUeSidelinkAggregateMaximumBitRateIeNumberDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := lteUeSidelinkAggregateMaximumBitRateIeExample.ies, deed := { what := "considers the value 0 as a logical error", ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] } }
  broken := { receiver := "gNB-DU", ies := lteUeSidelinkAggregateMaximumBitRateIeExample.ies, deed := { what := "considers the value 0 as a logical error", yes := false, ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteUeSidelinkAggregateMaximumBitRateIeUseOfNumber.watch : Watch lteUeSidelinkAggregateMaximumBitRateIeUseOfNumber where read := elementsHandled "LTE UE Sidelink Aggregate Maximum Bit Rate" lteUeSidelinkAggregateMaximumBitRateIePlaces

/-! ## 9.3.1.119 NR UE Sidelink Aggregate Maximum Bit Rate -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrUeSidelinkAggregateMaximumBitRateIeComposition : Rule (ElementSent "NR UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.119"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ outsideIn nrUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ invalidIn nrUeSidelinkAggregateMaximumBitRateIeTable x.ies = [] ∧ misassignedIn nrUeSidelinkAggregateMaximumBitRateIeTable x.criticality = []
  respected := nrUeSidelinkAggregateMaximumBitRateIeExample
  broken := { nrUeSidelinkAggregateMaximumBitRateIeExample with ies := nrUeSidelinkAggregateMaximumBitRateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrUeSidelinkAggregateMaximumBitRateIeComposition.watch : Watch nrUeSidelinkAggregateMaximumBitRateIeComposition where read := elements "NR UE Sidelink Aggregate Maximum Bit Rate" nrUeSidelinkAggregateMaximumBitRateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo : Rule (ElementSent "NR UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.119"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrUeSidelinkAggregateMaximumBitRateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrUeSidelinkAggregateMaximumBitRateIeMeanings, s.2 = s.1
  respected := nrUeSidelinkAggregateMaximumBitRateIeExample
  broken := { nrUeSidelinkAggregateMaximumBitRateIeExample with facts := [{ what := "it is the aggregate maximum bit rate of what the UE sends and receives on the NR sidelink", yes := false, ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo.watch : Watch nrUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo where read := elements "NR UE Sidelink Aggregate Maximum Bit Rate" nrUeSidelinkAggregateMaximumBitRateIePlaces

/-- What the receiver does when an IE is a certain number. -/
abbrev nrUeSidelinkAggregateMaximumBitRateIeUseOfNumber : Rule (ElementHandled "NR UE Sidelink Aggregate Maximum Bit Rate") where
  sources := [⟨"38.473", "9.3.1.119"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.dueByNumber nrUeSidelinkAggregateMaximumBitRateIeNumberDuties ≠ []
  demands x := ∀ yes ∈ x.dueByNumber nrUeSidelinkAggregateMaximumBitRateIeNumberDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := nrUeSidelinkAggregateMaximumBitRateIeExample.ies, deed := { what := "considers the value 0 as a logical error", ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] } }
  broken := { receiver := "gNB-DU", ies := nrUeSidelinkAggregateMaximumBitRateIeExample.ies, deed := { what := "considers the value 0 as a logical error", yes := false, ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrUeSidelinkAggregateMaximumBitRateIeUseOfNumber.watch : Watch nrUeSidelinkAggregateMaximumBitRateIeUseOfNumber where read := elementsHandled "NR UE Sidelink Aggregate Maximum Bit Rate" nrUeSidelinkAggregateMaximumBitRateIePlaces

/-! ## 9.3.1.120 SL DRB ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev slDrbIdIeComposition : Rule (ElementSent "SL DRB ID") where
  sources := [⟨"38.473", "9.3.1.120"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn slDrbIdIeTable x.ies = [] ∧ outsideIn slDrbIdIeTable x.ies = [] ∧ invalidIn slDrbIdIeTable x.ies = [] ∧ misassignedIn slDrbIdIeTable x.criticality = []
  respected := slDrbIdIeExample
  broken := { slDrbIdIeExample with ies := slDrbIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrbIdIeComposition.watch : Watch slDrbIdIeComposition where read := elements "SL DRB ID" slDrbIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev slDrbIdIeSaysWhatIsSo : Rule (ElementSent "SL DRB ID") where
  sources := [⟨"38.473", "9.3.1.120"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said slDrbIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said slDrbIdIeMeanings, s.2 = s.1
  respected := slDrbIdIeExample
  broken := { slDrbIdIeExample with facts := [{ what := "it is the one number of this SL DRB of the UE", yes := false, ie := ["SL DRB ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrbIdIeSaysWhatIsSo.watch : Watch slDrbIdIeSaysWhatIsSo where read := elements "SL DRB ID" slDrbIdIePlaces

/-! ## 9.3.1.121 PC5 QoS Flow Identifier -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pc5QosFlowIdentifierIeComposition : Rule (ElementSent "PC5 QoS Flow Identifier") where
  sources := [⟨"38.473", "9.3.1.121"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pc5QosFlowIdentifierIeTable x.ies = [] ∧ outsideIn pc5QosFlowIdentifierIeTable x.ies = [] ∧ invalidIn pc5QosFlowIdentifierIeTable x.ies = [] ∧ misassignedIn pc5QosFlowIdentifierIeTable x.criticality = []
  respected := pc5QosFlowIdentifierIeExample
  broken := { pc5QosFlowIdentifierIeExample with ies := pc5QosFlowIdentifierIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5QosFlowIdentifierIeComposition.watch : Watch pc5QosFlowIdentifierIeComposition where read := elements "PC5 QoS Flow Identifier" pc5QosFlowIdentifierIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pc5QosFlowIdentifierIeSaysWhatIsSo : Rule (ElementSent "PC5 QoS Flow Identifier") where
  sources := [⟨"38.473", "9.3.1.121"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pc5QosFlowIdentifierIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pc5QosFlowIdentifierIeMeanings, s.2 = s.1
  respected := pc5QosFlowIdentifierIeExample
  broken := { pc5QosFlowIdentifierIeExample with facts := [{ what := "it is the one number, for this UE, of a sidelink QoS flow between the UE and the network", yes := false, ie := ["PC5 QoS Flow Identifier"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5QosFlowIdentifierIeSaysWhatIsSo.watch : Watch pc5QosFlowIdentifierIeSaysWhatIsSo where read := elements "PC5 QoS Flow Identifier" pc5QosFlowIdentifierIePlaces

/-! ## 9.3.1.122 PC5 QoS Parameters -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pc5QosParametersIeComposition : Rule (ElementSent "PC5 QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.122"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pc5QosParametersIeTable x.ies = [] ∧ outsideIn pc5QosParametersIeTable x.ies = [] ∧ invalidIn pc5QosParametersIeTable x.ies = [] ∧ misassignedIn pc5QosParametersIeTable x.criticality = []
  respected := pc5QosParametersIeExample
  broken := { pc5QosParametersIeExample with ies := pc5QosParametersIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5QosParametersIeComposition.watch : Watch pc5QosParametersIeComposition where read := elements "PC5 QoS Parameters" pc5QosParametersIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pc5QosParametersIeSaysWhatIsSo : Rule (ElementSent "PC5 QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.122"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pc5QosParametersIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pc5QosParametersIeMeanings, s.2 = s.1
  respected := pc5QosParametersIeExample
  broken := { pc5QosParametersIeExample with facts := [{ what := "this is the QoS of an SL DRB, or of a PC5 Relay RLC channel for L2 U2U relaying", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5QosParametersIeSaysWhatIsSo.watch : Watch pc5QosParametersIeSaysWhatIsSo where read := elements "PC5 QoS Parameters" pc5QosParametersIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev pc5QosParametersIeUse : Rule (ElementHandled "PC5 QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.122"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due pc5QosParametersIeDuties ≠ []
  demands x := ∀ yes ∈ x.due pc5QosParametersIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := pc5QosParametersIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", yes := false, ie := ["PC5 QoS Flow Bit Rates"] } }
  broken := { receiver := "gNB-DU", ies := pc5QosParametersIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", ie := ["PC5 QoS Flow Bit Rates"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5QosParametersIeUse.watch : Watch pc5QosParametersIeUse where read := elementsHandled "PC5 QoS Parameters" pc5QosParametersIePlaces

/-! ## 9.3.1.126 Non Dynamic PQI Descriptor -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nonDynamicPqiDescriptorIeComposition : Rule (ElementSent "Non Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.126"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nonDynamicPqiDescriptorIeTable x.ies = [] ∧ outsideIn nonDynamicPqiDescriptorIeTable x.ies = [] ∧ invalidIn nonDynamicPqiDescriptorIeTable x.ies = [] ∧ misassignedIn nonDynamicPqiDescriptorIeTable x.criticality = []
  respected := nonDynamicPqiDescriptorIeExample
  broken := { nonDynamicPqiDescriptorIeExample with ies := nonDynamicPqiDescriptorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamicPqiDescriptorIeComposition.watch : Watch nonDynamicPqiDescriptorIeComposition where read := elements "Non Dynamic PQI Descriptor" nonDynamicPqiDescriptorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nonDynamicPqiDescriptorIeSaysWhatIsSo : Rule (ElementSent "Non Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.126"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nonDynamicPqiDescriptorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nonDynamicPqiDescriptorIeMeanings, s.2 = s.1
  respected := nonDynamicPqiDescriptorIeExample
  broken := { nonDynamicPqiDescriptorIeExample with facts := [{ what := "these are the QoS characteristics of a standardized or pre-configured PQI for the sidelink", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamicPqiDescriptorIeSaysWhatIsSo.watch : Watch nonDynamicPqiDescriptorIeSaysWhatIsSo where read := elements "Non Dynamic PQI Descriptor" nonDynamicPqiDescriptorIePlaces

/-! ## 9.3.1.127 Dynamic PQI Descriptor -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev dynamicPqiDescriptorIeComposition : Rule (ElementSent "Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.127"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn dynamicPqiDescriptorIeTable x.ies = [] ∧ outsideIn dynamicPqiDescriptorIeTable x.ies = [] ∧ invalidIn dynamicPqiDescriptorIeTable x.ies = [] ∧ misassignedIn dynamicPqiDescriptorIeTable x.criticality = []
  respected := dynamicPqiDescriptorIeExample
  broken := { dynamicPqiDescriptorIeExample with ies := dynamicPqiDescriptorIeExample.ies ++ dynamicPqiDescriptorIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicPqiDescriptorIeComposition.watch : Watch dynamicPqiDescriptorIeComposition where read := elements "Dynamic PQI Descriptor" dynamicPqiDescriptorIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev dynamicPqiDescriptorIeIesInTheirCase : Rule (ElementSent "Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.127"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dynamicPqiDescriptorIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld dynamicPqiDescriptorIeConditions = [] ∧ x.uncalled dynamicPqiDescriptorIeConditions = []
  respected := dynamicPqiDescriptorIeExample
  broken := { dynamicPqiDescriptorIeExample with ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "PC5 QoS Flow Bit Rates" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicPqiDescriptorIeIesInTheirCase.watch : Watch dynamicPqiDescriptorIeIesInTheirCase where read := elements "Dynamic PQI Descriptor" dynamicPqiDescriptorIePlaces

/-- The IE is there when the clause calls for it; of the other cases the clause says nothing. -/
abbrev dynamicPqiDescriptorIeIesWhenCalled : Rule (ElementSent "Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.127"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dynamicPqiDescriptorIeCalled, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := x.withheld dynamicPqiDescriptorIeCalled = []
  respected := dynamicPqiDescriptorIeExample
  broken := { dynamicPqiDescriptorIeExample with ies := [word "Resource Type" "delay critical GBR", num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicPqiDescriptorIeIesWhenCalled.watch : Watch dynamicPqiDescriptorIeIesWhenCalled where read := elements "Dynamic PQI Descriptor" dynamicPqiDescriptorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev dynamicPqiDescriptorIeSaysWhatIsSo : Rule (ElementSent "Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.127"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said dynamicPqiDescriptorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said dynamicPqiDescriptorIeMeanings, s.2 = s.1
  respected := dynamicPqiDescriptorIeExample
  broken := { dynamicPqiDescriptorIeExample with facts := [{ what := "these are the QoS characteristics of a PQI for the sidelink that is not standardized or not pre-configured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicPqiDescriptorIeSaysWhatIsSo.watch : Watch dynamicPqiDescriptorIeSaysWhatIsSo where read := elements "Dynamic PQI Descriptor" dynamicPqiDescriptorIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev dynamicPqiDescriptorIeUse : Rule (ElementHandled "Dynamic PQI Descriptor") where
  sources := [⟨"38.473", "9.3.1.127"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due dynamicPqiDescriptorIeDuties ≠ []
  demands x := ∀ yes ∈ x.due dynamicPqiDescriptorIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := dynamicPqiDescriptorIeExample2.ies, deed := { what := "uses the IE", yes := false, ie := ["Maximum Data Burst Volume"] } }
  broken := { receiver := "gNB-DU", ies := dynamicPqiDescriptorIeExample2.ies, deed := { what := "uses the IE", ie := ["Maximum Data Burst Volume"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicPqiDescriptorIeUse.watch : Watch dynamicPqiDescriptorIeUse where read := elementsHandled "Dynamic PQI Descriptor" dynamicPqiDescriptorIePlaces

/-! ## 9.3.1.263 Path Switch Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pathSwitchConfigurationIeComposition : Rule (ElementSent "Path Switch Configuration") where
  sources := [⟨"38.473", "9.3.1.263"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pathSwitchConfigurationIeTable x.ies = [] ∧ outsideIn pathSwitchConfigurationIeTable x.ies = [] ∧ invalidIn pathSwitchConfigurationIeTable x.ies = [] ∧ misassignedIn pathSwitchConfigurationIeTable x.criticality = []
  respected := pathSwitchConfigurationIeExample
  broken := { pathSwitchConfigurationIeExample with ies := pathSwitchConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchConfigurationIeComposition.watch : Watch pathSwitchConfigurationIeComposition where read := elements "Path Switch Configuration" pathSwitchConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pathSwitchConfigurationIeSaysWhatIsSo : Rule (ElementSent "Path Switch Configuration") where
  sources := [⟨"38.473", "9.3.1.263"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pathSwitchConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pathSwitchConfigurationIeMeanings, s.2 = s.1
  respected := pathSwitchConfigurationIeExample
  broken := { pathSwitchConfigurationIeExample with facts := [{ what := "it is for the switch from a direct path or a single-hop indirect one to an indirect path of one or several hops, for the switch from a multi-hop indirect path to a single-hop one, or for the release of the direct path alone during multi-path", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchConfigurationIeSaysWhatIsSo.watch : Watch pathSwitchConfigurationIeSaysWhatIsSo where read := elements "Path Switch Configuration" pathSwitchConfigurationIePlaces

/-! ## 9.3.1.264 Sidelink Relay Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sidelinkRelayConfigurationIeComposition : Rule (ElementSent "Sidelink Relay Configuration") where
  sources := [⟨"38.473", "9.3.1.264"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sidelinkRelayConfigurationIeTable x.ies = [] ∧ outsideIn sidelinkRelayConfigurationIeTable x.ies = [] ∧ invalidIn sidelinkRelayConfigurationIeTable x.ies = [] ∧ misassignedIn sidelinkRelayConfigurationIeTable x.criticality = []
  respected := sidelinkRelayConfigurationIeExample
  broken := { sidelinkRelayConfigurationIeExample with ies := sidelinkRelayConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkRelayConfigurationIeComposition.watch : Watch sidelinkRelayConfigurationIeComposition where read := elements "Sidelink Relay Configuration" sidelinkRelayConfigurationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev sidelinkRelayConfigurationIeContentAsSaid : Rule (ElementSent "Sidelink Relay Configuration") where
  sources := [⟨"38.473", "9.3.1.264"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ sidelinkRelayConfigurationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled sidelinkRelayConfigurationIeContents = []
  respected := sidelinkRelayConfigurationIeExample
  broken := { sidelinkRelayConfigurationIeExample with ies := [num "gNB-DU UE F1AP ID of Relay UE" 1, num "Remote UE Local ID" 1, group "Sidelink Configuration Container" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkRelayConfigurationIeContentAsSaid.watch : Watch sidelinkRelayConfigurationIeContentAsSaid where read := elements "Sidelink Relay Configuration" sidelinkRelayConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sidelinkRelayConfigurationIeSaysWhatIsSo : Rule (ElementSent "Sidelink Relay Configuration") where
  sources := [⟨"38.473", "9.3.1.264"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sidelinkRelayConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sidelinkRelayConfigurationIeMeanings, s.2 = s.1
  respected := sidelinkRelayConfigurationIeExample
  broken := { sidelinkRelayConfigurationIeExample with facts := [{ what := "it is about a U2N Remote UE that reaches the network through a U2N Relay UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkRelayConfigurationIeSaysWhatIsSo.watch : Watch sidelinkRelayConfigurationIeSaysWhatIsSo where read := elements "Sidelink Relay Configuration" sidelinkRelayConfigurationIePlaces

/-! ## 9.3.1.265 PC5 RLC Channel ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pc5RlcChannelIdIeComposition : Rule (ElementSent "PC5 RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.265"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn pc5RlcChannelIdIeTable x.ies = [] ∧ outsideIn pc5RlcChannelIdIeTable x.ies = [] ∧ invalidIn pc5RlcChannelIdIeTable x.ies = [] ∧ misassignedIn pc5RlcChannelIdIeTable x.criticality = []
  respected := pc5RlcChannelIdIeExample
  broken := { pc5RlcChannelIdIeExample with ies := pc5RlcChannelIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5RlcChannelIdIeComposition.watch : Watch pc5RlcChannelIdIeComposition where read := elements "PC5 RLC Channel ID" pc5RlcChannelIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pc5RlcChannelIdIeSaysWhatIsSo : Rule (ElementSent "PC5 RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.265"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said pc5RlcChannelIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pc5RlcChannelIdIeMeanings, s.2 = s.1
  respected := pc5RlcChannelIdIeExample
  broken := { pc5RlcChannelIdIeExample with facts := [{ what := "it is the one number of this PC5 Relay RLC channel on a PC5 link between an L2 U2N Remote UE and an L2 U2N Relay UE, an L2 U2U Remote UE and an L2 U2U Relay UE, or two L2 U2N Relay UEs of a multi-hop relay", yes := false, ie := ["PC5 RLC Channel ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pc5RlcChannelIdIeSaysWhatIsSo.watch : Watch pc5RlcChannelIdIeSaysWhatIsSo where read := elements "PC5 RLC Channel ID" pc5RlcChannelIdIePlaces

/-! ## 9.3.1.266 Uu RLC Channel ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uuRlcChannelIdIeComposition : Rule (ElementSent "Uu RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.266"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn uuRlcChannelIdIeTable x.ies = [] ∧ outsideIn uuRlcChannelIdIeTable x.ies = [] ∧ invalidIn uuRlcChannelIdIeTable x.ies = [] ∧ misassignedIn uuRlcChannelIdIeTable x.criticality = []
  respected := uuRlcChannelIdIeExample
  broken := { uuRlcChannelIdIeExample with ies := uuRlcChannelIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuRlcChannelIdIeComposition.watch : Watch uuRlcChannelIdIeComposition where read := elements "Uu RLC Channel ID" uuRlcChannelIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uuRlcChannelIdIeSaysWhatIsSo : Rule (ElementSent "Uu RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.266"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said uuRlcChannelIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uuRlcChannelIdIeMeanings, s.2 = s.1
  respected := uuRlcChannelIdIeExample
  broken := { uuRlcChannelIdIeExample with facts := [{ what := "it is the one number of this Uu Relay RLC channel of an L2 U2N Relay UE, or of an L2 MP Relay UE with N3C", yes := false, ie := ["Uu RLC Channel ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuRlcChannelIdIeSaysWhatIsSo.watch : Watch uuRlcChannelIdIeSaysWhatIsSo where read := elements "Uu RLC Channel ID" uuRlcChannelIdIePlaces

/-! ## 9.3.1.267 Remote UE Local ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev remoteUeLocalIdIeComposition : Rule (ElementSent "Remote UE Local ID") where
  sources := [⟨"38.473", "9.3.1.267"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn remoteUeLocalIdIeTable x.ies = [] ∧ outsideIn remoteUeLocalIdIeTable x.ies = [] ∧ invalidIn remoteUeLocalIdIeTable x.ies = [] ∧ misassignedIn remoteUeLocalIdIeTable x.criticality = []
  respected := remoteUeLocalIdIeExample
  broken := { remoteUeLocalIdIeExample with ies := remoteUeLocalIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remoteUeLocalIdIeComposition.watch : Watch remoteUeLocalIdIeComposition where read := elements "Remote UE Local ID" remoteUeLocalIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev remoteUeLocalIdIeSaysWhatIsSo : Rule (ElementSent "Remote UE Local ID") where
  sources := [⟨"38.473", "9.3.1.267"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said remoteUeLocalIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said remoteUeLocalIdIeMeanings, s.2 = s.1
  respected := remoteUeLocalIdIeExample
  broken := { remoteUeLocalIdIeExample with facts := [{ what := "it is the one number of this L2 U2N Remote UE within the Relay UE that it is connected to, or within the Last U2N Relay UE of a multi-hop relay", yes := false, ie := ["Remote UE Local ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remoteUeLocalIdIeSaysWhatIsSo.watch : Watch remoteUeLocalIdIeSaysWhatIsSo where read := elements "Remote UE Local ID" remoteUeLocalIdIePlaces

/-! ## 9.3.1.268 5G ProSe Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev fivegProseAuthorizedIeComposition : Rule (ElementSent "5G ProSe Authorized") where
  sources := [⟨"38.473", "9.3.1.268"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn fivegProseAuthorizedIeTable x.ies = [] ∧ outsideIn fivegProseAuthorizedIeTable x.ies = [] ∧ invalidIn fivegProseAuthorizedIeTable x.ies = [] ∧ misassignedIn fivegProseAuthorizedIeTable x.criticality = []
  respected := fivegProseAuthorizedIeExample
  broken := { fivegProseAuthorizedIeExample with ies := fivegProseAuthorizedIeExample.ies ++ fivegProseAuthorizedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fivegProseAuthorizedIeComposition.watch : Watch fivegProseAuthorizedIeComposition where read := elements "5G ProSe Authorized" fivegProseAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev fivegProseAuthorizedIeSaysWhatIsSo : Rule (ElementSent "5G ProSe Authorized") where
  sources := [⟨"38.473", "9.3.1.268"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said fivegProseAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said fivegProseAuthorizedIeMeanings, s.2 = s.1
  respected := fivegProseAuthorizedIeExample
  broken := { fivegProseAuthorizedIeExample with facts := [{ what := "it is about what the UE may do for NR ProSe services", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fivegProseAuthorizedIeSaysWhatIsSo.watch : Watch fivegProseAuthorizedIeSaysWhatIsSo where read := elements "5G ProSe Authorized" fivegProseAuthorizedIePlaces

/-! ## 9.3.1.296 Path Addition Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pathAdditionInformationIeComposition : Rule (ElementSent "Path Addition Information") where
  sources := [⟨"38.473", "9.3.1.296"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pathAdditionInformationIeTable x.ies = [] ∧ outsideIn pathAdditionInformationIeTable x.ies = [] ∧ invalidIn pathAdditionInformationIeTable x.ies = [] ∧ misassignedIn pathAdditionInformationIeTable x.criticality = []
  respected := pathAdditionInformationIeExample
  broken := { pathAdditionInformationIeExample with ies := pathAdditionInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathAdditionInformationIeComposition.watch : Watch pathAdditionInformationIeComposition where read := elements "Path Addition Information" pathAdditionInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pathAdditionInformationIeSaysWhatIsSo : Rule (ElementSent "Path Addition Information") where
  sources := [⟨"38.473", "9.3.1.296"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pathAdditionInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pathAdditionInformationIeMeanings, s.2 = s.1
  respected := pathAdditionInformationIeExample
  broken := { pathAdditionInformationIeExample with facts := [{ what := "it is for the addition of a path in multi-path", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathAdditionInformationIeSaysWhatIsSo.watch : Watch pathAdditionInformationIeSaysWhatIsSo where read := elements "Path Addition Information" pathAdditionInformationIePlaces

/-! ## 9.3.1.323 NR A2X Services Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrA2xServicesAuthorizedIeComposition : Rule (ElementSent "NR A2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.323"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrA2xServicesAuthorizedIeTable x.ies = [] ∧ outsideIn nrA2xServicesAuthorizedIeTable x.ies = [] ∧ invalidIn nrA2xServicesAuthorizedIeTable x.ies = [] ∧ misassignedIn nrA2xServicesAuthorizedIeTable x.criticality = []
  respected := nrA2xServicesAuthorizedIeExample
  broken := { nrA2xServicesAuthorizedIeExample with ies := nrA2xServicesAuthorizedIeExample.ies ++ nrA2xServicesAuthorizedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrA2xServicesAuthorizedIeComposition.watch : Watch nrA2xServicesAuthorizedIeComposition where read := elements "NR A2X Services Authorized" nrA2xServicesAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrA2xServicesAuthorizedIeSaysWhatIsSo : Rule (ElementSent "NR A2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.323"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrA2xServicesAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrA2xServicesAuthorizedIeMeanings, s.2 = s.1
  respected := nrA2xServicesAuthorizedIeExample
  broken := { nrA2xServicesAuthorizedIeExample with facts := [{ what := "it is about what the UE may do on the NR sidelink for A2X services", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrA2xServicesAuthorizedIeSaysWhatIsSo.watch : Watch nrA2xServicesAuthorizedIeSaysWhatIsSo where read := elements "NR A2X Services Authorized" nrA2xServicesAuthorizedIePlaces

/-! ## 9.3.1.324 LTE A2X Services Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lteA2xServicesAuthorizedIeComposition : Rule (ElementSent "LTE A2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.324"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lteA2xServicesAuthorizedIeTable x.ies = [] ∧ outsideIn lteA2xServicesAuthorizedIeTable x.ies = [] ∧ invalidIn lteA2xServicesAuthorizedIeTable x.ies = [] ∧ misassignedIn lteA2xServicesAuthorizedIeTable x.criticality = []
  respected := lteA2xServicesAuthorizedIeExample
  broken := { lteA2xServicesAuthorizedIeExample with ies := lteA2xServicesAuthorizedIeExample.ies ++ lteA2xServicesAuthorizedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteA2xServicesAuthorizedIeComposition.watch : Watch lteA2xServicesAuthorizedIeComposition where read := elements "LTE A2X Services Authorized" lteA2xServicesAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lteA2xServicesAuthorizedIeSaysWhatIsSo : Rule (ElementSent "LTE A2X Services Authorized") where
  sources := [⟨"38.473", "9.3.1.324"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lteA2xServicesAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lteA2xServicesAuthorizedIeMeanings, s.2 = s.1
  respected := lteA2xServicesAuthorizedIeExample
  broken := { lteA2xServicesAuthorizedIeExample with facts := [{ what := "it is about what the UE may do on the LTE sidelink for A2X services", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lteA2xServicesAuthorizedIeSaysWhatIsSo.watch : Watch lteA2xServicesAuthorizedIeSaysWhatIsSo where read := elements "LTE A2X Services Authorized" lteA2xServicesAuthorizedIePlaces

/-! ## 9.3.1.331 Ranging and Sidelink Positioning Service Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rangingAndSidelinkPositioningServiceInformationIeComposition : Rule (ElementSent "Ranging and Sidelink Positioning Service Information") where
  sources := [⟨"38.473", "9.3.1.331"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rangingAndSidelinkPositioningServiceInformationIeTable x.ies = [] ∧ outsideIn rangingAndSidelinkPositioningServiceInformationIeTable x.ies = [] ∧ invalidIn rangingAndSidelinkPositioningServiceInformationIeTable x.ies = [] ∧ misassignedIn rangingAndSidelinkPositioningServiceInformationIeTable x.criticality = []
  respected := rangingAndSidelinkPositioningServiceInformationIeExample
  broken := { rangingAndSidelinkPositioningServiceInformationIeExample with ies := rangingAndSidelinkPositioningServiceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangingAndSidelinkPositioningServiceInformationIeComposition.watch : Watch rangingAndSidelinkPositioningServiceInformationIeComposition where read := elements "Ranging and Sidelink Positioning Service Information" rangingAndSidelinkPositioningServiceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rangingAndSidelinkPositioningServiceInformationIeSaysWhatIsSo : Rule (ElementSent "Ranging and Sidelink Positioning Service Information") where
  sources := [⟨"38.473", "9.3.1.331"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rangingAndSidelinkPositioningServiceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rangingAndSidelinkPositioningServiceInformationIeMeanings, s.2 = s.1
  respected := rangingAndSidelinkPositioningServiceInformationIeExample
  broken := { rangingAndSidelinkPositioningServiceInformationIeExample with facts := [{ what := "it is for the Ranging and Sidelink Positioning service of the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangingAndSidelinkPositioningServiceInformationIeSaysWhatIsSo.watch : Watch rangingAndSidelinkPositioningServiceInformationIeSaysWhatIsSo where read := elements "Ranging and Sidelink Positioning Service Information" rangingAndSidelinkPositioningServiceInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev rangingAndSidelinkPositioningServiceInformationIeUse : Rule (ElementHandled "Ranging and Sidelink Positioning Service Information") where
  sources := [⟨"38.473", "9.3.1.331"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due rangingAndSidelinkPositioningServiceInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due rangingAndSidelinkPositioningServiceInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := rangingAndSidelinkPositioningServiceInformationIeExample.ies, deed := { what := "applies the IE", yes := false, ie := ["RSPP Transport QoS Parameters"] } }
  broken := { receiver := "gNB-DU", ies := rangingAndSidelinkPositioningServiceInformationIeExample.ies, deed := { what := "applies the IE", ie := ["RSPP Transport QoS Parameters"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangingAndSidelinkPositioningServiceInformationIeUse.watch : Watch rangingAndSidelinkPositioningServiceInformationIeUse where read := elementsHandled "Ranging and Sidelink Positioning Service Information" rangingAndSidelinkPositioningServiceInformationIePlaces

/-! ## 9.3.1.332 RSPP Transport QoS Parameters -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rsppTransportQosParametersIeComposition : Rule (ElementSent "RSPP Transport QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.332"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rsppTransportQosParametersIeTable x.ies = [] ∧ outsideIn rsppTransportQosParametersIeTable x.ies = [] ∧ invalidIn rsppTransportQosParametersIeTable x.ies = [] ∧ misassignedIn rsppTransportQosParametersIeTable x.criticality = []
  respected := rsppTransportQosParametersIeExample
  broken := { rsppTransportQosParametersIeExample with ies := rsppTransportQosParametersIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rsppTransportQosParametersIeComposition.watch : Watch rsppTransportQosParametersIeComposition where read := elements "RSPP Transport QoS Parameters" rsppTransportQosParametersIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rsppTransportQosParametersIeSaysWhatIsSo : Rule (ElementSent "RSPP Transport QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.332"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rsppTransportQosParametersIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rsppTransportQosParametersIeMeanings, s.2 = s.1
  respected := rsppTransportQosParametersIeExample
  broken := { rsppTransportQosParametersIeExample with facts := [{ what := "these are the QoS parameters of the RSPP transport", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rsppTransportQosParametersIeSaysWhatIsSo.watch : Watch rsppTransportQosParametersIeSaysWhatIsSo where read := elements "RSPP Transport QoS Parameters" rsppTransportQosParametersIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev rsppTransportQosParametersIeUse : Rule (ElementHandled "RSPP Transport QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.332"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due rsppTransportQosParametersIeDuties ≠ []
  demands x := ∀ yes ∈ x.due rsppTransportQosParametersIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := rsppTransportQosParametersIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", yes := false, ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates"], place := [1] } }
  broken := { receiver := "gNB-DU", ies := rsppTransportQosParametersIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", ie := ["RSPP Transport QoS Flow List", "RSPP Transport Bit Rates"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rsppTransportQosParametersIeUse.watch : Watch rsppTransportQosParametersIeUse where read := elementsHandled "RSPP Transport QoS Parameters" rsppTransportQosParametersIePlaces

end FiveG.F1ap
