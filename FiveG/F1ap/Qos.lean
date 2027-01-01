import FiveG.F1ap.QosTables

/-! F1AP, QoS of flows and bearers: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.19 E-UTRAN QoS -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev eUtranQosIeComposition : Rule (ElementSent "E-UTRAN QoS") where
  sources := [⟨"38.473", "9.3.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn eUtranQosIeTable x.ies = [] ∧ outsideIn eUtranQosIeTable x.ies = [] ∧ invalidIn eUtranQosIeTable x.ies = [] ∧ misassignedIn eUtranQosIeTable x.criticality = []
  respected := eUtranQosIeExample
  broken := { eUtranQosIeExample with ies := eUtranQosIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtranQosIeComposition.watch : Watch eUtranQosIeComposition where read := elements "E-UTRAN QoS" eUtranQosIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev eUtranQosIeIesInTheirCase : Rule (ElementSent "E-UTRAN QoS") where
  sources := [⟨"38.473", "9.3.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ eUtranQosIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld eUtranQosIeConditions = [] ∧ x.uncalled eUtranQosIeConditions = []
  respected := eUtranQosIeExample
  broken := { eUtranQosIeExample with ies := [num "QCI" 1, num "Allocation and Retention Priority" 7], facts := [{ what := "the bearer is a GBR one" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtranQosIeIesInTheirCase.watch : Watch eUtranQosIeIesInTheirCase where read := elements "E-UTRAN QoS" eUtranQosIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev eUtranQosIeSaysWhatIsSo : Rule (ElementSent "E-UTRAN QoS") where
  sources := [⟨"38.473", "9.3.1.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eUtranQosIeMeanings ≠ []
  demands x := ∀ s ∈ x.said eUtranQosIeMeanings, s.2 = s.1
  respected := eUtranQosIeExample
  broken := { eUtranQosIeExample with facts := [{ what := "this is the QoS of a DRB or of a BH RLC channel, for the EN-DC case", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtranQosIeSaysWhatIsSo.watch : Watch eUtranQosIeSaysWhatIsSo where read := elements "E-UTRAN QoS" eUtranQosIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev eUtranQosIeUse : Rule (ElementHandled "E-UTRAN QoS") where
  sources := [⟨"38.473", "9.3.1.19"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due eUtranQosIeDuties ≠ []
  demands x := ∀ yes ∈ x.due eUtranQosIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := eUtranQosIeExample.ies, deed := { what := "uses the IE though the bearer is not a GBR one", yes := false, ie := ["GBR QoS Information"] } }
  broken := { receiver := "gNB-DU", ies := eUtranQosIeExample.ies, deed := { what := "uses the IE though the bearer is not a GBR one", ie := ["GBR QoS Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtranQosIeUse.watch : Watch eUtranQosIeUse where read := elementsHandled "E-UTRAN QoS" eUtranQosIePlaces

/-! ## 9.3.1.20 Allocation and Retention Priority -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev allocationAndRetentionPriorityIeComposition : Rule (ElementSent "Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn allocationAndRetentionPriorityIeTable x.ies = [] ∧ outsideIn allocationAndRetentionPriorityIeTable x.ies = [] ∧ invalidIn allocationAndRetentionPriorityIeTable x.ies = [] ∧ misassignedIn allocationAndRetentionPriorityIeTable x.criticality = []
  respected := allocationAndRetentionPriorityIeExample
  broken := { allocationAndRetentionPriorityIeExample with ies := allocationAndRetentionPriorityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationAndRetentionPriorityIeComposition.watch : Watch allocationAndRetentionPriorityIeComposition where read := elements "Allocation and Retention Priority" allocationAndRetentionPriorityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev allocationAndRetentionPriorityIeSaysWhatIsSo : Rule (ElementSent "Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said allocationAndRetentionPriorityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said allocationAndRetentionPriorityIeMeanings, s.2 = s.1
  respected := allocationAndRetentionPriorityIeExample
  broken := { allocationAndRetentionPriorityIeExample with facts := [{ what := "this is how much the E-RAB matters beside other ones when radio access bearers are allocated and kept", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationAndRetentionPriorityIeSaysWhatIsSo.watch : Watch allocationAndRetentionPriorityIeSaysWhatIsSo where read := elements "Allocation and Retention Priority" allocationAndRetentionPriorityIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev allocationAndRetentionPriorityIeUse : Rule (ElementHandled "Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due allocationAndRetentionPriorityIeDuties ≠ []
  demands x := ∀ yes ∈ x.due allocationAndRetentionPriorityIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "lets the E-RAB pre-empt other E-RABs", yes := false, ie := ["Pre-emption Capability"] } }
  broken := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "lets the E-RAB pre-empt other E-RABs", ie := ["Pre-emption Capability"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationAndRetentionPriorityIeUse.watch : Watch allocationAndRetentionPriorityIeUse where read := elementsHandled "Allocation and Retention Priority" allocationAndRetentionPriorityIePlaces

/-- What the clause allows the receiver to do. -/
abbrev allocationAndRetentionPriorityIeUseAllowed : Rule (ElementHandled "Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.20"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.due allocationAndRetentionPriorityIeLiberties ≠ []
  demands x := ∀ yes ∈ x.due allocationAndRetentionPriorityIeLiberties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "lets other E-RABs pre-empt the E-RAB", ie := ["Pre-emption Vulnerability"] } }
  broken := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "lets other E-RABs pre-empt the E-RAB", yes := false, ie := ["Pre-emption Vulnerability"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationAndRetentionPriorityIeUseAllowed.watch : Watch allocationAndRetentionPriorityIeUseAllowed where read := elementsHandled "Allocation and Retention Priority" allocationAndRetentionPriorityIePlaces

/-- What the receiver does when an IE is a certain number. -/
abbrev allocationAndRetentionPriorityIeUseOfNumber : Rule (ElementHandled "Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.dueByNumber allocationAndRetentionPriorityIeNumberDuties ≠ []
  demands x := ∀ yes ∈ x.dueByNumber allocationAndRetentionPriorityIeNumberDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "treats the value 0 as a logical error", ie := ["Priority Level"] } }
  broken := { receiver := "gNB-DU", ies := allocationAndRetentionPriorityIeExample.ies, deed := { what := "treats the value 0 as a logical error", yes := false, ie := ["Priority Level"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationAndRetentionPriorityIeUseOfNumber.watch : Watch allocationAndRetentionPriorityIeUseOfNumber where read := elementsHandled "Allocation and Retention Priority" allocationAndRetentionPriorityIePlaces

/-! ## 9.3.1.21 GBR QoS Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gbrQosInformationIeComposition : Rule (ElementSent "GBR QoS Information") where
  sources := [⟨"38.473", "9.3.1.21"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn gbrQosInformationIeTable x.ies = [] ∧ outsideIn gbrQosInformationIeTable x.ies = [] ∧ invalidIn gbrQosInformationIeTable x.ies = [] ∧ misassignedIn gbrQosInformationIeTable x.criticality = []
  respected := gbrQosInformationIeExample
  broken := { gbrQosInformationIeExample with ies := gbrQosInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrQosInformationIeComposition.watch : Watch gbrQosInformationIeComposition where read := elements "GBR QoS Information" gbrQosInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gbrQosInformationIeSaysWhatIsSo : Rule (ElementSent "GBR QoS Information") where
  sources := [⟨"38.473", "9.3.1.21"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gbrQosInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gbrQosInformationIeMeanings, s.2 = s.1
  respected := gbrQosInformationIeExample
  broken := { gbrQosInformationIeExample with facts := [{ what := "these are the greatest and the guaranteed bit rates of a GBR E-RAB, for both directions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrQosInformationIeSaysWhatIsSo.watch : Watch gbrQosInformationIeSaysWhatIsSo where read := elements "GBR QoS Information" gbrQosInformationIePlaces

/-! ## 9.3.1.22 Bit Rate -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bitRateIeComposition : Rule (ElementSent "Bit Rate") where
  sources := [⟨"38.473", "9.3.1.22"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn bitRateIeTable x.ies = [] ∧ outsideIn bitRateIeTable x.ies = [] ∧ invalidIn bitRateIeTable x.ies = [] ∧ misassignedIn bitRateIeTable x.criticality = []
  respected := bitRateIeExample
  broken := { bitRateIeExample with ies := bitRateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitRateIeComposition.watch : Watch bitRateIeComposition where read := elements "Bit Rate" bitRateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bitRateIeSaysWhatIsSo : Rule (ElementSent "Bit Rate") where
  sources := [⟨"38.473", "9.3.1.22"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said bitRateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bitRateIeMeanings, s.2 = s.1
  respected := bitRateIeExample
  broken := { bitRateIeExample with facts := [{ what := "it is the number of bits that the NG-RAN delivers in UL, or that are delivered to it in DL, in a time, divided by this time", yes := false, ie := ["Bit Rate"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitRateIeSaysWhatIsSo.watch : Watch bitRateIeSaysWhatIsSo where read := elements "Bit Rate" bitRateIePlaces

/-! ## 9.3.1.45 QoS Flow Level QoS Parameters -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev qosFlowLevelQosParametersIeComposition : Rule (ElementSent "QoS Flow Level QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.45"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn qosFlowLevelQosParametersIeTable x.ies = [] ∧ outsideIn qosFlowLevelQosParametersIeTable x.ies = [] ∧ invalidIn qosFlowLevelQosParametersIeTable x.ies = [] ∧ misassignedIn qosFlowLevelQosParametersIeTable x.criticality = []
  respected := qosFlowLevelQosParametersIeExample
  broken := { qosFlowLevelQosParametersIeExample with ies := qosFlowLevelQosParametersIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowLevelQosParametersIeComposition.watch : Watch qosFlowLevelQosParametersIeComposition where read := elements "QoS Flow Level QoS Parameters" qosFlowLevelQosParametersIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev qosFlowLevelQosParametersIeIesInTheirCase : Rule (ElementSent "QoS Flow Level QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.45"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ qosFlowLevelQosParametersIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld qosFlowLevelQosParametersIeConditions = [] ∧ x.uncalled qosFlowLevelQosParametersIeConditions = []
  respected := qosFlowLevelQosParametersIeExample
  broken := { qosFlowLevelQosParametersIeExample with ies := [group "Non-dynamic 5QI" [num "Non Dynamic 5QI Descriptor" 7], num "NG-RAN Allocation and Retention Priority" 7], facts := [{ what := "the QoS flow is a GBR one" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowLevelQosParametersIeIesInTheirCase.watch : Watch qosFlowLevelQosParametersIeIesInTheirCase where read := elements "QoS Flow Level QoS Parameters" qosFlowLevelQosParametersIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev qosFlowLevelQosParametersIeSaysWhatIsSo : Rule (ElementSent "QoS Flow Level QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.45"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qosFlowLevelQosParametersIeMeanings ≠ []
  demands x := ∀ s ∈ x.said qosFlowLevelQosParametersIeMeanings, s.2 = s.1
  respected := qosFlowLevelQosParametersIeExample
  broken := { qosFlowLevelQosParametersIeExample with facts := [{ what := "this is the QoS of a QoS flow, of a DRB, of a BH RLC channel, of a Uu Relay RLC channel, of a PC5 Relay RLC channel or of an MRB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowLevelQosParametersIeSaysWhatIsSo.watch : Watch qosFlowLevelQosParametersIeSaysWhatIsSo where read := elements "QoS Flow Level QoS Parameters" qosFlowLevelQosParametersIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev qosFlowLevelQosParametersIeUse : Rule (ElementHandled "QoS Flow Level QoS Parameters") where
  sources := [⟨"38.473", "9.3.1.45"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due qosFlowLevelQosParametersIeDuties ≠ []
  demands x := ∀ yes ∈ x.due qosFlowLevelQosParametersIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := qosFlowLevelQosParametersIeExample.ies, deed := { what := "uses the IE though the QoS flow is not a GBR one", yes := false, ie := ["GBR QoS Flow Information"] } }
  broken := { receiver := "gNB-DU", ies := qosFlowLevelQosParametersIeExample.ies, deed := { what := "uses the IE though the QoS flow is not a GBR one", ie := ["GBR QoS Flow Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowLevelQosParametersIeUse.watch : Watch qosFlowLevelQosParametersIeUse where read := elementsHandled "QoS Flow Level QoS Parameters" qosFlowLevelQosParametersIePlaces

/-! ## 9.3.1.46 GBR QoS Flow Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gbrQosFlowInformationIeComposition : Rule (ElementSent "GBR QoS Flow Information") where
  sources := [⟨"38.473", "9.3.1.46"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn gbrQosFlowInformationIeTable x.ies = [] ∧ outsideIn gbrQosFlowInformationIeTable x.ies = [] ∧ invalidIn gbrQosFlowInformationIeTable x.ies = [] ∧ misassignedIn gbrQosFlowInformationIeTable x.criticality = []
  respected := gbrQosFlowInformationIeExample
  broken := { gbrQosFlowInformationIeExample with ies := gbrQosFlowInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrQosFlowInformationIeComposition.watch : Watch gbrQosFlowInformationIeComposition where read := elements "GBR QoS Flow Information" gbrQosFlowInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev gbrQosFlowInformationIeIesInTheirCase : Rule (ElementSent "GBR QoS Flow Information") where
  sources := [⟨"38.473", "9.3.1.46"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ gbrQosFlowInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld gbrQosFlowInformationIeConditions = [] ∧ x.uncalled gbrQosFlowInformationIeConditions = []
  respected := gbrQosFlowInformationIeExample
  broken := { gbrQosFlowInformationIeExample with ies := [num "Maximum Flow Bit Rate Downlink" 1, num "Maximum Flow Bit Rate Uplink" 1, num "Guaranteed Flow Bit Rate Downlink" 1, num "Guaranteed Flow Bit Rate Uplink" 1, group "Monitoring Request on Available Bitrate" [word "Monitoring Request" "dl"]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrQosFlowInformationIeIesInTheirCase.watch : Watch gbrQosFlowInformationIeIesInTheirCase where read := elements "GBR QoS Flow Information" gbrQosFlowInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gbrQosFlowInformationIeSaysWhatIsSo : Rule (ElementSent "GBR QoS Flow Information") where
  sources := [⟨"38.473", "9.3.1.46"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gbrQosFlowInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gbrQosFlowInformationIeMeanings, s.2 = s.1
  respected := gbrQosFlowInformationIeExample
  broken := { gbrQosFlowInformationIeExample with facts := [{ what := "these are the QoS parameters of a GBR QoS flow or of a GBR bearer, for both directions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrQosFlowInformationIeSaysWhatIsSo.watch : Watch gbrQosFlowInformationIeSaysWhatIsSo where read := elements "GBR QoS Flow Information" gbrQosFlowInformationIePlaces

/-! ## 9.3.1.47 Dynamic 5QI Descriptor -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev dynamic5qiDescriptorIeComposition : Rule (ElementSent "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn dynamic5qiDescriptorIeTable x.ies = [] ∧ outsideIn dynamic5qiDescriptorIeTable x.ies = [] ∧ invalidIn dynamic5qiDescriptorIeTable x.ies = [] ∧ misassignedIn dynamic5qiDescriptorIeTable x.criticality = []
  respected := dynamic5qiDescriptorIeExample
  broken := { dynamic5qiDescriptorIeExample with ies := dynamic5qiDescriptorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeComposition.watch : Watch dynamic5qiDescriptorIeComposition where read := elements "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev dynamic5qiDescriptorIeIesInTheirCase : Rule (ElementSent "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dynamic5qiDescriptorIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld dynamic5qiDescriptorIeConditions = [] ∧ x.uncalled dynamic5qiDescriptorIeConditions = []
  respected := dynamic5qiDescriptorIeExample
  broken := { dynamic5qiDescriptorIeExample with ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "Averaging Window" 1, num "Maximum Data Burst Volume" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeIesInTheirCase.watch : Watch dynamic5qiDescriptorIeIesInTheirCase where read := elements "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-- The IE is there when the clause calls for it; of the other cases the clause says nothing. -/
abbrev dynamic5qiDescriptorIeIesWhenCalled : Rule (ElementSent "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dynamic5qiDescriptorIeCalled, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := x.withheld dynamic5qiDescriptorIeCalled = []
  respected := dynamic5qiDescriptorIeExample
  broken := { dynamic5qiDescriptorIeExample with ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, word "Delay Critical" "delay critical", num "Averaging Window" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeIesWhenCalled.watch : Watch dynamic5qiDescriptorIeIesWhenCalled where read := elements "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-- In this case the IE may be there. -/
abbrev dynamic5qiDescriptorIeIesAllowed : Rule (ElementSent "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ dynamic5qiDescriptorIeAllowed, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := ∃ c ∈ dynamic5qiDescriptorIeAllowed, (true, true) ∈ c.cases x.toMessageSent
  respected := dynamic5qiDescriptorIeExample
  broken := { dynamic5qiDescriptorIeExample with ies := [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, word "Delay Critical" "delay critical", num "Averaging Window" 1, num "Maximum Data Burst Volume" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeIesAllowed.watch : Watch dynamic5qiDescriptorIeIesAllowed where read := elements "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev dynamic5qiDescriptorIeSaysWhatIsSo : Rule (ElementSent "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said dynamic5qiDescriptorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said dynamic5qiDescriptorIeMeanings, s.2 = s.1
  respected := dynamic5qiDescriptorIeExample
  broken := { dynamic5qiDescriptorIeExample with facts := [{ what := "these are the QoS characteristics of a 5QI that is not standardized or not pre-configured, for both directions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeSaysWhatIsSo.watch : Watch dynamic5qiDescriptorIeSaysWhatIsSo where read := elements "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev dynamic5qiDescriptorIeUse : Rule (ElementHandled "Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.47"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due dynamic5qiDescriptorIeDuties ≠ []
  demands x := ∀ yes ∈ x.due dynamic5qiDescriptorIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := dynamic5qiDescriptorIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Packet Delay Budget"] } }
  broken := { receiver := "gNB-DU", ies := dynamic5qiDescriptorIeExample.ies, deed := { what := "uses the IE", ie := ["Packet Delay Budget"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamic5qiDescriptorIeUse.watch : Watch dynamic5qiDescriptorIeUse where read := elementsHandled "Dynamic 5QI Descriptor" dynamic5qiDescriptorIePlaces

/-! ## 9.3.1.48 NG-RAN Allocation and Retention Priority -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ngRanAllocationAndRetentionPriorityIeComposition : Rule (ElementSent "NG-RAN Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.48"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ngRanAllocationAndRetentionPriorityIeTable x.ies = [] ∧ outsideIn ngRanAllocationAndRetentionPriorityIeTable x.ies = [] ∧ invalidIn ngRanAllocationAndRetentionPriorityIeTable x.ies = [] ∧ misassignedIn ngRanAllocationAndRetentionPriorityIeTable x.criticality = []
  respected := ngRanAllocationAndRetentionPriorityIeExample
  broken := { ngRanAllocationAndRetentionPriorityIeExample with ies := ngRanAllocationAndRetentionPriorityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAllocationAndRetentionPriorityIeComposition.watch : Watch ngRanAllocationAndRetentionPriorityIeComposition where read := elements "NG-RAN Allocation and Retention Priority" ngRanAllocationAndRetentionPriorityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ngRanAllocationAndRetentionPriorityIeSaysWhatIsSo : Rule (ElementSent "NG-RAN Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.48"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ngRanAllocationAndRetentionPriorityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ngRanAllocationAndRetentionPriorityIeMeanings, s.2 = s.1
  respected := ngRanAllocationAndRetentionPriorityIeExample
  broken := { ngRanAllocationAndRetentionPriorityIeExample with facts := [{ what := "this is how much a QoS flow or a DRB matters beside other ones when NG-RAN resources are allocated and kept", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAllocationAndRetentionPriorityIeSaysWhatIsSo.watch : Watch ngRanAllocationAndRetentionPriorityIeSaysWhatIsSo where read := elements "NG-RAN Allocation and Retention Priority" ngRanAllocationAndRetentionPriorityIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev ngRanAllocationAndRetentionPriorityIeUse : Rule (ElementHandled "NG-RAN Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.48"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ngRanAllocationAndRetentionPriorityIeDuties ≠ []
  demands x := ∀ yes ∈ x.due ngRanAllocationAndRetentionPriorityIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := ngRanAllocationAndRetentionPriorityIeExample.ies, deed := { what := "lets the QoS flow pre-empt other QoS flows", yes := false, ie := ["Pre-emption Capability"] } }
  broken := { receiver := "gNB-DU", ies := ngRanAllocationAndRetentionPriorityIeExample.ies, deed := { what := "lets the QoS flow pre-empt other QoS flows", ie := ["Pre-emption Capability"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAllocationAndRetentionPriorityIeUse.watch : Watch ngRanAllocationAndRetentionPriorityIeUse where read := elementsHandled "NG-RAN Allocation and Retention Priority" ngRanAllocationAndRetentionPriorityIePlaces

/-- What the clause allows the receiver to do. -/
abbrev ngRanAllocationAndRetentionPriorityIeUseAllowed : Rule (ElementHandled "NG-RAN Allocation and Retention Priority") where
  sources := [⟨"38.473", "9.3.1.48"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.due ngRanAllocationAndRetentionPriorityIeLiberties ≠ []
  demands x := ∀ yes ∈ x.due ngRanAllocationAndRetentionPriorityIeLiberties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := ngRanAllocationAndRetentionPriorityIeExample.ies, deed := { what := "lets other QoS flows pre-empt the QoS flow", ie := ["Pre-emption Vulnerability"] } }
  broken := { receiver := "gNB-DU", ies := ngRanAllocationAndRetentionPriorityIeExample.ies, deed := { what := "lets other QoS flows pre-empt the QoS flow", yes := false, ie := ["Pre-emption Vulnerability"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngRanAllocationAndRetentionPriorityIeUseAllowed.watch : Watch ngRanAllocationAndRetentionPriorityIeUseAllowed where read := elementsHandled "NG-RAN Allocation and Retention Priority" ngRanAllocationAndRetentionPriorityIePlaces

/-! ## 9.3.1.49 Non Dynamic 5QI Descriptor -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nonDynamic5qiDescriptorIeComposition : Rule (ElementSent "Non Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.49"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nonDynamic5qiDescriptorIeTable x.ies = [] ∧ outsideIn nonDynamic5qiDescriptorIeTable x.ies = [] ∧ invalidIn nonDynamic5qiDescriptorIeTable x.ies = [] ∧ misassignedIn nonDynamic5qiDescriptorIeTable x.criticality = []
  respected := nonDynamic5qiDescriptorIeExample
  broken := { nonDynamic5qiDescriptorIeExample with ies := nonDynamic5qiDescriptorIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamic5qiDescriptorIeComposition.watch : Watch nonDynamic5qiDescriptorIeComposition where read := elements "Non Dynamic 5QI Descriptor" nonDynamic5qiDescriptorIePlaces

/-- In this case the IE may be there. -/
abbrev nonDynamic5qiDescriptorIeIesAllowed : Rule (ElementSent "Non Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.49"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ nonDynamic5qiDescriptorIeAllowed, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := ∃ c ∈ nonDynamic5qiDescriptorIeAllowed, (true, true) ∈ c.cases x.toMessageSent
  respected := nonDynamic5qiDescriptorIeExample
  broken := { nonDynamic5qiDescriptorIeExample with ies := [num "5QI" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "GBR QoS Flow Information" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamic5qiDescriptorIeIesAllowed.watch : Watch nonDynamic5qiDescriptorIeIesAllowed where read := elements "Non Dynamic 5QI Descriptor" nonDynamic5qiDescriptorIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nonDynamic5qiDescriptorIeSaysWhatIsSo : Rule (ElementSent "Non Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.49"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nonDynamic5qiDescriptorIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nonDynamic5qiDescriptorIeMeanings, s.2 = s.1
  respected := nonDynamic5qiDescriptorIeExample
  broken := { nonDynamic5qiDescriptorIeExample with facts := [{ what := "these are the QoS characteristics of a standardized or pre-configured 5QI, for both directions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamic5qiDescriptorIeSaysWhatIsSo.watch : Watch nonDynamic5qiDescriptorIeSaysWhatIsSo where read := elements "Non Dynamic 5QI Descriptor" nonDynamic5qiDescriptorIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev nonDynamic5qiDescriptorIeUse : Rule (ElementHandled "Non Dynamic 5QI Descriptor") where
  sources := [⟨"38.473", "9.3.1.49"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due nonDynamic5qiDescriptorIeDuties ≠ []
  demands x := ∀ yes ∈ x.due nonDynamic5qiDescriptorIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := nonDynamic5qiDescriptorIeExample2.ies, deed := { what := "uses the IE", yes := false, ie := ["CN Packet Delay Budget Downlink"] } }
  broken := { receiver := "gNB-DU", ies := nonDynamic5qiDescriptorIeExample2.ies, deed := { what := "uses the IE", ie := ["CN Packet Delay Budget Downlink"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonDynamic5qiDescriptorIeUse.watch : Watch nonDynamic5qiDescriptorIeUse where read := elementsHandled "Non Dynamic 5QI Descriptor" nonDynamic5qiDescriptorIePlaces

/-! ## 9.3.1.50 Maximum Packet Loss Rate -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev maximumPacketLossRateIeComposition : Rule (ElementSent "Maximum Packet Loss Rate") where
  sources := [⟨"38.473", "9.3.1.50"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn maximumPacketLossRateIeTable x.ies = [] ∧ outsideIn maximumPacketLossRateIeTable x.ies = [] ∧ invalidIn maximumPacketLossRateIeTable x.ies = [] ∧ misassignedIn maximumPacketLossRateIeTable x.criticality = []
  respected := maximumPacketLossRateIeExample
  broken := { maximumPacketLossRateIeExample with ies := maximumPacketLossRateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximumPacketLossRateIeComposition.watch : Watch maximumPacketLossRateIeComposition where read := elements "Maximum Packet Loss Rate" maximumPacketLossRateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev maximumPacketLossRateIeSaysWhatIsSo : Rule (ElementSent "Maximum Packet Loss Rate") where
  sources := [⟨"38.473", "9.3.1.50"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said maximumPacketLossRateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said maximumPacketLossRateIeMeanings, s.2 = s.1
  respected := maximumPacketLossRateIeExample
  broken := { maximumPacketLossRateIeExample with facts := [{ what := "this is the maximum packet loss rate: lost packets for a thousand sent", yes := false, ie := ["Maximum Packet Loss Rate"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximumPacketLossRateIeSaysWhatIsSo.watch : Watch maximumPacketLossRateIeSaysWhatIsSo where read := elements "Maximum Packet Loss Rate" maximumPacketLossRateIePlaces

/-! ## 9.3.1.51 Packet Delay Budget -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev packetDelayBudgetIeComposition : Rule (ElementSent "Packet Delay Budget") where
  sources := [⟨"38.473", "9.3.1.51"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn packetDelayBudgetIeTable x.ies = [] ∧ outsideIn packetDelayBudgetIeTable x.ies = [] ∧ invalidIn packetDelayBudgetIeTable x.ies = [] ∧ misassignedIn packetDelayBudgetIeTable x.criticality = []
  respected := packetDelayBudgetIeExample
  broken := { packetDelayBudgetIeExample with ies := packetDelayBudgetIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetDelayBudgetIeComposition.watch : Watch packetDelayBudgetIeComposition where read := elements "Packet Delay Budget" packetDelayBudgetIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev packetDelayBudgetIeSaysWhatIsSo : Rule (ElementSent "Packet Delay Budget") where
  sources := [⟨"38.473", "9.3.1.51"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said packetDelayBudgetIeMeanings ≠ []
  demands x := ∀ s ∈ x.said packetDelayBudgetIeMeanings, s.2 = s.1
  respected := packetDelayBudgetIeExample
  broken := { packetDelayBudgetIeExample with facts := [{ what := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.5 ms", yes := false, ie := ["Packet Delay Budget"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetDelayBudgetIeSaysWhatIsSo.watch : Watch packetDelayBudgetIeSaysWhatIsSo where read := elements "Packet Delay Budget" packetDelayBudgetIePlaces

/-! ## 9.3.1.52 Packet Error Rate -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev packetErrorRateIeComposition : Rule (ElementSent "Packet Error Rate") where
  sources := [⟨"38.473", "9.3.1.52"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn packetErrorRateIeTable x.ies = [] ∧ outsideIn packetErrorRateIeTable x.ies = [] ∧ invalidIn packetErrorRateIeTable x.ies = [] ∧ misassignedIn packetErrorRateIeTable x.criticality = []
  respected := packetErrorRateIeExample
  broken := { packetErrorRateIeExample with ies := packetErrorRateIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetErrorRateIeComposition.watch : Watch packetErrorRateIeComposition where read := elements "Packet Error Rate" packetErrorRateIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev packetErrorRateIeSaysWhatIsSo : Rule (ElementSent "Packet Error Rate") where
  sources := [⟨"38.473", "9.3.1.52"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said packetErrorRateIeMeanings ≠ []
  demands x := ∀ s ∈ x.said packetErrorRateIeMeanings, s.2 = s.1
  respected := packetErrorRateIeExample
  broken := { packetErrorRateIeExample with facts := [{ what := "the packet error rate of the QoS flow is the Scalar times ten to the power of minus the Exponent", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetErrorRateIeSaysWhatIsSo.watch : Watch packetErrorRateIeSaysWhatIsSo where read := elements "Packet Error Rate" packetErrorRateIePlaces

/-! ## 9.3.1.53 Averaging Window -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev averagingWindowIeComposition : Rule (ElementSent "Averaging Window") where
  sources := [⟨"38.473", "9.3.1.53"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn averagingWindowIeTable x.ies = [] ∧ outsideIn averagingWindowIeTable x.ies = [] ∧ invalidIn averagingWindowIeTable x.ies = [] ∧ misassignedIn averagingWindowIeTable x.criticality = []
  respected := averagingWindowIeExample
  broken := { averagingWindowIeExample with ies := averagingWindowIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowIeComposition.watch : Watch averagingWindowIeComposition where read := elements "Averaging Window" averagingWindowIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev averagingWindowIeSaysWhatIsSo : Rule (ElementSent "Averaging Window") where
  sources := [⟨"38.473", "9.3.1.53"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said averagingWindowIeMeanings ≠ []
  demands x := ∀ s ∈ x.said averagingWindowIeMeanings, s.2 = s.1
  respected := averagingWindowIeExample
  broken := { averagingWindowIeExample with facts := [{ what := "this is the averaging window of a QoS flow, in ms", yes := false, ie := ["Averaging Window"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowIeSaysWhatIsSo.watch : Watch averagingWindowIeSaysWhatIsSo where read := elements "Averaging Window" averagingWindowIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev averagingWindowIeUse : Rule (ElementHandled "Averaging Window") where
  sources := [⟨"38.473", "9.3.1.53"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due averagingWindowIeDuties ≠ []
  demands x := ∀ yes ∈ x.due averagingWindowIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := averagingWindowIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", yes := false, ie := ["Averaging Window"] } }
  broken := { receiver := "gNB-DU", ies := averagingWindowIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a GBR one", ie := ["Averaging Window"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowIeUse.watch : Watch averagingWindowIeUse where read := elementsHandled "Averaging Window" averagingWindowIePlaces

/-! ## 9.3.1.54 Maximum Data Burst Volume -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev maximumDataBurstVolumeIeComposition : Rule (ElementSent "Maximum Data Burst Volume") where
  sources := [⟨"38.473", "9.3.1.54"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn maximumDataBurstVolumeIeTable x.ies = [] ∧ outsideIn maximumDataBurstVolumeIeTable x.ies = [] ∧ invalidIn maximumDataBurstVolumeIeTable x.ies = [] ∧ misassignedIn maximumDataBurstVolumeIeTable x.criticality = []
  respected := maximumDataBurstVolumeIeExample
  broken := { maximumDataBurstVolumeIeExample with ies := maximumDataBurstVolumeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximumDataBurstVolumeIeComposition.watch : Watch maximumDataBurstVolumeIeComposition where read := elements "Maximum Data Burst Volume" maximumDataBurstVolumeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev maximumDataBurstVolumeIeSaysWhatIsSo : Rule (ElementSent "Maximum Data Burst Volume") where
  sources := [⟨"38.473", "9.3.1.54"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said maximumDataBurstVolumeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said maximumDataBurstVolumeIeMeanings, s.2 = s.1
  respected := maximumDataBurstVolumeIeExample
  broken := { maximumDataBurstVolumeIeExample with facts := [{ what := "this is the maximum data burst volume of a QoS flow", yes := false, ie := ["Maximum Data Burst Volume"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximumDataBurstVolumeIeSaysWhatIsSo.watch : Watch maximumDataBurstVolumeIeSaysWhatIsSo where read := elements "Maximum Data Burst Volume" maximumDataBurstVolumeIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev maximumDataBurstVolumeIeUse : Rule (ElementHandled "Maximum Data Burst Volume") where
  sources := [⟨"38.473", "9.3.1.54"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due maximumDataBurstVolumeIeDuties ≠ []
  demands x := ∀ yes ∈ x.due maximumDataBurstVolumeIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := maximumDataBurstVolumeIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a delay critical GBR one", yes := false, ie := ["Maximum Data Burst Volume"] } }
  broken := { receiver := "gNB-DU", ies := maximumDataBurstVolumeIeExample.ies, deed := { what := "applies the IE though the QoS flow is not a delay critical GBR one", ie := ["Maximum Data Burst Volume"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximumDataBurstVolumeIeUse.watch : Watch maximumDataBurstVolumeIeUse where read := elementsHandled "Maximum Data Burst Volume" maximumDataBurstVolumeIePlaces

/-! ## 9.3.1.56 Notification Control -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev notificationControlIeComposition : Rule (ElementSent "Notification Control") where
  sources := [⟨"38.473", "9.3.1.56"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn notificationControlIeTable x.ies = [] ∧ outsideIn notificationControlIeTable x.ies = [] ∧ invalidIn notificationControlIeTable x.ies = [] ∧ misassignedIn notificationControlIeTable x.criticality = []
  respected := notificationControlIeExample
  broken := { notificationControlIeExample with ies := notificationControlIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationControlIeComposition.watch : Watch notificationControlIeComposition where read := elements "Notification Control" notificationControlIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev notificationControlIeSaysWhatIsSo : Rule (ElementSent "Notification Control") where
  sources := [⟨"38.473", "9.3.1.56"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said notificationControlIeMeanings ≠ []
  demands x := ∀ s ∈ x.said notificationControlIeMeanings, s.2 = s.1
  respected := notificationControlIeExample
  broken := { notificationControlIeExample with facts := [{ what := "the notification control of the DRB is active", yes := false, ie := ["Notification Control"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationControlIeSaysWhatIsSo.watch : Watch notificationControlIeSaysWhatIsSo where read := elements "Notification Control" notificationControlIePlaces

/-! ## 9.3.1.72 QoS Flow Mapping Indication -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev qosFlowMappingIndicationIeComposition : Rule (ElementSent "QoS Flow Mapping Indication") where
  sources := [⟨"38.473", "9.3.1.72"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn qosFlowMappingIndicationIeTable x.ies = [] ∧ outsideIn qosFlowMappingIndicationIeTable x.ies = [] ∧ invalidIn qosFlowMappingIndicationIeTable x.ies = [] ∧ misassignedIn qosFlowMappingIndicationIeTable x.criticality = []
  respected := qosFlowMappingIndicationIeExample
  broken := { qosFlowMappingIndicationIeExample with ies := qosFlowMappingIndicationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowMappingIndicationIeComposition.watch : Watch qosFlowMappingIndicationIeComposition where read := elements "QoS Flow Mapping Indication" qosFlowMappingIndicationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev qosFlowMappingIndicationIeSaysWhatIsSo : Rule (ElementSent "QoS Flow Mapping Indication") where
  sources := [⟨"38.473", "9.3.1.72"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qosFlowMappingIndicationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said qosFlowMappingIndicationIeMeanings, s.2 = s.1
  respected := qosFlowMappingIndicationIeExample
  broken := { qosFlowMappingIndicationIeExample with facts := [{ what := "only the uplink QoS flow is mapped to the DRB", yes := false, ie := ["QoS Flow Mapping Indication"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowMappingIndicationIeSaysWhatIsSo.watch : Watch qosFlowMappingIndicationIeSaysWhatIsSo where read := elements "QoS Flow Mapping Indication" qosFlowMappingIndicationIePlaces

/-! ## 9.3.1.123 Alternative QoS Parameters Set Index -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev alternativeQosParametersSetIndexIeComposition : Rule (ElementSent "Alternative QoS Parameters Set Index") where
  sources := [⟨"38.473", "9.3.1.123"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn alternativeQosParametersSetIndexIeTable x.ies = [] ∧ outsideIn alternativeQosParametersSetIndexIeTable x.ies = [] ∧ invalidIn alternativeQosParametersSetIndexIeTable x.ies = [] ∧ misassignedIn alternativeQosParametersSetIndexIeTable x.criticality = []
  respected := alternativeQosParametersSetIndexIeExample
  broken := { alternativeQosParametersSetIndexIeExample with ies := alternativeQosParametersSetIndexIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetIndexIeComposition.watch : Watch alternativeQosParametersSetIndexIeComposition where read := elements "Alternative QoS Parameters Set Index" alternativeQosParametersSetIndexIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev alternativeQosParametersSetIndexIeSaysWhatIsSo : Rule (ElementSent "Alternative QoS Parameters Set Index") where
  sources := [⟨"38.473", "9.3.1.123"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said alternativeQosParametersSetIndexIeMeanings ≠ []
  demands x := ∀ s ∈ x.said alternativeQosParametersSetIndexIeMeanings, s.2 = s.1
  respected := alternativeQosParametersSetIndexIeExample
  broken := { alternativeQosParametersSetIndexIeExample with facts := [{ what := "it is the index of an alternative QoS parameters set, by its priority: 1 is the highest, 8 the lowest", yes := false, ie := ["Alternative QoS Parameters Set Index"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetIndexIeSaysWhatIsSo.watch : Watch alternativeQosParametersSetIndexIeSaysWhatIsSo where read := elements "Alternative QoS Parameters Set Index" alternativeQosParametersSetIndexIePlaces

/-! ## 9.3.1.124 Alternative QoS Parameters Set Notify Index -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev alternativeQosParametersSetNotifyIndexIeComposition : Rule (ElementSent "Alternative QoS Parameters Set Notify Index") where
  sources := [⟨"38.473", "9.3.1.124"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn alternativeQosParametersSetNotifyIndexIeTable x.ies = [] ∧ outsideIn alternativeQosParametersSetNotifyIndexIeTable x.ies = [] ∧ invalidIn alternativeQosParametersSetNotifyIndexIeTable x.ies = [] ∧ misassignedIn alternativeQosParametersSetNotifyIndexIeTable x.criticality = []
  respected := alternativeQosParametersSetNotifyIndexIeExample
  broken := { alternativeQosParametersSetNotifyIndexIeExample with ies := alternativeQosParametersSetNotifyIndexIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetNotifyIndexIeComposition.watch : Watch alternativeQosParametersSetNotifyIndexIeComposition where read := elements "Alternative QoS Parameters Set Notify Index" alternativeQosParametersSetNotifyIndexIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev alternativeQosParametersSetNotifyIndexIeSaysWhatIsSo : Rule (ElementSent "Alternative QoS Parameters Set Notify Index") where
  sources := [⟨"38.473", "9.3.1.124"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said alternativeQosParametersSetNotifyIndexIeMeanings ≠ []
  demands x := ∀ s ∈ x.said alternativeQosParametersSetNotifyIndexIeMeanings, s.2 = s.1
  respected := alternativeQosParametersSetNotifyIndexIeExample
  broken := { alternativeQosParametersSetNotifyIndexIeExample with facts := [{ what := "it is the index, in the Alternative QoS Parameters Set List, of the set that can be fulfilled at present", yes := false, ie := ["Alternative QoS Parameters Set Notify Index"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetNotifyIndexIeSaysWhatIsSo.watch : Watch alternativeQosParametersSetNotifyIndexIeSaysWhatIsSo where read := elements "Alternative QoS Parameters Set Notify Index" alternativeQosParametersSetNotifyIndexIePlaces

/-! ## 9.3.1.125 Alternative QoS Parameters Set List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev alternativeQosParametersSetListIeComposition : Rule (ElementSent "Alternative QoS Parameters Set List") where
  sources := [⟨"38.473", "9.3.1.125"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn alternativeQosParametersSetListIeTable x.ies = [] ∧ outsideIn alternativeQosParametersSetListIeTable x.ies = [] ∧ invalidIn alternativeQosParametersSetListIeTable x.ies = [] ∧ misassignedIn alternativeQosParametersSetListIeTable x.criticality = []
  respected := alternativeQosParametersSetListIeExample
  broken := { alternativeQosParametersSetListIeExample with ies := alternativeQosParametersSetListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetListIeComposition.watch : Watch alternativeQosParametersSetListIeComposition where read := elements "Alternative QoS Parameters Set List" alternativeQosParametersSetListIePlaces

/-- In this case the IE may be there. -/
abbrev alternativeQosParametersSetListIeIesAllowed : Rule (ElementSent "Alternative QoS Parameters Set List") where
  sources := [⟨"38.473", "9.3.1.125"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ alternativeQosParametersSetListIeAllowed, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := ∃ c ∈ alternativeQosParametersSetListIeAllowed, (true, true) ∈ c.cases x.toMessageSent
  respected := alternativeQosParametersSetListIeExample
  broken := { alternativeQosParametersSetListIeExample with ies := [list "Alternative QoS Parameters Set Item" [[num "Alternative QoS Parameters Set Index" 1]], word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "Dynamic 5QI" [group "Dynamic 5QI Descriptor" [word "Delay Critical" "delay critical"]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetListIeIesAllowed.watch : Watch alternativeQosParametersSetListIeIesAllowed where read := elements "Alternative QoS Parameters Set List" alternativeQosParametersSetListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev alternativeQosParametersSetListIeSaysWhatIsSo : Rule (ElementSent "Alternative QoS Parameters Set List") where
  sources := [⟨"38.473", "9.3.1.125"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said alternativeQosParametersSetListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said alternativeQosParametersSetListIeMeanings, s.2 = s.1
  respected := alternativeQosParametersSetListIeExample
  broken := { alternativeQosParametersSetListIeExample with facts := [{ what := "with notification control, the gNB can say that it fulfils one of these sets when it cannot fulfil the QoS parameters that were asked for", yes := false, ie := ["Alternative QoS Parameters Set Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetListIeSaysWhatIsSo.watch : Watch alternativeQosParametersSetListIeSaysWhatIsSo where read := elements "Alternative QoS Parameters Set List" alternativeQosParametersSetListIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev alternativeQosParametersSetListIeUse : Rule (ElementHandled "Alternative QoS Parameters Set List") where
  sources := [⟨"38.473", "9.3.1.125"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due alternativeQosParametersSetListIeDuties ≠ []
  demands x := ∀ yes ∈ x.due alternativeQosParametersSetListIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := alternativeQosParametersSetListIeExample2.ies, deed := { what := "uses the IE", yes := false, ie := ["Alternative QoS Parameters Set Item", "Maximum Data Burst Volume"], place := [1] } }
  broken := { receiver := "gNB-DU", ies := alternativeQosParametersSetListIeExample2.ies, deed := { what := "uses the IE", ie := ["Alternative QoS Parameters Set Item", "Maximum Data Burst Volume"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeQosParametersSetListIeUse.watch : Watch alternativeQosParametersSetListIeUse where read := elementsHandled "Alternative QoS Parameters Set List" alternativeQosParametersSetListIePlaces

/-! ## 9.3.1.319 PDU Set QoS Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pduSetQosInformationIeComposition : Rule (ElementSent "PDU Set QoS Information") where
  sources := [⟨"38.473", "9.3.1.319"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pduSetQosInformationIeTable x.ies = [] ∧ outsideIn pduSetQosInformationIeTable x.ies = [] ∧ invalidIn pduSetQosInformationIeTable x.ies = [] ∧ misassignedIn pduSetQosInformationIeTable x.criticality = []
  respected := pduSetQosInformationIeExample
  broken := { pduSetQosInformationIeExample with ies := pduSetQosInformationIeExample.ies ++ pduSetQosInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetQosInformationIeComposition.watch : Watch pduSetQosInformationIeComposition where read := elements "PDU Set QoS Information" pduSetQosInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pduSetQosInformationIeSaysWhatIsSo : Rule (ElementSent "PDU Set QoS Information") where
  sources := [⟨"38.473", "9.3.1.319"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pduSetQosInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pduSetQosInformationIeMeanings, s.2 = s.1
  respected := pduSetQosInformationIeExample
  broken := { pduSetQosInformationIeExample with facts := [{ what := "this PDU Set QoS information applies to a QoS flow", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduSetQosInformationIeSaysWhatIsSo.watch : Watch pduSetQosInformationIeSaysWhatIsSo where read := elements "PDU Set QoS Information" pduSetQosInformationIePlaces

end FiveG.F1ap
