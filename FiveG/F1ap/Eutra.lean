import FiveG.F1ap.EutraTables

/-! F1AP, E-UTRA cells beside NR, RIM and timing: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.34 RAT-Frequency Priority Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ratFrequencyPriorityInformationIeComposition : Rule (ElementSent "RAT-Frequency Priority Information") where
  sources := [⟨"38.473", "9.3.1.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ratFrequencyPriorityInformationIeTable x.ies = [] ∧ outsideIn ratFrequencyPriorityInformationIeTable x.ies = [] ∧ invalidIn ratFrequencyPriorityInformationIeTable x.ies = [] ∧ misassignedIn ratFrequencyPriorityInformationIeTable x.criticality = []
  respected := ratFrequencyPriorityInformationIeExample
  broken := { ratFrequencyPriorityInformationIeExample with ies := ratFrequencyPriorityInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratFrequencyPriorityInformationIeComposition.watch : Watch ratFrequencyPriorityInformationIeComposition where read := elements "RAT-Frequency Priority Information" ratFrequencyPriorityInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ratFrequencyPriorityInformationIeSaysWhatIsSo : Rule (ElementSent "RAT-Frequency Priority Information") where
  sources := [⟨"38.473", "9.3.1.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ratFrequencyPriorityInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ratFrequencyPriorityInformationIeMeanings, s.2 = s.1
  respected := ratFrequencyPriorityInformationIeExample
  broken := { ratFrequencyPriorityInformationIeExample with facts := [{ what := "it is the Subscriber Profile ID for RAT/Frequency priority or the Index to RAT/Frequency Selection Priority, from which local configuration for RRM strategies is set", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratFrequencyPriorityInformationIeSaysWhatIsSo.watch : Watch ratFrequencyPriorityInformationIeSaysWhatIsSo where read := elements "RAT-Frequency Priority Information" ratFrequencyPriorityInformationIePlaces

/-! ## 9.3.1.64 Served E-UTRA Cell Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev servedEUtraCellInformationIeComposition : Rule (ElementSent "Served E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.64"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn servedEUtraCellInformationIeTable x.ies = [] ∧ outsideIn servedEUtraCellInformationIeTable x.ies = [] ∧ invalidIn servedEUtraCellInformationIeTable x.ies = [] ∧ misassignedIn servedEUtraCellInformationIeTable x.criticality = []
  respected := servedEUtraCellInformationIeExample
  broken := { servedEUtraCellInformationIeExample with ies := servedEUtraCellInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedEUtraCellInformationIeComposition.watch : Watch servedEUtraCellInformationIeComposition where read := elements "Served E-UTRA Cell Information" servedEUtraCellInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev servedEUtraCellInformationIeSaysWhatIsSo : Rule (ElementSent "Served E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.64"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said servedEUtraCellInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said servedEUtraCellInformationIeMeanings, s.2 = s.1
  respected := servedEUtraCellInformationIeExample
  broken := { servedEUtraCellInformationIeExample with facts := [{ what := "it is about a served E-UTRA cell, for sharing the spectrum between E-UTRA and NR", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedEUtraCellInformationIeSaysWhatIsSo.watch : Watch servedEUtraCellInformationIeSaysWhatIsSo where read := elements "Served E-UTRA Cell Information" servedEUtraCellInformationIePlaces

/-! ## 9.3.1.73 Resource Coordination Transfer Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev resourceCoordinationTransferInformationIeComposition : Rule (ElementSent "Resource Coordination Transfer Information") where
  sources := [⟨"38.473", "9.3.1.73"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn resourceCoordinationTransferInformationIeTable x.ies = [] ∧ outsideIn resourceCoordinationTransferInformationIeTable x.ies = [] ∧ invalidIn resourceCoordinationTransferInformationIeTable x.ies = [] ∧ misassignedIn resourceCoordinationTransferInformationIeTable x.criticality = []
  respected := resourceCoordinationTransferInformationIeExample
  broken := { resourceCoordinationTransferInformationIeExample with ies := resourceCoordinationTransferInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationTransferInformationIeComposition.watch : Watch resourceCoordinationTransferInformationIeComposition where read := elements "Resource Coordination Transfer Information" resourceCoordinationTransferInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev resourceCoordinationTransferInformationIeSaysWhatIsSo : Rule (ElementSent "Resource Coordination Transfer Information") where
  sources := [⟨"38.473", "9.3.1.73"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said resourceCoordinationTransferInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceCoordinationTransferInformationIeMeanings, s.2 = s.1
  respected := resourceCoordinationTransferInformationIeExample
  broken := { resourceCoordinationTransferInformationIeExample with facts := [{ what := "it is for the E-UTRA - NR resource coordination of a UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationTransferInformationIeSaysWhatIsSo.watch : Watch resourceCoordinationTransferInformationIeSaysWhatIsSo where read := elements "Resource Coordination Transfer Information" resourceCoordinationTransferInformationIePlaces

/-! ## 9.3.1.74 E-UTRA PRACH Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev eUtraPrachConfigurationIeComposition : Rule (ElementSent "E-UTRA PRACH Configuration") where
  sources := [⟨"38.473", "9.3.1.74"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn eUtraPrachConfigurationIeTable x.ies = [] ∧ outsideIn eUtraPrachConfigurationIeTable x.ies = [] ∧ invalidIn eUtraPrachConfigurationIeTable x.ies = [] ∧ misassignedIn eUtraPrachConfigurationIeTable x.criticality = []
  respected := eUtraPrachConfigurationIeExample
  broken := { eUtraPrachConfigurationIeExample with ies := eUtraPrachConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtraPrachConfigurationIeComposition.watch : Watch eUtraPrachConfigurationIeComposition where read := elements "E-UTRA PRACH Configuration" eUtraPrachConfigurationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev eUtraPrachConfigurationIeIesInTheirCase : Rule (ElementSent "E-UTRA PRACH Configuration") where
  sources := [⟨"38.473", "9.3.1.74"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ eUtraPrachConfigurationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld eUtraPrachConfigurationIeConditions = [] ∧ x.uncalled eUtraPrachConfigurationIeConditions = []
  respected := eUtraPrachConfigurationIeExample
  broken := { eUtraPrachConfigurationIeExample with ies := [num "RootSequenceIndex" 1, num "ZeroCorrelationZoneConfiguration" 1, word "HighSpeedFlag" "TRUE", num "PRACH-FrequencyOffset" 1, word "the message" "UE CONTEXT MODIFICATION REQUEST", group "around it" [num "Transaction ID" 1, group "TDD" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtraPrachConfigurationIeIesInTheirCase.watch : Watch eUtraPrachConfigurationIeIesInTheirCase where read := elements "E-UTRA PRACH Configuration" eUtraPrachConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev eUtraPrachConfigurationIeSaysWhatIsSo : Rule (ElementSent "E-UTRA PRACH Configuration") where
  sources := [⟨"38.473", "9.3.1.74"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eUtraPrachConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said eUtraPrachConfigurationIeMeanings, s.2 = s.1
  respected := eUtraPrachConfigurationIeExample
  broken := { eUtraPrachConfigurationIeExample with facts := [{ what := "these are the PRACH resources of the E-UTRA cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtraPrachConfigurationIeSaysWhatIsSo.watch : Watch eUtraPrachConfigurationIeSaysWhatIsSo where read := elements "E-UTRA PRACH Configuration" eUtraPrachConfigurationIePlaces

/-! ## 9.3.1.75 Resource Coordination E-UTRA Cell Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev resourceCoordinationEUtraCellInformationIeComposition : Rule (ElementSent "Resource Coordination E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.75"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn resourceCoordinationEUtraCellInformationIeTable x.ies = [] ∧ outsideIn resourceCoordinationEUtraCellInformationIeTable x.ies = [] ∧ invalidIn resourceCoordinationEUtraCellInformationIeTable x.ies = [] ∧ misassignedIn resourceCoordinationEUtraCellInformationIeTable x.criticality = []
  respected := resourceCoordinationEUtraCellInformationIeExample
  broken := { resourceCoordinationEUtraCellInformationIeExample with ies := resourceCoordinationEUtraCellInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationEUtraCellInformationIeComposition.watch : Watch resourceCoordinationEUtraCellInformationIeComposition where read := elements "Resource Coordination E-UTRA Cell Information" resourceCoordinationEUtraCellInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev resourceCoordinationEUtraCellInformationIeIesInTheirCase : Rule (ElementSent "Resource Coordination E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.75"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ resourceCoordinationEUtraCellInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld resourceCoordinationEUtraCellInformationIeConditions = [] ∧ x.uncalled resourceCoordinationEUtraCellInformationIeConditions = []
  respected := resourceCoordinationEUtraCellInformationIeExample
  broken := { resourceCoordinationEUtraCellInformationIeExample with ies := [group "FDD" [group "FDD Info" [num "UL EARFCN" 1, num "DL EARFCN" 1, word "DL Transmission Bandwidth" "bw6"]], num "E-UTRA PRACH Configuration" 7], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationEUtraCellInformationIeIesInTheirCase.watch : Watch resourceCoordinationEUtraCellInformationIeIesInTheirCase where read := elements "Resource Coordination E-UTRA Cell Information" resourceCoordinationEUtraCellInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev resourceCoordinationEUtraCellInformationIeContentAsSaid : Rule (ElementSent "Resource Coordination E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.75"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ resourceCoordinationEUtraCellInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled resourceCoordinationEUtraCellInformationIeContents = []
  respected := resourceCoordinationEUtraCellInformationIeExample2
  broken := { resourceCoordinationEUtraCellInformationIeExample with ies := [group "TDD" [group "TDD Info" [num "EARFCN" 1, word "Transmission Bandwidth" "bw6", word "Subframe Assignment" "sa0", group "Special Subframe Info" [word "Special Subframe Patterns" "ssp0", word "Cyclic Prefix DL" "Normal", word "Cyclic Prefix UL" "Normal"]]], num "E-UTRA PRACH Configuration" 7], facts := [{ what := "the cell is an NB-IoT one" }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationEUtraCellInformationIeContentAsSaid.watch : Watch resourceCoordinationEUtraCellInformationIeContentAsSaid where read := elements "Resource Coordination E-UTRA Cell Information" resourceCoordinationEUtraCellInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev resourceCoordinationEUtraCellInformationIeSaysWhatIsSo : Rule (ElementSent "Resource Coordination E-UTRA Cell Information") where
  sources := [⟨"38.473", "9.3.1.75"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said resourceCoordinationEUtraCellInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said resourceCoordinationEUtraCellInformationIeMeanings, s.2 = s.1
  respected := resourceCoordinationEUtraCellInformationIeExample
  broken := { resourceCoordinationEUtraCellInformationIeExample with facts := [{ what := "it is about the E-UTRA cell, for the E-UTRA - NR resource coordination of a UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceCoordinationEUtraCellInformationIeSaysWhatIsSo.watch : Watch resourceCoordinationEUtraCellInformationIeSaysWhatIsSo where read := elements "Resource Coordination E-UTRA Cell Information" resourceCoordinationEUtraCellInformationIePlaces

/-! ## 9.3.1.80 E-UTRA Transmission Bandwidth -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev eUtraTransmissionBandwidthIeComposition : Rule (ElementSent "E-UTRA Transmission Bandwidth") where
  sources := [⟨"38.473", "9.3.1.80"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn eUtraTransmissionBandwidthIeTable x.ies = [] ∧ outsideIn eUtraTransmissionBandwidthIeTable x.ies = [] ∧ invalidIn eUtraTransmissionBandwidthIeTable x.ies = [] ∧ misassignedIn eUtraTransmissionBandwidthIeTable x.criticality = []
  respected := eUtraTransmissionBandwidthIeExample
  broken := { eUtraTransmissionBandwidthIeExample with ies := eUtraTransmissionBandwidthIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtraTransmissionBandwidthIeComposition.watch : Watch eUtraTransmissionBandwidthIeComposition where read := elements "E-UTRA Transmission Bandwidth" eUtraTransmissionBandwidthIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev eUtraTransmissionBandwidthIeSaysWhatIsSo : Rule (ElementSent "E-UTRA Transmission Bandwidth") where
  sources := [⟨"38.473", "9.3.1.80"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eUtraTransmissionBandwidthIeMeanings ≠ []
  demands x := ∀ s ∈ x.said eUtraTransmissionBandwidthIeMeanings, s.2 = s.1
  respected := eUtraTransmissionBandwidthIeExample
  broken := { eUtraTransmissionBandwidthIeExample with facts := [{ what := "the E-UTRA transmission bandwidth in this direction is 6 resource blocks, NRB of TS 36.104", yes := false, ie := ["E-UTRA Transmission Bandwidth"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eUtraTransmissionBandwidthIeSaysWhatIsSo.watch : Watch eUtraTransmissionBandwidthIeSaysWhatIsSo where read := elements "E-UTRA Transmission Bandwidth" eUtraTransmissionBandwidthIePlaces

/-! ## 9.3.1.90 Additional RRM Policy Index -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev additionalRrmPolicyIndexIeComposition : Rule (ElementSent "Additional RRM Policy Index") where
  sources := [⟨"38.473", "9.3.1.90"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn additionalRrmPolicyIndexIeTable x.ies = [] ∧ outsideIn additionalRrmPolicyIndexIeTable x.ies = [] ∧ invalidIn additionalRrmPolicyIndexIeTable x.ies = [] ∧ misassignedIn additionalRrmPolicyIndexIeTable x.criticality = []
  respected := additionalRrmPolicyIndexIeExample
  broken := { additionalRrmPolicyIndexIeExample with ies := additionalRrmPolicyIndexIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalRrmPolicyIndexIeComposition.watch : Watch additionalRrmPolicyIndexIeComposition where read := elements "Additional RRM Policy Index" additionalRrmPolicyIndexIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev additionalRrmPolicyIndexIeSaysWhatIsSo : Rule (ElementSent "Additional RRM Policy Index") where
  sources := [⟨"38.473", "9.3.1.90"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said additionalRrmPolicyIndexIeMeanings ≠ []
  demands x := ∀ s ∈ x.said additionalRrmPolicyIndexIeMeanings, s.2 = s.1
  respected := additionalRrmPolicyIndexIeExample
  broken := { additionalRrmPolicyIndexIeExample with facts := [{ what := "it says something more than the Subscriber Profile ID for RAT/Frequency priority, and apart from it, as TS 36.300 has it", yes := false, ie := ["Additional RRM Policy Index"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalRrmPolicyIndexIeSaysWhatIsSo.watch : Watch additionalRrmPolicyIndexIeSaysWhatIsSo where read := elements "Additional RRM Policy Index" additionalRrmPolicyIndexIePlaces

/-! ## 9.3.1.91 DU-CU RIM Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev duCuRimInformationIeComposition : Rule (ElementSent "DU-CU RIM Information") where
  sources := [⟨"38.473", "9.3.1.91"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn duCuRimInformationIeTable x.ies = [] ∧ outsideIn duCuRimInformationIeTable x.ies = [] ∧ invalidIn duCuRimInformationIeTable x.ies = [] ∧ misassignedIn duCuRimInformationIeTable x.criticality = []
  respected := duCuRimInformationIeExample
  broken := { duCuRimInformationIeExample with ies := duCuRimInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRimInformationIeComposition.watch : Watch duCuRimInformationIeComposition where read := elements "DU-CU RIM Information" duCuRimInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev duCuRimInformationIeSaysWhatIsSo : Rule (ElementSent "DU-CU RIM Information") where
  sources := [⟨"38.473", "9.3.1.91"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuRimInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said duCuRimInformationIeMeanings, s.2 = s.1
  respected := duCuRimInformationIeExample
  broken := { duCuRimInformationIeExample with facts := [{ what := "it takes the message of Remote Interference Management from the gNB-DU to the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRimInformationIeSaysWhatIsSo.watch : Watch duCuRimInformationIeSaysWhatIsSo where read := elements "DU-CU RIM Information" duCuRimInformationIePlaces

/-! ## 9.3.1.92 CU-DU RIM Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cuDuRimInformationIeComposition : Rule (ElementSent "CU-DU RIM Information") where
  sources := [⟨"38.473", "9.3.1.92"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cuDuRimInformationIeTable x.ies = [] ∧ outsideIn cuDuRimInformationIeTable x.ies = [] ∧ invalidIn cuDuRimInformationIeTable x.ies = [] ∧ misassignedIn cuDuRimInformationIeTable x.criticality = []
  respected := cuDuRimInformationIeExample
  broken := { cuDuRimInformationIeExample with ies := cuDuRimInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRimInformationIeComposition.watch : Watch cuDuRimInformationIeComposition where read := elements "CU-DU RIM Information" cuDuRimInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cuDuRimInformationIeSaysWhatIsSo : Rule (ElementSent "CU-DU RIM Information") where
  sources := [⟨"38.473", "9.3.1.92"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuRimInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cuDuRimInformationIeMeanings, s.2 = s.1
  respected := cuDuRimInformationIeExample
  broken := { cuDuRimInformationIeExample with facts := [{ what := "it takes the message of Remote Interference Management from the gNB-CU to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRimInformationIeSaysWhatIsSo.watch : Watch cuDuRimInformationIeSaysWhatIsSo where read := elements "CU-DU RIM Information" cuDuRimInformationIePlaces

/-! ## 9.3.1.93 gNB Set ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbSetIdIeComposition : Rule (ElementSent "gNB Set ID") where
  sources := [⟨"38.473", "9.3.1.93"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbSetIdIeTable x.ies = [] ∧ outsideIn gnbSetIdIeTable x.ies = [] ∧ invalidIn gnbSetIdIeTable x.ies = [] ∧ misassignedIn gnbSetIdIeTable x.criticality = []
  respected := gnbSetIdIeExample
  broken := { gnbSetIdIeExample with ies := gnbSetIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSetIdIeComposition.watch : Watch gnbSetIdIeComposition where read := elements "gNB Set ID" gnbSetIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbSetIdIeSaysWhatIsSo : Rule (ElementSent "gNB Set ID") where
  sources := [⟨"38.473", "9.3.1.93"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbSetIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbSetIdIeMeanings, s.2 = s.1
  respected := gnbSetIdIeExample
  broken := { gnbSetIdIeExample with facts := [{ what := "it is the number of a group of gNBs that send the same RIM-RS", yes := false, ie := ["gNB Set ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbSetIdIeSaysWhatIsSo.watch : Watch gnbSetIdIeSaysWhatIsSo where read := elements "gNB Set ID" gnbSetIdIePlaces

/-! ## 9.3.1.147 Reporting Request Type -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev reportingRequestTypeIeComposition : Rule (ElementSent "Reporting Request Type") where
  sources := [⟨"38.473", "9.3.1.147"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn reportingRequestTypeIeTable x.ies = [] ∧ outsideIn reportingRequestTypeIeTable x.ies = [] ∧ invalidIn reportingRequestTypeIeTable x.ies = [] ∧ misassignedIn reportingRequestTypeIeTable x.criticality = []
  respected := reportingRequestTypeIeExample
  broken := { reportingRequestTypeIeExample with ies := reportingRequestTypeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingRequestTypeIeComposition.watch : Watch reportingRequestTypeIeComposition where read := elements "Reporting Request Type" reportingRequestTypeIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev reportingRequestTypeIeIesInTheirCase : Rule (ElementSent "Reporting Request Type") where
  sources := [⟨"38.473", "9.3.1.147"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ reportingRequestTypeIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld reportingRequestTypeIeConditions = [] ∧ x.uncalled reportingRequestTypeIeConditions = []
  respected := reportingRequestTypeIeExample
  broken := { reportingRequestTypeIeExample with ies := [word "Event Type" "periodic"], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingRequestTypeIeIesInTheirCase.watch : Watch reportingRequestTypeIeIesInTheirCase where read := elements "Reporting Request Type" reportingRequestTypeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev reportingRequestTypeIeSaysWhatIsSo : Rule (ElementSent "Reporting Request Type") where
  sources := [⟨"38.473", "9.3.1.147"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said reportingRequestTypeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said reportingRequestTypeIeMeanings, s.2 = s.1
  respected := reportingRequestTypeIeExample
  broken := { reportingRequestTypeIeExample with facts := [{ what := "this is how the gNB-DU is to report the accurate reference time", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingRequestTypeIeSaysWhatIsSo.watch : Watch reportingRequestTypeIeSaysWhatIsSo where read := elements "Reporting Request Type" reportingRequestTypeIePlaces

/-! ## 9.3.1.148 Time Reference Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timeReferenceInformationIeComposition : Rule (ElementSent "Time Reference Information") where
  sources := [⟨"38.473", "9.3.1.148"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn timeReferenceInformationIeTable x.ies = [] ∧ outsideIn timeReferenceInformationIeTable x.ies = [] ∧ invalidIn timeReferenceInformationIeTable x.ies = [] ∧ misassignedIn timeReferenceInformationIeTable x.criticality = []
  respected := timeReferenceInformationIeExample
  broken := { timeReferenceInformationIeExample with ies := timeReferenceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeReferenceInformationIeComposition.watch : Watch timeReferenceInformationIeComposition where read := elements "Time Reference Information" timeReferenceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timeReferenceInformationIeSaysWhatIsSo : Rule (ElementSent "Time Reference Information") where
  sources := [⟨"38.473", "9.3.1.148"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timeReferenceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timeReferenceInformationIeMeanings, s.2 = s.1
  respected := timeReferenceInformationIeExample
  broken := { timeReferenceInformationIeExample with facts := [{ what := "this is a time reference", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeReferenceInformationIeSaysWhatIsSo.watch : Watch timeReferenceInformationIeSaysWhatIsSo where read := elements "Time Reference Information" timeReferenceInformationIePlaces

/-! ## 9.3.1.149 Reference Time -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev referenceTimeIeComposition : Rule (ElementSent "Reference Time") where
  sources := [⟨"38.473", "9.3.1.149"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn referenceTimeIeTable x.ies = [] ∧ outsideIn referenceTimeIeTable x.ies = [] ∧ invalidIn referenceTimeIeTable x.ies = [] ∧ misassignedIn referenceTimeIeTable x.criticality = []
  respected := referenceTimeIeExample
  broken := { referenceTimeIeExample with ies := referenceTimeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeIeComposition.watch : Watch referenceTimeIeComposition where read := elements "Reference Time" referenceTimeIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev referenceTimeIeContentAsSaid : Rule (ElementSent "Reference Time") where
  sources := [⟨"38.473", "9.3.1.149"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ referenceTimeIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled referenceTimeIeContents = []
  respected := referenceTimeIeExample
  broken := { referenceTimeIeExample with ies := [group "Reference Time" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeIeContentAsSaid.watch : Watch referenceTimeIeContentAsSaid where read := elements "Reference Time" referenceTimeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev referenceTimeIeSaysWhatIsSo : Rule (ElementSent "Reference Time") where
  sources := [⟨"38.473", "9.3.1.149"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said referenceTimeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said referenceTimeIeMeanings, s.2 = s.1
  respected := referenceTimeIeExample
  broken := { referenceTimeIeExample with facts := [{ what := "this is the accurate reference time", yes := false, ie := ["Reference Time"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeIeSaysWhatIsSo.watch : Watch referenceTimeIeSaysWhatIsSo where read := elements "Reference Time" referenceTimeIePlaces

/-! ## 9.3.1.200 Cell Portion ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cellPortionIdIeComposition : Rule (ElementSent "Cell Portion ID") where
  sources := [⟨"38.473", "9.3.1.200"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn cellPortionIdIeTable x.ies = [] ∧ outsideIn cellPortionIdIeTable x.ies = [] ∧ invalidIn cellPortionIdIeTable x.ies = [] ∧ misassignedIn cellPortionIdIeTable x.criticality = []
  respected := cellPortionIdIeExample
  broken := { cellPortionIdIeExample with ies := cellPortionIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellPortionIdIeComposition.watch : Watch cellPortionIdIeComposition where read := elements "Cell Portion ID" cellPortionIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cellPortionIdIeSaysWhatIsSo : Rule (ElementSent "Cell Portion ID") where
  sources := [⟨"38.473", "9.3.1.200"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellPortionIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cellPortionIdIeMeanings, s.2 = s.1
  respected := cellPortionIdIeExample
  broken := { cellPortionIdIeExample with facts := [{ what := "this is the cell portion in which the target UE is now; the number is the only one of its kind within the cell", yes := false, ie := ["Cell Portion ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellPortionIdIeSaysWhatIsSo.watch : Watch cellPortionIdIeSaysWhatIsSo where read := elements "Cell Portion ID" cellPortionIdIePlaces

/-! ## 9.3.1.208 SFN Offset -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sfnOffsetIeComposition : Rule (ElementSent "SFN Offset") where
  sources := [⟨"38.473", "9.3.1.208"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sfnOffsetIeTable x.ies = [] ∧ outsideIn sfnOffsetIeTable x.ies = [] ∧ invalidIn sfnOffsetIeTable x.ies = [] ∧ misassignedIn sfnOffsetIeTable x.criticality = []
  respected := sfnOffsetIeExample
  broken := { sfnOffsetIeExample with ies := sfnOffsetIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sfnOffsetIeComposition.watch : Watch sfnOffsetIeComposition where read := elements "SFN Offset" sfnOffsetIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sfnOffsetIeSaysWhatIsSo : Rule (ElementSent "SFN Offset") where
  sources := [⟨"38.473", "9.3.1.208"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sfnOffsetIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sfnOffsetIeMeanings, s.2 = s.1
  respected := sfnOffsetIeExample
  broken := { sfnOffsetIeExample with facts := [{ what := "it is the time in microseconds from the absolute time reference, 1980-01-06 T00:00:19 of the International Atomic Time, to the start of SFN0, as if the SFNs had been sent from that reference on", yes := false, ie := ["SFN Time Offset"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sfnOffsetIeSaysWhatIsSo.watch : Watch sfnOffsetIeSaysWhatIsSo where read := elements "SFN Offset" sfnOffsetIePlaces

/-! ## 9.3.1.232 PDC Measurement Result -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pdcMeasurementResultIeComposition : Rule (ElementSent "PDC Measurement Result") where
  sources := [⟨"38.473", "9.3.1.232"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn pdcMeasurementResultIeTable x.ies = [] ∧ outsideIn pdcMeasurementResultIeTable x.ies = [] ∧ invalidIn pdcMeasurementResultIeTable x.ies = [] ∧ misassignedIn pdcMeasurementResultIeTable x.criticality = []
  respected := pdcMeasurementResultIeExample
  broken := { pdcMeasurementResultIeExample with ies := pdcMeasurementResultIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementResultIeComposition.watch : Watch pdcMeasurementResultIeComposition where read := elements "PDC Measurement Result" pdcMeasurementResultIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pdcMeasurementResultIeSaysWhatIsSo : Rule (ElementSent "PDC Measurement Result") where
  sources := [⟨"38.473", "9.3.1.232"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pdcMeasurementResultIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementResultIeMeanings, s.2 = s.1
  respected := pdcMeasurementResultIeExample
  broken := { pdcMeasurementResultIeExample with facts := [{ what := "this is the result of the PDC measurement", yes := false, ie := ["PDC Measured Results List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementResultIeSaysWhatIsSo.watch : Watch pdcMeasurementResultIeSaysWhatIsSo where read := elements "PDC Measurement Result" pdcMeasurementResultIePlaces

/-! ## 9.3.1.298 RAN Timing Synchronisation Status Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ranTimingSynchronisationStatusInformationIeComposition : Rule (ElementSent "RAN Timing Synchronisation Status Information") where
  sources := [⟨"38.473", "9.3.1.298"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ranTimingSynchronisationStatusInformationIeTable x.ies = [] ∧ outsideIn ranTimingSynchronisationStatusInformationIeTable x.ies = [] ∧ invalidIn ranTimingSynchronisationStatusInformationIeTable x.ies = [] ∧ misassignedIn ranTimingSynchronisationStatusInformationIeTable x.criticality = []
  respected := ranTimingSynchronisationStatusInformationIeExample
  broken := { ranTimingSynchronisationStatusInformationIeExample with ies := ranTimingSynchronisationStatusInformationIeExample.ies ++ ranTimingSynchronisationStatusInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranTimingSynchronisationStatusInformationIeComposition.watch : Watch ranTimingSynchronisationStatusInformationIeComposition where read := elements "RAN Timing Synchronisation Status Information" ranTimingSynchronisationStatusInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ranTimingSynchronisationStatusInformationIeSaysWhatIsSo : Rule (ElementSent "RAN Timing Synchronisation Status Information") where
  sources := [⟨"38.473", "9.3.1.298"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ranTimingSynchronisationStatusInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ranTimingSynchronisationStatusInformationIeMeanings, s.2 = s.1
  respected := ranTimingSynchronisationStatusInformationIeExample
  broken := { ranTimingSynchronisationStatusInformationIeExample with facts := [{ what := "the gNB-DU tells the gNB-CU the status of the timing synchronisation of the RAN", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranTimingSynchronisationStatusInformationIeSaysWhatIsSo.watch : Watch ranTimingSynchronisationStatusInformationIeSaysWhatIsSo where read := elements "RAN Timing Synchronisation Status Information" ranTimingSynchronisationStatusInformationIePlaces

/-! ## 9.3.1.299 Clock Accuracy -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev clockAccuracyIeComposition : Rule (ElementSent "Clock Accuracy") where
  sources := [⟨"38.473", "9.3.1.299"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn clockAccuracyIeTable x.ies = [] ∧ outsideIn clockAccuracyIeTable x.ies = [] ∧ invalidIn clockAccuracyIeTable x.ies = [] ∧ misassignedIn clockAccuracyIeTable x.criticality = []
  respected := clockAccuracyIeExample
  broken := { clockAccuracyIeExample with ies := clockAccuracyIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockAccuracyIeComposition.watch : Watch clockAccuracyIeComposition where read := elements "Clock Accuracy" clockAccuracyIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev clockAccuracyIeSaysWhatIsSo : Rule (ElementSent "Clock Accuracy") where
  sources := [⟨"38.473", "9.3.1.299"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said clockAccuracyIeMeanings ≠ []
  demands x := ∀ s ∈ x.said clockAccuracyIeMeanings, s.2 = s.1
  respected := clockAccuracyIeExample
  broken := { clockAccuracyIeExample with facts := [{ what := "it is the clock accuracy of TS 23.501", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockAccuracyIeSaysWhatIsSo.watch : Watch clockAccuracyIeSaysWhatIsSo where read := elements "Clock Accuracy" clockAccuracyIePlaces

end FiveG.F1ap
