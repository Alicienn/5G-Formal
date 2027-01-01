import FiveG.F1ap.ConnectionTables

/-! F1AP, duplication, SDT, SCG and other states of a UE: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.146 RLC Duplication Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rlcDuplicationInformationIeComposition : Rule (ElementSent "RLC Duplication Information") where
  sources := [⟨"38.473", "9.3.1.146"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn rlcDuplicationInformationIeTable x.ies = [] ∧ outsideIn rlcDuplicationInformationIeTable x.ies = [] ∧ invalidIn rlcDuplicationInformationIeTable x.ies = [] ∧ misassignedIn rlcDuplicationInformationIeTable x.criticality = []
  respected := rlcDuplicationInformationIeExample
  broken := { rlcDuplicationInformationIeExample with ies := rlcDuplicationInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcDuplicationInformationIeComposition.watch : Watch rlcDuplicationInformationIeComposition where read := elements "RLC Duplication Information" rlcDuplicationInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rlcDuplicationInformationIeSaysWhatIsSo : Rule (ElementSent "RLC Duplication Information") where
  sources := [⟨"38.473", "9.3.1.146"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said rlcDuplicationInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rlcDuplicationInformationIeMeanings, s.2 = s.1
  respected := rlcDuplicationInformationIeExample
  broken := { rlcDuplicationInformationIeExample with facts := [{ what := "the DRB is configured with more than two RLC entities, and this is about their duplication", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlcDuplicationInformationIeSaysWhatIsSo.watch : Watch rlcDuplicationInformationIeSaysWhatIsSo where read := elements "RLC Duplication Information" rlcDuplicationInformationIePlaces

/-! ## 9.3.1.207 F1-C Transfer Path -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev f1CTransferPathIeComposition : Rule (ElementSent "F1-C Transfer Path") where
  sources := [⟨"38.473", "9.3.1.207"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn f1CTransferPathIeTable x.ies = [] ∧ outsideIn f1CTransferPathIeTable x.ies = [] ∧ invalidIn f1CTransferPathIeTable x.ies = [] ∧ misassignedIn f1CTransferPathIeTable x.criticality = []
  respected := f1CTransferPathIeExample
  broken := { f1CTransferPathIeExample with ies := f1CTransferPathIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1CTransferPathIeComposition.watch : Watch f1CTransferPathIeComposition where read := elements "F1-C Transfer Path" f1CTransferPathIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev f1CTransferPathIeSaysWhatIsSo : Rule (ElementSent "F1-C Transfer Path") where
  sources := [⟨"38.473", "9.3.1.207"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said f1CTransferPathIeMeanings ≠ []
  demands x := ∀ s ∈ x.said f1CTransferPathIeMeanings, s.2 = s.1
  respected := f1CTransferPathIeExample
  broken := { f1CTransferPathIeExample with facts := [{ what := "this is the path of the F1-C traffic", yes := false, ie := ["F1-C Path NSA"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1CTransferPathIeSaysWhatIsSo.watch : Watch f1CTransferPathIeSaysWhatIsSo where read := elements "F1-C Transfer Path" f1CTransferPathIePlaces

/-! ## 9.3.1.233 SCG Activation Request -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev scgActivationRequestIeComposition : Rule (ElementSent "SCG Activation Request") where
  sources := [⟨"38.473", "9.3.1.233"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn scgActivationRequestIeTable x.ies = [] ∧ outsideIn scgActivationRequestIeTable x.ies = [] ∧ invalidIn scgActivationRequestIeTable x.ies = [] ∧ misassignedIn scgActivationRequestIeTable x.criticality = []
  respected := scgActivationRequestIeExample
  broken := { scgActivationRequestIeExample with ies := scgActivationRequestIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivationRequestIeComposition.watch : Watch scgActivationRequestIeComposition where read := elements "SCG Activation Request" scgActivationRequestIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev scgActivationRequestIeSaysWhatIsSo : Rule (ElementSent "SCG Activation Request") where
  sources := [⟨"38.473", "9.3.1.233"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said scgActivationRequestIeMeanings ≠ []
  demands x := ∀ s ∈ x.said scgActivationRequestIeMeanings, s.2 = s.1
  respected := scgActivationRequestIeExample
  broken := { scgActivationRequestIeExample with facts := [{ what := "the SCG resources have to be activated", yes := false, ie := ["SCG Activation Request"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivationRequestIeSaysWhatIsSo.watch : Watch scgActivationRequestIeSaysWhatIsSo where read := elements "SCG Activation Request" scgActivationRequestIePlaces

/-! ## 9.3.1.234 SCG Activation Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev scgActivationStatusIeComposition : Rule (ElementSent "SCG Activation Status") where
  sources := [⟨"38.473", "9.3.1.234"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn scgActivationStatusIeTable x.ies = [] ∧ outsideIn scgActivationStatusIeTable x.ies = [] ∧ invalidIn scgActivationStatusIeTable x.ies = [] ∧ misassignedIn scgActivationStatusIeTable x.criticality = []
  respected := scgActivationStatusIeExample
  broken := { scgActivationStatusIeExample with ies := scgActivationStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivationStatusIeComposition.watch : Watch scgActivationStatusIeComposition where read := elements "SCG Activation Status" scgActivationStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev scgActivationStatusIeSaysWhatIsSo : Rule (ElementSent "SCG Activation Status") where
  sources := [⟨"38.473", "9.3.1.234"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said scgActivationStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said scgActivationStatusIeMeanings, s.2 = s.1
  respected := scgActivationStatusIeExample
  broken := { scgActivationStatusIeExample with facts := [{ what := "the SCG resources are active", yes := false, ie := ["SCG Activation Status"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivationStatusIeSaysWhatIsSo.watch : Watch scgActivationStatusIeSaysWhatIsSo where read := elements "SCG Activation Status" scgActivationStatusIePlaces

/-! ## 9.3.1.260 QoE Metrics -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev qoeMetricsIeComposition : Rule (ElementSent "QoE Metrics") where
  sources := [⟨"38.473", "9.3.1.260"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn qoeMetricsIeTable x.ies = [] ∧ outsideIn qoeMetricsIeTable x.ies = [] ∧ invalidIn qoeMetricsIeTable x.ies = [] ∧ misassignedIn qoeMetricsIeTable x.criticality = []
  respected := qoeMetricsIeExample
  broken := { qoeMetricsIeExample with ies := qoeMetricsIeExample.ies ++ qoeMetricsIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeMetricsIeComposition.watch : Watch qoeMetricsIeComposition where read := elements "QoE Metrics" qoeMetricsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev qoeMetricsIeSaysWhatIsSo : Rule (ElementSent "QoE Metrics") where
  sources := [⟨"38.473", "9.3.1.260"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qoeMetricsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said qoeMetricsIeMeanings, s.2 = s.1
  respected := qoeMetricsIeExample
  broken := { qoeMetricsIeExample with facts := [{ what := "this is the QoE measurement report that the RAN can see, for the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeMetricsIeSaysWhatIsSo.watch : Watch qoeMetricsIeSaysWhatIsSo where read := elements "QoE Metrics" qoeMetricsIePlaces

/-! ## 9.3.1.262 SDT Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sdtInformationIeComposition : Rule (ElementSent "SDT Information") where
  sources := [⟨"38.473", "9.3.1.262"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sdtInformationIeTable x.ies = [] ∧ outsideIn sdtInformationIeTable x.ies = [] ∧ invalidIn sdtInformationIeTable x.ies = [] ∧ misassignedIn sdtInformationIeTable x.criticality = []
  respected := sdtInformationIeExample
  broken := { sdtInformationIeExample with ies := sdtInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtInformationIeComposition.watch : Watch sdtInformationIeComposition where read := elements "SDT Information" sdtInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sdtInformationIeSaysWhatIsSo : Rule (ElementSent "SDT Information") where
  sources := [⟨"38.473", "9.3.1.262"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sdtInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sdtInformationIeMeanings, s.2 = s.1
  respected := sdtInformationIeExample
  broken := { sdtInformationIeExample with facts := [{ what := "an SDT transaction takes place, and this is what the UE says to assist it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtInformationIeSaysWhatIsSo.watch : Watch sdtInformationIeSaysWhatIsSo where read := elements "SDT Information" sdtInformationIePlaces

/-! ## 9.3.1.277 SDT Bearer Configuration Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sdtBearerConfigurationInfoIeComposition : Rule (ElementSent "SDT Bearer Configuration Info") where
  sources := [⟨"38.473", "9.3.1.277"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn sdtBearerConfigurationInfoIeTable x.ies = [] ∧ outsideIn sdtBearerConfigurationInfoIeTable x.ies = [] ∧ invalidIn sdtBearerConfigurationInfoIeTable x.ies = [] ∧ misassignedIn sdtBearerConfigurationInfoIeTable x.criticality = []
  respected := sdtBearerConfigurationInfoIeExample
  broken := { sdtBearerConfigurationInfoIeExample with ies := sdtBearerConfigurationInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtBearerConfigurationInfoIeComposition.watch : Watch sdtBearerConfigurationInfoIeComposition where read := elements "SDT Bearer Configuration Info" sdtBearerConfigurationInfoIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev sdtBearerConfigurationInfoIeContentAsSaid : Rule (ElementSent "SDT Bearer Configuration Info") where
  sources := [⟨"38.473", "9.3.1.277"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ sdtBearerConfigurationInfoIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled sdtBearerConfigurationInfoIeContents = []
  respected := sdtBearerConfigurationInfoIeExample
  broken := { sdtBearerConfigurationInfoIeExample with ies := [list "SDT Bearer Config List" [[group "SRB" [num "SRB ID" 1], group "SDT RLC Bearer Configuration" [group "something else" []]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtBearerConfigurationInfoIeContentAsSaid.watch : Watch sdtBearerConfigurationInfoIeContentAsSaid where read := elements "SDT Bearer Configuration Info" sdtBearerConfigurationInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sdtBearerConfigurationInfoIeSaysWhatIsSo : Rule (ElementSent "SDT Bearer Configuration Info") where
  sources := [⟨"38.473", "9.3.1.277"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said sdtBearerConfigurationInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sdtBearerConfigurationInfoIeMeanings, s.2 = s.1
  respected := sdtBearerConfigurationInfoIeExample
  broken := { sdtBearerConfigurationInfoIeExample with facts := [{ what := "this is the configuration of the RLC bearer of each SDT bearer", yes := false, ie := ["SDT Bearer Config List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtBearerConfigurationInfoIeSaysWhatIsSo.watch : Watch sdtBearerConfigurationInfoIeSaysWhatIsSo where read := elements "SDT Bearer Configuration Info" sdtBearerConfigurationInfoIePlaces

/-! ## 9.3.1.283 Uplink TxDirectCurrentTwoCarrierList Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uplinkTxdirectcurrenttwocarrierlistInformationIeComposition : Rule (ElementSent "Uplink TxDirectCurrentTwoCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.283"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uplinkTxdirectcurrenttwocarrierlistInformationIeTable x.ies = [] ∧ outsideIn uplinkTxdirectcurrenttwocarrierlistInformationIeTable x.ies = [] ∧ invalidIn uplinkTxdirectcurrenttwocarrierlistInformationIeTable x.ies = [] ∧ misassignedIn uplinkTxdirectcurrenttwocarrierlistInformationIeTable x.criticality = []
  respected := uplinkTxdirectcurrenttwocarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrenttwocarrierlistInformationIeExample with ies := uplinkTxdirectcurrenttwocarrierlistInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrenttwocarrierlistInformationIeComposition.watch : Watch uplinkTxdirectcurrenttwocarrierlistInformationIeComposition where read := elements "Uplink TxDirectCurrentTwoCarrierList Information" uplinkTxdirectcurrenttwocarrierlistInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev uplinkTxdirectcurrenttwocarrierlistInformationIeContentAsSaid : Rule (ElementSent "Uplink TxDirectCurrentTwoCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.283"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ uplinkTxdirectcurrenttwocarrierlistInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled uplinkTxdirectcurrenttwocarrierlistInformationIeContents = []
  respected := uplinkTxdirectcurrenttwocarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrenttwocarrierlistInformationIeExample with ies := [group "Uplink TxDirectCurrentTwoCarrierList Information" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrenttwocarrierlistInformationIeContentAsSaid.watch : Watch uplinkTxdirectcurrenttwocarrierlistInformationIeContentAsSaid where read := elements "Uplink TxDirectCurrentTwoCarrierList Information" uplinkTxdirectcurrenttwocarrierlistInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uplinkTxdirectcurrenttwocarrierlistInformationIeSaysWhatIsSo : Rule (ElementSent "Uplink TxDirectCurrentTwoCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.283"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uplinkTxdirectcurrenttwocarrierlistInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uplinkTxdirectcurrenttwocarrierlistInformationIeMeanings, s.2 = s.1
  respected := uplinkTxdirectcurrenttwocarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrenttwocarrierlistInformationIeExample with facts := [{ what := "the UE configured this Uplink TxDirectCurrentTwoCarrierList information", yes := false, ie := ["Uplink TxDirectCurrentTwoCarrierList Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrenttwocarrierlistInformationIeSaysWhatIsSo.watch : Watch uplinkTxdirectcurrenttwocarrierlistInformationIeSaysWhatIsSo where read := elements "Uplink TxDirectCurrentTwoCarrierList Information" uplinkTxdirectcurrenttwocarrierlistInformationIePlaces

/-! ## 9.3.1.284 Uplink TxDirectCurrentMoreCarrierList Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uplinkTxdirectcurrentmorecarrierlistInformationIeComposition : Rule (ElementSent "Uplink TxDirectCurrentMoreCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.284"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uplinkTxdirectcurrentmorecarrierlistInformationIeTable x.ies = [] ∧ outsideIn uplinkTxdirectcurrentmorecarrierlistInformationIeTable x.ies = [] ∧ invalidIn uplinkTxdirectcurrentmorecarrierlistInformationIeTable x.ies = [] ∧ misassignedIn uplinkTxdirectcurrentmorecarrierlistInformationIeTable x.criticality = []
  respected := uplinkTxdirectcurrentmorecarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrentmorecarrierlistInformationIeExample with ies := uplinkTxdirectcurrentmorecarrierlistInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentmorecarrierlistInformationIeComposition.watch : Watch uplinkTxdirectcurrentmorecarrierlistInformationIeComposition where read := elements "Uplink TxDirectCurrentMoreCarrierList Information" uplinkTxdirectcurrentmorecarrierlistInformationIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev uplinkTxdirectcurrentmorecarrierlistInformationIeContentAsSaid : Rule (ElementSent "Uplink TxDirectCurrentMoreCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.284"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ uplinkTxdirectcurrentmorecarrierlistInformationIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled uplinkTxdirectcurrentmorecarrierlistInformationIeContents = []
  respected := uplinkTxdirectcurrentmorecarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrentmorecarrierlistInformationIeExample with ies := [group "Uplink TxDirectCurrentMoreCarrierList Information" [group "something else" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentmorecarrierlistInformationIeContentAsSaid.watch : Watch uplinkTxdirectcurrentmorecarrierlistInformationIeContentAsSaid where read := elements "Uplink TxDirectCurrentMoreCarrierList Information" uplinkTxdirectcurrentmorecarrierlistInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uplinkTxdirectcurrentmorecarrierlistInformationIeSaysWhatIsSo : Rule (ElementSent "Uplink TxDirectCurrentMoreCarrierList Information") where
  sources := [⟨"38.473", "9.3.1.284"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uplinkTxdirectcurrentmorecarrierlistInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uplinkTxdirectcurrentmorecarrierlistInformationIeMeanings, s.2 = s.1
  respected := uplinkTxdirectcurrentmorecarrierlistInformationIeExample
  broken := { uplinkTxdirectcurrentmorecarrierlistInformationIeExample with facts := [{ what := "the UE configured this Uplink TxDirectCurrentMoreCarrierList information", yes := false, ie := ["Uplink TxDirectCurrentMoreCarrierList Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTxdirectcurrentmorecarrierlistInformationIeSaysWhatIsSo.watch : Watch uplinkTxdirectcurrentmorecarrierlistInformationIeSaysWhatIsSo where read := elements "Uplink TxDirectCurrentMoreCarrierList Information" uplinkTxdirectcurrentmorecarrierlistInformationIePlaces

/-! ## 9.3.1.288 Network Controlled Repeater Authorized -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev networkControlledRepeaterAuthorizedIeComposition : Rule (ElementSent "Network Controlled Repeater Authorized") where
  sources := [⟨"38.473", "9.3.1.288"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn networkControlledRepeaterAuthorizedIeTable x.ies = [] ∧ outsideIn networkControlledRepeaterAuthorizedIeTable x.ies = [] ∧ invalidIn networkControlledRepeaterAuthorizedIeTable x.ies = [] ∧ misassignedIn networkControlledRepeaterAuthorizedIeTable x.criticality = []
  respected := networkControlledRepeaterAuthorizedIeExample
  broken := { networkControlledRepeaterAuthorizedIeExample with ies := networkControlledRepeaterAuthorizedIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkControlledRepeaterAuthorizedIeComposition.watch : Watch networkControlledRepeaterAuthorizedIeComposition where read := elements "Network Controlled Repeater Authorized" networkControlledRepeaterAuthorizedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev networkControlledRepeaterAuthorizedIeSaysWhatIsSo : Rule (ElementSent "Network Controlled Repeater Authorized") where
  sources := [⟨"38.473", "9.3.1.288"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said networkControlledRepeaterAuthorizedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said networkControlledRepeaterAuthorizedIeMeanings, s.2 = s.1
  respected := networkControlledRepeaterAuthorizedIeExample
  broken := { networkControlledRepeaterAuthorizedIeExample with facts := [{ what := "the Network Controlled Repeater is authorised", yes := false, ie := ["Network Controlled Repeater Authorized"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkControlledRepeaterAuthorizedIeSaysWhatIsSo.watch : Watch networkControlledRepeaterAuthorizedIeSaysWhatIsSo where read := elements "Network Controlled Repeater Authorized" networkControlledRepeaterAuthorizedIePlaces

/-! ## 9.3.1.289 MT-SDT Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mtSdtInformationIeComposition : Rule (ElementSent "MT-SDT Information") where
  sources := [⟨"38.473", "9.3.1.289"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mtSdtInformationIeTable x.ies = [] ∧ outsideIn mtSdtInformationIeTable x.ies = [] ∧ invalidIn mtSdtInformationIeTable x.ies = [] ∧ misassignedIn mtSdtInformationIeTable x.criticality = []
  respected := mtSdtInformationIeExample
  broken := { mtSdtInformationIeExample with ies := mtSdtInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtSdtInformationIeComposition.watch : Watch mtSdtInformationIeComposition where read := elements "MT-SDT Information" mtSdtInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mtSdtInformationIeSaysWhatIsSo : Rule (ElementSent "MT-SDT Information") where
  sources := [⟨"38.473", "9.3.1.289"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mtSdtInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mtSdtInformationIeMeanings, s.2 = s.1
  respected := mtSdtInformationIeExample
  broken := { mtSdtInformationIeExample with facts := [{ what := "it is about MT-SDT", yes := false, ie := ["MT-SDT Indicator"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtSdtInformationIeSaysWhatIsSo.watch : Watch mtSdtInformationIeSaysWhatIsSo where read := elements "MT-SDT Information" mtSdtInformationIePlaces

/-! ## 9.3.1.327 DL LBT Failure Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev dlLbtFailureInformationIeComposition : Rule (ElementSent "DL LBT Failure Information") where
  sources := [⟨"38.473", "9.3.1.327"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn dlLbtFailureInformationIeTable x.ies = [] ∧ outsideIn dlLbtFailureInformationIeTable x.ies = [] ∧ invalidIn dlLbtFailureInformationIeTable x.ies = [] ∧ misassignedIn dlLbtFailureInformationIeTable x.criticality = []
  respected := dlLbtFailureInformationIeExample
  broken := { dlLbtFailureInformationIeExample with ies := dlLbtFailureInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlLbtFailureInformationIeComposition.watch : Watch dlLbtFailureInformationIeComposition where read := elements "DL LBT Failure Information" dlLbtFailureInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev dlLbtFailureInformationIeSaysWhatIsSo : Rule (ElementSent "DL LBT Failure Information") where
  sources := [⟨"38.473", "9.3.1.327"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said dlLbtFailureInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said dlLbtFailureInformationIeMeanings, s.2 = s.1
  respected := dlLbtFailureInformationIeExample
  broken := { dlLbtFailureInformationIeExample with facts := [{ what := "it is about the DL LBT failures at the target gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlLbtFailureInformationIeSaysWhatIsSo.watch : Watch dlLbtFailureInformationIeSaysWhatIsSo where read := elements "DL LBT Failure Information" dlLbtFailureInformationIePlaces

/-! ## 9.3.1.344 Non-Integer DRX Cycle -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nonIntegerDrxCycleIeComposition : Rule (ElementSent "Non-Integer DRX Cycle") where
  sources := [⟨"38.473", "9.3.1.344"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nonIntegerDrxCycleIeTable x.ies = [] ∧ outsideIn nonIntegerDrxCycleIeTable x.ies = [] ∧ invalidIn nonIntegerDrxCycleIeTable x.ies = [] ∧ misassignedIn nonIntegerDrxCycleIeTable x.criticality = []
  respected := nonIntegerDrxCycleIeExample
  broken := { nonIntegerDrxCycleIeExample with ies := nonIntegerDrxCycleIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonIntegerDrxCycleIeComposition.watch : Watch nonIntegerDrxCycleIeComposition where read := elements "Non-Integer DRX Cycle" nonIntegerDrxCycleIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nonIntegerDrxCycleIeSaysWhatIsSo : Rule (ElementSent "Non-Integer DRX Cycle") where
  sources := [⟨"38.473", "9.3.1.344"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nonIntegerDrxCycleIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nonIntegerDrxCycleIeMeanings, s.2 = s.1
  respected := nonIntegerDrxCycleIeExample
  broken := { nonIntegerDrxCycleIeExample with facts := [{ what := "this is the non-integer DRX cycle that is wished for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonIntegerDrxCycleIeSaysWhatIsSo.watch : Watch nonIntegerDrxCycleIeSaysWhatIsSo where read := elements "Non-Integer DRX Cycle" nonIntegerDrxCycleIePlaces

end FiveG.F1ap
