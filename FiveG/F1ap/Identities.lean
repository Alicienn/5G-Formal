import FiveG.F1ap.IdentitiesTables

/-! F1AP, identities of UEs, nodes, cells and bearers, causes: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.2 Cause -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev causeIeComposition : Rule (ElementSent "Cause") where
  sources := [⟨"38.473", "9.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn causeIeTable x.ies = [] ∧ outsideIn causeIeTable x.ies = [] ∧ invalidIn causeIeTable x.ies = [] ∧ misassignedIn causeIeTable x.criticality = []
  respected := causeIeExample
  broken := { causeIeExample with ies := causeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeIeComposition.watch : Watch causeIeComposition where read := elements "Cause" causeIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev causeIeContentAsSaid : Rule (ElementSent "Cause") where
  sources := [⟨"38.473", "9.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ causeIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled causeIeContents = []
  respected := causeIeExample
  broken := { causeIeExample with ies := [group "Radio Network Layer" [word "Radio Network Layer Cause" "Multiple BH RLC CH ID Instances"]], facts := [{ what := "the error is about IAB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeIeContentAsSaid.watch : Watch causeIeContentAsSaid where read := elements "Cause" causeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev causeIeSaysWhatIsSo : Rule (ElementSent "Cause") where
  sources := [⟨"38.473", "9.3.1.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said causeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said causeIeMeanings, s.2 = s.1
  respected := causeIeExample
  broken := { causeIeExample with facts := [{ what := "this is why the event happened", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeIeSaysWhatIsSo.watch : Watch causeIeSaysWhatIsSo where read := elements "Cause" causeIePlaces

/-! ## 9.3.1.3 Criticality Diagnostics -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev criticalityDiagnosticsIeComposition : Rule (ElementSent "Criticality Diagnostics") where
  sources := [⟨"38.473", "9.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn criticalityDiagnosticsIeTable x.ies = [] ∧ outsideIn criticalityDiagnosticsIeTable x.ies = [] ∧ invalidIn criticalityDiagnosticsIeTable x.ies = [] ∧ misassignedIn criticalityDiagnosticsIeTable x.criticality = []
  respected := criticalityDiagnosticsIeExample
  broken := { criticalityDiagnosticsIeExample with ies := criticalityDiagnosticsIeExample.ies ++ criticalityDiagnosticsIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityDiagnosticsIeComposition.watch : Watch criticalityDiagnosticsIeComposition where read := elements "Criticality Diagnostics" criticalityDiagnosticsIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev criticalityDiagnosticsIeIesInTheirCase : Rule (ElementSent "Criticality Diagnostics") where
  sources := [⟨"38.473", "9.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ criticalityDiagnosticsIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld criticalityDiagnosticsIeConditions = [] ∧ x.uncalled criticalityDiagnosticsIeConditions = []
  respected := criticalityDiagnosticsIeExample
  broken := { criticalityDiagnosticsIeExample with ies := [num "Procedure Code" 1, word "the message" "another", group "around it" [num "Transaction ID" 1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityDiagnosticsIeIesInTheirCase.watch : Watch criticalityDiagnosticsIeIesInTheirCase where read := elements "Criticality Diagnostics" criticalityDiagnosticsIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev criticalityDiagnosticsIeContentAsSaid : Rule (ElementSent "Criticality Diagnostics") where
  sources := [⟨"38.473", "9.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ c ∈ criticalityDiagnosticsIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled criticalityDiagnosticsIeContents = []
  respected := criticalityDiagnosticsIeExample
  broken := { criticalityDiagnosticsIeExample with ies := [list "Information Element Criticality Diagnostics" [[word "IE Criticality" "ignore", num "IE ID" 1, word "Type of Error" "not understood"]], word "the message" "ERROR INDICATION", group "around it" [num "Transaction ID" 1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityDiagnosticsIeContentAsSaid.watch : Watch criticalityDiagnosticsIeContentAsSaid where read := elements "Criticality Diagnostics" criticalityDiagnosticsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev criticalityDiagnosticsIeSaysWhatIsSo : Rule (ElementSent "Criticality Diagnostics") where
  sources := [⟨"38.473", "9.3.1.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said criticalityDiagnosticsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said criticalityDiagnosticsIeMeanings, s.2 = s.1
  respected := criticalityDiagnosticsIeExample
  broken := { criticalityDiagnosticsIeExample with facts := [{ what := "parts of a message that the sender received were missing or not understood, or the message had logical errors", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityDiagnosticsIeSaysWhatIsSo.watch : Watch criticalityDiagnosticsIeSaysWhatIsSo where read := elements "Criticality Diagnostics" criticalityDiagnosticsIePlaces

/-! ## 9.3.1.4 gNB-CU UE F1AP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbCuUeF1apIdIeComposition : Rule (ElementSent "gNB-CU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.4"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbCuUeF1apIdIeTable x.ies = [] ∧ outsideIn gnbCuUeF1apIdIeTable x.ies = [] ∧ invalidIn gnbCuUeF1apIdIeTable x.ies = [] ∧ misassignedIn gnbCuUeF1apIdIeTable x.criticality = []
  respected := gnbCuUeF1apIdIeExample
  broken := { gnbCuUeF1apIdIeExample with ies := gnbCuUeF1apIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuUeF1apIdIeComposition.watch : Watch gnbCuUeF1apIdIeComposition where read := elements "gNB-CU UE F1AP ID" gnbCuUeF1apIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbCuUeF1apIdIeSaysWhatIsSo : Rule (ElementSent "gNB-CU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.4"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbCuUeF1apIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuUeF1apIdIeMeanings, s.2 = s.1
  respected := gnbCuUeF1apIdIeExample
  broken := { gnbCuUeF1apIdIeExample with facts := [{ what := "it is the one number of this UE association on the F1 interface within the gNB-CU", yes := false, ie := ["gNB-CU UE F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuUeF1apIdIeSaysWhatIsSo.watch : Watch gnbCuUeF1apIdIeSaysWhatIsSo where read := elements "gNB-CU UE F1AP ID" gnbCuUeF1apIdIePlaces

/-! ## 9.3.1.5 gNB-DU UE F1AP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbDuUeF1apIdIeComposition : Rule (ElementSent "gNB-DU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbDuUeF1apIdIeTable x.ies = [] ∧ outsideIn gnbDuUeF1apIdIeTable x.ies = [] ∧ invalidIn gnbDuUeF1apIdIeTable x.ies = [] ∧ misassignedIn gnbDuUeF1apIdIeTable x.criticality = []
  respected := gnbDuUeF1apIdIeExample
  broken := { gnbDuUeF1apIdIeExample with ies := gnbDuUeF1apIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuUeF1apIdIeComposition.watch : Watch gnbDuUeF1apIdIeComposition where read := elements "gNB-DU UE F1AP ID" gnbDuUeF1apIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuUeF1apIdIeSaysWhatIsSo : Rule (ElementSent "gNB-DU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbDuUeF1apIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuUeF1apIdIeMeanings, s.2 = s.1
  respected := gnbDuUeF1apIdIeExample
  broken := { gnbDuUeF1apIdIeExample with facts := [{ what := "it is the one number of this UE association on the F1 interface within the gNB-DU", yes := false, ie := ["gNB-DU UE F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuUeF1apIdIeSaysWhatIsSo.watch : Watch gnbDuUeF1apIdIeSaysWhatIsSo where read := elements "gNB-DU UE F1AP ID" gnbDuUeF1apIdIePlaces

/-! ## 9.3.1.7 SRB ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srbIdIeComposition : Rule (ElementSent "SRB ID") where
  sources := [⟨"38.473", "9.3.1.7"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srbIdIeTable x.ies = [] ∧ outsideIn srbIdIeTable x.ies = [] ∧ invalidIn srbIdIeTable x.ies = [] ∧ misassignedIn srbIdIeTable x.criticality = []
  respected := srbIdIeExample
  broken := { srbIdIeExample with ies := srbIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbIdIeComposition.watch : Watch srbIdIeComposition where read := elements "SRB ID" srbIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srbIdIeSaysWhatIsSo : Rule (ElementSent "SRB ID") where
  sources := [⟨"38.473", "9.3.1.7"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srbIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srbIdIeMeanings, s.2 = s.1
  respected := srbIdIeExample
  broken := { srbIdIeExample with facts := [{ what := "it is the one number of this SRB of the UE", yes := false, ie := ["SRB ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbIdIeSaysWhatIsSo.watch : Watch srbIdIeSaysWhatIsSo where read := elements "SRB ID" srbIdIePlaces

/-! ## 9.3.1.8 DRB ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev drbIdIeComposition : Rule (ElementSent "DRB ID") where
  sources := [⟨"38.473", "9.3.1.8"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn drbIdIeTable x.ies = [] ∧ outsideIn drbIdIeTable x.ies = [] ∧ invalidIn drbIdIeTable x.ies = [] ∧ misassignedIn drbIdIeTable x.criticality = []
  respected := drbIdIeExample
  broken := { drbIdIeExample with ies := drbIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drbIdIeComposition.watch : Watch drbIdIeComposition where read := elements "DRB ID" drbIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev drbIdIeSaysWhatIsSo : Rule (ElementSent "DRB ID") where
  sources := [⟨"38.473", "9.3.1.8"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said drbIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said drbIdIeMeanings, s.2 = s.1
  respected := drbIdIeExample
  broken := { drbIdIeExample with facts := [{ what := "it is the one number of this DRB of the UE", yes := false, ie := ["DRB ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drbIdIeSaysWhatIsSo.watch : Watch drbIdIeSaysWhatIsSo where read := elements "DRB ID" drbIdIePlaces

/-! ## 9.3.1.9 gNB-DU ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbDuIdIeComposition : Rule (ElementSent "gNB-DU ID") where
  sources := [⟨"38.473", "9.3.1.9"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbDuIdIeTable x.ies = [] ∧ outsideIn gnbDuIdIeTable x.ies = [] ∧ invalidIn gnbDuIdIeTable x.ies = [] ∧ misassignedIn gnbDuIdIeTable x.criticality = []
  respected := gnbDuIdIeExample
  broken := { gnbDuIdIeExample with ies := gnbDuIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuIdIeComposition.watch : Watch gnbDuIdIeComposition where read := elements "gNB-DU ID" gnbDuIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuIdIeSaysWhatIsSo : Rule (ElementSent "gNB-DU ID") where
  sources := [⟨"38.473", "9.3.1.9"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbDuIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuIdIeMeanings, s.2 = s.1
  respected := gnbDuIdIeExample
  broken := { gnbDuIdIeExample with facts := [{ what := "it is the one number of this gNB-DU, at least within a gNB-CU", yes := false, ie := ["gNB-DU ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuIdIeSaysWhatIsSo.watch : Watch gnbDuIdIeSaysWhatIsSo where read := elements "gNB-DU ID" gnbDuIdIePlaces

/-! ## 9.3.1.12 NR CGI -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrCgiIeComposition : Rule (ElementSent "NR CGI") where
  sources := [⟨"38.473", "9.3.1.12"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn nrCgiIeTable x.ies = [] ∧ outsideIn nrCgiIeTable x.ies = [] ∧ invalidIn nrCgiIeTable x.ies = [] ∧ misassignedIn nrCgiIeTable x.criticality = []
  respected := nrCgiIeExample
  broken := { nrCgiIeExample with ies := nrCgiIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrCgiIeComposition.watch : Watch nrCgiIeComposition where read := elements "NR CGI" nrCgiIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrCgiIeSaysWhatIsSo : Rule (ElementSent "NR CGI") where
  sources := [⟨"38.473", "9.3.1.12"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said nrCgiIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrCgiIeMeanings, s.2 = s.1
  respected := nrCgiIeExample
  broken := { nrCgiIeExample with facts := [{ what := "it identifies the cell in all the world", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrCgiIeSaysWhatIsSo.watch : Watch nrCgiIeSaysWhatIsSo where read := elements "NR CGI" nrCgiIePlaces

/-! ## 9.3.1.13 Time To wait -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timeToWaitIeComposition : Rule (ElementSent "Time To wait") where
  sources := [⟨"38.473", "9.3.1.13"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn timeToWaitIeTable x.ies = [] ∧ outsideIn timeToWaitIeTable x.ies = [] ∧ invalidIn timeToWaitIeTable x.ies = [] ∧ misassignedIn timeToWaitIeTable x.criticality = []
  respected := timeToWaitIeExample
  broken := { timeToWaitIeExample with ies := timeToWaitIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeToWaitIeComposition.watch : Watch timeToWaitIeComposition where read := elements "Time To wait" timeToWaitIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timeToWaitIeSaysWhatIsSo : Rule (ElementSent "Time To wait") where
  sources := [⟨"38.473", "9.3.1.13"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said timeToWaitIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timeToWaitIeMeanings, s.2 = s.1
  respected := timeToWaitIeExample
  broken := { timeToWaitIeExample with facts := [{ what := "this is the least time to wait", yes := false, ie := ["Time to wait"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeToWaitIeSaysWhatIsSo.watch : Watch timeToWaitIeSaysWhatIsSo where read := elements "Time To wait" timeToWaitIePlaces

/-! ## 9.3.1.14 PLMN Identity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev plmnIdentityIeComposition : Rule (ElementSent "PLMN Identity") where
  sources := [⟨"38.473", "9.3.1.14"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn plmnIdentityIeTable x.ies = [] ∧ outsideIn plmnIdentityIeTable x.ies = [] ∧ invalidIn plmnIdentityIeTable x.ies = [] ∧ misassignedIn plmnIdentityIeTable x.criticality = []
  respected := plmnIdentityIeExample
  broken := { plmnIdentityIeExample with ies := plmnIdentityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnIdentityIeComposition.watch : Watch plmnIdentityIeComposition where read := elements "PLMN Identity" plmnIdentityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev plmnIdentityIeSaysWhatIsSo : Rule (ElementSent "PLMN Identity") where
  sources := [⟨"38.473", "9.3.1.14"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said plmnIdentityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said plmnIdentityIeMeanings, s.2 = s.1
  respected := plmnIdentityIeExample
  broken := { plmnIdentityIeExample with facts := [{ what := "this is the PLMN", yes := false, ie := ["PLMN Identity"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnIdentityIeSaysWhatIsSo.watch : Watch plmnIdentityIeSaysWhatIsSo where read := elements "PLMN Identity" plmnIdentityIePlaces

/-! ## 9.3.1.23 Transaction ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transactionIdIeComposition : Rule (ElementSent "Transaction ID") where
  sources := [⟨"38.473", "9.3.1.23"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn transactionIdIeTable x.ies = [] ∧ outsideIn transactionIdIeTable x.ies = [] ∧ invalidIn transactionIdIeTable x.ies = [] ∧ misassignedIn transactionIdIeTable x.criticality = []
  respected := transactionIdIeExample
  broken := { transactionIdIeExample with ies := transactionIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transactionIdIeComposition.watch : Watch transactionIdIeComposition where read := elements "Transaction ID" transactionIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transactionIdIeSaysWhatIsSo : Rule (ElementSent "Transaction ID") where
  sources := [⟨"38.473", "9.3.1.23"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said transactionIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transactionIdIeMeanings, s.2 = s.1
  respected := transactionIdIeExample
  broken := { transactionIdIeExample with facts := [{ what := "it tells the procedure apart from all the others of its type that the same peer has started and that are going on; the messages of a procedure have the same one, which the peer that starts the procedure chooses", yes := false, ie := ["Transaction ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transactionIdIeSaysWhatIsSo.watch : Watch transactionIdIeSaysWhatIsSo where read := elements "Transaction ID" transactionIdIePlaces

/-! ## 9.3.1.29 5GS TAC -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev fivegsTacIeComposition : Rule (ElementSent "5GS TAC") where
  sources := [⟨"38.473", "9.3.1.29"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn fivegsTacIeTable x.ies = [] ∧ outsideIn fivegsTacIeTable x.ies = [] ∧ invalidIn fivegsTacIeTable x.ies = [] ∧ misassignedIn fivegsTacIeTable x.criticality = []
  respected := fivegsTacIeExample
  broken := { fivegsTacIeExample with ies := fivegsTacIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fivegsTacIeComposition.watch : Watch fivegsTacIeComposition where read := elements "5GS TAC" fivegsTacIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev fivegsTacIeSaysWhatIsSo : Rule (ElementSent "5GS TAC") where
  sources := [⟨"38.473", "9.3.1.29"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said fivegsTacIeMeanings ≠ []
  demands x := ∀ s ∈ x.said fivegsTacIeMeanings, s.2 = s.1
  respected := fivegsTacIeExample
  broken := { fivegsTacIeExample with facts := [{ what := "this is a Tracking Area Code", yes := false, ie := ["5GS TAC"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fivegsTacIeSaysWhatIsSo.watch : Watch fivegsTacIeSaysWhatIsSo where read := elements "5GS TAC" fivegsTacIePlaces

/-! ## 9.3.1.29a Configured EPS TAC -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev configuredEpsTacIeComposition : Rule (ElementSent "Configured EPS TAC") where
  sources := [⟨"38.473", "9.3.1.29a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn configuredEpsTacIeTable x.ies = [] ∧ outsideIn configuredEpsTacIeTable x.ies = [] ∧ invalidIn configuredEpsTacIeTable x.ies = [] ∧ misassignedIn configuredEpsTacIeTable x.criticality = []
  respected := configuredEpsTacIeExample
  broken := { configuredEpsTacIeExample with ies := configuredEpsTacIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredEpsTacIeComposition.watch : Watch configuredEpsTacIeComposition where read := elements "Configured EPS TAC" configuredEpsTacIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev configuredEpsTacIeSaysWhatIsSo : Rule (ElementSent "Configured EPS TAC") where
  sources := [⟨"38.473", "9.3.1.29a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said configuredEpsTacIeMeanings ≠ []
  demands x := ∀ s ∈ x.said configuredEpsTacIeMeanings, s.2 = s.1
  respected := configuredEpsTacIeExample
  broken := { configuredEpsTacIeExample with facts := [{ what := "this is the EPS Tracking Area Code configured for the cell and not broadcast, so that roaming and access restrictions can be applied for EN-DC as TS 37.340 has it", yes := false, ie := ["Configured EPS TAC"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredEpsTacIeSaysWhatIsSo.watch : Watch configuredEpsTacIeSaysWhatIsSo where read := elements "Configured EPS TAC" configuredEpsTacIePlaces

/-! ## 9.3.1.32 C-RNTI -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cRntiIeComposition : Rule (ElementSent "C-RNTI") where
  sources := [⟨"38.473", "9.3.1.32"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn cRntiIeTable x.ies = [] ∧ outsideIn cRntiIeTable x.ies = [] ∧ invalidIn cRntiIeTable x.ies = [] ∧ misassignedIn cRntiIeTable x.criticality = []
  respected := cRntiIeExample
  broken := { cRntiIeExample with ies := cRntiIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cRntiIeComposition.watch : Watch cRntiIeComposition where read := elements "C-RNTI" cRntiIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cRntiIeSaysWhatIsSo : Rule (ElementSent "C-RNTI") where
  sources := [⟨"38.473", "9.3.1.32"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said cRntiIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cRntiIeMeanings, s.2 = s.1
  respected := cRntiIeExample
  broken := { cRntiIeExample with facts := [{ what := "this is the C-RNTI of TS 38.331", yes := false, ie := ["C-RNTI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cRntiIeSaysWhatIsSo.watch : Watch cRntiIeSaysWhatIsSo where read := elements "C-RNTI" cRntiIePlaces

/-! ## 9.3.1.35 LCID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lcidIeComposition : Rule (ElementSent "LCID") where
  sources := [⟨"38.473", "9.3.1.35"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn lcidIeTable x.ies = [] ∧ outsideIn lcidIeTable x.ies = [] ∧ invalidIn lcidIeTable x.ies = [] ∧ misassignedIn lcidIeTable x.criticality = []
  respected := lcidIeExample
  broken := { lcidIeExample with ies := lcidIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lcidIeComposition.watch : Watch lcidIeComposition where read := elements "LCID" lcidIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lcidIeSaysWhatIsSo : Rule (ElementSent "LCID") where
  sources := [⟨"38.473", "9.3.1.35"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said lcidIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lcidIeMeanings, s.2 = s.1
  respected := lcidIeExample
  broken := { lcidIeExample with facts := [{ what := "it is the one number of the logical channel of this SRB or DRB", yes := false, ie := ["LCID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lcidIeSaysWhatIsSo.watch : Watch lcidIeSaysWhatIsSo where read := elements "LCID" lcidIePlaces

/-! ## 9.3.1.39 UE Identity Index value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ueIdentityIndexValueIeComposition : Rule (ElementSent "UE Identity Index value") where
  sources := [⟨"38.473", "9.3.1.39"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ueIdentityIndexValueIeTable x.ies = [] ∧ outsideIn ueIdentityIndexValueIeTable x.ies = [] ∧ invalidIn ueIdentityIndexValueIeTable x.ies = [] ∧ misassignedIn ueIdentityIndexValueIeTable x.criticality = []
  respected := ueIdentityIndexValueIeExample
  broken := { ueIdentityIndexValueIeExample with ies := ueIdentityIndexValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdentityIndexValueIeComposition.watch : Watch ueIdentityIndexValueIeComposition where read := elements "UE Identity Index value" ueIdentityIndexValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ueIdentityIndexValueIeSaysWhatIsSo : Rule (ElementSent "UE Identity Index value") where
  sources := [⟨"38.473", "9.3.1.39"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueIdentityIndexValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ueIdentityIndexValueIeMeanings, s.2 = s.1
  respected := ueIdentityIndexValueIeExample
  broken := { ueIdentityIndexValueIeExample with facts := [{ what := "the gNB-DU works out the paging frame from it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdentityIndexValueIeSaysWhatIsSo.watch : Watch ueIdentityIndexValueIeSaysWhatIsSo where read := elements "UE Identity Index value" ueIdentityIndexValueIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev ueIdentityIndexValueIeUse : Rule (ElementHandled "UE Identity Index value") where
  sources := [⟨"38.473", "9.3.1.39"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due ueIdentityIndexValueIeDuties ≠ []
  demands x := ∀ yes ∈ x.due ueIdentityIndexValueIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := ueIdentityIndexValueIeExample.ies, deed := { what := "works out the paging frame from it, as the gNB-DU" } }
  broken := { receiver := "gNB-DU", ies := ueIdentityIndexValueIeExample.ies, deed := { what := "works out the paging frame from it, as the gNB-DU", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdentityIndexValueIeUse.watch : Watch ueIdentityIndexValueIeUse where read := elementsHandled "UE Identity Index value" ueIdentityIndexValueIePlaces

/-! ## 9.3.1.55 Masked IMEISV -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev maskedImeisvIeComposition : Rule (ElementSent "Masked IMEISV") where
  sources := [⟨"38.473", "9.3.1.55"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn maskedImeisvIeTable x.ies = [] ∧ outsideIn maskedImeisvIeTable x.ies = [] ∧ invalidIn maskedImeisvIeTable x.ies = [] ∧ misassignedIn maskedImeisvIeTable x.criticality = []
  respected := maskedImeisvIeExample
  broken := { maskedImeisvIeExample with ies := maskedImeisvIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maskedImeisvIeComposition.watch : Watch maskedImeisvIeComposition where read := elements "Masked IMEISV" maskedImeisvIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev maskedImeisvIeSaysWhatIsSo : Rule (ElementSent "Masked IMEISV") where
  sources := [⟨"38.473", "9.3.1.55"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said maskedImeisvIeMeanings ≠ []
  demands x := ∀ s ∈ x.said maskedImeisvIeMeanings, s.2 = s.1
  respected := maskedImeisvIeExample
  broken := { maskedImeisvIeExample with facts := [{ what := "it is the IMEISV of TS 23.003, its first digit in the first four bits and so on, with all the bits of the last 4 digits of the SNR set to 1: it tells the model of the terminal, not which one it is", yes := false, ie := ["Masked IMEISV"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maskedImeisvIeSaysWhatIsSo.watch : Watch maskedImeisvIeSaysWhatIsSo where read := elements "Masked IMEISV" maskedImeisvIePlaces

/-! ## 9.3.1.57 RAN Area Code -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ranAreaCodeIeComposition : Rule (ElementSent "RAN Area Code") where
  sources := [⟨"38.473", "9.3.1.57"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ranAreaCodeIeTable x.ies = [] ∧ outsideIn ranAreaCodeIeTable x.ies = [] ∧ invalidIn ranAreaCodeIeTable x.ies = [] ∧ misassignedIn ranAreaCodeIeTable x.criticality = []
  respected := ranAreaCodeIeExample
  broken := { ranAreaCodeIeExample with ies := ranAreaCodeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranAreaCodeIeComposition.watch : Watch ranAreaCodeIeComposition where read := elements "RAN Area Code" ranAreaCodeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ranAreaCodeIeSaysWhatIsSo : Rule (ElementSent "RAN Area Code") where
  sources := [⟨"38.473", "9.3.1.57"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ranAreaCodeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ranAreaCodeIeMeanings, s.2 = s.1
  respected := ranAreaCodeIeExample
  broken := { ranAreaCodeIeExample with facts := [{ what := "this is a RAN Area Code", yes := false, ie := ["RANAC"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranAreaCodeIeSaysWhatIsSo.watch : Watch ranAreaCodeIeSaysWhatIsSo where read := elements "RAN Area Code" ranAreaCodeIePlaces

/-! ## 9.3.1.87a Configured TAC Indication -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev configuredTacIndicationIeComposition : Rule (ElementSent "Configured TAC Indication") where
  sources := [⟨"38.473", "9.3.1.87a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn configuredTacIndicationIeTable x.ies = [] ∧ outsideIn configuredTacIndicationIeTable x.ies = [] ∧ invalidIn configuredTacIndicationIeTable x.ies = [] ∧ misassignedIn configuredTacIndicationIeTable x.criticality = []
  respected := configuredTacIndicationIeExample
  broken := { configuredTacIndicationIeExample with ies := configuredTacIndicationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredTacIndicationIeComposition.watch : Watch configuredTacIndicationIeComposition where read := elements "Configured TAC Indication" configuredTacIndicationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev configuredTacIndicationIeSaysWhatIsSo : Rule (ElementSent "Configured TAC Indication") where
  sources := [⟨"38.473", "9.3.1.87a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said configuredTacIndicationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said configuredTacIndicationIeMeanings, s.2 = s.1
  respected := configuredTacIndicationIeExample
  broken := { configuredTacIndicationIeExample with facts := [{ what := "the TAC that this IE goes with is configured for the cell but not broadcast", yes := false, ie := ["Configured TAC Indication"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredTacIndicationIeSaysWhatIsSo.watch : Watch configuredTacIndicationIeSaysWhatIsSo where read := elements "Configured TAC Indication" configuredTacIndicationIePlaces

/-! ## 9.3.1.205 Extended gNB-DU Name -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedGnbDuNameIeComposition : Rule (ElementSent "Extended gNB-DU Name") where
  sources := [⟨"38.473", "9.3.1.205"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn extendedGnbDuNameIeTable x.ies = [] ∧ outsideIn extendedGnbDuNameIeTable x.ies = [] ∧ invalidIn extendedGnbDuNameIeTable x.ies = [] ∧ misassignedIn extendedGnbDuNameIeTable x.criticality = []
  respected := extendedGnbDuNameIeExample
  broken := { extendedGnbDuNameIeExample with ies := extendedGnbDuNameIeExample.ies ++ extendedGnbDuNameIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedGnbDuNameIeComposition.watch : Watch extendedGnbDuNameIeComposition where read := elements "Extended gNB-DU Name" extendedGnbDuNameIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedGnbDuNameIeSaysWhatIsSo : Rule (ElementSent "Extended gNB-DU Name") where
  sources := [⟨"38.473", "9.3.1.205"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said extendedGnbDuNameIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedGnbDuNameIeMeanings, s.2 = s.1
  respected := extendedGnbDuNameIeExample
  broken := { extendedGnbDuNameIeExample with facts := [{ what := "it is a longer name of the gNB-DU, for people to read", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedGnbDuNameIeSaysWhatIsSo.watch : Watch extendedGnbDuNameIeSaysWhatIsSo where read := elements "Extended gNB-DU Name" extendedGnbDuNameIePlaces

/-! ## 9.3.1.206 Extended gNB-CU Name -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedGnbCuNameIeComposition : Rule (ElementSent "Extended gNB-CU Name") where
  sources := [⟨"38.473", "9.3.1.206"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn extendedGnbCuNameIeTable x.ies = [] ∧ outsideIn extendedGnbCuNameIeTable x.ies = [] ∧ invalidIn extendedGnbCuNameIeTable x.ies = [] ∧ misassignedIn extendedGnbCuNameIeTable x.criticality = []
  respected := extendedGnbCuNameIeExample
  broken := { extendedGnbCuNameIeExample with ies := extendedGnbCuNameIeExample.ies ++ extendedGnbCuNameIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedGnbCuNameIeComposition.watch : Watch extendedGnbCuNameIeComposition where read := elements "Extended gNB-CU Name" extendedGnbCuNameIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedGnbCuNameIeSaysWhatIsSo : Rule (ElementSent "Extended gNB-CU Name") where
  sources := [⟨"38.473", "9.3.1.206"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said extendedGnbCuNameIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedGnbCuNameIeMeanings, s.2 = s.1
  respected := extendedGnbCuNameIeExample
  broken := { extendedGnbCuNameIeExample with facts := [{ what := "it is a longer name of the gNB-CU, for people to read", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedGnbCuNameIeSaysWhatIsSo.watch : Watch extendedGnbCuNameIeSaysWhatIsSo where read := elements "Extended gNB-CU Name" extendedGnbCuNameIePlaces

/-! ## 9.3.1.261 CG-SDT Session Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cgSdtSessionInfoIeComposition : Rule (ElementSent "CG-SDT Session Info") where
  sources := [⟨"38.473", "9.3.1.261"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cgSdtSessionInfoIeTable x.ies = [] ∧ outsideIn cgSdtSessionInfoIeTable x.ies = [] ∧ invalidIn cgSdtSessionInfoIeTable x.ies = [] ∧ misassignedIn cgSdtSessionInfoIeTable x.criticality = []
  respected := cgSdtSessionInfoIeExample
  broken := { cgSdtSessionInfoIeExample with ies := cgSdtSessionInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgSdtSessionInfoIeComposition.watch : Watch cgSdtSessionInfoIeComposition where read := elements "CG-SDT Session Info" cgSdtSessionInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cgSdtSessionInfoIeSaysWhatIsSo : Rule (ElementSent "CG-SDT Session Info") where
  sources := [⟨"38.473", "9.3.1.261"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cgSdtSessionInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cgSdtSessionInfoIeMeanings, s.2 = s.1
  respected := cgSdtSessionInfoIeExample
  broken := { cgSdtSessionInfoIeExample with facts := [{ what := "it identifies a CG-SDT session of a UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgSdtSessionInfoIeSaysWhatIsSo.watch : Watch cgSdtSessionInfoIeSaysWhatIsSo where read := elements "CG-SDT Session Info" cgSdtSessionInfoIePlaces

/-! ## 9.3.1.285 Extended UE Identity Index Value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedUeIdentityIndexValueIeComposition : Rule (ElementSent "Extended UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.285"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn extendedUeIdentityIndexValueIeTable x.ies = [] ∧ outsideIn extendedUeIdentityIndexValueIeTable x.ies = [] ∧ invalidIn extendedUeIdentityIndexValueIeTable x.ies = [] ∧ misassignedIn extendedUeIdentityIndexValueIeTable x.criticality = []
  respected := extendedUeIdentityIndexValueIeExample
  broken := { extendedUeIdentityIndexValueIeExample with ies := extendedUeIdentityIndexValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedUeIdentityIndexValueIeComposition.watch : Watch extendedUeIdentityIndexValueIeComposition where read := elements "Extended UE Identity Index Value" extendedUeIdentityIndexValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedUeIdentityIndexValueIeSaysWhatIsSo : Rule (ElementSent "Extended UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.285"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said extendedUeIdentityIndexValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedUeIdentityIndexValueIeMeanings, s.2 = s.1
  respected := extendedUeIdentityIndexValueIeExample
  broken := { extendedUeIdentityIndexValueIeExample with facts := [{ what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI that is based on the UE_ID, as TS 38.304 has them", yes := false, ie := ["Extended UE Identity Index Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedUeIdentityIndexValueIeSaysWhatIsSo.watch : Watch extendedUeIdentityIndexValueIeSaysWhatIsSo where read := elements "Extended UE Identity Index Value" extendedUeIdentityIndexValueIePlaces

/-! ## 9.3.1.286 Hashed UE Identity Index Value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev hashedUeIdentityIndexValueIeComposition : Rule (ElementSent "Hashed UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.286"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn hashedUeIdentityIndexValueIeTable x.ies = [] ∧ outsideIn hashedUeIdentityIndexValueIeTable x.ies = [] ∧ invalidIn hashedUeIdentityIndexValueIeTable x.ies = [] ∧ misassignedIn hashedUeIdentityIndexValueIeTable x.criticality = []
  respected := hashedUeIdentityIndexValueIeExample
  broken := { hashedUeIdentityIndexValueIeExample with ies := hashedUeIdentityIndexValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hashedUeIdentityIndexValueIeComposition.watch : Watch hashedUeIdentityIndexValueIeComposition where read := elements "Hashed UE Identity Index Value" hashedUeIdentityIndexValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev hashedUeIdentityIndexValueIeSaysWhatIsSo : Rule (ElementSent "Hashed UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.286"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said hashedUeIdentityIndexValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said hashedUeIdentityIndexValueIeMeanings, s.2 = s.1
  respected := hashedUeIdentityIndexValueIeExample
  broken := { hashedUeIdentityIndexValueIeExample with facts := [{ what := "these are the 13 most significant bits of the Hashed ID of TS 38.304", yes := false, ie := ["Hashed UE Identity Index Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hashedUeIdentityIndexValueIeSaysWhatIsSo.watch : Watch hashedUeIdentityIndexValueIeSaysWhatIsSo where read := elements "Hashed UE Identity Index Value" hashedUeIdentityIndexValueIePlaces

/-! ## 9.3.1.305 Global gNB ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev globalGnbIdIeComposition : Rule (ElementSent "Global gNB ID") where
  sources := [⟨"38.473", "9.3.1.305"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn globalGnbIdIeTable x.ies = [] ∧ outsideIn globalGnbIdIeTable x.ies = [] ∧ invalidIn globalGnbIdIeTable x.ies = [] ∧ misassignedIn globalGnbIdIeTable x.criticality = []
  respected := globalGnbIdIeExample
  broken := { globalGnbIdIeExample with ies := globalGnbIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def globalGnbIdIeComposition.watch : Watch globalGnbIdIeComposition where read := elements "Global gNB ID" globalGnbIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev globalGnbIdIeSaysWhatIsSo : Rule (ElementSent "Global gNB ID") where
  sources := [⟨"38.473", "9.3.1.305"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said globalGnbIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said globalGnbIdIeMeanings, s.2 = s.1
  respected := globalGnbIdIeExample
  broken := { globalGnbIdIeExample with facts := [{ what := "it identifies this gNB, and no other in the world, as TS 38.300 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def globalGnbIdIeSaysWhatIsSo.watch : Watch globalGnbIdIeSaysWhatIsSo where read := elements "Global gNB ID" globalGnbIdIePlaces

/-! ## 9.3.1.308 TAI -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev taiIeComposition : Rule (ElementSent "TAI") where
  sources := [⟨"38.473", "9.3.1.308"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn taiIeTable x.ies = [] ∧ outsideIn taiIeTable x.ies = [] ∧ invalidIn taiIeTable x.ies = [] ∧ misassignedIn taiIeTable x.criticality = []
  respected := taiIeExample
  broken := { taiIeExample with ies := taiIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiIeComposition.watch : Watch taiIeComposition where read := elements "TAI" taiIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev taiIeSaysWhatIsSo : Rule (ElementSent "TAI") where
  sources := [⟨"38.473", "9.3.1.308"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said taiIeMeanings ≠ []
  demands x := ∀ s ∈ x.said taiIeMeanings, s.2 = s.1
  respected := taiIeExample
  broken := { taiIeExample with facts := [{ what := "it identifies this tracking area, and no other", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiIeSaysWhatIsSo.watch : Watch taiIeSaysWhatIsSo where read := elements "TAI" taiIePlaces

/-! ## 9.3.1.355 Further Extended UE Identity Index Value -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev furtherExtendedUeIdentityIndexValueIeComposition : Rule (ElementSent "Further Extended UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.355"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn furtherExtendedUeIdentityIndexValueIeTable x.ies = [] ∧ outsideIn furtherExtendedUeIdentityIndexValueIeTable x.ies = [] ∧ invalidIn furtherExtendedUeIdentityIndexValueIeTable x.ies = [] ∧ misassignedIn furtherExtendedUeIdentityIndexValueIeTable x.criticality = []
  respected := furtherExtendedUeIdentityIndexValueIeExample
  broken := { furtherExtendedUeIdentityIndexValueIeExample with ies := furtherExtendedUeIdentityIndexValueIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherExtendedUeIdentityIndexValueIeComposition.watch : Watch furtherExtendedUeIdentityIndexValueIeComposition where read := elements "Further Extended UE Identity Index Value" furtherExtendedUeIdentityIndexValueIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev furtherExtendedUeIdentityIndexValueIeSaysWhatIsSo : Rule (ElementSent "Further Extended UE Identity Index Value") where
  sources := [⟨"38.473", "9.3.1.355"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said furtherExtendedUeIdentityIndexValueIeMeanings ≠ []
  demands x := ∀ s ∈ x.said furtherExtendedUeIdentityIndexValueIeMeanings, s.2 = s.1
  respected := furtherExtendedUeIdentityIndexValueIeExample
  broken := { furtherExtendedUeIdentityIndexValueIeExample with facts := [{ what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI and LP-WUS that is based on the UE_ID, as TS 38.304 has them", yes := false, ie := ["Further Extended UE Identity Index Value"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherExtendedUeIdentityIndexValueIeSaysWhatIsSo.watch : Watch furtherExtendedUeIdentityIndexValueIeSaysWhatIsSo where read := elements "Further Extended UE Identity Index Value" furtherExtendedUeIdentityIndexValueIePlaces

/-! ## 9.3.1.371 gNB-CU or cNB-DU UE F1AP ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbCuOrCnbDuUeF1apIdIeComposition : Rule (ElementSent "gNB-CU or cNB-DU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.371"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gnbCuOrCnbDuUeF1apIdIeTable x.ies = [] ∧ outsideIn gnbCuOrCnbDuUeF1apIdIeTable x.ies = [] ∧ invalidIn gnbCuOrCnbDuUeF1apIdIeTable x.ies = [] ∧ misassignedIn gnbCuOrCnbDuUeF1apIdIeTable x.criticality = []
  respected := gnbCuOrCnbDuUeF1apIdIeExample
  broken := { gnbCuOrCnbDuUeF1apIdIeExample with ies := gnbCuOrCnbDuUeF1apIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuOrCnbDuUeF1apIdIeComposition.watch : Watch gnbCuOrCnbDuUeF1apIdIeComposition where read := elements "gNB-CU or cNB-DU UE F1AP ID" gnbCuOrCnbDuUeF1apIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbCuOrCnbDuUeF1apIdIeSaysWhatIsSo : Rule (ElementSent "gNB-CU or cNB-DU UE F1AP ID") where
  sources := [⟨"38.473", "9.3.1.371"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gnbCuOrCnbDuUeF1apIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbCuOrCnbDuUeF1apIdIeMeanings, s.2 = s.1
  respected := gnbCuOrCnbDuUeF1apIdIeExample
  broken := { gnbCuOrCnbDuUeF1apIdIeExample with facts := [{ what := "it is the one number of this UE association over the F1 interface within the gNB-CU or the gNB-DU", yes := false, ie := ["gNB-CU of gNB-DU UE F1AP ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuOrCnbDuUeF1apIdIeSaysWhatIsSo.watch : Watch gnbCuOrCnbDuUeF1apIdIeSaysWhatIsSo where read := elements "gNB-CU or cNB-DU UE F1AP ID" gnbCuOrCnbDuUeF1apIdIePlaces

end FiveG.F1ap
