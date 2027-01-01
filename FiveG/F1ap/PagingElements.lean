import FiveG.F1ap.PagingElementsTables

/-! F1AP, paging, warnings and system information: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.40 Paging DRX -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pagingDrxIeComposition : Rule (ElementSent "Paging DRX") where
  sources := [⟨"38.473", "9.3.1.40"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pagingDrxIeTable x.ies = [] ∧ outsideIn pagingDrxIeTable x.ies = [] ∧ invalidIn pagingDrxIeTable x.ies = [] ∧ misassignedIn pagingDrxIeTable x.criticality = []
  respected := pagingDrxIeExample
  broken := { pagingDrxIeExample with ies := pagingDrxIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingDrxIeComposition.watch : Watch pagingDrxIeComposition where read := elements "Paging DRX" pagingDrxIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pagingDrxIeSaysWhatIsSo : Rule (ElementSent "Paging DRX") where
  sources := [⟨"38.473", "9.3.1.40"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pagingDrxIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pagingDrxIeMeanings, s.2 = s.1
  respected := pagingDrxIeExample
  broken := { pagingDrxIeExample with facts := [{ what := "this is the paging DRX of TS 38.304", yes := false, ie := ["Paging DRX"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingDrxIeSaysWhatIsSo.watch : Watch pagingDrxIeSaysWhatIsSo where read := elements "Paging DRX" pagingDrxIePlaces

/-! ## 9.3.1.41 Paging Priority -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pagingPriorityIeComposition : Rule (ElementSent "Paging Priority") where
  sources := [⟨"38.473", "9.3.1.41"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pagingPriorityIeTable x.ies = [] ∧ outsideIn pagingPriorityIeTable x.ies = [] ∧ invalidIn pagingPriorityIeTable x.ies = [] ∧ misassignedIn pagingPriorityIeTable x.criticality = []
  respected := pagingPriorityIeExample
  broken := { pagingPriorityIeExample with ies := pagingPriorityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPriorityIeComposition.watch : Watch pagingPriorityIeComposition where read := elements "Paging Priority" pagingPriorityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pagingPriorityIeSaysWhatIsSo : Rule (ElementSent "Paging Priority") where
  sources := [⟨"38.473", "9.3.1.41"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pagingPriorityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pagingPriorityIeMeanings, s.2 = s.1
  respected := pagingPriorityIeExample
  broken := { pagingPriorityIeExample with facts := [{ what := "this is the priority for paging the UE: the lower the number in it, the higher the priority", yes := false, ie := ["Paging Priority"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPriorityIeSaysWhatIsSo.watch : Watch pagingPriorityIeSaysWhatIsSo where read := elements "Paging Priority" pagingPriorityIePlaces

/-! ## 9.3.1.43 RAN UE Paging identity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ranUePagingIdentityIeComposition : Rule (ElementSent "RAN UE Paging identity") where
  sources := [⟨"38.473", "9.3.1.43"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ranUePagingIdentityIeTable x.ies = [] ∧ outsideIn ranUePagingIdentityIeTable x.ies = [] ∧ invalidIn ranUePagingIdentityIeTable x.ies = [] ∧ misassignedIn ranUePagingIdentityIeTable x.criticality = []
  respected := ranUePagingIdentityIeExample
  broken := { ranUePagingIdentityIeExample with ies := ranUePagingIdentityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranUePagingIdentityIeComposition.watch : Watch ranUePagingIdentityIeComposition where read := elements "RAN UE Paging identity" ranUePagingIdentityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ranUePagingIdentityIeSaysWhatIsSo : Rule (ElementSent "RAN UE Paging identity") where
  sources := [⟨"38.473", "9.3.1.43"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ranUePagingIdentityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ranUePagingIdentityIeMeanings, s.2 = s.1
  respected := ranUePagingIdentityIeExample
  broken := { ranUePagingIdentityIeExample with facts := [{ what := "this is the identity for RAN paging of the UE", yes := false, ie := ["I-RNTI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranUePagingIdentityIeSaysWhatIsSo.watch : Watch ranUePagingIdentityIeSaysWhatIsSo where read := elements "RAN UE Paging identity" ranUePagingIdentityIePlaces

/-! ## 9.3.1.44 CN UE Paging Identity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cnUePagingIdentityIeComposition : Rule (ElementSent "CN UE Paging Identity") where
  sources := [⟨"38.473", "9.3.1.44"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn cnUePagingIdentityIeTable x.ies = [] ∧ outsideIn cnUePagingIdentityIeTable x.ies = [] ∧ invalidIn cnUePagingIdentityIeTable x.ies = [] ∧ misassignedIn cnUePagingIdentityIeTable x.criticality = []
  respected := cnUePagingIdentityIeExample
  broken := { cnUePagingIdentityIeExample with ies := cnUePagingIdentityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cnUePagingIdentityIeComposition.watch : Watch cnUePagingIdentityIeComposition where read := elements "CN UE Paging Identity" cnUePagingIdentityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cnUePagingIdentityIeSaysWhatIsSo : Rule (ElementSent "CN UE Paging Identity") where
  sources := [⟨"38.473", "9.3.1.44"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cnUePagingIdentityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cnUePagingIdentityIeMeanings, s.2 = s.1
  respected := cnUePagingIdentityIeExample
  broken := { cnUePagingIdentityIeExample with facts := [{ what := "this is the identity of the UE for CN paging", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cnUePagingIdentityIeSaysWhatIsSo.watch : Watch cnUePagingIdentityIeSaysWhatIsSo where read := elements "CN UE Paging Identity" cnUePagingIdentityIePlaces

/-! ## 9.3.1.58 PWS System Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pwsSystemInformationIeComposition : Rule (ElementSent "PWS System Information") where
  sources := [⟨"38.473", "9.3.1.58"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pwsSystemInformationIeTable x.ies = [] ∧ outsideIn pwsSystemInformationIeTable x.ies = [] ∧ invalidIn pwsSystemInformationIeTable x.ies = [] ∧ misassignedIn pwsSystemInformationIeTable x.criticality = []
  respected := pwsSystemInformationIeExample
  broken := { pwsSystemInformationIeExample with ies := pwsSystemInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsSystemInformationIeComposition.watch : Watch pwsSystemInformationIeComposition where read := elements "PWS System Information" pwsSystemInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pwsSystemInformationIeSaysWhatIsSo : Rule (ElementSent "PWS System Information") where
  sources := [⟨"38.473", "9.3.1.58"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pwsSystemInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pwsSystemInformationIeMeanings, s.2 = s.1
  respected := pwsSystemInformationIeExample
  broken := { pwsSystemInformationIeExample with facts := [{ what := "this system information is for a public warning", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsSystemInformationIeSaysWhatIsSo.watch : Watch pwsSystemInformationIeSaysWhatIsSo where read := elements "PWS System Information" pwsSystemInformationIePlaces

/-! ## 9.3.1.59 Repetition Period -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev repetitionPeriodIeComposition : Rule (ElementSent "Repetition Period") where
  sources := [⟨"38.473", "9.3.1.59"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn repetitionPeriodIeTable x.ies = [] ∧ outsideIn repetitionPeriodIeTable x.ies = [] ∧ invalidIn repetitionPeriodIeTable x.ies = [] ∧ misassignedIn repetitionPeriodIeTable x.criticality = []
  respected := repetitionPeriodIeExample
  broken := { repetitionPeriodIeExample with ies := repetitionPeriodIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repetitionPeriodIeComposition.watch : Watch repetitionPeriodIeComposition where read := elements "Repetition Period" repetitionPeriodIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev repetitionPeriodIeSaysWhatIsSo : Rule (ElementSent "Repetition Period") where
  sources := [⟨"38.473", "9.3.1.59"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said repetitionPeriodIeMeanings ≠ []
  demands x := ∀ s ∈ x.said repetitionPeriodIeMeanings, s.2 = s.1
  respected := repetitionPeriodIeExample
  broken := { repetitionPeriodIeExample with facts := [{ what := "this is the period at which the warning message is to be broadcast", yes := false, ie := ["Repetition Period"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repetitionPeriodIeSaysWhatIsSo.watch : Watch repetitionPeriodIeSaysWhatIsSo where read := elements "Repetition Period" repetitionPeriodIePlaces

/-! ## 9.3.1.60 Number of Broadcasts Requested -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev numberOfBroadcastsRequestedIeComposition : Rule (ElementSent "Number of Broadcasts Requested") where
  sources := [⟨"38.473", "9.3.1.60"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn numberOfBroadcastsRequestedIeTable x.ies = [] ∧ outsideIn numberOfBroadcastsRequestedIeTable x.ies = [] ∧ invalidIn numberOfBroadcastsRequestedIeTable x.ies = [] ∧ misassignedIn numberOfBroadcastsRequestedIeTable x.criticality = []
  respected := numberOfBroadcastsRequestedIeExample
  broken := { numberOfBroadcastsRequestedIeExample with ies := numberOfBroadcastsRequestedIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberOfBroadcastsRequestedIeComposition.watch : Watch numberOfBroadcastsRequestedIeComposition where read := elements "Number of Broadcasts Requested" numberOfBroadcastsRequestedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev numberOfBroadcastsRequestedIeSaysWhatIsSo : Rule (ElementSent "Number of Broadcasts Requested") where
  sources := [⟨"38.473", "9.3.1.60"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said numberOfBroadcastsRequestedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said numberOfBroadcastsRequestedIeMeanings, s.2 = s.1
  respected := numberOfBroadcastsRequestedIeExample
  broken := { numberOfBroadcastsRequestedIeExample with facts := [{ what := "the message is to be broadcast this many times", yes := false, ie := ["Number of Broadcasts Requested"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberOfBroadcastsRequestedIeSaysWhatIsSo.watch : Watch numberOfBroadcastsRequestedIeSaysWhatIsSo where read := elements "Number of Broadcasts Requested" numberOfBroadcastsRequestedIePlaces

/-! ## 9.3.1.62 SIType List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev sitypeListIeComposition : Rule (ElementSent "SIType List") where
  sources := [⟨"38.473", "9.3.1.62"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn sitypeListIeTable x.ies = [] ∧ outsideIn sitypeListIeTable x.ies = [] ∧ invalidIn sitypeListIeTable x.ies = [] ∧ misassignedIn sitypeListIeTable x.criticality = []
  respected := sitypeListIeExample
  broken := { sitypeListIeExample with ies := sitypeListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sitypeListIeComposition.watch : Watch sitypeListIeComposition where read := elements "SIType List" sitypeListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev sitypeListIeSaysWhatIsSo : Rule (ElementSent "SIType List") where
  sources := [⟨"38.473", "9.3.1.62"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said sitypeListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said sitypeListIeMeanings, s.2 = s.1
  respected := sitypeListIeExample
  broken := { sitypeListIeExample with facts := [{ what := "the gNB-CU tells the gNB-DU to broadcast these SystemInformation messages, those with the other SI among them", yes := false, ie := ["SI type item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sitypeListIeSaysWhatIsSo.watch : Watch sitypeListIeSaysWhatIsSo where read := elements "SIType List" sitypeListIePlaces

/-! ## 9.3.1.79 Paging Origin -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pagingOriginIeComposition : Rule (ElementSent "Paging Origin") where
  sources := [⟨"38.473", "9.3.1.79"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pagingOriginIeTable x.ies = [] ∧ outsideIn pagingOriginIeTable x.ies = [] ∧ invalidIn pagingOriginIeTable x.ies = [] ∧ misassignedIn pagingOriginIeTable x.criticality = []
  respected := pagingOriginIeExample
  broken := { pagingOriginIeExample with ies := pagingOriginIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingOriginIeComposition.watch : Watch pagingOriginIeComposition where read := elements "Paging Origin" pagingOriginIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pagingOriginIeSaysWhatIsSo : Rule (ElementSent "Paging Origin") where
  sources := [⟨"38.473", "9.3.1.79"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pagingOriginIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pagingOriginIeMeanings, s.2 = s.1
  respected := pagingOriginIeExample
  broken := { pagingOriginIeExample with facts := [{ what := "the paging comes from PDU sessions of non-3GPP access", yes := false, ie := ["Paging Origin"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingOriginIeSaysWhatIsSo.watch : Watch pagingOriginIeSaysWhatIsSo where read := elements "Paging Origin" pagingOriginIePlaces

/-! ## 9.3.1.81 Message Identifier -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev messageIdentifierIeComposition : Rule (ElementSent "Message Identifier") where
  sources := [⟨"38.473", "9.3.1.81"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn messageIdentifierIeTable x.ies = [] ∧ outsideIn messageIdentifierIeTable x.ies = [] ∧ invalidIn messageIdentifierIeTable x.ies = [] ∧ misassignedIn messageIdentifierIeTable x.criticality = []
  respected := messageIdentifierIeExample
  broken := { messageIdentifierIeExample with ies := messageIdentifierIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIdentifierIeComposition.watch : Watch messageIdentifierIeComposition where read := elements "Message Identifier" messageIdentifierIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev messageIdentifierIeSaysWhatIsSo : Rule (ElementSent "Message Identifier") where
  sources := [⟨"38.473", "9.3.1.81"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said messageIdentifierIeMeanings ≠ []
  demands x := ∀ s ∈ x.said messageIdentifierIeMeanings, s.2 = s.1
  respected := messageIdentifierIeExample
  broken := { messageIdentifierIeExample with facts := [{ what := "it identifies the warning message; the 5GC chose it, and the gNB passes it on to the UE", yes := false, ie := ["Message Identifier"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIdentifierIeSaysWhatIsSo.watch : Watch messageIdentifierIeSaysWhatIsSo where read := elements "Message Identifier" messageIdentifierIePlaces

/-! ## 9.3.1.82 Serial Number -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev serialNumberIeComposition : Rule (ElementSent "Serial Number") where
  sources := [⟨"38.473", "9.3.1.82"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn serialNumberIeTable x.ies = [] ∧ outsideIn serialNumberIeTable x.ies = [] ∧ invalidIn serialNumberIeTable x.ies = [] ∧ misassignedIn serialNumberIeTable x.criticality = []
  respected := serialNumberIeExample
  broken := { serialNumberIeExample with ies := serialNumberIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serialNumberIeComposition.watch : Watch serialNumberIeComposition where read := elements "Serial Number" serialNumberIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev serialNumberIeSaysWhatIsSo : Rule (ElementSent "Serial Number") where
  sources := [⟨"38.473", "9.3.1.82"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said serialNumberIeMeanings ≠ []
  demands x := ∀ s ∈ x.said serialNumberIeMeanings, s.2 = s.1
  respected := serialNumberIeExample
  broken := { serialNumberIeExample with facts := [{ what := "it tells one message from the others of the source and type that the Message Identifier gives, and it changes each time that a message with this Message Identifier changes", yes := false, ie := ["Serial Number"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serialNumberIeSaysWhatIsSo.watch : Watch serialNumberIeSaysWhatIsSo where read := elements "Serial Number" serialNumberIePlaces

/-! ## 9.3.1.83 UAC Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uacAssistanceInformationIeComposition : Rule (ElementSent "UAC Assistance Information") where
  sources := [⟨"38.473", "9.3.1.83"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uacAssistanceInformationIeTable x.ies = [] ∧ outsideIn uacAssistanceInformationIeTable x.ies = [] ∧ invalidIn uacAssistanceInformationIeTable x.ies = [] ∧ misassignedIn uacAssistanceInformationIeTable x.criticality = []
  respected := uacAssistanceInformationIeExample
  broken := { uacAssistanceInformationIeExample with ies := uacAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacAssistanceInformationIeComposition.watch : Watch uacAssistanceInformationIeComposition where read := elements "UAC Assistance Information" uacAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uacAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "UAC Assistance Information") where
  sources := [⟨"38.473", "9.3.1.83"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uacAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uacAssistanceInformationIeMeanings, s.2 = s.1
  respected := uacAssistanceInformationIeExample
  broken := { uacAssistanceInformationIeExample with facts := [{ what := "it helps the gNB-DU to set the parameters of Unified Access Class barring", yes := false, ie := ["UAC PLMN List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacAssistanceInformationIeSaysWhatIsSo.watch : Watch uacAssistanceInformationIeSaysWhatIsSo where read := elements "UAC Assistance Information" uacAssistanceInformationIePlaces

/-! ## 9.3.1.84 UAC Action -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uacActionIeComposition : Rule (ElementSent "UAC Action") where
  sources := [⟨"38.473", "9.3.1.84"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uacActionIeTable x.ies = [] ∧ outsideIn uacActionIeTable x.ies = [] ∧ invalidIn uacActionIeTable x.ies = [] ∧ misassignedIn uacActionIeTable x.criticality = []
  respected := uacActionIeExample
  broken := { uacActionIeExample with ies := uacActionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacActionIeComposition.watch : Watch uacActionIeComposition where read := elements "UAC Action" uacActionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uacActionIeSaysWhatIsSo : Rule (ElementSent "UAC Action") where
  sources := [⟨"38.473", "9.3.1.84"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uacActionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uacActionIeMeanings, s.2 = s.1
  respected := uacActionIeExample
  broken := { uacActionIeExample with facts := [{ what := "this is the signalling traffic that the gNB-CU wants reduced, as TS 38.413 8.7.7 has it", yes := false, ie := ["UAC Action"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacActionIeSaysWhatIsSo.watch : Watch uacActionIeSaysWhatIsSo where read := elements "UAC Action" uacActionIePlaces

/-! ## 9.3.1.85 UAC reduction Indication -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uacReductionIndicationIeComposition : Rule (ElementSent "UAC reduction Indication") where
  sources := [⟨"38.473", "9.3.1.85"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uacReductionIndicationIeTable x.ies = [] ∧ outsideIn uacReductionIndicationIeTable x.ies = [] ∧ invalidIn uacReductionIndicationIeTable x.ies = [] ∧ misassignedIn uacReductionIndicationIeTable x.criticality = []
  respected := uacReductionIndicationIeExample
  broken := { uacReductionIndicationIeExample with ies := uacReductionIndicationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacReductionIndicationIeComposition.watch : Watch uacReductionIndicationIeComposition where read := elements "UAC reduction Indication" uacReductionIndicationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uacReductionIndicationIeSaysWhatIsSo : Rule (ElementSent "UAC reduction Indication") where
  sources := [⟨"38.473", "9.3.1.85"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uacReductionIndicationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uacReductionIndicationIeMeanings, s.2 = s.1
  respected := uacReductionIndicationIeExample
  broken := { uacReductionIndicationIeExample with facts := [{ what := "the gNB-CU wants the signalling traffic reduced by this percentage of the rate that comes from the gNB-DU at the moment", yes := false, ie := ["UAC reduction Indication"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacReductionIndicationIeSaysWhatIsSo.watch : Watch uacReductionIndicationIeSaysWhatIsSo where read := elements "UAC reduction Indication" uacReductionIndicationIePlaces

/-! ## 9.3.1.86 Additional SIB Message List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev additionalSibMessageListIeComposition : Rule (ElementSent "Additional SIB Message List") where
  sources := [⟨"38.473", "9.3.1.86"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn additionalSibMessageListIeTable x.ies = [] ∧ outsideIn additionalSibMessageListIeTable x.ies = [] ∧ invalidIn additionalSibMessageListIeTable x.ies = [] ∧ misassignedIn additionalSibMessageListIeTable x.criticality = []
  respected := additionalSibMessageListIeExample
  broken := { additionalSibMessageListIeExample with ies := additionalSibMessageListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalSibMessageListIeComposition.watch : Watch additionalSibMessageListIeComposition where read := elements "Additional SIB Message List" additionalSibMessageListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev additionalSibMessageListIeSaysWhatIsSo : Rule (ElementSent "Additional SIB Message List") where
  sources := [⟨"38.473", "9.3.1.86"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said additionalSibMessageListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said additionalSibMessageListIeMeanings, s.2 = s.1
  respected := additionalSibMessageListIeExample
  broken := { additionalSibMessageListIeExample with facts := [{ what := "these SIB messages have all the other segments of a public warning message that is cut in segments", yes := false, ie := ["Additional SIB Message List Item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalSibMessageListIeSaysWhatIsSo.watch : Watch additionalSibMessageListIeSaysWhatIsSo where read := elements "Additional SIB Message List" additionalSibMessageListIePlaces

/-! ## 9.3.1.258 NR Paging eDRX Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPagingEdrxInformationIeComposition : Rule (ElementSent "NR Paging eDRX Information") where
  sources := [⟨"38.473", "9.3.1.258"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrPagingEdrxInformationIeTable x.ies = [] ∧ outsideIn nrPagingEdrxInformationIeTable x.ies = [] ∧ invalidIn nrPagingEdrxInformationIeTable x.ies = [] ∧ misassignedIn nrPagingEdrxInformationIeTable x.criticality = []
  respected := nrPagingEdrxInformationIeExample
  broken := { nrPagingEdrxInformationIeExample with ies := nrPagingEdrxInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingEdrxInformationIeComposition.watch : Watch nrPagingEdrxInformationIeComposition where read := elements "NR Paging eDRX Information" nrPagingEdrxInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPagingEdrxInformationIeSaysWhatIsSo : Rule (ElementSent "NR Paging eDRX Information") where
  sources := [⟨"38.473", "9.3.1.258"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrPagingEdrxInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPagingEdrxInformationIeMeanings, s.2 = s.1
  respected := nrPagingEdrxInformationIeExample
  broken := { nrPagingEdrxInformationIeExample with facts := [{ what := "these are the eDRX parameters of NR paging for RRC_IDLE of TS 38.304", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingEdrxInformationIeSaysWhatIsSo.watch : Watch nrPagingEdrxInformationIeSaysWhatIsSo where read := elements "NR Paging eDRX Information" nrPagingEdrxInformationIePlaces

/-! ## 9.3.1.259 NR Paging eDRX Information for RRC INACTIVE -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPagingEdrxInformationForRrcInactiveIeComposition : Rule (ElementSent "NR Paging eDRX Information for RRC INACTIVE") where
  sources := [⟨"38.473", "9.3.1.259"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrPagingEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ outsideIn nrPagingEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ invalidIn nrPagingEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ misassignedIn nrPagingEdrxInformationForRrcInactiveIeTable x.criticality = []
  respected := nrPagingEdrxInformationForRrcInactiveIeExample
  broken := { nrPagingEdrxInformationForRrcInactiveIeExample with ies := nrPagingEdrxInformationForRrcInactiveIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingEdrxInformationForRrcInactiveIeComposition.watch : Watch nrPagingEdrxInformationForRrcInactiveIeComposition where read := elements "NR Paging eDRX Information for RRC INACTIVE" nrPagingEdrxInformationForRrcInactiveIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPagingEdrxInformationForRrcInactiveIeSaysWhatIsSo : Rule (ElementSent "NR Paging eDRX Information for RRC INACTIVE") where
  sources := [⟨"38.473", "9.3.1.259"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrPagingEdrxInformationForRrcInactiveIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPagingEdrxInformationForRrcInactiveIeMeanings, s.2 = s.1
  respected := nrPagingEdrxInformationForRrcInactiveIeExample
  broken := { nrPagingEdrxInformationForRrcInactiveIeExample with facts := [{ what := "these are the eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304", yes := false, ie := ["NR Paging eDRX Cycle Inactive"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingEdrxInformationForRrcInactiveIeSaysWhatIsSo.watch : Watch nrPagingEdrxInformationForRrcInactiveIeSaysWhatIsSo where read := elements "NR Paging eDRX Information for RRC INACTIVE" nrPagingEdrxInformationForRrcInactiveIePlaces

/-! ## 9.3.1.269 PEIPS Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev peipsAssistanceInformationIeComposition : Rule (ElementSent "PEIPS Assistance Information") where
  sources := [⟨"38.473", "9.3.1.269"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn peipsAssistanceInformationIeTable x.ies = [] ∧ outsideIn peipsAssistanceInformationIeTable x.ies = [] ∧ invalidIn peipsAssistanceInformationIeTable x.ies = [] ∧ misassignedIn peipsAssistanceInformationIeTable x.criticality = []
  respected := peipsAssistanceInformationIeExample
  broken := { peipsAssistanceInformationIeExample with ies := peipsAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peipsAssistanceInformationIeComposition.watch : Watch peipsAssistanceInformationIeComposition where read := elements "PEIPS Assistance Information" peipsAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev peipsAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "PEIPS Assistance Information") where
  sources := [⟨"38.473", "9.3.1.269"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said peipsAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said peipsAssistanceInformationIeMeanings, s.2 = s.1
  respected := peipsAssistanceInformationIeExample
  broken := { peipsAssistanceInformationIeExample with facts := [{ what := "it is about the CN paging subgroup of this UE, as TS 38.304 has it", yes := false, ie := ["CN Subgroup ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peipsAssistanceInformationIeSaysWhatIsSo.watch : Watch peipsAssistanceInformationIeSaysWhatIsSo where read := elements "PEIPS Assistance Information" peipsAssistanceInformationIePlaces

/-! ## 9.3.1.270 UE Paging Capability -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uePagingCapabilityIeComposition : Rule (ElementSent "UE Paging Capability") where
  sources := [⟨"38.473", "9.3.1.270"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uePagingCapabilityIeTable x.ies = [] ∧ outsideIn uePagingCapabilityIeTable x.ies = [] ∧ invalidIn uePagingCapabilityIeTable x.ies = [] ∧ misassignedIn uePagingCapabilityIeTable x.criticality = []
  respected := uePagingCapabilityIeExample
  broken := { uePagingCapabilityIeExample with ies := uePagingCapabilityIeExample.ies ++ uePagingCapabilityIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePagingCapabilityIeComposition.watch : Watch uePagingCapabilityIeComposition where read := elements "UE Paging Capability" uePagingCapabilityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uePagingCapabilityIeSaysWhatIsSo : Rule (ElementSent "UE Paging Capability") where
  sources := [⟨"38.473", "9.3.1.270"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uePagingCapabilityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uePagingCapabilityIeMeanings, s.2 = s.1
  respected := uePagingCapabilityIeExample
  broken := { uePagingCapabilityIeExample with facts := [{ what := "these are the paging capabilities of the UE that paging needs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePagingCapabilityIeSaysWhatIsSo.watch : Watch uePagingCapabilityIeSaysWhatIsSo where read := elements "UE Paging Capability" uePagingCapabilityIePlaces

/-! ## 9.3.1.278 PosSIType List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev possitypeListIeComposition : Rule (ElementSent "PosSIType List") where
  sources := [⟨"38.473", "9.3.1.278"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn possitypeListIeTable x.ies = [] ∧ outsideIn possitypeListIeTable x.ies = [] ∧ invalidIn possitypeListIeTable x.ies = [] ∧ misassignedIn possitypeListIeTable x.criticality = []
  respected := possitypeListIeExample
  broken := { possitypeListIeExample with ies := possitypeListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def possitypeListIeComposition.watch : Watch possitypeListIeComposition where read := elements "PosSIType List" possitypeListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev possitypeListIeSaysWhatIsSo : Rule (ElementSent "PosSIType List") where
  sources := [⟨"38.473", "9.3.1.278"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said possitypeListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said possitypeListIeMeanings, s.2 = s.1
  respected := possitypeListIeExample
  broken := { possitypeListIeExample with facts := [{ what := "these positioning SI messages are to be broadcast", yes := false, ie := ["PosSI type item IEs"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def possitypeListIeSaysWhatIsSo.watch : Watch possitypeListIeSaysWhatIsSo where read := elements "PosSIType List" possitypeListIePlaces

/-! ## 9.3.1.297 Recommended SSBs for Paging List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev recommendedSsbsForPagingListIeComposition : Rule (ElementSent "Recommended SSBs for Paging List") where
  sources := [⟨"38.473", "9.3.1.297"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn recommendedSsbsForPagingListIeTable x.ies = [] ∧ outsideIn recommendedSsbsForPagingListIeTable x.ies = [] ∧ invalidIn recommendedSsbsForPagingListIeTable x.ies = [] ∧ misassignedIn recommendedSsbsForPagingListIeTable x.criticality = []
  respected := recommendedSsbsForPagingListIeExample
  broken := { recommendedSsbsForPagingListIeExample with ies := recommendedSsbsForPagingListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedSsbsForPagingListIeComposition.watch : Watch recommendedSsbsForPagingListIeComposition where read := elements "Recommended SSBs for Paging List" recommendedSsbsForPagingListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev recommendedSsbsForPagingListIeSaysWhatIsSo : Rule (ElementSent "Recommended SSBs for Paging List") where
  sources := [⟨"38.473", "9.3.1.297"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said recommendedSsbsForPagingListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said recommendedSsbsForPagingListIeMeanings, s.2 = s.1
  respected := recommendedSsbsForPagingListIeExample
  broken := { recommendedSsbsForPagingListIeExample with facts := [{ what := "these SSBs are recommended for paging", yes := false, ie := ["Recommended SSBs for Paging List Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedSsbsForPagingListIeSaysWhatIsSo.watch : Watch recommendedSsbsForPagingListIeSaysWhatIsSo where read := elements "Recommended SSBs for Paging List" recommendedSsbsForPagingListIePlaces

/-! ## 9.3.1.325 NR Paging Long eDRX Information for RRC INACTIVE -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nrPagingLongEdrxInformationForRrcInactiveIeComposition : Rule (ElementSent "NR Paging Long eDRX Information for RRC INACTIVE") where
  sources := [⟨"38.473", "9.3.1.325"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nrPagingLongEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ outsideIn nrPagingLongEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ invalidIn nrPagingLongEdrxInformationForRrcInactiveIeTable x.ies = [] ∧ misassignedIn nrPagingLongEdrxInformationForRrcInactiveIeTable x.criticality = []
  respected := nrPagingLongEdrxInformationForRrcInactiveIeExample
  broken := { nrPagingLongEdrxInformationForRrcInactiveIeExample with ies := nrPagingLongEdrxInformationForRrcInactiveIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingLongEdrxInformationForRrcInactiveIeComposition.watch : Watch nrPagingLongEdrxInformationForRrcInactiveIeComposition where read := elements "NR Paging Long eDRX Information for RRC INACTIVE" nrPagingLongEdrxInformationForRrcInactiveIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nrPagingLongEdrxInformationForRrcInactiveIeSaysWhatIsSo : Rule (ElementSent "NR Paging Long eDRX Information for RRC INACTIVE") where
  sources := [⟨"38.473", "9.3.1.325"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nrPagingLongEdrxInformationForRrcInactiveIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nrPagingLongEdrxInformationForRrcInactiveIeMeanings, s.2 = s.1
  respected := nrPagingLongEdrxInformationForRrcInactiveIeExample
  broken := { nrPagingLongEdrxInformationForRrcInactiveIeExample with facts := [{ what := "these are the long eDRX parameters of NR paging for RRC_INACTIVE of TS 38.304", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrPagingLongEdrxInformationForRrcInactiveIeSaysWhatIsSo.watch : Watch nrPagingLongEdrxInformationForRrcInactiveIeSaysWhatIsSo where read := elements "NR Paging Long eDRX Information for RRC INACTIVE" nrPagingLongEdrxInformationForRrcInactiveIePlaces

/-! ## 9.3.1.354 LP-WUSPS Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lpWuspsAssistanceInformationIeComposition : Rule (ElementSent "LP-WUSPS Assistance Information") where
  sources := [⟨"38.473", "9.3.1.354"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lpWuspsAssistanceInformationIeTable x.ies = [] ∧ outsideIn lpWuspsAssistanceInformationIeTable x.ies = [] ∧ invalidIn lpWuspsAssistanceInformationIeTable x.ies = [] ∧ misassignedIn lpWuspsAssistanceInformationIeTable x.criticality = []
  respected := lpWuspsAssistanceInformationIeExample
  broken := { lpWuspsAssistanceInformationIeExample with ies := lpWuspsAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lpWuspsAssistanceInformationIeComposition.watch : Watch lpWuspsAssistanceInformationIeComposition where read := elements "LP-WUSPS Assistance Information" lpWuspsAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lpWuspsAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "LP-WUSPS Assistance Information") where
  sources := [⟨"38.473", "9.3.1.354"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lpWuspsAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lpWuspsAssistanceInformationIeMeanings, s.2 = s.1
  respected := lpWuspsAssistanceInformationIeExample
  broken := { lpWuspsAssistanceInformationIeExample with facts := [{ what := "it is about the LP-WUS paging subgroup that the CN assigned to this UE, as TS 38.304 has it", yes := false, ie := ["LP-WUS CN Subgroup ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lpWuspsAssistanceInformationIeSaysWhatIsSo.watch : Watch lpWuspsAssistanceInformationIeSaysWhatIsSo where read := elements "LP-WUSPS Assistance Information" lpWuspsAssistanceInformationIePlaces

/-! ## 9.3.1.376 LP-WUS Supported Band Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev lpWusSupportedBandInformationIeComposition : Rule (ElementSent "LP-WUS Supported Band Information") where
  sources := [⟨"38.473", "9.3.1.376"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn lpWusSupportedBandInformationIeTable x.ies = [] ∧ outsideIn lpWusSupportedBandInformationIeTable x.ies = [] ∧ invalidIn lpWusSupportedBandInformationIeTable x.ies = [] ∧ misassignedIn lpWusSupportedBandInformationIeTable x.criticality = []
  respected := lpWusSupportedBandInformationIeExample
  broken := { lpWusSupportedBandInformationIeExample with ies := lpWusSupportedBandInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lpWusSupportedBandInformationIeComposition.watch : Watch lpWusSupportedBandInformationIeComposition where read := elements "LP-WUS Supported Band Information" lpWusSupportedBandInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev lpWusSupportedBandInformationIeSaysWhatIsSo : Rule (ElementSent "LP-WUS Supported Band Information") where
  sources := [⟨"38.473", "9.3.1.376"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said lpWusSupportedBandInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said lpWusSupportedBandInformationIeMeanings, s.2 = s.1
  respected := lpWusSupportedBandInformationIeExample
  broken := { lpWusSupportedBandInformationIeExample with facts := [{ what := "these are the bands of LP-WUS support, which paging needs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lpWusSupportedBandInformationIeSaysWhatIsSo.watch : Watch lpWusSupportedBandInformationIeSaysWhatIsSo where read := elements "LP-WUS Supported Band Information" lpWusSupportedBandInformationIePlaces

end FiveG.F1ap
