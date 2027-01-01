import FiveG.F1ap.PrsTables

/-! F1AP, TRPs and their PRS: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.176 TRP Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpInformationIeComposition : Rule (ElementSent "TRP Information") where
  sources := [⟨"38.473", "9.3.1.176"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpInformationIeTable x.ies = [] ∧ outsideIn trpInformationIeTable x.ies = [] ∧ invalidIn trpInformationIeTable x.ies = [] ∧ misassignedIn trpInformationIeTable x.criticality = []
  respected := trpInformationIeExample
  broken := { trpInformationIeExample with ies := trpInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationIeComposition.watch : Watch trpInformationIeComposition where read := elements "TRP Information" trpInformationIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev trpInformationIeIesInTheirCase : Rule (ElementSent "TRP Information") where
  sources := [⟨"38.473", "9.3.1.176"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ trpInformationIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld trpInformationIeConditions = [] ∧ x.uncalled trpInformationIeConditions = []
  respected := trpInformationIeExample
  broken := { trpInformationIeExample with ies := [num "TRP ID" 1, list "TRP Information Type Response List" [[word "TRP Type" "mobile-trp"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationIeIesInTheirCase.watch : Watch trpInformationIeIesInTheirCase where read := elements "TRP Information" trpInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpInformationIeSaysWhatIsSo : Rule (ElementSent "TRP Information") where
  sources := [⟨"38.473", "9.3.1.176"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpInformationIeMeanings, s.2 = s.1
  respected := trpInformationIeExample
  broken := { trpInformationIeExample with facts := [{ what := "it is about one TRP of a gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationIeSaysWhatIsSo.watch : Watch trpInformationIeSaysWhatIsSo where read := elements "TRP Information" trpInformationIePlaces

/-! ## 9.3.1.177 PRS Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev prsConfigurationIeComposition : Rule (ElementSent "PRS Configuration") where
  sources := [⟨"38.473", "9.3.1.177"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn prsConfigurationIeTable x.ies = [] ∧ outsideIn prsConfigurationIeTable x.ies = [] ∧ invalidIn prsConfigurationIeTable x.ies = [] ∧ misassignedIn prsConfigurationIeTable x.criticality = []
  respected := prsConfigurationIeExample
  broken := { prsConfigurationIeExample with ies := prsConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationIeComposition.watch : Watch prsConfigurationIeComposition where read := elements "PRS Configuration" prsConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev prsConfigurationIeSaysWhatIsSo : Rule (ElementSent "PRS Configuration") where
  sources := [⟨"38.473", "9.3.1.177"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said prsConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said prsConfigurationIeMeanings, s.2 = s.1
  respected := prsConfigurationIeExample
  broken := { prsConfigurationIeExample with facts := [{ what := "this is the DL PRS configuration of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationIeSaysWhatIsSo.watch : Watch prsConfigurationIeSaysWhatIsSo where read := elements "PRS Configuration" prsConfigurationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev prsConfigurationIeUse : Rule (ElementHandled "PRS Configuration") where
  sources := [⟨"38.473", "9.3.1.177"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due prsConfigurationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due prsConfigurationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := prsConfigurationIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["PRS Resource Set List", "PRS Resource List", "Resource Symbol Offset"], place := [1, 1] } }
  broken := { receiver := "gNB-CU", ies := prsConfigurationIeExample.ies, deed := { what := "uses the IE", ie := ["PRS Resource Set List", "PRS Resource List", "Resource Symbol Offset"], place := [1, 1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationIeUse.watch : Watch prsConfigurationIeUse where read := elementsHandled "PRS Configuration" prsConfigurationIePlaces

/-! ## 9.3.1.178 DL-PRS Muting Pattern -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev dlPrsMutingPatternIeComposition : Rule (ElementSent "DL-PRS Muting Pattern") where
  sources := [⟨"38.473", "9.3.1.178"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn dlPrsMutingPatternIeTable x.ies = [] ∧ outsideIn dlPrsMutingPatternIeTable x.ies = [] ∧ invalidIn dlPrsMutingPatternIeTable x.ies = [] ∧ misassignedIn dlPrsMutingPatternIeTable x.criticality = []
  respected := dlPrsMutingPatternIeExample
  broken := { dlPrsMutingPatternIeExample with ies := dlPrsMutingPatternIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlPrsMutingPatternIeComposition.watch : Watch dlPrsMutingPatternIeComposition where read := elements "DL-PRS Muting Pattern" dlPrsMutingPatternIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev dlPrsMutingPatternIeSaysWhatIsSo : Rule (ElementSent "DL-PRS Muting Pattern") where
  sources := [⟨"38.473", "9.3.1.178"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said dlPrsMutingPatternIeMeanings ≠ []
  demands x := ∀ s ∈ x.said dlPrsMutingPatternIeMeanings, s.2 = s.1
  respected := dlPrsMutingPatternIeExample
  broken := { dlPrsMutingPatternIeExample with facts := [{ what := "this is the muting pattern of the DL-PRS", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlPrsMutingPatternIeSaysWhatIsSo.watch : Watch dlPrsMutingPatternIeSaysWhatIsSo where read := elements "DL-PRS Muting Pattern" dlPrsMutingPatternIePlaces

/-! ## 9.3.1.179 Spatial Direction Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev spatialDirectionInformationIeComposition : Rule (ElementSent "Spatial Direction Information") where
  sources := [⟨"38.473", "9.3.1.179"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn spatialDirectionInformationIeTable x.ies = [] ∧ outsideIn spatialDirectionInformationIeTable x.ies = [] ∧ invalidIn spatialDirectionInformationIeTable x.ies = [] ∧ misassignedIn spatialDirectionInformationIeTable x.criticality = []
  respected := spatialDirectionInformationIeExample
  broken := { spatialDirectionInformationIeExample with ies := spatialDirectionInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialDirectionInformationIeComposition.watch : Watch spatialDirectionInformationIeComposition where read := elements "Spatial Direction Information" spatialDirectionInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev spatialDirectionInformationIeSaysWhatIsSo : Rule (ElementSent "Spatial Direction Information") where
  sources := [⟨"38.473", "9.3.1.179"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said spatialDirectionInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said spatialDirectionInformationIeMeanings, s.2 = s.1
  respected := spatialDirectionInformationIeExample
  broken := { spatialDirectionInformationIeExample with facts := [{ what := "these are the spatial directions of the DL-PRS resources of the TRP", yes := false, ie := ["NR-PRS Beam Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialDirectionInformationIeSaysWhatIsSo.watch : Watch spatialDirectionInformationIeSaysWhatIsSo where read := elements "Spatial Direction Information" spatialDirectionInformationIePlaces

/-! ## 9.3.1.235 Requested DL PRS Transmission Characteristics -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev requestedDlPrsTransmissionCharacteristicsIeComposition : Rule (ElementSent "Requested DL PRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.235"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn requestedDlPrsTransmissionCharacteristicsIeTable x.ies = [] ∧ outsideIn requestedDlPrsTransmissionCharacteristicsIeTable x.ies = [] ∧ invalidIn requestedDlPrsTransmissionCharacteristicsIeTable x.ies = [] ∧ misassignedIn requestedDlPrsTransmissionCharacteristicsIeTable x.criticality = []
  respected := requestedDlPrsTransmissionCharacteristicsIeExample
  broken := { requestedDlPrsTransmissionCharacteristicsIeExample with ies := requestedDlPrsTransmissionCharacteristicsIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDlPrsTransmissionCharacteristicsIeComposition.watch : Watch requestedDlPrsTransmissionCharacteristicsIeComposition where read := elements "Requested DL PRS Transmission Characteristics" requestedDlPrsTransmissionCharacteristicsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev requestedDlPrsTransmissionCharacteristicsIeSaysWhatIsSo : Rule (ElementSent "Requested DL PRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.235"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said requestedDlPrsTransmissionCharacteristicsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said requestedDlPrsTransmissionCharacteristicsIeMeanings, s.2 = s.1
  respected := requestedDlPrsTransmissionCharacteristicsIeExample
  broken := { requestedDlPrsTransmissionCharacteristicsIeExample with facts := [{ what := "the gNB-CU asks for the PRS to be sent with this configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDlPrsTransmissionCharacteristicsIeSaysWhatIsSo.watch : Watch requestedDlPrsTransmissionCharacteristicsIeSaysWhatIsSo where read := elements "Requested DL PRS Transmission Characteristics" requestedDlPrsTransmissionCharacteristicsIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev requestedDlPrsTransmissionCharacteristicsIeUse : Rule (ElementHandled "Requested DL PRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.235"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due requestedDlPrsTransmissionCharacteristicsIeDuties ≠ []
  demands x := ∀ yes ∈ x.due requestedDlPrsTransmissionCharacteristicsIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := requestedDlPrsTransmissionCharacteristicsIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Requested DL-PRS Resource Set List", "Resource Set Start Time and Duration"], place := [1] } }
  broken := { receiver := "gNB-DU", ies := requestedDlPrsTransmissionCharacteristicsIeExample.ies, deed := { what := "uses the IE", ie := ["Requested DL-PRS Resource Set List", "Resource Set Start Time and Duration"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDlPrsTransmissionCharacteristicsIeUse.watch : Watch requestedDlPrsTransmissionCharacteristicsIeUse where read := elementsHandled "Requested DL PRS Transmission Characteristics" requestedDlPrsTransmissionCharacteristicsIePlaces

/-! ## 9.3.1.236 Start Time and Duration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev startTimeAndDurationIeComposition : Rule (ElementSent "Start Time and Duration") where
  sources := [⟨"38.473", "9.3.1.236"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn startTimeAndDurationIeTable x.ies = [] ∧ outsideIn startTimeAndDurationIeTable x.ies = [] ∧ invalidIn startTimeAndDurationIeTable x.ies = [] ∧ misassignedIn startTimeAndDurationIeTable x.criticality = []
  respected := startTimeAndDurationIeExample
  broken := { startTimeAndDurationIeExample with ies := startTimeAndDurationIeExample.ies ++ startTimeAndDurationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startTimeAndDurationIeComposition.watch : Watch startTimeAndDurationIeComposition where read := elements "Start Time and Duration" startTimeAndDurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev startTimeAndDurationIeSaysWhatIsSo : Rule (ElementSent "Start Time and Duration") where
  sources := [⟨"38.473", "9.3.1.236"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said startTimeAndDurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said startTimeAndDurationIeMeanings, s.2 = s.1
  respected := startTimeAndDurationIeExample
  broken := { startTimeAndDurationIeExample with facts := [{ what := "this is when the on-demand DL-PRS begins, how long it lasts, or both", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startTimeAndDurationIeSaysWhatIsSo.watch : Watch startTimeAndDurationIeSaysWhatIsSo where read := elements "Start Time and Duration" startTimeAndDurationIePlaces

/-! ## 9.3.1.237 PRS Transmission Off Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev prsTransmissionOffInformationIeComposition : Rule (ElementSent "PRS Transmission Off Information") where
  sources := [⟨"38.473", "9.3.1.237"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn prsTransmissionOffInformationIeTable x.ies = [] ∧ outsideIn prsTransmissionOffInformationIeTable x.ies = [] ∧ invalidIn prsTransmissionOffInformationIeTable x.ies = [] ∧ misassignedIn prsTransmissionOffInformationIeTable x.criticality = []
  respected := prsTransmissionOffInformationIeExample
  broken := { prsTransmissionOffInformationIeExample with ies := prsTransmissionOffInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsTransmissionOffInformationIeComposition.watch : Watch prsTransmissionOffInformationIeComposition where read := elements "PRS Transmission Off Information" prsTransmissionOffInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev prsTransmissionOffInformationIeSaysWhatIsSo : Rule (ElementSent "PRS Transmission Off Information") where
  sources := [⟨"38.473", "9.3.1.237"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said prsTransmissionOffInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said prsTransmissionOffInformationIeMeanings, s.2 = s.1
  respected := prsTransmissionOffInformationIeExample
  broken := { prsTransmissionOffInformationIeExample with facts := [{ what := "these PRS transmissions are to be turned off", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsTransmissionOffInformationIeSaysWhatIsSo.watch : Watch prsTransmissionOffInformationIeSaysWhatIsSo where read := elements "PRS Transmission Off Information" prsTransmissionOffInformationIePlaces

/-! ## 9.3.1.240 On-demand PRS TRP Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev onDemandPrsTrpInformationIeComposition : Rule (ElementSent "On-demand PRS TRP Information") where
  sources := [⟨"38.473", "9.3.1.240"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn onDemandPrsTrpInformationIeTable x.ies = [] ∧ outsideIn onDemandPrsTrpInformationIeTable x.ies = [] ∧ invalidIn onDemandPrsTrpInformationIeTable x.ies = [] ∧ misassignedIn onDemandPrsTrpInformationIeTable x.criticality = []
  respected := onDemandPrsTrpInformationIeExample
  broken := { onDemandPrsTrpInformationIeExample with ies := onDemandPrsTrpInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDemandPrsTrpInformationIeComposition.watch : Watch onDemandPrsTrpInformationIeComposition where read := elements "On-demand PRS TRP Information" onDemandPrsTrpInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev onDemandPrsTrpInformationIeSaysWhatIsSo : Rule (ElementSent "On-demand PRS TRP Information") where
  sources := [⟨"38.473", "9.3.1.240"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said onDemandPrsTrpInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said onDemandPrsTrpInformationIeMeanings, s.2 = s.1
  respected := onDemandPrsTrpInformationIeExample
  broken := { onDemandPrsTrpInformationIeExample with facts := [{ what := "it is about the on-demand PRS of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDemandPrsTrpInformationIeSaysWhatIsSo.watch : Watch onDemandPrsTrpInformationIeSaysWhatIsSo where read := elements "On-demand PRS TRP Information" onDemandPrsTrpInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev onDemandPrsTrpInformationIeUse : Rule (ElementHandled "On-demand PRS TRP Information") where
  sources := [⟨"38.473", "9.3.1.240"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due onDemandPrsTrpInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due onDemandPrsTrpInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := onDemandPrsTrpInformationIeExample.ies, deed := { what := "applies the IE", yes := false, ie := ["Allowed Resource Set Periodicity Values"] } }
  broken := { receiver := "gNB-CU", ies := onDemandPrsTrpInformationIeExample.ies, deed := { what := "applies the IE", ie := ["Allowed Resource Set Periodicity Values"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDemandPrsTrpInformationIeUse.watch : Watch onDemandPrsTrpInformationIeUse where read := elementsHandled "On-demand PRS TRP Information" onDemandPrsTrpInformationIePlaces

/-! ## 9.3.1.250 Requested DL-PRS Resource List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev requestedDlPrsResourceListIeComposition : Rule (ElementSent "Requested DL-PRS Resource List") where
  sources := [⟨"38.473", "9.3.1.250"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn requestedDlPrsResourceListIeTable x.ies = [] ∧ outsideIn requestedDlPrsResourceListIeTable x.ies = [] ∧ invalidIn requestedDlPrsResourceListIeTable x.ies = [] ∧ misassignedIn requestedDlPrsResourceListIeTable x.criticality = []
  respected := requestedDlPrsResourceListIeExample
  broken := { requestedDlPrsResourceListIeExample with ies := requestedDlPrsResourceListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDlPrsResourceListIeComposition.watch : Watch requestedDlPrsResourceListIeComposition where read := elements "Requested DL-PRS Resource List" requestedDlPrsResourceListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev requestedDlPrsResourceListIeSaysWhatIsSo : Rule (ElementSent "Requested DL-PRS Resource List") where
  sources := [⟨"38.473", "9.3.1.250"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said requestedDlPrsResourceListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said requestedDlPrsResourceListIeMeanings, s.2 = s.1
  respected := requestedDlPrsResourceListIeExample
  broken := { requestedDlPrsResourceListIeExample with facts := [{ what := "these DL-PRS resources are asked for, as the NR-DL-PRS-Resource-r16 of TS 37.355 has them", yes := false, ie := ["Requested DL-PRS Resource List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDlPrsResourceListIeSaysWhatIsSo.watch : Watch requestedDlPrsResourceListIeSaysWhatIsSo where read := elements "Requested DL-PRS Resource List" requestedDlPrsResourceListIePlaces

/-! ## 9.3.1.252 TRP Tx TEG Association -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpTxTegAssociationIeComposition : Rule (ElementSent "TRP Tx TEG Association") where
  sources := [⟨"38.473", "9.3.1.252"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpTxTegAssociationIeTable x.ies = [] ∧ outsideIn trpTxTegAssociationIeTable x.ies = [] ∧ invalidIn trpTxTegAssociationIeTable x.ies = [] ∧ misassignedIn trpTxTegAssociationIeTable x.criticality = []
  respected := trpTxTegAssociationIeExample
  broken := { trpTxTegAssociationIeExample with ies := trpTxTegAssociationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTxTegAssociationIeComposition.watch : Watch trpTxTegAssociationIeComposition where read := elements "TRP Tx TEG Association" trpTxTegAssociationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpTxTegAssociationIeSaysWhatIsSo : Rule (ElementSent "TRP Tx TEG Association") where
  sources := [⟨"38.473", "9.3.1.252"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpTxTegAssociationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpTxTegAssociationIeMeanings, s.2 = s.1
  respected := trpTxTegAssociationIeExample
  broken := { trpTxTegAssociationIeExample with facts := [{ what := "it is about the Tx TEGs of the TRP", yes := false, ie := ["TRP TEG item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTxTegAssociationIeSaysWhatIsSo.watch : Watch trpTxTegAssociationIeSaysWhatIsSo where read := elements "TRP Tx TEG Association" trpTxTegAssociationIePlaces

/-! ## 9.3.1.253 TRP TEG Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpTegInformationIeComposition : Rule (ElementSent "TRP TEG Information") where
  sources := [⟨"38.473", "9.3.1.253"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpTegInformationIeTable x.ies = [] ∧ outsideIn trpTegInformationIeTable x.ies = [] ∧ invalidIn trpTegInformationIeTable x.ies = [] ∧ misassignedIn trpTegInformationIeTable x.criticality = []
  respected := trpTegInformationIeExample
  broken := { trpTegInformationIeExample with ies := trpTegInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTegInformationIeComposition.watch : Watch trpTegInformationIeComposition where read := elements "TRP TEG Information" trpTegInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpTegInformationIeSaysWhatIsSo : Rule (ElementSent "TRP TEG Information") where
  sources := [⟨"38.473", "9.3.1.253"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpTegInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpTegInformationIeMeanings, s.2 = s.1
  respected := trpTegInformationIeExample
  broken := { trpTegInformationIeExample with facts := [{ what := "it is about the TEGs of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTegInformationIeSaysWhatIsSo.watch : Watch trpTegInformationIeSaysWhatIsSo where read := elements "TRP TEG Information" trpTegInformationIePlaces

/-! ## 9.3.1.276 Timing Error Margin -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timingErrorMarginIeComposition : Rule (ElementSent "Timing Error Margin") where
  sources := [⟨"38.473", "9.3.1.276"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn timingErrorMarginIeTable x.ies = [] ∧ outsideIn timingErrorMarginIeTable x.ies = [] ∧ invalidIn timingErrorMarginIeTable x.ies = [] ∧ misassignedIn timingErrorMarginIeTable x.criticality = []
  respected := timingErrorMarginIeExample
  broken := { timingErrorMarginIeExample with ies := timingErrorMarginIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingErrorMarginIeComposition.watch : Watch timingErrorMarginIeComposition where read := elements "Timing Error Margin" timingErrorMarginIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timingErrorMarginIeSaysWhatIsSo : Rule (ElementSent "Timing Error Margin") where
  sources := [⟨"38.473", "9.3.1.276"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timingErrorMarginIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timingErrorMarginIeMeanings, s.2 = s.1
  respected := timingErrorMarginIeExample
  broken := { timingErrorMarginIeExample with facts := [{ what := "this is the timing error margin of the TRP Rx TEG or of the TRP Tx TEG", yes := false, ie := ["Timing Error Margin"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingErrorMarginIeSaysWhatIsSo.watch : Watch timingErrorMarginIeSaysWhatIsSo where read := elements "Timing Error Margin" timingErrorMarginIePlaces

/-! ## 9.3.1.280 TRP Rx TEG Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpRxTegInformationIeComposition : Rule (ElementSent "TRP Rx TEG Information") where
  sources := [⟨"38.473", "9.3.1.280"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpRxTegInformationIeTable x.ies = [] ∧ outsideIn trpRxTegInformationIeTable x.ies = [] ∧ invalidIn trpRxTegInformationIeTable x.ies = [] ∧ misassignedIn trpRxTegInformationIeTable x.criticality = []
  respected := trpRxTegInformationIeExample
  broken := { trpRxTegInformationIeExample with ies := trpRxTegInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpRxTegInformationIeComposition.watch : Watch trpRxTegInformationIeComposition where read := elements "TRP Rx TEG Information" trpRxTegInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpRxTegInformationIeSaysWhatIsSo : Rule (ElementSent "TRP Rx TEG Information") where
  sources := [⟨"38.473", "9.3.1.280"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpRxTegInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpRxTegInformationIeMeanings, s.2 = s.1
  respected := trpRxTegInformationIeExample
  broken := { trpRxTegInformationIeExample with facts := [{ what := "it is about the Rx TEG of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpRxTegInformationIeSaysWhatIsSo.watch : Watch trpRxTegInformationIeSaysWhatIsSo where read := elements "TRP Rx TEG Information" trpRxTegInformationIePlaces

/-! ## 9.3.1.281 TRP Tx TEG Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpTxTegInformationIeComposition : Rule (ElementSent "TRP Tx TEG Information") where
  sources := [⟨"38.473", "9.3.1.281"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpTxTegInformationIeTable x.ies = [] ∧ outsideIn trpTxTegInformationIeTable x.ies = [] ∧ invalidIn trpTxTegInformationIeTable x.ies = [] ∧ misassignedIn trpTxTegInformationIeTable x.criticality = []
  respected := trpTxTegInformationIeExample
  broken := { trpTxTegInformationIeExample with ies := trpTxTegInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTxTegInformationIeComposition.watch : Watch trpTxTegInformationIeComposition where read := elements "TRP Tx TEG Information" trpTxTegInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpTxTegInformationIeSaysWhatIsSo : Rule (ElementSent "TRP Tx TEG Information") where
  sources := [⟨"38.473", "9.3.1.281"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpTxTegInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpTxTegInformationIeMeanings, s.2 = s.1
  respected := trpTxTegInformationIeExample
  broken := { trpTxTegInformationIeExample with facts := [{ what := "it is about the Tx TEG of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpTxTegInformationIeSaysWhatIsSo.watch : Watch trpTxTegInformationIeSaysWhatIsSo where read := elements "TRP Tx TEG Information" trpTxTegInformationIePlaces

/-! ## 9.3.1.282 TRP RxTx TEG Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trpRxtxTegInformationIeComposition : Rule (ElementSent "TRP RxTx TEG Information") where
  sources := [⟨"38.473", "9.3.1.282"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn trpRxtxTegInformationIeTable x.ies = [] ∧ outsideIn trpRxtxTegInformationIeTable x.ies = [] ∧ invalidIn trpRxtxTegInformationIeTable x.ies = [] ∧ misassignedIn trpRxtxTegInformationIeTable x.criticality = []
  respected := trpRxtxTegInformationIeExample
  broken := { trpRxtxTegInformationIeExample with ies := trpRxtxTegInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpRxtxTegInformationIeComposition.watch : Watch trpRxtxTegInformationIeComposition where read := elements "TRP RxTx TEG Information" trpRxtxTegInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trpRxtxTegInformationIeSaysWhatIsSo : Rule (ElementSent "TRP RxTx TEG Information") where
  sources := [⟨"38.473", "9.3.1.282"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpRxtxTegInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trpRxtxTegInformationIeMeanings, s.2 = s.1
  respected := trpRxtxTegInformationIeExample
  broken := { trpRxtxTegInformationIeExample with facts := [{ what := "it is about the RxTx TEG of the TRP", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpRxtxTegInformationIeSaysWhatIsSo.watch : Watch trpRxtxTegInformationIeSaysWhatIsSo where read := elements "TRP RxTx TEG Information" trpRxtxTegInformationIePlaces

/-! ## 9.3.1.338 Aggregated PRS Resource Set List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev aggregatedPrsResourceSetListIeComposition : Rule (ElementSent "Aggregated PRS Resource Set List") where
  sources := [⟨"38.473", "9.3.1.338"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn aggregatedPrsResourceSetListIeTable x.ies = [] ∧ outsideIn aggregatedPrsResourceSetListIeTable x.ies = [] ∧ invalidIn aggregatedPrsResourceSetListIeTable x.ies = [] ∧ misassignedIn aggregatedPrsResourceSetListIeTable x.criticality = []
  respected := aggregatedPrsResourceSetListIeExample
  broken := { aggregatedPrsResourceSetListIeExample with ies := aggregatedPrsResourceSetListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aggregatedPrsResourceSetListIeComposition.watch : Watch aggregatedPrsResourceSetListIeComposition where read := elements "Aggregated PRS Resource Set List" aggregatedPrsResourceSetListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev aggregatedPrsResourceSetListIeSaysWhatIsSo : Rule (ElementSent "Aggregated PRS Resource Set List") where
  sources := [⟨"38.473", "9.3.1.338"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said aggregatedPrsResourceSetListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said aggregatedPrsResourceSetListIeMeanings, s.2 = s.1
  respected := aggregatedPrsResourceSetListIeExample
  broken := { aggregatedPrsResourceSetListIeExample with facts := [{ what := "these are the aggregated PRS resource sets", yes := false, ie := ["Aggregated PRS Resource Set Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aggregatedPrsResourceSetListIeSaysWhatIsSo.watch : Watch aggregatedPrsResourceSetListIeSaysWhatIsSo where read := elements "Aggregated PRS Resource Set List" aggregatedPrsResourceSetListIePlaces

/-! ## 9.3.1.347 PRS Bandwidth Aggregation Request Information List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev prsBandwidthAggregationRequestInformationListIeComposition : Rule (ElementSent "PRS Bandwidth Aggregation Request Information List") where
  sources := [⟨"38.473", "9.3.1.347"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn prsBandwidthAggregationRequestInformationListIeTable x.ies = [] ∧ outsideIn prsBandwidthAggregationRequestInformationListIeTable x.ies = [] ∧ invalidIn prsBandwidthAggregationRequestInformationListIeTable x.ies = [] ∧ misassignedIn prsBandwidthAggregationRequestInformationListIeTable x.criticality = []
  respected := prsBandwidthAggregationRequestInformationListIeExample
  broken := { prsBandwidthAggregationRequestInformationListIeExample with ies := prsBandwidthAggregationRequestInformationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsBandwidthAggregationRequestInformationListIeComposition.watch : Watch prsBandwidthAggregationRequestInformationListIeComposition where read := elements "PRS Bandwidth Aggregation Request Information List" prsBandwidthAggregationRequestInformationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev prsBandwidthAggregationRequestInformationListIeSaysWhatIsSo : Rule (ElementSent "PRS Bandwidth Aggregation Request Information List") where
  sources := [⟨"38.473", "9.3.1.347"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said prsBandwidthAggregationRequestInformationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said prsBandwidthAggregationRequestInformationListIeMeanings, s.2 = s.1
  respected := prsBandwidthAggregationRequestInformationListIeExample
  broken := { prsBandwidthAggregationRequestInformationListIeExample with facts := [{ what := "this configuration of aggregated DL-PRS is asked for", yes := false, ie := ["PRS Bandwidth Aggregation Request Information List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsBandwidthAggregationRequestInformationListIeSaysWhatIsSo.watch : Watch prsBandwidthAggregationRequestInformationListIeSaysWhatIsSo where read := elements "PRS Bandwidth Aggregation Request Information List" prsBandwidthAggregationRequestInformationListIePlaces

end FiveG.F1ap
