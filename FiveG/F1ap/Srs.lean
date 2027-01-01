import FiveG.F1ap.SrsTables

/-! F1AP, SRS for positioning: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.175 Requested SRS Transmission Characteristics -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev requestedSrsTransmissionCharacteristicsIeComposition : Rule (ElementSent "Requested SRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.175"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn requestedSrsTransmissionCharacteristicsIeTable x.ies = [] ∧ outsideIn requestedSrsTransmissionCharacteristicsIeTable x.ies = [] ∧ invalidIn requestedSrsTransmissionCharacteristicsIeTable x.ies = [] ∧ misassignedIn requestedSrsTransmissionCharacteristicsIeTable x.criticality = []
  respected := requestedSrsTransmissionCharacteristicsIeExample
  broken := { requestedSrsTransmissionCharacteristicsIeExample with ies := requestedSrsTransmissionCharacteristicsIeExample.ies ++ requestedSrsTransmissionCharacteristicsIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsTransmissionCharacteristicsIeComposition.watch : Watch requestedSrsTransmissionCharacteristicsIeComposition where read := elements "Requested SRS Transmission Characteristics" requestedSrsTransmissionCharacteristicsIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev requestedSrsTransmissionCharacteristicsIeIesInTheirCase : Rule (ElementSent "Requested SRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.175"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ requestedSrsTransmissionCharacteristicsIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld requestedSrsTransmissionCharacteristicsIeConditions = [] ∧ x.uncalled requestedSrsTransmissionCharacteristicsIeConditions = []
  respected := requestedSrsTransmissionCharacteristicsIeExample
  broken := { requestedSrsTransmissionCharacteristicsIeExample with ies := [word "Resource Type" "periodic", group "FR1" [word "FR1 Bandwidth" "5"]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsTransmissionCharacteristicsIeIesInTheirCase.watch : Watch requestedSrsTransmissionCharacteristicsIeIesInTheirCase where read := elements "Requested SRS Transmission Characteristics" requestedSrsTransmissionCharacteristicsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev requestedSrsTransmissionCharacteristicsIeSaysWhatIsSo : Rule (ElementSent "Requested SRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.175"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said requestedSrsTransmissionCharacteristicsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said requestedSrsTransmissionCharacteristicsIeMeanings, s.2 = s.1
  respected := requestedSrsTransmissionCharacteristicsIeExample
  broken := { requestedSrsTransmissionCharacteristicsIeExample with facts := [{ what := "this is the SRS configuration asked for, for positioning the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsTransmissionCharacteristicsIeSaysWhatIsSo.watch : Watch requestedSrsTransmissionCharacteristicsIeSaysWhatIsSo where read := elements "Requested SRS Transmission Characteristics" requestedSrsTransmissionCharacteristicsIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev requestedSrsTransmissionCharacteristicsIeUse : Rule (ElementHandled "Requested SRS Transmission Characteristics") where
  sources := [⟨"38.473", "9.3.1.175"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due requestedSrsTransmissionCharacteristicsIeDuties ≠ []
  demands x := ∀ yes ∈ x.due requestedSrsTransmissionCharacteristicsIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := requestedSrsTransmissionCharacteristicsIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["SRS Resource Set List", "Spatial Relation Information"], place := [1] } }
  broken := { receiver := "gNB-DU", ies := requestedSrsTransmissionCharacteristicsIeExample.ies, deed := { what := "uses the IE", ie := ["SRS Resource Set List", "Spatial Relation Information"], place := [1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsTransmissionCharacteristicsIeUse.watch : Watch requestedSrsTransmissionCharacteristicsIeUse where read := elementsHandled "Requested SRS Transmission Characteristics" requestedSrsTransmissionCharacteristicsIePlaces

/-! ## 9.3.1.180 SRS Resource Set ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceSetIdIeComposition : Rule (ElementSent "SRS Resource Set ID") where
  sources := [⟨"38.473", "9.3.1.180"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn srsResourceSetIdIeTable x.ies = [] ∧ outsideIn srsResourceSetIdIeTable x.ies = [] ∧ invalidIn srsResourceSetIdIeTable x.ies = [] ∧ misassignedIn srsResourceSetIdIeTable x.criticality = []
  respected := srsResourceSetIdIeExample
  broken := { srsResourceSetIdIeExample with ies := srsResourceSetIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceSetIdIeComposition.watch : Watch srsResourceSetIdIeComposition where read := elements "SRS Resource Set ID" srsResourceSetIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceSetIdIeSaysWhatIsSo : Rule (ElementSent "SRS Resource Set ID") where
  sources := [⟨"38.473", "9.3.1.180"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said srsResourceSetIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceSetIdIeMeanings, s.2 = s.1
  respected := srsResourceSetIdIeExample
  broken := { srsResourceSetIdIeExample with facts := [{ what := "it is a resource set of the UE for UL SRS transmission, as TS 38.331 has it", yes := false, ie := ["SRS Resource Set ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceSetIdIeSaysWhatIsSo.watch : Watch srsResourceSetIdIeSaysWhatIsSo where read := elements "SRS Resource Set ID" srsResourceSetIdIePlaces

/-! ## 9.3.1.181 Spatial Relation Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev spatialRelationInformationIeComposition : Rule (ElementSent "Spatial Relation Information") where
  sources := [⟨"38.473", "9.3.1.181"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn spatialRelationInformationIeTable x.ies = [] ∧ outsideIn spatialRelationInformationIeTable x.ies = [] ∧ invalidIn spatialRelationInformationIeTable x.ies = [] ∧ misassignedIn spatialRelationInformationIeTable x.criticality = []
  respected := spatialRelationInformationIeExample
  broken := { spatialRelationInformationIeExample with ies := spatialRelationInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialRelationInformationIeComposition.watch : Watch spatialRelationInformationIeComposition where read := elements "Spatial Relation Information" spatialRelationInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev spatialRelationInformationIeSaysWhatIsSo : Rule (ElementSent "Spatial Relation Information") where
  sources := [⟨"38.473", "9.3.1.181"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said spatialRelationInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said spatialRelationInformationIeMeanings, s.2 = s.1
  respected := spatialRelationInformationIeExample
  broken := { spatialRelationInformationIeExample with facts := [{ what := "it is a spatial relation for the UE to send the UL SRS, as TS 38.321 and TS 38.331 have it", yes := false, ie := ["Spatial Relation for Resource ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialRelationInformationIeSaysWhatIsSo.watch : Watch spatialRelationInformationIeSaysWhatIsSo where read := elements "Spatial Relation Information" spatialRelationInformationIePlaces

/-! ## 9.3.1.182 SRS Resource Trigger -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceTriggerIeComposition : Rule (ElementSent "SRS Resource Trigger") where
  sources := [⟨"38.473", "9.3.1.182"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn srsResourceTriggerIeTable x.ies = [] ∧ outsideIn srsResourceTriggerIeTable x.ies = [] ∧ invalidIn srsResourceTriggerIeTable x.ies = [] ∧ misassignedIn srsResourceTriggerIeTable x.criticality = []
  respected := srsResourceTriggerIeExample
  broken := { srsResourceTriggerIeExample with ies := srsResourceTriggerIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTriggerIeComposition.watch : Watch srsResourceTriggerIeComposition where read := elements "SRS Resource Trigger" srsResourceTriggerIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceTriggerIeSaysWhatIsSo : Rule (ElementSent "SRS Resource Trigger") where
  sources := [⟨"38.473", "9.3.1.182"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said srsResourceTriggerIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceTriggerIeMeanings, s.2 = s.1
  respected := srsResourceTriggerIeExample
  broken := { srsResourceTriggerIeExample with facts := [{ what := "it is a DCI code point for an SRS resource set configuration, as TS 38.331 has it", yes := false, ie := ["Aperiodic SRS Resource Trigger List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTriggerIeSaysWhatIsSo.watch : Watch srsResourceTriggerIeSaysWhatIsSo where read := elements "SRS Resource Trigger" srsResourceTriggerIePlaces

/-! ## 9.3.1.192 SRS Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsConfigurationIeComposition : Rule (ElementSent "SRS Configuration") where
  sources := [⟨"38.473", "9.3.1.192"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srsConfigurationIeTable x.ies = [] ∧ outsideIn srsConfigurationIeTable x.ies = [] ∧ invalidIn srsConfigurationIeTable x.ies = [] ∧ misassignedIn srsConfigurationIeTable x.criticality = []
  respected := srsConfigurationIeExample
  broken := { srsConfigurationIeExample with ies := srsConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsConfigurationIeComposition.watch : Watch srsConfigurationIeComposition where read := elements "SRS Configuration" srsConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsConfigurationIeSaysWhatIsSo : Rule (ElementSent "SRS Configuration") where
  sources := [⟨"38.473", "9.3.1.192"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srsConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsConfigurationIeMeanings, s.2 = s.1
  respected := srsConfigurationIeExample
  broken := { srsConfigurationIeExample with facts := [{ what := "the gNB-CU configured this SRS configuration for the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsConfigurationIeSaysWhatIsSo.watch : Watch srsConfigurationIeSaysWhatIsSo where read := elements "SRS Configuration" srsConfigurationIePlaces

/-! ## 9.3.1.193 SRS Resource -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceIeComposition : Rule (ElementSent "SRS Resource") where
  sources := [⟨"38.473", "9.3.1.193"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srsResourceIeTable x.ies = [] ∧ outsideIn srsResourceIeTable x.ies = [] ∧ invalidIn srsResourceIeTable x.ies = [] ∧ misassignedIn srsResourceIeTable x.criticality = []
  respected := srsResourceIeExample
  broken := { srsResourceIeExample with ies := srsResourceIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceIeComposition.watch : Watch srsResourceIeComposition where read := elements "SRS Resource" srsResourceIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceIeSaysWhatIsSo : Rule (ElementSent "SRS Resource") where
  sources := [⟨"38.473", "9.3.1.193"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srsResourceIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceIeMeanings, s.2 = s.1
  respected := srsResourceIeExample
  broken := { srsResourceIeExample with facts := [{ what := "this is the SRS resource", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceIeSaysWhatIsSo.watch : Watch srsResourceIeSaysWhatIsSo where read := elements "SRS Resource" srsResourceIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev srsResourceIeUse : Rule (ElementHandled "SRS Resource") where
  sources := [⟨"38.473", "9.3.1.193"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due srsResourceIeDuties ≠ []
  demands x := ∀ yes ∈ x.due srsResourceIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := srsResourceIeExample.ies, deed := { what := "uses the IE", yes := false, ie := ["Number of Symbols"] } }
  broken := { receiver := "gNB-CU", ies := srsResourceIeExample.ies, deed := { what := "uses the IE", ie := ["Number of Symbols"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceIeUse.watch : Watch srsResourceIeUse where read := elementsHandled "SRS Resource" srsResourceIePlaces

/-! ## 9.3.1.194 Positioning SRS Resource -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev positioningSrsResourceIeComposition : Rule (ElementSent "Positioning SRS Resource") where
  sources := [⟨"38.473", "9.3.1.194"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn positioningSrsResourceIeTable x.ies = [] ∧ outsideIn positioningSrsResourceIeTable x.ies = [] ∧ invalidIn positioningSrsResourceIeTable x.ies = [] ∧ misassignedIn positioningSrsResourceIeTable x.criticality = []
  respected := positioningSrsResourceIeExample
  broken := { positioningSrsResourceIeExample with ies := positioningSrsResourceIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSrsResourceIeComposition.watch : Watch positioningSrsResourceIeComposition where read := elements "Positioning SRS Resource" positioningSrsResourceIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev positioningSrsResourceIeSaysWhatIsSo : Rule (ElementSent "Positioning SRS Resource") where
  sources := [⟨"38.473", "9.3.1.194"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said positioningSrsResourceIeMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningSrsResourceIeMeanings, s.2 = s.1
  respected := positioningSrsResourceIeExample
  broken := { positioningSrsResourceIeExample with facts := [{ what := "this is the SRS resource for positioning", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSrsResourceIeSaysWhatIsSo.watch : Watch positioningSrsResourceIeSaysWhatIsSo where read := elements "Positioning SRS Resource" positioningSrsResourceIePlaces

/-! ## 9.3.1.195 SRS Resource Set -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceSetIeComposition : Rule (ElementSent "SRS Resource Set") where
  sources := [⟨"38.473", "9.3.1.195"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srsResourceSetIeTable x.ies = [] ∧ outsideIn srsResourceSetIeTable x.ies = [] ∧ invalidIn srsResourceSetIeTable x.ies = [] ∧ misassignedIn srsResourceSetIeTable x.criticality = []
  respected := srsResourceSetIeExample
  broken := { srsResourceSetIeExample with ies := srsResourceSetIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceSetIeComposition.watch : Watch srsResourceSetIeComposition where read := elements "SRS Resource Set" srsResourceSetIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceSetIeSaysWhatIsSo : Rule (ElementSent "SRS Resource Set") where
  sources := [⟨"38.473", "9.3.1.195"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srsResourceSetIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceSetIeMeanings, s.2 = s.1
  respected := srsResourceSetIeExample
  broken := { srsResourceSetIeExample with facts := [{ what := "this is an SRS resource set of the UE for UL SRS transmission", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceSetIeSaysWhatIsSo.watch : Watch srsResourceSetIeSaysWhatIsSo where read := elements "SRS Resource Set" srsResourceSetIePlaces

/-! ## 9.3.1.196 Positioning SRS Resource Set -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev positioningSrsResourceSetIeComposition : Rule (ElementSent "Positioning SRS Resource Set") where
  sources := [⟨"38.473", "9.3.1.196"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn positioningSrsResourceSetIeTable x.ies = [] ∧ outsideIn positioningSrsResourceSetIeTable x.ies = [] ∧ invalidIn positioningSrsResourceSetIeTable x.ies = [] ∧ misassignedIn positioningSrsResourceSetIeTable x.criticality = []
  respected := positioningSrsResourceSetIeExample
  broken := { positioningSrsResourceSetIeExample with ies := positioningSrsResourceSetIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSrsResourceSetIeComposition.watch : Watch positioningSrsResourceSetIeComposition where read := elements "Positioning SRS Resource Set" positioningSrsResourceSetIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev positioningSrsResourceSetIeSaysWhatIsSo : Rule (ElementSent "Positioning SRS Resource Set") where
  sources := [⟨"38.473", "9.3.1.196"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said positioningSrsResourceSetIeMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningSrsResourceSetIeMeanings, s.2 = s.1
  respected := positioningSrsResourceSetIeExample
  broken := { positioningSrsResourceSetIeExample with facts := [{ what := "this is a positioning SRS resource set of the UE for UL SRS transmission", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSrsResourceSetIeSaysWhatIsSo.watch : Watch positioningSrsResourceSetIeSaysWhatIsSo where read := elements "Positioning SRS Resource Set" positioningSrsResourceSetIePlaces

/-! ## 9.3.1.201 Pathloss Reference Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev pathlossReferenceInformationIeComposition : Rule (ElementSent "Pathloss Reference Information") where
  sources := [⟨"38.473", "9.3.1.201"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn pathlossReferenceInformationIeTable x.ies = [] ∧ outsideIn pathlossReferenceInformationIeTable x.ies = [] ∧ invalidIn pathlossReferenceInformationIeTable x.ies = [] ∧ misassignedIn pathlossReferenceInformationIeTable x.criticality = []
  respected := pathlossReferenceInformationIeExample
  broken := { pathlossReferenceInformationIeExample with ies := pathlossReferenceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathlossReferenceInformationIeComposition.watch : Watch pathlossReferenceInformationIeComposition where read := elements "Pathloss Reference Information" pathlossReferenceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev pathlossReferenceInformationIeSaysWhatIsSo : Rule (ElementSent "Pathloss Reference Information") where
  sources := [⟨"38.473", "9.3.1.201"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pathlossReferenceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said pathlossReferenceInformationIeMeanings, s.2 = s.1
  respected := pathlossReferenceInformationIeExample
  broken := { pathlossReferenceInformationIeExample with facts := [{ what := "it is a pathloss reference for the UE to send the UL SRS", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathlossReferenceInformationIeSaysWhatIsSo.watch : Watch pathlossReferenceInformationIeSaysWhatIsSo where read := elements "Pathloss Reference Information" pathlossReferenceInformationIePlaces

/-! ## 9.3.1.210 Spatial Relation Information per SRS Resource -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev spatialRelationInformationPerSrsResourceIeComposition : Rule (ElementSent "Spatial Relation Information per SRS Resource") where
  sources := [⟨"38.473", "9.3.1.210"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn spatialRelationInformationPerSrsResourceIeTable x.ies = [] ∧ outsideIn spatialRelationInformationPerSrsResourceIeTable x.ies = [] ∧ invalidIn spatialRelationInformationPerSrsResourceIeTable x.ies = [] ∧ misassignedIn spatialRelationInformationPerSrsResourceIeTable x.criticality = []
  respected := spatialRelationInformationPerSrsResourceIeExample
  broken := { spatialRelationInformationPerSrsResourceIeExample with ies := spatialRelationInformationPerSrsResourceIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialRelationInformationPerSrsResourceIeComposition.watch : Watch spatialRelationInformationPerSrsResourceIeComposition where read := elements "Spatial Relation Information per SRS Resource" spatialRelationInformationPerSrsResourceIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev spatialRelationInformationPerSrsResourceIeSaysWhatIsSo : Rule (ElementSent "Spatial Relation Information per SRS Resource") where
  sources := [⟨"38.473", "9.3.1.210"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said spatialRelationInformationPerSrsResourceIeMeanings ≠ []
  demands x := ∀ s ∈ x.said spatialRelationInformationPerSrsResourceIeMeanings, s.2 = s.1
  respected := spatialRelationInformationPerSrsResourceIeExample
  broken := { spatialRelationInformationPerSrsResourceIeExample with facts := [{ what := "the LMF recommends this spatial relation for sending each UL SRS resource", yes := false, ie := ["Spatial Relation per SRS Resource List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spatialRelationInformationPerSrsResourceIeSaysWhatIsSo.watch : Watch spatialRelationInformationPerSrsResourceIeSaysWhatIsSo where read := elements "Spatial Relation Information per SRS Resource" spatialRelationInformationPerSrsResourceIePlaces

/-! ## 9.3.1.247 SRS Resource type -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsResourceTypeIeComposition : Rule (ElementSent "SRS Resource type") where
  sources := [⟨"38.473", "9.3.1.247"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn srsResourceTypeIeTable x.ies = [] ∧ outsideIn srsResourceTypeIeTable x.ies = [] ∧ invalidIn srsResourceTypeIeTable x.ies = [] ∧ misassignedIn srsResourceTypeIeTable x.criticality = []
  respected := srsResourceTypeIeExample
  broken := { srsResourceTypeIeExample with ies := srsResourceTypeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTypeIeComposition.watch : Watch srsResourceTypeIeComposition where read := elements "SRS Resource type" srsResourceTypeIePlaces

/-- In this case the IE may be there. -/
abbrev srsResourceTypeIeIesAllowed : Rule (ElementSent "SRS Resource type") where
  sources := [⟨"38.473", "9.3.1.247"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ srsResourceTypeIeAllowed, ∃ k ∈ c.cases x.toMessageSent, k.1 = true
  demands x := ∃ c ∈ srsResourceTypeIeAllowed, (true, true) ∈ c.cases x.toMessageSent
  respected := srsResourceTypeIeExample
  broken := { srsResourceTypeIeExample with ies := [group "SRS" [num "SRS Resource ID" 1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTypeIeIesAllowed.watch : Watch srsResourceTypeIeIesAllowed where read := elements "SRS Resource type" srsResourceTypeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsResourceTypeIeSaysWhatIsSo : Rule (ElementSent "SRS Resource type") where
  sources := [⟨"38.473", "9.3.1.247"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said srsResourceTypeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsResourceTypeIeMeanings, s.2 = s.1
  respected := srsResourceTypeIeExample
  broken := { srsResourceTypeIeExample with facts := [{ what := "this is the kind of SRS resource", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTypeIeSaysWhatIsSo.watch : Watch srsResourceTypeIeSaysWhatIsSo where read := elements "SRS Resource type" srsResourceTypeIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev srsResourceTypeIeUse : Rule (ElementHandled "SRS Resource type") where
  sources := [⟨"38.473", "9.3.1.247"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due srsResourceTypeIeDuties ≠ []
  demands x := ∀ yes ∈ x.due srsResourceTypeIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := srsResourceTypeIeExample2.ies, deed := { what := "uses the IE", yes := false, ie := ["SRS Port Index"] } }
  broken := { receiver := "gNB-CU", ies := srsResourceTypeIeExample2.ies, deed := { what := "uses the IE", ie := ["SRS Port Index"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsResourceTypeIeUse.watch : Watch srsResourceTypeIeUse where read := elementsHandled "SRS Resource type" srsResourceTypeIePlaces

/-! ## 9.3.1.333 Time Window Information SRS List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timeWindowInformationSrsListIeComposition : Rule (ElementSent "Time Window Information SRS List") where
  sources := [⟨"38.473", "9.3.1.333"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn timeWindowInformationSrsListIeTable x.ies = [] ∧ outsideIn timeWindowInformationSrsListIeTable x.ies = [] ∧ invalidIn timeWindowInformationSrsListIeTable x.ies = [] ∧ misassignedIn timeWindowInformationSrsListIeTable x.criticality = []
  respected := timeWindowInformationSrsListIeExample
  broken := { timeWindowInformationSrsListIeExample with ies := timeWindowInformationSrsListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationSrsListIeComposition.watch : Watch timeWindowInformationSrsListIeComposition where read := elements "Time Window Information SRS List" timeWindowInformationSrsListIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev timeWindowInformationSrsListIeIesInTheirCase : Rule (ElementSent "Time Window Information SRS List") where
  sources := [⟨"38.473", "9.3.1.333"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ timeWindowInformationSrsListIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld timeWindowInformationSrsListIeConditions = [] ∧ x.uncalled timeWindowInformationSrsListIeConditions = []
  respected := timeWindowInformationSrsListIeExample
  broken := { timeWindowInformationSrsListIeExample with ies := [list "Time Window Information SRS List" [[group "Time Window Start" [num "System Frame Number" 1, num "Slot Number" 1, num "Symbol Index" 1], group "Symbols" [word "Duration in Symbols" "1"], word "Time Window Type" "periodic"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationSrsListIeIesInTheirCase.watch : Watch timeWindowInformationSrsListIeIesInTheirCase where read := elements "Time Window Information SRS List" timeWindowInformationSrsListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timeWindowInformationSrsListIeSaysWhatIsSo : Rule (ElementSent "Time Window Information SRS List") where
  sources := [⟨"38.473", "9.3.1.333"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said timeWindowInformationSrsListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timeWindowInformationSrsListIeMeanings, s.2 = s.1
  respected := timeWindowInformationSrsListIeExample
  broken := { timeWindowInformationSrsListIeExample with facts := [{ what := "the UL SRS is asked to be sent in these time windows", yes := false, ie := ["Time Window Information SRS List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationSrsListIeSaysWhatIsSo.watch : Watch timeWindowInformationSrsListIeSaysWhatIsSo where read := elements "Time Window Information SRS List" timeWindowInformationSrsListIePlaces

/-! ## 9.3.1.334 Time Window Information Measurement List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev timeWindowInformationMeasurementListIeComposition : Rule (ElementSent "Time Window Information Measurement List") where
  sources := [⟨"38.473", "9.3.1.334"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn timeWindowInformationMeasurementListIeTable x.ies = [] ∧ outsideIn timeWindowInformationMeasurementListIeTable x.ies = [] ∧ invalidIn timeWindowInformationMeasurementListIeTable x.ies = [] ∧ misassignedIn timeWindowInformationMeasurementListIeTable x.criticality = []
  respected := timeWindowInformationMeasurementListIeExample
  broken := { timeWindowInformationMeasurementListIeExample with ies := timeWindowInformationMeasurementListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationMeasurementListIeComposition.watch : Watch timeWindowInformationMeasurementListIeComposition where read := elements "Time Window Information Measurement List" timeWindowInformationMeasurementListIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev timeWindowInformationMeasurementListIeIesInTheirCase : Rule (ElementSent "Time Window Information Measurement List") where
  sources := [⟨"38.473", "9.3.1.334"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ timeWindowInformationMeasurementListIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld timeWindowInformationMeasurementListIeConditions = [] ∧ x.uncalled timeWindowInformationMeasurementListIeConditions = []
  respected := timeWindowInformationMeasurementListIeExample
  broken := { timeWindowInformationMeasurementListIeExample with ies := [list "Time Window Information Measurement List" [[group "Slots" [word "Duration in Slots" "1"], word "Time Window Type" "periodic", group "Time Window Start" [num "System Frame Number" 1, num "Slot Number" 1, num "Symbol Index" 1]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationMeasurementListIeIesInTheirCase.watch : Watch timeWindowInformationMeasurementListIeIesInTheirCase where read := elements "Time Window Information Measurement List" timeWindowInformationMeasurementListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev timeWindowInformationMeasurementListIeSaysWhatIsSo : Rule (ElementSent "Time Window Information Measurement List") where
  sources := [⟨"38.473", "9.3.1.334"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said timeWindowInformationMeasurementListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said timeWindowInformationMeasurementListIeMeanings, s.2 = s.1
  respected := timeWindowInformationMeasurementListIeExample
  broken := { timeWindowInformationMeasurementListIeExample with facts := [{ what := "the UL SRS is asked to be measured in these time windows", yes := false, ie := ["Time Window Information Measurement List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeWindowInformationMeasurementListIeSaysWhatIsSo.watch : Watch timeWindowInformationMeasurementListIeSaysWhatIsSo where read := elements "Time Window Information Measurement List" timeWindowInformationMeasurementListIePlaces

/-! ## 9.3.1.336 Positioning Validity Area Cell List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev positioningValidityAreaCellListIeComposition : Rule (ElementSent "Positioning Validity Area Cell List") where
  sources := [⟨"38.473", "9.3.1.336"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn positioningValidityAreaCellListIeTable x.ies = [] ∧ outsideIn positioningValidityAreaCellListIeTable x.ies = [] ∧ invalidIn positioningValidityAreaCellListIeTable x.ies = [] ∧ misassignedIn positioningValidityAreaCellListIeTable x.criticality = []
  respected := positioningValidityAreaCellListIeExample
  broken := { positioningValidityAreaCellListIeExample with ies := positioningValidityAreaCellListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningValidityAreaCellListIeComposition.watch : Watch positioningValidityAreaCellListIeComposition where read := elements "Positioning Validity Area Cell List" positioningValidityAreaCellListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev positioningValidityAreaCellListIeSaysWhatIsSo : Rule (ElementSent "Positioning Validity Area Cell List") where
  sources := [⟨"38.473", "9.3.1.336"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said positioningValidityAreaCellListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said positioningValidityAreaCellListIeMeanings, s.2 = s.1
  respected := positioningValidityAreaCellListIeExample
  broken := { positioningValidityAreaCellListIeExample with facts := [{ what := "these cells are of the validity area", yes := false, ie := ["Positioning Validity Area Cell List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningValidityAreaCellListIeSaysWhatIsSo.watch : Watch positioningValidityAreaCellListIeSaysWhatIsSo where read := elements "Positioning Validity Area Cell List" positioningValidityAreaCellListIePlaces

/-! ## 9.3.1.337 Aggregated Positioning SRS Resource Set List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev aggregatedPositioningSrsResourceSetListIeComposition : Rule (ElementSent "Aggregated Positioning SRS Resource Set List") where
  sources := [⟨"38.473", "9.3.1.337"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn aggregatedPositioningSrsResourceSetListIeTable x.ies = [] ∧ outsideIn aggregatedPositioningSrsResourceSetListIeTable x.ies = [] ∧ invalidIn aggregatedPositioningSrsResourceSetListIeTable x.ies = [] ∧ misassignedIn aggregatedPositioningSrsResourceSetListIeTable x.criticality = []
  respected := aggregatedPositioningSrsResourceSetListIeExample
  broken := { aggregatedPositioningSrsResourceSetListIeExample with ies := aggregatedPositioningSrsResourceSetListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aggregatedPositioningSrsResourceSetListIeComposition.watch : Watch aggregatedPositioningSrsResourceSetListIeComposition where read := elements "Aggregated Positioning SRS Resource Set List" aggregatedPositioningSrsResourceSetListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev aggregatedPositioningSrsResourceSetListIeSaysWhatIsSo : Rule (ElementSent "Aggregated Positioning SRS Resource Set List") where
  sources := [⟨"38.473", "9.3.1.337"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said aggregatedPositioningSrsResourceSetListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said aggregatedPositioningSrsResourceSetListIeMeanings, s.2 = s.1
  respected := aggregatedPositioningSrsResourceSetListIeExample
  broken := { aggregatedPositioningSrsResourceSetListIeExample with facts := [{ what := "these are the aggregated positioning SRS resource sets", yes := false, ie := ["Aggregated SRS Positioning Resource Set List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aggregatedPositioningSrsResourceSetListIeSaysWhatIsSo.watch : Watch aggregatedPositioningSrsResourceSetListIeSaysWhatIsSo where read := elements "Aggregated Positioning SRS Resource Set List" aggregatedPositioningSrsResourceSetListIePlaces

/-! ## 9.3.1.339 Validity Area specific SRS Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev validityAreaSpecificSrsInformationIeComposition : Rule (ElementSent "Validity Area specific SRS Information") where
  sources := [⟨"38.473", "9.3.1.339"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn validityAreaSpecificSrsInformationIeTable x.ies = [] ∧ outsideIn validityAreaSpecificSrsInformationIeTable x.ies = [] ∧ invalidIn validityAreaSpecificSrsInformationIeTable x.ies = [] ∧ misassignedIn validityAreaSpecificSrsInformationIeTable x.criticality = []
  respected := validityAreaSpecificSrsInformationIeExample
  broken := { validityAreaSpecificSrsInformationIeExample with ies := validityAreaSpecificSrsInformationIeExample.ies ++ validityAreaSpecificSrsInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityAreaSpecificSrsInformationIeComposition.watch : Watch validityAreaSpecificSrsInformationIeComposition where read := elements "Validity Area specific SRS Information" validityAreaSpecificSrsInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev validityAreaSpecificSrsInformationIeSaysWhatIsSo : Rule (ElementSent "Validity Area specific SRS Information") where
  sources := [⟨"38.473", "9.3.1.339"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said validityAreaSpecificSrsInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said validityAreaSpecificSrsInformationIeMeanings, s.2 = s.1
  respected := validityAreaSpecificSrsInformationIeExample
  broken := { validityAreaSpecificSrsInformationIeExample with facts := [{ what := "it is about the SRS", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityAreaSpecificSrsInformationIeSaysWhatIsSo.watch : Watch validityAreaSpecificSrsInformationIeSaysWhatIsSo where read := elements "Validity Area specific SRS Information" validityAreaSpecificSrsInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev validityAreaSpecificSrsInformationIeUse : Rule (ElementHandled "Validity Area specific SRS Information") where
  sources := [⟨"38.473", "9.3.1.339"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due validityAreaSpecificSrsInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due validityAreaSpecificSrsInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := validityAreaSpecificSrsInformationIeExample.ies, deed := { what := "applies the IE", yes := false, ie := ["aperiodic"] } }
  broken := { receiver := "gNB-DU", ies := validityAreaSpecificSrsInformationIeExample.ies, deed := { what := "applies the IE", ie := ["aperiodic"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityAreaSpecificSrsInformationIeUse.watch : Watch validityAreaSpecificSrsInformationIeUse where read := elementsHandled "Validity Area specific SRS Information" validityAreaSpecificSrsInformationIePlaces

/-! ## 9.3.1.340 Requested SRS Preconfiguration Characteristics List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev requestedSrsPreconfigurationCharacteristicsListIeComposition : Rule (ElementSent "Requested SRS Preconfiguration Characteristics List") where
  sources := [⟨"38.473", "9.3.1.340"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn requestedSrsPreconfigurationCharacteristicsListIeTable x.ies = [] ∧ outsideIn requestedSrsPreconfigurationCharacteristicsListIeTable x.ies = [] ∧ invalidIn requestedSrsPreconfigurationCharacteristicsListIeTable x.ies = [] ∧ misassignedIn requestedSrsPreconfigurationCharacteristicsListIeTable x.criticality = []
  respected := requestedSrsPreconfigurationCharacteristicsListIeExample
  broken := { requestedSrsPreconfigurationCharacteristicsListIeExample with ies := requestedSrsPreconfigurationCharacteristicsListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsPreconfigurationCharacteristicsListIeComposition.watch : Watch requestedSrsPreconfigurationCharacteristicsListIeComposition where read := elements "Requested SRS Preconfiguration Characteristics List" requestedSrsPreconfigurationCharacteristicsListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev requestedSrsPreconfigurationCharacteristicsListIeSaysWhatIsSo : Rule (ElementSent "Requested SRS Preconfiguration Characteristics List") where
  sources := [⟨"38.473", "9.3.1.340"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said requestedSrsPreconfigurationCharacteristicsListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said requestedSrsPreconfigurationCharacteristicsListIeMeanings, s.2 = s.1
  respected := requestedSrsPreconfigurationCharacteristicsListIeExample
  broken := { requestedSrsPreconfigurationCharacteristicsListIeExample with facts := [{ what := "these SRS preconfigurations are asked for", yes := false, ie := ["Requested SRS Preconfiguration List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedSrsPreconfigurationCharacteristicsListIeSaysWhatIsSo.watch : Watch requestedSrsPreconfigurationCharacteristicsListIeSaysWhatIsSo where read := elements "Requested SRS Preconfiguration Characteristics List" requestedSrsPreconfigurationCharacteristicsListIePlaces

/-! ## 9.3.1.341 SRS Preconfiguration List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsPreconfigurationListIeComposition : Rule (ElementSent "SRS Preconfiguration List") where
  sources := [⟨"38.473", "9.3.1.341"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn srsPreconfigurationListIeTable x.ies = [] ∧ outsideIn srsPreconfigurationListIeTable x.ies = [] ∧ invalidIn srsPreconfigurationListIeTable x.ies = [] ∧ misassignedIn srsPreconfigurationListIeTable x.criticality = []
  respected := srsPreconfigurationListIeExample
  broken := { srsPreconfigurationListIeExample with ies := srsPreconfigurationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsPreconfigurationListIeComposition.watch : Watch srsPreconfigurationListIeComposition where read := elements "SRS Preconfiguration List" srsPreconfigurationListIePlaces

/-- What is in an IE, and the values that it takes, are as the clause says. -/
abbrev srsPreconfigurationListIeContentAsSaid : Rule (ElementSent "SRS Preconfiguration List") where
  sources := [⟨"38.473", "9.3.1.341"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ srsPreconfigurationListIeContents, c.cases x.toMessageSent ≠ []
  demands x := x.misfilled srsPreconfigurationListIeContents = []
  respected := srsPreconfigurationListIeExample
  broken := { srsPreconfigurationListIeExample with ies := [list "SRS Preconfiguration List" [[group "SRS-PosRRC-InactiveValidityAreaConfig" [group "something else" []], list "Positioning Validity Area Cell List" [[num "NR CGI" 7]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsPreconfigurationListIeContentAsSaid.watch : Watch srsPreconfigurationListIeContentAsSaid where read := elements "SRS Preconfiguration List" srsPreconfigurationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsPreconfigurationListIeSaysWhatIsSo : Rule (ElementSent "SRS Preconfiguration List") where
  sources := [⟨"38.473", "9.3.1.341"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said srsPreconfigurationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsPreconfigurationListIeMeanings, s.2 = s.1
  respected := srsPreconfigurationListIeExample
  broken := { srsPreconfigurationListIeExample with facts := [{ what := "these are the SRS preconfigurations", yes := false, ie := ["SRS Preconfiguration List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsPreconfigurationListIeSaysWhatIsSo.watch : Watch srsPreconfigurationListIeSaysWhatIsSo where read := elements "SRS Preconfiguration List" srsPreconfigurationListIePlaces

/-! ## 9.3.1.342 SRS Periodicity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev srsPeriodicityIeComposition : Rule (ElementSent "SRS Periodicity") where
  sources := [⟨"38.473", "9.3.1.342"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn srsPeriodicityIeTable x.ies = [] ∧ outsideIn srsPeriodicityIeTable x.ies = [] ∧ invalidIn srsPeriodicityIeTable x.ies = [] ∧ misassignedIn srsPeriodicityIeTable x.criticality = []
  respected := srsPeriodicityIeExample
  broken := { srsPeriodicityIeExample with ies := srsPeriodicityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsPeriodicityIeComposition.watch : Watch srsPeriodicityIeComposition where read := elements "SRS Periodicity" srsPeriodicityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev srsPeriodicityIeSaysWhatIsSo : Rule (ElementSent "SRS Periodicity") where
  sources := [⟨"38.473", "9.3.1.342"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said srsPeriodicityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said srsPeriodicityIeMeanings, s.2 = s.1
  respected := srsPeriodicityIeExample
  broken := { srsPeriodicityIeExample with facts := [{ what := "this is the period of the SRS", yes := false, ie := ["SRS Periodicity"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsPeriodicityIeSaysWhatIsSo.watch : Watch srsPeriodicityIeSaysWhatIsSo where read := elements "SRS Periodicity" srsPeriodicityIePlaces

/-! ## 9.3.1.343 Tx Hopping Configuration -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev txHoppingConfigurationIeComposition : Rule (ElementSent "Tx Hopping Configuration") where
  sources := [⟨"38.473", "9.3.1.343"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn txHoppingConfigurationIeTable x.ies = [] ∧ outsideIn txHoppingConfigurationIeTable x.ies = [] ∧ invalidIn txHoppingConfigurationIeTable x.ies = [] ∧ misassignedIn txHoppingConfigurationIeTable x.criticality = []
  respected := txHoppingConfigurationIeExample
  broken := { txHoppingConfigurationIeExample with ies := txHoppingConfigurationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def txHoppingConfigurationIeComposition.watch : Watch txHoppingConfigurationIeComposition where read := elements "Tx Hopping Configuration" txHoppingConfigurationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev txHoppingConfigurationIeSaysWhatIsSo : Rule (ElementSent "Tx Hopping Configuration") where
  sources := [⟨"38.473", "9.3.1.343"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said txHoppingConfigurationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said txHoppingConfigurationIeMeanings, s.2 = s.1
  respected := txHoppingConfigurationIeExample
  broken := { txHoppingConfigurationIeExample with facts := [{ what := "this is the configuration of the Tx frequency hopping of the SRS", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def txHoppingConfigurationIeSaysWhatIsSo.watch : Watch txHoppingConfigurationIeSaysWhatIsSo where read := elements "Tx Hopping Configuration" txHoppingConfigurationIePlaces

/-! ## 9.3.1.351 Validity Area specific SRS Information Extended -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev validityAreaSpecificSrsInformationExtendedIeComposition : Rule (ElementSent "Validity Area specific SRS Information Extended") where
  sources := [⟨"38.473", "9.3.1.351"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn validityAreaSpecificSrsInformationExtendedIeTable x.ies = [] ∧ outsideIn validityAreaSpecificSrsInformationExtendedIeTable x.ies = [] ∧ invalidIn validityAreaSpecificSrsInformationExtendedIeTable x.ies = [] ∧ misassignedIn validityAreaSpecificSrsInformationExtendedIeTable x.criticality = []
  respected := validityAreaSpecificSrsInformationExtendedIeExample
  broken := { validityAreaSpecificSrsInformationExtendedIeExample with ies := validityAreaSpecificSrsInformationExtendedIeExample.ies ++ validityAreaSpecificSrsInformationExtendedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityAreaSpecificSrsInformationExtendedIeComposition.watch : Watch validityAreaSpecificSrsInformationExtendedIeComposition where read := elements "Validity Area specific SRS Information Extended" validityAreaSpecificSrsInformationExtendedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev validityAreaSpecificSrsInformationExtendedIeSaysWhatIsSo : Rule (ElementSent "Validity Area specific SRS Information Extended") where
  sources := [⟨"38.473", "9.3.1.351"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said validityAreaSpecificSrsInformationExtendedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said validityAreaSpecificSrsInformationExtendedIeMeanings, s.2 = s.1
  respected := validityAreaSpecificSrsInformationExtendedIeExample
  broken := { validityAreaSpecificSrsInformationExtendedIeExample with facts := [{ what := "it is more about the SRS", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityAreaSpecificSrsInformationExtendedIeSaysWhatIsSo.watch : Watch validityAreaSpecificSrsInformationExtendedIeSaysWhatIsSo where read := elements "Validity Area specific SRS Information Extended" validityAreaSpecificSrsInformationExtendedIePlaces

/-! ## 9.3.1.372 Area-specific Semi-persistent SRS Positioning Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev areaSpecificSemiPersistentSrsPositioningInformationIeComposition : Rule (ElementSent "Area-specific Semi-persistent SRS Positioning Information") where
  sources := [⟨"38.473", "9.3.1.372"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn areaSpecificSemiPersistentSrsPositioningInformationIeTable x.ies = [] ∧ outsideIn areaSpecificSemiPersistentSrsPositioningInformationIeTable x.ies = [] ∧ invalidIn areaSpecificSemiPersistentSrsPositioningInformationIeTable x.ies = [] ∧ misassignedIn areaSpecificSemiPersistentSrsPositioningInformationIeTable x.criticality = []
  respected := areaSpecificSemiPersistentSrsPositioningInformationIeExample
  broken := { areaSpecificSemiPersistentSrsPositioningInformationIeExample with ies := areaSpecificSemiPersistentSrsPositioningInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaSpecificSemiPersistentSrsPositioningInformationIeComposition.watch : Watch areaSpecificSemiPersistentSrsPositioningInformationIeComposition where read := elements "Area-specific Semi-persistent SRS Positioning Information" areaSpecificSemiPersistentSrsPositioningInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev areaSpecificSemiPersistentSrsPositioningInformationIeSaysWhatIsSo : Rule (ElementSent "Area-specific Semi-persistent SRS Positioning Information") where
  sources := [⟨"38.473", "9.3.1.372"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said areaSpecificSemiPersistentSrsPositioningInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said areaSpecificSemiPersistentSrsPositioningInformationIeMeanings, s.2 = s.1
  respected := areaSpecificSemiPersistentSrsPositioningInformationIeExample
  broken := { areaSpecificSemiPersistentSrsPositioningInformationIeExample with facts := [{ what := "it is for the semi-persistent SRS of an area-specific SRS configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaSpecificSemiPersistentSrsPositioningInformationIeSaysWhatIsSo.watch : Watch areaSpecificSemiPersistentSrsPositioningInformationIeSaysWhatIsSo where read := elements "Area-specific Semi-persistent SRS Positioning Information" areaSpecificSemiPersistentSrsPositioningInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev areaSpecificSemiPersistentSrsPositioningInformationIeUse : Rule (ElementHandled "Area-specific Semi-persistent SRS Positioning Information") where
  sources := [⟨"38.473", "9.3.1.372"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due areaSpecificSemiPersistentSrsPositioningInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due areaSpecificSemiPersistentSrsPositioningInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := areaSpecificSemiPersistentSrsPositioningInformationIeExample.ies, deed := { what := "applies the IE", yes := false, ie := ["Spatial Relation Information"] } }
  broken := { receiver := "gNB-DU", ies := areaSpecificSemiPersistentSrsPositioningInformationIeExample.ies, deed := { what := "applies the IE", ie := ["Spatial Relation Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaSpecificSemiPersistentSrsPositioningInformationIeUse.watch : Watch areaSpecificSemiPersistentSrsPositioningInformationIeUse where read := elementsHandled "Area-specific Semi-persistent SRS Positioning Information" areaSpecificSemiPersistentSrsPositioningInformationIePlaces

end FiveG.F1ap
