import FiveG.F1ap.TrafficTables

/-! F1AP, TSC traffic and what is reported of it, E1 to F1 transport: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.63 QoS Flow Identifier -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev qosFlowIdentifierIeComposition : Rule (ElementSent "QoS Flow Identifier") where
  sources := [⟨"38.473", "9.3.1.63"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn qosFlowIdentifierIeTable x.ies = [] ∧ outsideIn qosFlowIdentifierIeTable x.ies = [] ∧ invalidIn qosFlowIdentifierIeTable x.ies = [] ∧ misassignedIn qosFlowIdentifierIeTable x.criticality = []
  respected := qosFlowIdentifierIeExample
  broken := { qosFlowIdentifierIeExample with ies := qosFlowIdentifierIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowIdentifierIeComposition.watch : Watch qosFlowIdentifierIeComposition where read := elements "QoS Flow Identifier" qosFlowIdentifierIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev qosFlowIdentifierIeSaysWhatIsSo : Rule (ElementSent "QoS Flow Identifier") where
  sources := [⟨"38.473", "9.3.1.63"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qosFlowIdentifierIeMeanings ≠ []
  demands x := ∀ s ∈ x.said qosFlowIdentifierIeMeanings, s.2 = s.1
  respected := qosFlowIdentifierIeExample
  broken := { qosFlowIdentifierIeExample with facts := [{ what := "it identifies a QoS flow in a PDU session, or an MBS QoS flow in an MBS session, as TS 23.501 has it", yes := false, ie := ["QoS Flow Identifier"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosFlowIdentifierIeSaysWhatIsSo.watch : Watch qosFlowIdentifierIeSaysWhatIsSo where read := elements "QoS Flow Identifier" qosFlowIdentifierIePlaces

/-! ## 9.3.1.141 TSC Traffic Characteristics -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev tscTrafficCharacteristicsIeComposition : Rule (ElementSent "TSC Traffic Characteristics") where
  sources := [⟨"38.473", "9.3.1.141"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn tscTrafficCharacteristicsIeTable x.ies = [] ∧ outsideIn tscTrafficCharacteristicsIeTable x.ies = [] ∧ invalidIn tscTrafficCharacteristicsIeTable x.ies = [] ∧ misassignedIn tscTrafficCharacteristicsIeTable x.criticality = []
  respected := tscTrafficCharacteristicsIeExample
  broken := { tscTrafficCharacteristicsIeExample with ies := tscTrafficCharacteristicsIeExample.ies ++ tscTrafficCharacteristicsIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscTrafficCharacteristicsIeComposition.watch : Watch tscTrafficCharacteristicsIeComposition where read := elements "TSC Traffic Characteristics" tscTrafficCharacteristicsIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev tscTrafficCharacteristicsIeSaysWhatIsSo : Rule (ElementSent "TSC Traffic Characteristics") where
  sources := [⟨"38.473", "9.3.1.141"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said tscTrafficCharacteristicsIeMeanings ≠ []
  demands x := ∀ s ∈ x.said tscTrafficCharacteristicsIeMeanings, s.2 = s.1
  respected := tscTrafficCharacteristicsIeExample
  broken := { tscTrafficCharacteristicsIeExample with facts := [{ what := "these are the characteristics of the traffic of TSC QoS flows", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscTrafficCharacteristicsIeSaysWhatIsSo.watch : Watch tscTrafficCharacteristicsIeSaysWhatIsSo where read := elements "TSC Traffic Characteristics" tscTrafficCharacteristicsIePlaces

/-! ## 9.3.1.142 TSC Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev tscAssistanceInformationIeComposition : Rule (ElementSent "TSC Assistance Information") where
  sources := [⟨"38.473", "9.3.1.142"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn tscAssistanceInformationIeTable x.ies = [] ∧ outsideIn tscAssistanceInformationIeTable x.ies = [] ∧ invalidIn tscAssistanceInformationIeTable x.ies = [] ∧ misassignedIn tscAssistanceInformationIeTable x.criticality = []
  respected := tscAssistanceInformationIeExample
  broken := { tscAssistanceInformationIeExample with ies := tscAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscAssistanceInformationIeComposition.watch : Watch tscAssistanceInformationIeComposition where read := elements "TSC Assistance Information" tscAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev tscAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "TSC Assistance Information") where
  sources := [⟨"38.473", "9.3.1.142"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said tscAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said tscAssistanceInformationIeMeanings, s.2 = s.1
  respected := tscAssistanceInformationIeExample
  broken := { tscAssistanceInformationIeExample with facts := [{ what := "this is the TSC assistance information of a TSC QoS flow, in the uplink or the downlink", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscAssistanceInformationIeSaysWhatIsSo.watch : Watch tscAssistanceInformationIeSaysWhatIsSo where read := elements "TSC Assistance Information" tscAssistanceInformationIePlaces

/-! ## 9.3.1.143 Periodicity -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev periodicityIeComposition : Rule (ElementSent "Periodicity") where
  sources := [⟨"38.473", "9.3.1.143"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn periodicityIeTable x.ies = [] ∧ outsideIn periodicityIeTable x.ies = [] ∧ invalidIn periodicityIeTable x.ies = [] ∧ misassignedIn periodicityIeTable x.criticality = []
  respected := periodicityIeExample
  broken := { periodicityIeExample with ies := periodicityIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityIeComposition.watch : Watch periodicityIeComposition where read := elements "Periodicity" periodicityIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev periodicityIeSaysWhatIsSo : Rule (ElementSent "Periodicity") where
  sources := [⟨"38.473", "9.3.1.143"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said periodicityIeMeanings ≠ []
  demands x := ∀ s ∈ x.said periodicityIeMeanings, s.2 = s.1
  respected := periodicityIeExample
  broken := { periodicityIeExample with facts := [{ what := "this is the Periodicity of TS 23.501, in units of 1 us", yes := false, ie := ["Periodicity"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityIeSaysWhatIsSo.watch : Watch periodicityIeSaysWhatIsSo where read := elements "Periodicity" periodicityIePlaces

/-! ## 9.3.1.144 Burst Arrival Time -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev burstArrivalTimeIeComposition : Rule (ElementSent "Burst Arrival Time") where
  sources := [⟨"38.473", "9.3.1.144"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn burstArrivalTimeIeTable x.ies = [] ∧ outsideIn burstArrivalTimeIeTable x.ies = [] ∧ invalidIn burstArrivalTimeIeTable x.ies = [] ∧ misassignedIn burstArrivalTimeIeTable x.criticality = []
  respected := burstArrivalTimeIeExample
  broken := { burstArrivalTimeIeExample with ies := burstArrivalTimeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstArrivalTimeIeComposition.watch : Watch burstArrivalTimeIeComposition where read := elements "Burst Arrival Time" burstArrivalTimeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev burstArrivalTimeIeSaysWhatIsSo : Rule (ElementSent "Burst Arrival Time") where
  sources := [⟨"38.473", "9.3.1.144"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said burstArrivalTimeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said burstArrivalTimeIeMeanings, s.2 = s.1
  respected := burstArrivalTimeIeExample
  broken := { burstArrivalTimeIeExample with facts := [{ what := "this is the Burst Arrival Time of TS 23.501, coded as the ReferenceTime of TS 38.331 and exact to 1 us", yes := false, ie := ["Burst Arrival Time"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstArrivalTimeIeSaysWhatIsSo.watch : Watch burstArrivalTimeIeSaysWhatIsSo where read := elements "Burst Arrival Time" burstArrivalTimeIePlaces

/-! ## 9.3.1.145 Extended Packet Delay Budget -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev extendedPacketDelayBudgetIeComposition : Rule (ElementSent "Extended Packet Delay Budget") where
  sources := [⟨"38.473", "9.3.1.145"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn extendedPacketDelayBudgetIeTable x.ies = [] ∧ outsideIn extendedPacketDelayBudgetIeTable x.ies = [] ∧ invalidIn extendedPacketDelayBudgetIeTable x.ies = [] ∧ misassignedIn extendedPacketDelayBudgetIeTable x.criticality = []
  respected := extendedPacketDelayBudgetIeExample
  broken := { extendedPacketDelayBudgetIeExample with ies := extendedPacketDelayBudgetIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedPacketDelayBudgetIeComposition.watch : Watch extendedPacketDelayBudgetIeComposition where read := elements "Extended Packet Delay Budget" extendedPacketDelayBudgetIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev extendedPacketDelayBudgetIeSaysWhatIsSo : Rule (ElementSent "Extended Packet Delay Budget") where
  sources := [⟨"38.473", "9.3.1.145"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said extendedPacketDelayBudgetIeMeanings ≠ []
  demands x := ∀ s ∈ x.said extendedPacketDelayBudgetIeMeanings, s.2 = s.1
  respected := extendedPacketDelayBudgetIeExample
  broken := { extendedPacketDelayBudgetIeExample with facts := [{ what := "this is the packet delay budget of a QoS flow: the longest that a packet may be delayed, in units of 0.01 ms", yes := false, ie := ["Extended Packet Delay Budget"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedPacketDelayBudgetIeSaysWhatIsSo.watch : Watch extendedPacketDelayBudgetIeSaysWhatIsSo where read := elements "Extended Packet Delay Budget" extendedPacketDelayBudgetIePlaces

/-! ## 9.3.1.231 Survival Time -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev survivalTimeIeComposition : Rule (ElementSent "Survival Time") where
  sources := [⟨"38.473", "9.3.1.231"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn survivalTimeIeTable x.ies = [] ∧ outsideIn survivalTimeIeTable x.ies = [] ∧ invalidIn survivalTimeIeTable x.ies = [] ∧ misassignedIn survivalTimeIeTable x.criticality = []
  respected := survivalTimeIeExample
  broken := { survivalTimeIeExample with ies := survivalTimeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def survivalTimeIeComposition.watch : Watch survivalTimeIeComposition where read := elements "Survival Time" survivalTimeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev survivalTimeIeSaysWhatIsSo : Rule (ElementSent "Survival Time") where
  sources := [⟨"38.473", "9.3.1.231"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said survivalTimeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said survivalTimeIeMeanings, s.2 = s.1
  respected := survivalTimeIeExample
  broken := { survivalTimeIeExample with facts := [{ what := "it is the survival time of TS 23.501 of the TSC QoS flow, in units of 1 us", yes := false, ie := ["Survival Time"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def survivalTimeIeSaysWhatIsSo.watch : Watch survivalTimeIeSaysWhatIsSo where read := elements "Survival Time" survivalTimeIePlaces

/-! ## 9.3.1.271 gNB-DU UE Slice Maximum Bit Rate List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gnbDuUeSliceMaximumBitRateListIeComposition : Rule (ElementSent "gNB-DU UE Slice Maximum Bit Rate List") where
  sources := [⟨"38.473", "9.3.1.271"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn gnbDuUeSliceMaximumBitRateListIeTable x.ies = [] ∧ outsideIn gnbDuUeSliceMaximumBitRateListIeTable x.ies = [] ∧ invalidIn gnbDuUeSliceMaximumBitRateListIeTable x.ies = [] ∧ misassignedIn gnbDuUeSliceMaximumBitRateListIeTable x.criticality = []
  respected := gnbDuUeSliceMaximumBitRateListIeExample
  broken := { gnbDuUeSliceMaximumBitRateListIeExample with ies := gnbDuUeSliceMaximumBitRateListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuUeSliceMaximumBitRateListIeComposition.watch : Watch gnbDuUeSliceMaximumBitRateListIeComposition where read := elements "gNB-DU UE Slice Maximum Bit Rate List" gnbDuUeSliceMaximumBitRateListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gnbDuUeSliceMaximumBitRateListIeSaysWhatIsSo : Rule (ElementSent "gNB-DU UE Slice Maximum Bit Rate List") where
  sources := [⟨"38.473", "9.3.1.271"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuUeSliceMaximumBitRateListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gnbDuUeSliceMaximumBitRateListIeMeanings, s.2 = s.1
  respected := gnbDuUeSliceMaximumBitRateListIeExample
  broken := { gnbDuUeSliceMaximumBitRateListIeExample with facts := [{ what := "it is the UE Slice Maximum Bit Rate List of TS 23.501", yes := false, ie := ["UE Slice Maximum Bit Rate Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuUeSliceMaximumBitRateListIeSaysWhatIsSo.watch : Watch gnbDuUeSliceMaximumBitRateListIeSaysWhatIsSo where read := elements "gNB-DU UE Slice Maximum Bit Rate List" gnbDuUeSliceMaximumBitRateListIePlaces

/-! ## 9.3.1.300 Burst Arrival Time Window -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev burstArrivalTimeWindowIeComposition : Rule (ElementSent "Burst Arrival Time Window") where
  sources := [⟨"38.473", "9.3.1.300"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn burstArrivalTimeWindowIeTable x.ies = [] ∧ outsideIn burstArrivalTimeWindowIeTable x.ies = [] ∧ invalidIn burstArrivalTimeWindowIeTable x.ies = [] ∧ misassignedIn burstArrivalTimeWindowIeTable x.criticality = []
  respected := burstArrivalTimeWindowIeExample
  broken := { burstArrivalTimeWindowIeExample with ies := burstArrivalTimeWindowIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstArrivalTimeWindowIeComposition.watch : Watch burstArrivalTimeWindowIeComposition where read := elements "Burst Arrival Time Window" burstArrivalTimeWindowIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev burstArrivalTimeWindowIeSaysWhatIsSo : Rule (ElementSent "Burst Arrival Time Window") where
  sources := [⟨"38.473", "9.3.1.300"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said burstArrivalTimeWindowIeMeanings ≠ []
  demands x := ∀ s ∈ x.said burstArrivalTimeWindowIeMeanings, s.2 = s.1
  respected := burstArrivalTimeWindowIeExample
  broken := { burstArrivalTimeWindowIeExample with facts := [{ what := "it is the burst arrival time window of TS 23.501 of the TSC QoS flow", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstArrivalTimeWindowIeSaysWhatIsSo.watch : Watch burstArrivalTimeWindowIeSaysWhatIsSo where read := elements "Burst Arrival Time Window" burstArrivalTimeWindowIePlaces

/-! ## 9.3.1.301 Periodicity Range -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev periodicityRangeIeComposition : Rule (ElementSent "Periodicity Range") where
  sources := [⟨"38.473", "9.3.1.301"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn periodicityRangeIeTable x.ies = [] ∧ outsideIn periodicityRangeIeTable x.ies = [] ∧ invalidIn periodicityRangeIeTable x.ies = [] ∧ misassignedIn periodicityRangeIeTable x.criticality = []
  respected := periodicityRangeIeExample
  broken := { periodicityRangeIeExample with ies := periodicityRangeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityRangeIeComposition.watch : Watch periodicityRangeIeComposition where read := elements "Periodicity Range" periodicityRangeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev periodicityRangeIeSaysWhatIsSo : Rule (ElementSent "Periodicity Range") where
  sources := [⟨"38.473", "9.3.1.301"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said periodicityRangeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said periodicityRangeIeMeanings, s.2 = s.1
  respected := periodicityRangeIeExample
  broken := { periodicityRangeIeExample with facts := [{ what := "it is the periodicity range of TS 23.501 for the TSC QoS flow", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicityRangeIeSaysWhatIsSo.watch : Watch periodicityRangeIeSaysWhatIsSo where read := elements "Periodicity Range" periodicityRangeIePlaces

/-! ## 9.3.1.302 TSC Traffic Characteristics Feedback -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev tscTrafficCharacteristicsFeedbackIeComposition : Rule (ElementSent "TSC Traffic Characteristics Feedback") where
  sources := [⟨"38.473", "9.3.1.302"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn tscTrafficCharacteristicsFeedbackIeTable x.ies = [] ∧ outsideIn tscTrafficCharacteristicsFeedbackIeTable x.ies = [] ∧ invalidIn tscTrafficCharacteristicsFeedbackIeTable x.ies = [] ∧ misassignedIn tscTrafficCharacteristicsFeedbackIeTable x.criticality = []
  respected := tscTrafficCharacteristicsFeedbackIeExample
  broken := { tscTrafficCharacteristicsFeedbackIeExample with ies := tscTrafficCharacteristicsFeedbackIeExample.ies ++ tscTrafficCharacteristicsFeedbackIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscTrafficCharacteristicsFeedbackIeComposition.watch : Watch tscTrafficCharacteristicsFeedbackIeComposition where read := elements "TSC Traffic Characteristics Feedback" tscTrafficCharacteristicsFeedbackIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev tscTrafficCharacteristicsFeedbackIeSaysWhatIsSo : Rule (ElementSent "TSC Traffic Characteristics Feedback") where
  sources := [⟨"38.473", "9.3.1.302"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said tscTrafficCharacteristicsFeedbackIeMeanings ≠ []
  demands x := ∀ s ∈ x.said tscTrafficCharacteristicsFeedbackIeMeanings, s.2 = s.1
  respected := tscTrafficCharacteristicsFeedbackIeExample
  broken := { tscTrafficCharacteristicsFeedbackIeExample with facts := [{ what := "it is the feedback on the characteristics of the TSC traffic of a TSC QoS flow, as TS 23.501 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscTrafficCharacteristicsFeedbackIeSaysWhatIsSo.watch : Watch tscTrafficCharacteristicsFeedbackIeSaysWhatIsSo where read := elements "TSC Traffic Characteristics Feedback" tscTrafficCharacteristicsFeedbackIePlaces

/-! ## 9.3.1.303 TSC Feedback Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev tscFeedbackInformationIeComposition : Rule (ElementSent "TSC Feedback Information") where
  sources := [⟨"38.473", "9.3.1.303"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn tscFeedbackInformationIeTable x.ies = [] ∧ outsideIn tscFeedbackInformationIeTable x.ies = [] ∧ invalidIn tscFeedbackInformationIeTable x.ies = [] ∧ misassignedIn tscFeedbackInformationIeTable x.criticality = []
  respected := tscFeedbackInformationIeExample
  broken := { tscFeedbackInformationIeExample with ies := tscFeedbackInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscFeedbackInformationIeComposition.watch : Watch tscFeedbackInformationIeComposition where read := elements "TSC Feedback Information" tscFeedbackInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev tscFeedbackInformationIeSaysWhatIsSo : Rule (ElementSent "TSC Feedback Information") where
  sources := [⟨"38.473", "9.3.1.303"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said tscFeedbackInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said tscFeedbackInformationIeMeanings, s.2 = s.1
  respected := tscFeedbackInformationIeExample
  broken := { tscFeedbackInformationIeExample with facts := [{ what := "it is the TSC feedback for a TSC QoS flow, in the uplink or the downlink, as TS 23.501 has it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscFeedbackInformationIeSaysWhatIsSo.watch : Watch tscFeedbackInformationIeSaysWhatIsSo where read := elements "TSC Feedback Information" tscFeedbackInformationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev tscFeedbackInformationIeUse : Rule (ElementHandled "TSC Feedback Information") where
  sources := [⟨"38.473", "9.3.1.303"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due tscFeedbackInformationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due tscFeedbackInformationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := tscFeedbackInformationIeExample.ies, deed := { what := "applies the IE though the feedback is a reactive RAN feedback", yes := false, ie := ["Adjusted Periodicity"] } }
  broken := { receiver := "gNB-CU", ies := tscFeedbackInformationIeExample.ies, deed := { what := "applies the IE though the feedback is a reactive RAN feedback", ie := ["Adjusted Periodicity"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscFeedbackInformationIeUse.watch : Watch tscFeedbackInformationIeUse where read := elementsHandled "TSC Feedback Information" tscFeedbackInformationIePlaces

/-! ## 9.3.1.320 N6 Jitter Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev n6JitterInformationIeComposition : Rule (ElementSent "N6 Jitter Information") where
  sources := [⟨"38.473", "9.3.1.320"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn n6JitterInformationIeTable x.ies = [] ∧ outsideIn n6JitterInformationIeTable x.ies = [] ∧ invalidIn n6JitterInformationIeTable x.ies = [] ∧ misassignedIn n6JitterInformationIeTable x.criticality = []
  respected := n6JitterInformationIeExample
  broken := { n6JitterInformationIeExample with ies := n6JitterInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6JitterInformationIeComposition.watch : Watch n6JitterInformationIeComposition where read := elements "N6 Jitter Information" n6JitterInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev n6JitterInformationIeSaysWhatIsSo : Rule (ElementSent "N6 Jitter Information") where
  sources := [⟨"38.473", "9.3.1.320"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said n6JitterInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said n6JitterInformationIeMeanings, s.2 = s.1
  respected := n6JitterInformationIeExample
  broken := { n6JitterInformationIeExample with facts := [{ what := "this is the N6 jitter that goes with the Periodicity in the downlink", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6JitterInformationIeSaysWhatIsSo.watch : Watch n6JitterInformationIeSaysWhatIsSo where read := elements "N6 Jitter Information" n6JitterInformationIePlaces

/-! ## 9.3.1.321 ECN Marking or Congestion Information Reporting Request -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ecnMarkingOrCongestionInformationReportingRequestIeComposition : Rule (ElementSent "ECN Marking or Congestion Information Reporting Request") where
  sources := [⟨"38.473", "9.3.1.321"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ecnMarkingOrCongestionInformationReportingRequestIeTable x.ies = [] ∧ outsideIn ecnMarkingOrCongestionInformationReportingRequestIeTable x.ies = [] ∧ invalidIn ecnMarkingOrCongestionInformationReportingRequestIeTable x.ies = [] ∧ misassignedIn ecnMarkingOrCongestionInformationReportingRequestIeTable x.criticality = []
  respected := ecnMarkingOrCongestionInformationReportingRequestIeExample
  broken := { ecnMarkingOrCongestionInformationReportingRequestIeExample with ies := ecnMarkingOrCongestionInformationReportingRequestIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ecnMarkingOrCongestionInformationReportingRequestIeComposition.watch : Watch ecnMarkingOrCongestionInformationReportingRequestIeComposition where read := elements "ECN Marking or Congestion Information Reporting Request" ecnMarkingOrCongestionInformationReportingRequestIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ecnMarkingOrCongestionInformationReportingRequestIeSaysWhatIsSo : Rule (ElementSent "ECN Marking or Congestion Information Reporting Request") where
  sources := [⟨"38.473", "9.3.1.321"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ecnMarkingOrCongestionInformationReportingRequestIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ecnMarkingOrCongestionInformationReportingRequestIeMeanings, s.2 = s.1
  respected := ecnMarkingOrCongestionInformationReportingRequestIeExample
  broken := { ecnMarkingOrCongestionInformationReportingRequestIeExample with facts := [{ what := "the gNB-DU is asked, for a DRB, to report what ECN marking needs, or to report congestion", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ecnMarkingOrCongestionInformationReportingRequestIeSaysWhatIsSo.watch : Watch ecnMarkingOrCongestionInformationReportingRequestIeSaysWhatIsSo where read := elements "ECN Marking or Congestion Information Reporting Request" ecnMarkingOrCongestionInformationReportingRequestIePlaces

/-! ## 9.3.1.322 ECN Marking or Congestion Information Reporting Status -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/27 in problems.json. -/
abbrev ecnMarkingOrCongestionInformationReportingStatusIeComposition : Rule (ElementSent "ECN Marking or Congestion Information Reporting Status") where
  sources := [⟨"38.473", "9.3.1.322"⟩, ⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn ecnMarkingOrCongestionInformationReportingStatusIeTable x.ies = [] ∧ outsideIn ecnMarkingOrCongestionInformationReportingStatusIeTable x.ies = [] ∧ invalidIn ecnMarkingOrCongestionInformationReportingStatusIeTable x.ies = [] ∧ misassignedIn ecnMarkingOrCongestionInformationReportingStatusIeTable x.criticality = []
  respected := ecnMarkingOrCongestionInformationReportingStatusIeExample
  broken := { ecnMarkingOrCongestionInformationReportingStatusIeExample with ies := ecnMarkingOrCongestionInformationReportingStatusIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ecnMarkingOrCongestionInformationReportingStatusIeComposition.watch : Watch ecnMarkingOrCongestionInformationReportingStatusIeComposition where read := elements "ECN Marking or Congestion Information Reporting Status" ecnMarkingOrCongestionInformationReportingStatusIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ecnMarkingOrCongestionInformationReportingStatusIeSaysWhatIsSo : Rule (ElementSent "ECN Marking or Congestion Information Reporting Status") where
  sources := [⟨"38.473", "9.3.1.322"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ecnMarkingOrCongestionInformationReportingStatusIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ecnMarkingOrCongestionInformationReportingStatusIeMeanings, s.2 = s.1
  respected := ecnMarkingOrCongestionInformationReportingStatusIeExample
  broken := { ecnMarkingOrCongestionInformationReportingStatusIeExample with facts := [{ what := "this is the status of the reports for ECN marking or about congestion for a DRB", yes := false, ie := ["ECN Marking or Congestion Information Reporting Status"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ecnMarkingOrCongestionInformationReportingStatusIeSaysWhatIsSo.watch : Watch ecnMarkingOrCongestionInformationReportingStatusIeSaysWhatIsSo where read := elements "ECN Marking or Congestion Information Reporting Status" ecnMarkingOrCongestionInformationReportingStatusIePlaces

/-! ## 9.3.1.345 RAN Sharing Assistance Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ranSharingAssistanceInformationIeComposition : Rule (ElementSent "RAN Sharing Assistance Information") where
  sources := [⟨"38.473", "9.3.1.345"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ranSharingAssistanceInformationIeTable x.ies = [] ∧ outsideIn ranSharingAssistanceInformationIeTable x.ies = [] ∧ invalidIn ranSharingAssistanceInformationIeTable x.ies = [] ∧ misassignedIn ranSharingAssistanceInformationIeTable x.criticality = []
  respected := ranSharingAssistanceInformationIeExample
  broken := { ranSharingAssistanceInformationIeExample with ies := ranSharingAssistanceInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranSharingAssistanceInformationIeComposition.watch : Watch ranSharingAssistanceInformationIeComposition where read := elements "RAN Sharing Assistance Information" ranSharingAssistanceInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ranSharingAssistanceInformationIeSaysWhatIsSo : Rule (ElementSent "RAN Sharing Assistance Information") where
  sources := [⟨"38.473", "9.3.1.345"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ranSharingAssistanceInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ranSharingAssistanceInformationIeMeanings, s.2 = s.1
  respected := ranSharingAssistanceInformationIeExample
  broken := { ranSharingAssistanceInformationIeExample with facts := [{ what := "it helps the gNB-DU to decide whether to set up F1-U tunnel resources for an F1 MBS session context", yes := false, ie := ["RAN Sharing Assistance Information"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranSharingAssistanceInformationIeSaysWhatIsSo.watch : Watch ranSharingAssistanceInformationIeSaysWhatIsSo where read := elements "RAN Sharing Assistance Information" ranSharingAssistanceInformationIePlaces

/-! ## 9.3.1.353 Available Bitrate Reporting Threshold List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev availableBitrateReportingThresholdListIeComposition : Rule (ElementSent "Available Bitrate Reporting Threshold List") where
  sources := [⟨"38.473", "9.3.1.353"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn availableBitrateReportingThresholdListIeTable x.ies = [] ∧ outsideIn availableBitrateReportingThresholdListIeTable x.ies = [] ∧ invalidIn availableBitrateReportingThresholdListIeTable x.ies = [] ∧ misassignedIn availableBitrateReportingThresholdListIeTable x.criticality = []
  respected := availableBitrateReportingThresholdListIeExample
  broken := { availableBitrateReportingThresholdListIeExample with ies := availableBitrateReportingThresholdListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableBitrateReportingThresholdListIeComposition.watch : Watch availableBitrateReportingThresholdListIeComposition where read := elements "Available Bitrate Reporting Threshold List" availableBitrateReportingThresholdListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev availableBitrateReportingThresholdListIeSaysWhatIsSo : Rule (ElementSent "Available Bitrate Reporting Threshold List") where
  sources := [⟨"38.473", "9.3.1.353"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said availableBitrateReportingThresholdListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said availableBitrateReportingThresholdListIeMeanings, s.2 = s.1
  respected := availableBitrateReportingThresholdListIeExample
  broken := { availableBitrateReportingThresholdListIeExample with facts := [{ what := "these are the thresholds for the report of the available bit rate of TS 23.501, for UL, DL or both", yes := false, ie := ["Available Bitrate Report Threshold Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableBitrateReportingThresholdListIeSaysWhatIsSo.watch : Watch availableBitrateReportingThresholdListIeSaysWhatIsSo where read := elements "Available Bitrate Reporting Threshold List" availableBitrateReportingThresholdListIePlaces

/-! ## 9.3.1.370 UE Performance Delay Monitoring -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uePerformanceDelayMonitoringIeComposition : Rule (ElementSent "UE Performance Delay Monitoring") where
  sources := [⟨"38.473", "9.3.1.370"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uePerformanceDelayMonitoringIeTable x.ies = [] ∧ outsideIn uePerformanceDelayMonitoringIeTable x.ies = [] ∧ invalidIn uePerformanceDelayMonitoringIeTable x.ies = [] ∧ misassignedIn uePerformanceDelayMonitoringIeTable x.criticality = []
  respected := uePerformanceDelayMonitoringIeExample
  broken := { uePerformanceDelayMonitoringIeExample with ies := uePerformanceDelayMonitoringIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePerformanceDelayMonitoringIeComposition.watch : Watch uePerformanceDelayMonitoringIeComposition where read := elements "UE Performance Delay Monitoring" uePerformanceDelayMonitoringIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uePerformanceDelayMonitoringIeSaysWhatIsSo : Rule (ElementSent "UE Performance Delay Monitoring") where
  sources := [⟨"38.473", "9.3.1.370"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uePerformanceDelayMonitoringIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uePerformanceDelayMonitoringIeMeanings, s.2 = s.1
  respected := uePerformanceDelayMonitoringIeExample
  broken := { uePerformanceDelayMonitoringIeExample with facts := [{ what := "these are the parameters of the delay measurements of UE performance, or the order to stop one", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePerformanceDelayMonitoringIeSaysWhatIsSo.watch : Watch uePerformanceDelayMonitoringIeSaysWhatIsSo where read := elements "UE Performance Delay Monitoring" uePerformanceDelayMonitoringIePlaces

/-! ## 9.3.2.1 UP Transport Layer Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev upTransportLayerInformationIeComposition : Rule (ElementSent "UP Transport Layer Information") where
  sources := [⟨"38.473", "9.3.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn upTransportLayerInformationIeTable x.ies = [] ∧ outsideIn upTransportLayerInformationIeTable x.ies = [] ∧ invalidIn upTransportLayerInformationIeTable x.ies = [] ∧ misassignedIn upTransportLayerInformationIeTable x.criticality = []
  respected := upTransportLayerInformationIeExample
  broken := { upTransportLayerInformationIeExample with ies := upTransportLayerInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upTransportLayerInformationIeComposition.watch : Watch upTransportLayerInformationIeComposition where read := elements "UP Transport Layer Information" upTransportLayerInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev upTransportLayerInformationIeSaysWhatIsSo : Rule (ElementSent "UP Transport Layer Information") where
  sources := [⟨"38.473", "9.3.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said upTransportLayerInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said upTransportLayerInformationIeMeanings, s.2 = s.1
  respected := upTransportLayerInformationIeExample
  broken := { upTransportLayerInformationIeExample with facts := [{ what := "it identifies an F1 transport bearer that goes with a DRB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upTransportLayerInformationIeSaysWhatIsSo.watch : Watch upTransportLayerInformationIeSaysWhatIsSo where read := elements "UP Transport Layer Information" upTransportLayerInformationIePlaces

/-! ## 9.3.2.2 GTP-TEID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev gtpTeidIeComposition : Rule (ElementSent "GTP-TEID") where
  sources := [⟨"38.473", "9.3.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn gtpTeidIeTable x.ies = [] ∧ outsideIn gtpTeidIeTable x.ies = [] ∧ invalidIn gtpTeidIeTable x.ies = [] ∧ misassignedIn gtpTeidIeTable x.criticality = []
  respected := gtpTeidIeExample
  broken := { gtpTeidIeExample with ies := gtpTeidIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gtpTeidIeComposition.watch : Watch gtpTeidIeComposition where read := elements "GTP-TEID" gtpTeidIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev gtpTeidIeSaysWhatIsSo : Rule (ElementSent "GTP-TEID") where
  sources := [⟨"38.473", "9.3.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said gtpTeidIeMeanings ≠ []
  demands x := ∀ s ∈ x.said gtpTeidIeMeanings, s.2 = s.1
  respected := gtpTeidIeExample
  broken := { gtpTeidIeExample with facts := [{ what := "it is the GTP Tunnel Endpoint Identifier to use for the user plane transport between the gNB-CU and the gNB-DU", yes := false, ie := ["GTP-TEID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gtpTeidIeSaysWhatIsSo.watch : Watch gtpTeidIeSaysWhatIsSo where read := elements "GTP-TEID" gtpTeidIePlaces

/-! ## 9.3.2.3 Transport Layer Address -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transportLayerAddressIeComposition : Rule (ElementSent "Transport Layer Address") where
  sources := [⟨"38.473", "9.3.2.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn transportLayerAddressIeTable x.ies = [] ∧ outsideIn transportLayerAddressIeTable x.ies = [] ∧ invalidIn transportLayerAddressIeTable x.ies = [] ∧ misassignedIn transportLayerAddressIeTable x.criticality = []
  respected := transportLayerAddressIeExample
  broken := { transportLayerAddressIeExample with ies := transportLayerAddressIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportLayerAddressIeComposition.watch : Watch transportLayerAddressIeComposition where read := elements "Transport Layer Address" transportLayerAddressIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transportLayerAddressIeSaysWhatIsSo : Rule (ElementSent "Transport Layer Address") where
  sources := [⟨"38.473", "9.3.2.3"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said transportLayerAddressIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transportLayerAddressIeMeanings, s.2 = s.1
  respected := transportLayerAddressIeExample
  broken := { transportLayerAddressIeExample with facts := [{ what := "it is an IP address", yes := false, ie := ["Transport Layer Address"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportLayerAddressIeSaysWhatIsSo.watch : Watch transportLayerAddressIeSaysWhatIsSo where read := elements "Transport Layer Address" transportLayerAddressIePlaces

/-- What the receiver should do with the element, or should not do. -/
abbrev transportLayerAddressIeUseAdvised : Rule (ElementHandled "Transport Layer Address") where
  sources := [⟨"38.473", "9.3.2.3"⟩]
  strength := .should
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.due transportLayerAddressIeAdvice ≠ []
  demands x := ∀ yes ∈ x.due transportLayerAddressIeAdvice, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := transportLayerAddressIeExample.ies, deed := { what := "interprets the address in the radio network layer", yes := false, ie := ["Transport Layer Address"] } }
  broken := { receiver := "gNB-DU", ies := transportLayerAddressIeExample.ies, deed := { what := "interprets the address in the radio network layer", ie := ["Transport Layer Address"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportLayerAddressIeUseAdvised.watch : Watch transportLayerAddressIeUseAdvised where read := elementsHandled "Transport Layer Address" transportLayerAddressIePlaces

/-! ## 9.3.2.4 CP Transport Layer Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev cpTransportLayerInformationIeComposition : Rule (ElementSent "CP Transport Layer Information") where
  sources := [⟨"38.473", "9.3.2.4"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn cpTransportLayerInformationIeTable x.ies = [] ∧ outsideIn cpTransportLayerInformationIeTable x.ies = [] ∧ invalidIn cpTransportLayerInformationIeTable x.ies = [] ∧ misassignedIn cpTransportLayerInformationIeTable x.criticality = []
  respected := cpTransportLayerInformationIeExample
  broken := { cpTransportLayerInformationIeExample with ies := cpTransportLayerInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpTransportLayerInformationIeComposition.watch : Watch cpTransportLayerInformationIeComposition where read := elements "CP Transport Layer Information" cpTransportLayerInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev cpTransportLayerInformationIeSaysWhatIsSo : Rule (ElementSent "CP Transport Layer Information") where
  sources := [⟨"38.473", "9.3.2.4"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said cpTransportLayerInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said cpTransportLayerInformationIeMeanings, s.2 = s.1
  respected := cpTransportLayerInformationIeExample
  broken := { cpTransportLayerInformationIeExample with facts := [{ what := "it is about the transport layer of the F1 control plane between a gNB-CU and a gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpTransportLayerInformationIeSaysWhatIsSo.watch : Watch cpTransportLayerInformationIeSaysWhatIsSo where read := elements "CP Transport Layer Information" cpTransportLayerInformationIePlaces

/-! ## 9.3.2.5 Transport Layer Address Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev transportLayerAddressInfoIeComposition : Rule (ElementSent "Transport Layer Address Info") where
  sources := [⟨"38.473", "9.3.2.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn transportLayerAddressInfoIeTable x.ies = [] ∧ outsideIn transportLayerAddressInfoIeTable x.ies = [] ∧ invalidIn transportLayerAddressInfoIeTable x.ies = [] ∧ misassignedIn transportLayerAddressInfoIeTable x.criticality = []
  respected := transportLayerAddressInfoIeExample
  broken := { transportLayerAddressInfoIeExample with ies := transportLayerAddressInfoIeExample.ies ++ transportLayerAddressInfoIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportLayerAddressInfoIeComposition.watch : Watch transportLayerAddressInfoIeComposition where read := elements "Transport Layer Address Info" transportLayerAddressInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev transportLayerAddressInfoIeSaysWhatIsSo : Rule (ElementSent "Transport Layer Address Info") where
  sources := [⟨"38.473", "9.3.2.5"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said transportLayerAddressInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said transportLayerAddressInfoIeMeanings, s.2 = s.1
  respected := transportLayerAddressInfoIeExample
  broken := { transportLayerAddressInfoIeExample with facts := [{ what := "it is about the TNL configuration of the IPsec tunnel that carries the GTP traffic", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportLayerAddressInfoIeSaysWhatIsSo.watch : Watch transportLayerAddressInfoIeSaysWhatIsSo where read := elements "Transport Layer Address Info" transportLayerAddressInfoIePlaces

/-! ## 9.3.2.6 URI -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uriIeComposition : Rule (ElementSent "URI") where
  sources := [⟨"38.473", "9.3.2.6"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn uriIeTable x.ies = [] ∧ outsideIn uriIeTable x.ies = [] ∧ invalidIn uriIeTable x.ies = [] ∧ misassignedIn uriIeTable x.criticality = []
  respected := uriIeExample
  broken := { uriIeExample with ies := uriIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriIeComposition.watch : Watch uriIeComposition where read := elements "URI" uriIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uriIeSaysWhatIsSo : Rule (ElementSent "URI") where
  sources := [⟨"38.473", "9.3.2.6"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said uriIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uriIeMeanings, s.2 = s.1
  respected := uriIeExample
  broken := { uriIeExample with facts := [{ what := "it is a Uniform Resource Identifier", yes := false, ie := ["URI"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriIeSaysWhatIsSo.watch : Watch uriIeSaysWhatIsSo where read := elements "URI" uriIePlaces

end FiveG.F1ap
