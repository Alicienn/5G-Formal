import FiveG.F1ap.RelayTables

/-! F1AP, the backhaul of IAB: the rules of these information elements of 38.473 clause 9.3, each in every message that has the element. For each element: its table; then, where the clause says it, when an IE is there, what an IE contains, what the element says, and what the receiver does with it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.95 Traffic Mapping Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev trafficMappingInformationIeComposition : Rule (ElementSent "Traffic Mapping Information") where
  sources := [⟨"38.473", "9.3.1.95"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn trafficMappingInformationIeTable x.ies = [] ∧ outsideIn trafficMappingInformationIeTable x.ies = [] ∧ invalidIn trafficMappingInformationIeTable x.ies = [] ∧ misassignedIn trafficMappingInformationIeTable x.criticality = []
  respected := trafficMappingInformationIeExample
  broken := { trafficMappingInformationIeExample with ies := trafficMappingInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMappingInformationIeComposition.watch : Watch trafficMappingInformationIeComposition where read := elements "Traffic Mapping Information" trafficMappingInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev trafficMappingInformationIeSaysWhatIsSo : Rule (ElementSent "Traffic Mapping Information") where
  sources := [⟨"38.473", "9.3.1.95"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said trafficMappingInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said trafficMappingInformationIeMeanings, s.2 = s.1
  respected := trafficMappingInformationIeExample
  broken := { trafficMappingInformationIeExample with facts := [{ what := "the gNB-DU maps traffic with it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMappingInformationIeSaysWhatIsSo.watch : Watch trafficMappingInformationIeSaysWhatIsSo where read := elements "Traffic Mapping Information" trafficMappingInformationIePlaces

/-! ## 9.3.1.96 IP-to-layer-2 traffic mapping Information List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ipToLayer2TrafficMappingInformationListIeComposition : Rule (ElementSent "IP-to-layer-2 traffic mapping Information List") where
  sources := [⟨"38.473", "9.3.1.96"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ipToLayer2TrafficMappingInformationListIeTable x.ies = [] ∧ outsideIn ipToLayer2TrafficMappingInformationListIeTable x.ies = [] ∧ invalidIn ipToLayer2TrafficMappingInformationListIeTable x.ies = [] ∧ misassignedIn ipToLayer2TrafficMappingInformationListIeTable x.criticality = []
  respected := ipToLayer2TrafficMappingInformationListIeExample
  broken := { ipToLayer2TrafficMappingInformationListIeExample with ies := ipToLayer2TrafficMappingInformationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipToLayer2TrafficMappingInformationListIeComposition.watch : Watch ipToLayer2TrafficMappingInformationListIeComposition where read := elements "IP-to-layer-2 traffic mapping Information List" ipToLayer2TrafficMappingInformationListIePlaces

/-- The IE that the clause advises against in this case is not there. -/
abbrev ipToLayer2TrafficMappingInformationListIeIesDiscouraged : Rule (ElementSent "IP-to-layer-2 traffic mapping Information List") where
  sources := [⟨"38.473", "9.3.1.96"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ ipToLayer2TrafficMappingInformationListIeDiscouraged, ∃ k ∈ c.cases x.toMessageSent, k.1 = false
  demands x := x.uncalled ipToLayer2TrafficMappingInformationListIeDiscouraged = []
  respected := ipToLayer2TrafficMappingInformationListIeExample
  broken := { ipToLayer2TrafficMappingInformationListIeExample with ies := [list "IP-to-layer-2 mapping information Item" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, group "BH Information" [num "BAP Routing ID" 7, group "Egress BH RLC CH List" []]]], word "the message" "BAP MAPPING CONFIGURATION", group "around it" [num "Transaction ID" 1, group "gNB-CU UE F1AP ID" []]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipToLayer2TrafficMappingInformationListIeIesDiscouraged.watch : Watch ipToLayer2TrafficMappingInformationListIeIesDiscouraged where read := elements "IP-to-layer-2 traffic mapping Information List" ipToLayer2TrafficMappingInformationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ipToLayer2TrafficMappingInformationListIeSaysWhatIsSo : Rule (ElementSent "IP-to-layer-2 traffic mapping Information List") where
  sources := [⟨"38.473", "9.3.1.96"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ipToLayer2TrafficMappingInformationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ipToLayer2TrafficMappingInformationListIeMeanings, s.2 = s.1
  respected := ipToLayer2TrafficMappingInformationListIeExample
  broken := { ipToLayer2TrafficMappingInformationListIeExample with facts := [{ what := "the IAB-donor-DU maps from the IP layer to layer 2 with it", yes := false, ie := ["IP-to-layer-2 mapping information Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipToLayer2TrafficMappingInformationListIeSaysWhatIsSo.watch : Watch ipToLayer2TrafficMappingInformationListIeSaysWhatIsSo where read := elements "IP-to-layer-2 traffic mapping Information List" ipToLayer2TrafficMappingInformationListIePlaces

/-! ## 9.3.1.97 IP Header Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev ipHeaderInformationIeComposition : Rule (ElementSent "IP Header Information") where
  sources := [⟨"38.473", "9.3.1.97"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn ipHeaderInformationIeTable x.ies = [] ∧ outsideIn ipHeaderInformationIeTable x.ies = [] ∧ invalidIn ipHeaderInformationIeTable x.ies = [] ∧ misassignedIn ipHeaderInformationIeTable x.criticality = []
  respected := ipHeaderInformationIeExample
  broken := { ipHeaderInformationIeExample with ies := ipHeaderInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipHeaderInformationIeComposition.watch : Watch ipHeaderInformationIeComposition where read := elements "IP Header Information" ipHeaderInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev ipHeaderInformationIeSaysWhatIsSo : Rule (ElementSent "IP Header Information") where
  sources := [⟨"38.473", "9.3.1.97"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ipHeaderInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said ipHeaderInformationIeMeanings, s.2 = s.1
  respected := ipHeaderInformationIeExample
  broken := { ipHeaderInformationIeExample with facts := [{ what := "it is the IP header of the DL traffic that the traffic mapping is about", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipHeaderInformationIeSaysWhatIsSo.watch : Watch ipHeaderInformationIeSaysWhatIsSo where read := elements "IP Header Information" ipHeaderInformationIePlaces

/-! ## 9.3.1.98 BAP layer BH RLC channel mapping Information List -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bapLayerBhRlcChannelMappingInformationListIeComposition : Rule (ElementSent "BAP layer BH RLC channel mapping Information List") where
  sources := [⟨"38.473", "9.3.1.98"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn bapLayerBhRlcChannelMappingInformationListIeTable x.ies = [] ∧ outsideIn bapLayerBhRlcChannelMappingInformationListIeTable x.ies = [] ∧ invalidIn bapLayerBhRlcChannelMappingInformationListIeTable x.ies = [] ∧ misassignedIn bapLayerBhRlcChannelMappingInformationListIeTable x.criticality = []
  respected := bapLayerBhRlcChannelMappingInformationListIeExample
  broken := { bapLayerBhRlcChannelMappingInformationListIeExample with ies := bapLayerBhRlcChannelMappingInformationListIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapLayerBhRlcChannelMappingInformationListIeComposition.watch : Watch bapLayerBhRlcChannelMappingInformationListIeComposition where read := elements "BAP layer BH RLC channel mapping Information List" bapLayerBhRlcChannelMappingInformationListIePlaces

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev bapLayerBhRlcChannelMappingInformationListIeIesInTheirCase : Rule (ElementSent "BAP layer BH RLC channel mapping Information List") where
  sources := [⟨"38.473", "9.3.1.98"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ bapLayerBhRlcChannelMappingInformationListIeConditions, c.cases x.toMessageSent ≠ []
  demands x := x.withheld bapLayerBhRlcChannelMappingInformationListIeConditions = [] ∧ x.uncalled bapLayerBhRlcChannelMappingInformationListIeConditions = []
  respected := bapLayerBhRlcChannelMappingInformationListIeExample
  broken := { bapLayerBhRlcChannelMappingInformationListIeExample with ies := [list "BAP layer BH RLC channel mapping info Item" [[word "Mapping Information Index" "00000000000000000000000000", word "Prior-Hop BAP Address" "0000000000", word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]], word "the message" "BAP MAPPING CONFIGURATION", group "around it" [num "Transaction ID" 1]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapLayerBhRlcChannelMappingInformationListIeIesInTheirCase.watch : Watch bapLayerBhRlcChannelMappingInformationListIeIesInTheirCase where read := elements "BAP layer BH RLC channel mapping Information List" bapLayerBhRlcChannelMappingInformationListIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bapLayerBhRlcChannelMappingInformationListIeSaysWhatIsSo : Rule (ElementSent "BAP layer BH RLC channel mapping Information List") where
  sources := [⟨"38.473", "9.3.1.98"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said bapLayerBhRlcChannelMappingInformationListIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bapLayerBhRlcChannelMappingInformationListIeMeanings, s.2 = s.1
  respected := bapLayerBhRlcChannelMappingInformationListIeExample
  broken := { bapLayerBhRlcChannelMappingInformationListIeExample with facts := [{ what := "the IAB-DU maps to BH RLC channels with it when it forwards traffic on the BAP sublayer", yes := false, ie := ["BAP layer BH RLC channel mapping info Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapLayerBhRlcChannelMappingInformationListIeSaysWhatIsSo.watch : Watch bapLayerBhRlcChannelMappingInformationListIeSaysWhatIsSo where read := elements "BAP layer BH RLC channel mapping Information List" bapLayerBhRlcChannelMappingInformationListIePlaces

/-! ## 9.3.1.99 Mapping Information to Remove -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mappingInformationToRemoveIeComposition : Rule (ElementSent "Mapping Information to Remove") where
  sources := [⟨"38.473", "9.3.1.99"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mappingInformationToRemoveIeTable x.ies = [] ∧ outsideIn mappingInformationToRemoveIeTable x.ies = [] ∧ invalidIn mappingInformationToRemoveIeTable x.ies = [] ∧ misassignedIn mappingInformationToRemoveIeTable x.criticality = []
  respected := mappingInformationToRemoveIeExample
  broken := { mappingInformationToRemoveIeExample with ies := mappingInformationToRemoveIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingInformationToRemoveIeComposition.watch : Watch mappingInformationToRemoveIeComposition where read := elements "Mapping Information to Remove" mappingInformationToRemoveIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mappingInformationToRemoveIeSaysWhatIsSo : Rule (ElementSent "Mapping Information to Remove") where
  sources := [⟨"38.473", "9.3.1.99"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mappingInformationToRemoveIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mappingInformationToRemoveIeMeanings, s.2 = s.1
  respected := mappingInformationToRemoveIeExample
  broken := { mappingInformationToRemoveIeExample with facts := [{ what := "the mapping configuration with these indexes is to be removed", yes := false, ie := ["Mapping Information to Remove List Item"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingInformationToRemoveIeSaysWhatIsSo.watch : Watch mappingInformationToRemoveIeSaysWhatIsSo where read := elements "Mapping Information to Remove" mappingInformationToRemoveIePlaces

/-! ## 9.3.1.100 Mapping Information Index -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mappingInformationIndexIeComposition : Rule (ElementSent "Mapping Information Index") where
  sources := [⟨"38.473", "9.3.1.100"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn mappingInformationIndexIeTable x.ies = [] ∧ outsideIn mappingInformationIndexIeTable x.ies = [] ∧ invalidIn mappingInformationIndexIeTable x.ies = [] ∧ misassignedIn mappingInformationIndexIeTable x.criticality = []
  respected := mappingInformationIndexIeExample
  broken := { mappingInformationIndexIeExample with ies := mappingInformationIndexIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingInformationIndexIeComposition.watch : Watch mappingInformationIndexIeComposition where read := elements "Mapping Information Index" mappingInformationIndexIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mappingInformationIndexIeSaysWhatIsSo : Rule (ElementSent "Mapping Information Index") where
  sources := [⟨"38.473", "9.3.1.100"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said mappingInformationIndexIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mappingInformationIndexIeMeanings, s.2 = s.1
  respected := mappingInformationIndexIeExample
  broken := { mappingInformationIndexIeExample with facts := [{ what := "it is the index of one mapping entry at the IAB-donor-DU or at an IAB-DU", yes := false, ie := ["Mapping Information Index"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingInformationIndexIeSaysWhatIsSo.watch : Watch mappingInformationIndexIeSaysWhatIsSo where read := elements "Mapping Information Index" mappingInformationIndexIePlaces

/-! ## 9.3.1.101 IAB TNL Addresses Requested -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressesRequestedIeComposition : Rule (ElementSent "IAB TNL Addresses Requested") where
  sources := [⟨"38.473", "9.3.1.101"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn iabTnlAddressesRequestedIeTable x.ies = [] ∧ outsideIn iabTnlAddressesRequestedIeTable x.ies = [] ∧ invalidIn iabTnlAddressesRequestedIeTable x.ies = [] ∧ misassignedIn iabTnlAddressesRequestedIeTable x.criticality = []
  respected := iabTnlAddressesRequestedIeExample
  broken := { iabTnlAddressesRequestedIeExample with ies := iabTnlAddressesRequestedIeExample.ies ++ iabTnlAddressesRequestedIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressesRequestedIeComposition.watch : Watch iabTnlAddressesRequestedIeComposition where read := elements "IAB TNL Addresses Requested" iabTnlAddressesRequestedIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabTnlAddressesRequestedIeSaysWhatIsSo : Rule (ElementSent "IAB TNL Addresses Requested") where
  sources := [⟨"38.473", "9.3.1.101"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabTnlAddressesRequestedIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressesRequestedIeMeanings, s.2 = s.1
  respected := iabTnlAddressesRequestedIeExample
  broken := { iabTnlAddressesRequestedIeExample with facts := [{ what := "this is how many IPv4 addresses, IPv6 addresses or IPv6 prefixes are asked for, and for which use", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressesRequestedIeSaysWhatIsSo.watch : Watch iabTnlAddressesRequestedIeSaysWhatIsSo where read := elements "IAB TNL Addresses Requested" iabTnlAddressesRequestedIePlaces

/-! ## 9.3.1.102 IAB TNL Address -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressIeComposition : Rule (ElementSent "IAB TNL Address") where
  sources := [⟨"38.473", "9.3.1.102"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn iabTnlAddressIeTable x.ies = [] ∧ outsideIn iabTnlAddressIeTable x.ies = [] ∧ invalidIn iabTnlAddressIeTable x.ies = [] ∧ misassignedIn iabTnlAddressIeTable x.criticality = []
  respected := iabTnlAddressIeExample
  broken := { iabTnlAddressIeExample with ies := iabTnlAddressIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressIeComposition.watch : Watch iabTnlAddressIeComposition where read := elements "IAB TNL Address" iabTnlAddressIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabTnlAddressIeSaysWhatIsSo : Rule (ElementSent "IAB TNL Address") where
  sources := [⟨"38.473", "9.3.1.102"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said iabTnlAddressIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressIeMeanings, s.2 = s.1
  respected := iabTnlAddressIeExample
  broken := { iabTnlAddressIeExample with facts := [{ what := "this IPv4 address, IPv6 address or IPv6 prefix is assigned to an IAB-node", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressIeSaysWhatIsSo.watch : Watch iabTnlAddressIeSaysWhatIsSo where read := elements "IAB TNL Address" iabTnlAddressIePlaces

/-! ## 9.3.1.103 Uplink BH Non-UP Traffic Mapping -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev uplinkBhNonUpTrafficMappingIeComposition : Rule (ElementSent "Uplink BH Non-UP Traffic Mapping") where
  sources := [⟨"38.473", "9.3.1.103"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn uplinkBhNonUpTrafficMappingIeTable x.ies = [] ∧ outsideIn uplinkBhNonUpTrafficMappingIeTable x.ies = [] ∧ invalidIn uplinkBhNonUpTrafficMappingIeTable x.ies = [] ∧ misassignedIn uplinkBhNonUpTrafficMappingIeTable x.criticality = []
  respected := uplinkBhNonUpTrafficMappingIeExample
  broken := { uplinkBhNonUpTrafficMappingIeExample with ies := uplinkBhNonUpTrafficMappingIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkBhNonUpTrafficMappingIeComposition.watch : Watch uplinkBhNonUpTrafficMappingIeComposition where read := elements "Uplink BH Non-UP Traffic Mapping" uplinkBhNonUpTrafficMappingIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev uplinkBhNonUpTrafficMappingIeSaysWhatIsSo : Rule (ElementSent "Uplink BH Non-UP Traffic Mapping") where
  sources := [⟨"38.473", "9.3.1.103"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said uplinkBhNonUpTrafficMappingIeMeanings ≠ []
  demands x := ∀ s ∈ x.said uplinkBhNonUpTrafficMappingIeMeanings, s.2 = s.1
  respected := uplinkBhNonUpTrafficMappingIeExample
  broken := { uplinkBhNonUpTrafficMappingIeExample with facts := [{ what := "the uplink traffic other than UP is mapped to this BH RLC channel and this BAP Routing ID", yes := false, ie := ["Uplink Non-UP Traffic Mapping List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkBhNonUpTrafficMappingIeSaysWhatIsSo.watch : Watch uplinkBhNonUpTrafficMappingIeSaysWhatIsSo where read := elements "Uplink BH Non-UP Traffic Mapping" uplinkBhNonUpTrafficMappingIePlaces

/-! ## 9.3.1.104 Non-UP Traffic Type -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev nonUpTrafficTypeIeComposition : Rule (ElementSent "Non-UP Traffic Type") where
  sources := [⟨"38.473", "9.3.1.104"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn nonUpTrafficTypeIeTable x.ies = [] ∧ outsideIn nonUpTrafficTypeIeTable x.ies = [] ∧ invalidIn nonUpTrafficTypeIeTable x.ies = [] ∧ misassignedIn nonUpTrafficTypeIeTable x.criticality = []
  respected := nonUpTrafficTypeIeExample
  broken := { nonUpTrafficTypeIeExample with ies := nonUpTrafficTypeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUpTrafficTypeIeComposition.watch : Watch nonUpTrafficTypeIeComposition where read := elements "Non-UP Traffic Type" nonUpTrafficTypeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev nonUpTrafficTypeIeSaysWhatIsSo : Rule (ElementSent "Non-UP Traffic Type") where
  sources := [⟨"38.473", "9.3.1.104"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said nonUpTrafficTypeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said nonUpTrafficTypeIeMeanings, s.2 = s.1
  respected := nonUpTrafficTypeIeExample
  broken := { nonUpTrafficTypeIeExample with facts := [{ what := "this is the type of the traffic other than UP", yes := false, ie := ["Non-UP Traffic Type"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonUpTrafficTypeIeSaysWhatIsSo.watch : Watch nonUpTrafficTypeIeSaysWhatIsSo where read := elements "Non-UP Traffic Type" nonUpTrafficTypeIePlaces

/-! ## 9.3.1.105 IAB Info IAB-donor-CU -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabInfoIabDonorCuIeComposition : Rule (ElementSent "IAB Info IAB-donor-CU") where
  sources := [⟨"38.473", "9.3.1.105"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn iabInfoIabDonorCuIeTable x.ies = [] ∧ outsideIn iabInfoIabDonorCuIeTable x.ies = [] ∧ invalidIn iabInfoIabDonorCuIeTable x.ies = [] ∧ misassignedIn iabInfoIabDonorCuIeTable x.criticality = []
  respected := iabInfoIabDonorCuIeExample
  broken := { iabInfoIabDonorCuIeExample with ies := iabInfoIabDonorCuIeExample.ies ++ iabInfoIabDonorCuIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabInfoIabDonorCuIeComposition.watch : Watch iabInfoIabDonorCuIeComposition where read := elements "IAB Info IAB-donor-CU" iabInfoIabDonorCuIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabInfoIabDonorCuIeSaysWhatIsSo : Rule (ElementSent "IAB Info IAB-donor-CU") where
  sources := [⟨"38.473", "9.3.1.105"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabInfoIabDonorCuIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabInfoIabDonorCuIeMeanings, s.2 = s.1
  respected := iabInfoIabDonorCuIeExample
  broken := { iabInfoIabDonorCuIeExample with facts := [{ what := "the IAB-donor-CU sends this about a cell to an IAB-DU or an IAB-donor-DU, for IAB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabInfoIabDonorCuIeSaysWhatIsSo.watch : Watch iabInfoIabDonorCuIeSaysWhatIsSo where read := elements "IAB Info IAB-donor-CU" iabInfoIabDonorCuIePlaces

/-! ## 9.3.1.106 IAB Info IAB-DU -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabInfoIabDuIeComposition : Rule (ElementSent "IAB Info IAB-DU") where
  sources := [⟨"38.473", "9.3.1.106"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn iabInfoIabDuIeTable x.ies = [] ∧ outsideIn iabInfoIabDuIeTable x.ies = [] ∧ invalidIn iabInfoIabDuIeTable x.ies = [] ∧ misassignedIn iabInfoIabDuIeTable x.criticality = []
  respected := iabInfoIabDuIeExample
  broken := { iabInfoIabDuIeExample with ies := iabInfoIabDuIeExample.ies ++ iabInfoIabDuIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabInfoIabDuIeComposition.watch : Watch iabInfoIabDuIeComposition where read := elements "IAB Info IAB-DU" iabInfoIabDuIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabInfoIabDuIeSaysWhatIsSo : Rule (ElementSent "IAB Info IAB-DU") where
  sources := [⟨"38.473", "9.3.1.106"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabInfoIabDuIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabInfoIabDuIeMeanings, s.2 = s.1
  respected := iabInfoIabDuIeExample
  broken := { iabInfoIabDuIeExample with facts := [{ what := "an IAB-DU or an IAB-donor-DU sends this about a cell to an IAB-donor-CU, for IAB", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabInfoIabDuIeSaysWhatIsSo.watch : Watch iabInfoIabDuIeSaysWhatIsSo where read := elements "IAB Info IAB-DU" iabInfoIabDuIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev iabInfoIabDuIeUse : Rule (ElementHandled "IAB Info IAB-DU") where
  sources := [⟨"38.473", "9.3.1.106"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due iabInfoIabDuIeDuties ≠ []
  demands x := ∀ yes ∈ x.due iabInfoIabDuIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := iabInfoIabDuIeExample.ies, deed := { what := "applies the IE though the sender is not an IAB-DU", yes := false, ie := ["Multiplexing Info"] } }
  broken := { receiver := "gNB-CU", ies := iabInfoIabDuIeExample.ies, deed := { what := "applies the IE though the sender is not an IAB-DU", ie := ["Multiplexing Info"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabInfoIabDuIeUse.watch : Watch iabInfoIabDuIeUse where read := elementsHandled "IAB Info IAB-DU" iabInfoIabDuIePlaces

/-! ## 9.3.1.110 BAP Routing ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bapRoutingIdIeComposition : Rule (ElementSent "BAP Routing ID") where
  sources := [⟨"38.473", "9.3.1.110"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bapRoutingIdIeTable x.ies = [] ∧ outsideIn bapRoutingIdIeTable x.ies = [] ∧ invalidIn bapRoutingIdIeTable x.ies = [] ∧ misassignedIn bapRoutingIdIeTable x.criticality = []
  respected := bapRoutingIdIeExample
  broken := { bapRoutingIdIeExample with ies := bapRoutingIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapRoutingIdIeComposition.watch : Watch bapRoutingIdIeComposition where read := elements "BAP Routing ID" bapRoutingIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bapRoutingIdIeSaysWhatIsSo : Rule (ElementSent "BAP Routing ID") where
  sources := [⟨"38.473", "9.3.1.110"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bapRoutingIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bapRoutingIdIeMeanings, s.2 = s.1
  respected := bapRoutingIdIeExample
  broken := { bapRoutingIdIeExample with facts := [{ what := "this is the BAP Routing ID", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapRoutingIdIeSaysWhatIsSo.watch : Watch bapRoutingIdIeSaysWhatIsSo where read := elements "BAP Routing ID" bapRoutingIdIePlaces

/-! ## 9.3.1.111 BAP Address -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bapAddressIeComposition : Rule (ElementSent "BAP Address") where
  sources := [⟨"38.473", "9.3.1.111"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bapAddressIeTable x.ies = [] ∧ outsideIn bapAddressIeTable x.ies = [] ∧ invalidIn bapAddressIeTable x.ies = [] ∧ misassignedIn bapAddressIeTable x.criticality = []
  respected := bapAddressIeExample
  broken := { bapAddressIeExample with ies := bapAddressIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapAddressIeComposition.watch : Watch bapAddressIeComposition where read := elements "BAP Address" bapAddressIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bapAddressIeSaysWhatIsSo : Rule (ElementSent "BAP Address") where
  sources := [⟨"38.473", "9.3.1.111"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bapAddressIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bapAddressIeMeanings, s.2 = s.1
  respected := bapAddressIeExample
  broken := { bapAddressIeExample with facts := [{ what := "it is the BAP address of an IAB-node or of an IAB-donor-DU, one part of the BAP Routing ID", yes := false, ie := ["BAP Address"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapAddressIeSaysWhatIsSo.watch : Watch bapAddressIeSaysWhatIsSo where read := elements "BAP Address" bapAddressIePlaces

/-! ## 9.3.1.112 BAP Path ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bapPathIdIeComposition : Rule (ElementSent "BAP Path ID") where
  sources := [⟨"38.473", "9.3.1.112"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bapPathIdIeTable x.ies = [] ∧ outsideIn bapPathIdIeTable x.ies = [] ∧ invalidIn bapPathIdIeTable x.ies = [] ∧ misassignedIn bapPathIdIeTable x.criticality = []
  respected := bapPathIdIeExample
  broken := { bapPathIdIeExample with ies := bapPathIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapPathIdIeComposition.watch : Watch bapPathIdIeComposition where read := elements "BAP Path ID" bapPathIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bapPathIdIeSaysWhatIsSo : Rule (ElementSent "BAP Path ID") where
  sources := [⟨"38.473", "9.3.1.112"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bapPathIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bapPathIdIeMeanings, s.2 = s.1
  respected := bapPathIdIeExample
  broken := { bapPathIdIeExample with facts := [{ what := "it is the BAP path ID, one part of the BAP Routing ID", yes := false, ie := ["BAP Path ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapPathIdIeSaysWhatIsSo.watch : Watch bapPathIdIeSaysWhatIsSo where read := elements "BAP Path ID" bapPathIdIePlaces

/-! ## 9.3.1.113 BH RLC Channel ID -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bhRlcChannelIdIeComposition : Rule (ElementSent "BH RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.113"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bhRlcChannelIdIeTable x.ies = [] ∧ outsideIn bhRlcChannelIdIeTable x.ies = [] ∧ invalidIn bhRlcChannelIdIeTable x.ies = [] ∧ misassignedIn bhRlcChannelIdIeTable x.criticality = []
  respected := bhRlcChannelIdIeExample
  broken := { bhRlcChannelIdIeExample with ies := bhRlcChannelIdIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bhRlcChannelIdIeComposition.watch : Watch bhRlcChannelIdIeComposition where read := elements "BH RLC Channel ID" bhRlcChannelIdIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bhRlcChannelIdIeSaysWhatIsSo : Rule (ElementSent "BH RLC Channel ID") where
  sources := [⟨"38.473", "9.3.1.113"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bhRlcChannelIdIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bhRlcChannelIdIeMeanings, s.2 = s.1
  respected := bhRlcChannelIdIeExample
  broken := { bhRlcChannelIdIeExample with facts := [{ what := "it is the one number of this BH RLC channel between the IAB-MT of the IAB-node and the IAB-DU of its parent or the IAB-donor-DU", yes := false, ie := ["BH RLC CH ID"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bhRlcChannelIdIeSaysWhatIsSo.watch : Watch bhRlcChannelIdIeSaysWhatIsSo where read := elements "BH RLC Channel ID" bhRlcChannelIdIePlaces

/-! ## 9.3.1.114 BH Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev bhInformationIeComposition : Rule (ElementSent "BH Information") where
  sources := [⟨"38.473", "9.3.1.114"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := missingIn bhInformationIeTable x.ies = [] ∧ outsideIn bhInformationIeTable x.ies = [] ∧ invalidIn bhInformationIeTable x.ies = [] ∧ misassignedIn bhInformationIeTable x.criticality = []
  respected := bhInformationIeExample
  broken := { bhInformationIeExample with ies := bhInformationIeExample.ies ++ bhInformationIeExample.ies.take 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bhInformationIeComposition.watch : Watch bhInformationIeComposition where read := elements "BH Information" bhInformationIePlaces

/-- No two items of the list have the same Next-Hop BAP Address. -/
abbrev bhInformationIeNoTwoAlike : Rule (ElementSent "BH Information") where
  sources := [⟨"38.473", "9.3.1.114"⟩]
  strength := .should
  actors := ["gNB-DU", "gNB-CU"]
  applies x := ∃ l ∈ x.across ["Egress BH RLC CH List"] "Next-Hop BAP Address", l ≠ []
  demands x := ∀ l ∈ x.across ["Egress BH RLC CH List"] "Next-Hop BAP Address", (l.map (·.value)).Nodup
  respected := bhInformationIeExample
  broken := { bhInformationIeExample with ies := [list "Egress BH RLC CH List" [[word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"], [word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bhInformationIeNoTwoAlike.watch : Watch bhInformationIeNoTwoAlike where read := elements "BH Information" bhInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev bhInformationIeSaysWhatIsSo : Rule (ElementSent "BH Information") where
  sources := [⟨"38.473", "9.3.1.114"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said bhInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said bhInformationIeMeanings, s.2 = s.1
  respected := bhInformationIeExample
  broken := { bhInformationIeExample with facts := [{ what := "it is the backhaul information for the UL or for the DL", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bhInformationIeSaysWhatIsSo.watch : Watch bhInformationIeSaysWhatIsSo where read := elements "BH Information" bhInformationIePlaces

/-! ## 9.3.1.115 Control Plane Traffic Type -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev controlPlaneTrafficTypeIeComposition : Rule (ElementSent "Control Plane Traffic Type") where
  sources := [⟨"38.473", "9.3.1.115"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn controlPlaneTrafficTypeIeTable x.ies = [] ∧ outsideIn controlPlaneTrafficTypeIeTable x.ies = [] ∧ invalidIn controlPlaneTrafficTypeIeTable x.ies = [] ∧ misassignedIn controlPlaneTrafficTypeIeTable x.criticality = []
  respected := controlPlaneTrafficTypeIeExample
  broken := { controlPlaneTrafficTypeIeExample with ies := controlPlaneTrafficTypeIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneTrafficTypeIeComposition.watch : Watch controlPlaneTrafficTypeIeComposition where read := elements "Control Plane Traffic Type" controlPlaneTrafficTypeIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev controlPlaneTrafficTypeIeSaysWhatIsSo : Rule (ElementSent "Control Plane Traffic Type") where
  sources := [⟨"38.473", "9.3.1.115"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said controlPlaneTrafficTypeIeMeanings ≠ []
  demands x := ∀ s ∈ x.said controlPlaneTrafficTypeIeMeanings, s.2 = s.1
  respected := controlPlaneTrafficTypeIeExample
  broken := { controlPlaneTrafficTypeIeExample with facts := [{ what := "it is the type of control plane traffic on a BH RLC channel, by its priority: 1 is the highest", yes := false, ie := ["Control Plane Traffic Type"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneTrafficTypeIeSaysWhatIsSo.watch : Watch controlPlaneTrafficTypeIeSaysWhatIsSo where read := elements "Control Plane Traffic Type" controlPlaneTrafficTypeIePlaces

/-! ## 9.3.1.227 IAB Congestion Indication -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabCongestionIndicationIeComposition : Rule (ElementSent "IAB Congestion Indication") where
  sources := [⟨"38.473", "9.3.1.227"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn iabCongestionIndicationIeTable x.ies = [] ∧ outsideIn iabCongestionIndicationIeTable x.ies = [] ∧ invalidIn iabCongestionIndicationIeTable x.ies = [] ∧ misassignedIn iabCongestionIndicationIeTable x.criticality = []
  respected := iabCongestionIndicationIeExample
  broken := { iabCongestionIndicationIeExample with ies := iabCongestionIndicationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabCongestionIndicationIeComposition.watch : Watch iabCongestionIndicationIeComposition where read := elements "IAB Congestion Indication" iabCongestionIndicationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabCongestionIndicationIeSaysWhatIsSo : Rule (ElementSent "IAB Congestion Indication") where
  sources := [⟨"38.473", "9.3.1.227"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabCongestionIndicationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabCongestionIndicationIeMeanings, s.2 = s.1
  respected := iabCongestionIndicationIeExample
  broken := { iabCongestionIndicationIeExample with facts := [{ what := "the IAB downlink is congested", yes := false, ie := ["IAB Congestion Indication List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabCongestionIndicationIeSaysWhatIsSo.watch : Watch iabCongestionIndicationIeSaysWhatIsSo where read := elements "IAB Congestion Indication" iabCongestionIndicationIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev iabCongestionIndicationIeUse : Rule (ElementHandled "IAB Congestion Indication") where
  sources := [⟨"38.473", "9.3.1.227"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due iabCongestionIndicationIeDuties ≠ []
  demands x := ∀ yes ∈ x.due iabCongestionIndicationIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-CU", ies := iabCongestionIndicationIeExample.ies, deed := { what := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false, ie := ["IAB Congestion Indication List"] } }
  broken := { receiver := "gNB-CU", ies := iabCongestionIndicationIeExample.ies, deed := { what := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", ie := ["IAB Congestion Indication List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabCongestionIndicationIeUse.watch : Watch iabCongestionIndicationIeUse where read := elementsHandled "IAB Congestion Indication" iabCongestionIndicationIePlaces

/-! ## 9.3.1.228 F1-C Transfer Path NRDC -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev f1CTransferPathNrdcIeComposition : Rule (ElementSent "F1-C Transfer Path NRDC") where
  sources := [⟨"38.473", "9.3.1.228"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn f1CTransferPathNrdcIeTable x.ies = [] ∧ outsideIn f1CTransferPathNrdcIeTable x.ies = [] ∧ invalidIn f1CTransferPathNrdcIeTable x.ies = [] ∧ misassignedIn f1CTransferPathNrdcIeTable x.criticality = []
  respected := f1CTransferPathNrdcIeExample
  broken := { f1CTransferPathNrdcIeExample with ies := f1CTransferPathNrdcIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1CTransferPathNrdcIeComposition.watch : Watch f1CTransferPathNrdcIeComposition where read := elements "F1-C Transfer Path NRDC" f1CTransferPathNrdcIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev f1CTransferPathNrdcIeSaysWhatIsSo : Rule (ElementSent "F1-C Transfer Path NRDC") where
  sources := [⟨"38.473", "9.3.1.228"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said f1CTransferPathNrdcIeMeanings ≠ []
  demands x := ∀ s ∈ x.said f1CTransferPathNrdcIeMeanings, s.2 = s.1
  respected := f1CTransferPathNrdcIeExample
  broken := { f1CTransferPathNrdcIeExample with facts := [{ what := "this is the path of the F1-C traffic in NR-DC", yes := false, ie := ["F1-C Path NRDC"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1CTransferPathNrdcIeSaysWhatIsSo.watch : Watch f1CTransferPathNrdcIeSaysWhatIsSo where read := elements "F1-C Transfer Path NRDC" f1CTransferPathNrdcIePlaces

/-- What the receiver does with the element, or does not do, as the clause says. -/
abbrev f1CTransferPathNrdcIeUse : Rule (ElementHandled "F1-C Transfer Path NRDC") where
  sources := [⟨"38.473", "9.3.1.228"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due f1CTransferPathNrdcIeDuties ≠ []
  demands x := ∀ yes ∈ x.due f1CTransferPathNrdcIeDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := f1CTransferPathNrdcIeExample.ies, deed := { what := "applies the IE though the UE is not an IAB-MT", yes := false, ie := ["F1-C Path NRDC"] } }
  broken := { receiver := "gNB-DU", ies := f1CTransferPathNrdcIeExample.ies, deed := { what := "applies the IE though the UE is not an IAB-MT", ie := ["F1-C Path NRDC"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1CTransferPathNrdcIeUse.watch : Watch f1CTransferPathNrdcIeUse where read := elementsHandled "F1-C Transfer Path NRDC" f1CTransferPathNrdcIePlaces

/-! ## 9.3.1.229 IAB TNL Address Exception -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev iabTnlAddressExceptionIeComposition : Rule (ElementSent "IAB TNL Address Exception") where
  sources := [⟨"38.473", "9.3.1.229"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := missingIn iabTnlAddressExceptionIeTable x.ies = [] ∧ outsideIn iabTnlAddressExceptionIeTable x.ies = [] ∧ invalidIn iabTnlAddressExceptionIeTable x.ies = [] ∧ misassignedIn iabTnlAddressExceptionIeTable x.criticality = []
  respected := iabTnlAddressExceptionIeExample
  broken := { iabTnlAddressExceptionIeExample with ies := iabTnlAddressExceptionIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressExceptionIeComposition.watch : Watch iabTnlAddressExceptionIeComposition where read := elements "IAB TNL Address Exception" iabTnlAddressExceptionIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev iabTnlAddressExceptionIeSaysWhatIsSo : Rule (ElementSent "IAB TNL Address Exception") where
  sources := [⟨"38.473", "9.3.1.229"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabTnlAddressExceptionIeMeanings ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressExceptionIeMeanings, s.2 = s.1
  respected := iabTnlAddressExceptionIeExample
  broken := { iabTnlAddressExceptionIeExample with facts := [{ what := "the IAB-donor-DU forwards the packets of these TNL addresses through the tunnel between IAB-donor-DUs", yes := false, ie := ["IAB TNL Address List"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressExceptionIeSaysWhatIsSo.watch : Watch iabTnlAddressExceptionIeSaysWhatIsSo where read := elements "IAB TNL Address Exception" iabTnlAddressExceptionIePlaces

/-! ## 9.3.1.306 RRC Terminating IAB-Donor Related Info -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev rrcTerminatingIabDonorRelatedInfoIeComposition : Rule (ElementSent "RRC Terminating IAB-Donor Related Info") where
  sources := [⟨"38.473", "9.3.1.306"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn rrcTerminatingIabDonorRelatedInfoIeTable x.ies = [] ∧ outsideIn rrcTerminatingIabDonorRelatedInfoIeTable x.ies = [] ∧ invalidIn rrcTerminatingIabDonorRelatedInfoIeTable x.ies = [] ∧ misassignedIn rrcTerminatingIabDonorRelatedInfoIeTable x.criticality = []
  respected := rrcTerminatingIabDonorRelatedInfoIeExample
  broken := { rrcTerminatingIabDonorRelatedInfoIeExample with ies := rrcTerminatingIabDonorRelatedInfoIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTerminatingIabDonorRelatedInfoIeComposition.watch : Watch rrcTerminatingIabDonorRelatedInfoIeComposition where read := elements "RRC Terminating IAB-Donor Related Info" rrcTerminatingIabDonorRelatedInfoIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev rrcTerminatingIabDonorRelatedInfoIeSaysWhatIsSo : Rule (ElementSent "RRC Terminating IAB-Donor Related Info") where
  sources := [⟨"38.473", "9.3.1.306"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said rrcTerminatingIabDonorRelatedInfoIeMeanings ≠ []
  demands x := ∀ s ∈ x.said rrcTerminatingIabDonorRelatedInfoIeMeanings, s.2 = s.1
  respected := rrcTerminatingIabDonorRelatedInfoIeExample
  broken := { rrcTerminatingIabDonorRelatedInfoIeExample with facts := [{ what := "it is about the IAB-donor where the RRC connection of a mobile IAB-node ends", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcTerminatingIabDonorRelatedInfoIeSaysWhatIsSo.watch : Watch rrcTerminatingIabDonorRelatedInfoIeSaysWhatIsSo where read := elements "RRC Terminating IAB-Donor Related Info" rrcTerminatingIabDonorRelatedInfoIePlaces

/-! ## 9.3.1.307 Mobile IAB-MT User Location Information -/

/-- The element has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where the message gives a criticality, the one assigned to the row. -/
abbrev mobileIabMtUserLocationInformationIeComposition : Rule (ElementSent "Mobile IAB-MT User Location Information") where
  sources := [⟨"38.473", "9.3.1.307"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := missingIn mobileIabMtUserLocationInformationIeTable x.ies = [] ∧ outsideIn mobileIabMtUserLocationInformationIeTable x.ies = [] ∧ invalidIn mobileIabMtUserLocationInformationIeTable x.ies = [] ∧ misassignedIn mobileIabMtUserLocationInformationIeTable x.criticality = []
  respected := mobileIabMtUserLocationInformationIeExample
  broken := { mobileIabMtUserLocationInformationIeExample with ies := mobileIabMtUserLocationInformationIeExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileIabMtUserLocationInformationIeComposition.watch : Watch mobileIabMtUserLocationInformationIeComposition where read := elements "Mobile IAB-MT User Location Information" mobileIabMtUserLocationInformationIePlaces

/-- What the element says is so for the sender of the message. -/
abbrev mobileIabMtUserLocationInformationIeSaysWhatIsSo : Rule (ElementSent "Mobile IAB-MT User Location Information") where
  sources := [⟨"38.473", "9.3.1.307"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said mobileIabMtUserLocationInformationIeMeanings ≠ []
  demands x := ∀ s ∈ x.said mobileIabMtUserLocationInformationIeMeanings, s.2 = s.1
  respected := mobileIabMtUserLocationInformationIeExample
  broken := { mobileIabMtUserLocationInformationIeExample with facts := [{ what := "it is where the mobile IAB-MT beside the mobile IAB-DU is, as a user", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileIabMtUserLocationInformationIeSaysWhatIsSo.watch : Watch mobileIabMtUserLocationInformationIeSaysWhatIsSo where read := elements "Mobile IAB-MT User Location Information" mobileIabMtUserLocationInformationIePlaces

end FiveG.F1ap
