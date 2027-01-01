import FiveG.F1ap.Relay

/-! F1AP, the backhaul of IAB: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def trafficMappingInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "the gNB-DU maps traffic with it", ie := ["Traffic Mapping Information"] },
    knows 2 2 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "this mapping for forwarding traffic from IP to layer 2 is to be added", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"] },
    knows 3 3 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "this mapping for forwarding traffic from IP to layer 2 is to be removed", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, num "BH Information" 7]], list "IP to layer2 Traffic Mapping Info To Remove" [[word "Mapping Information Index" "00000000000000000000000000"]]]]] },
    knows 5 5 "gNB-CU1" 2 "BAP MAPPING CONFIGURATION" { what := "the IAB-donor-DU maps from the IP layer to layer 2 with it", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add"] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, group "BH Information" [num "BAP Routing ID" 7]]], group "gNB-CU UE F1AP ID" []]]] },
    knows 7 7 "gNB-CU1" 3 "BAP MAPPING CONFIGURATION" { what := "it is the IP header of the DL traffic that the traffic mapping is about", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add", "IP header information"], place := [1] },
    knows 8 8 "gNB-CU1" 3 "BAP MAPPING CONFIGURATION" { what := "this is the IPv4 address, the IPv6 address or the IPv6 prefix to which a DL packet goes", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add", "IP header information", "Destination IAB TNL Address"], place := [1] },
    knows 9 9 "gNB-CU1" 3 "BAP MAPPING CONFIGURATION" { what := "this is the DS information of the DL traffic", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add", "IP header information", "DS Information List", "DSCP"], place := [1, 1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 3 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", group "IP header information" [num "Destination IAB TNL Address" 7, list "DS Information List" [[word "DSCP" "000000"]]], num "BH Information" 7]]]]] },
    knows 11 11 "gNB-CU1" 4 "BAP MAPPING CONFIGURATION" { what := "the IAB-DU maps to BH RLC channels with it when it forwards traffic on the BAP sublayer", ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add"] },
    knows 12 12 "gNB-CU1" 4 "BAP MAPPING CONFIGURATION" { what := "in UE-associated signalling, the mapping is for the downlink", ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add", "Prior-Hop BAP Address"], place := [1] },
    knows 13 13 "gNB-CU1" 4 "BAP MAPPING CONFIGURATION" { what := "in UE-associated signalling, the mapping is for the uplink", ie := ["Traffic Mapping Information", "BAP layer BH RLC channel Mapping Info", "BAP layer BH RLC channel Mapping Info To Add", "Next-Hop BAP Address"], place := [1] },
    sends 14 14 "gNB-CU1" "gNB-DU1" 4 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "BAP layer BH RLC channel Mapping Info" [list "BAP layer BH RLC channel Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", word "Prior-Hop BAP Address" "0000000000", word "Ingress BH RLC CH ID" "0000000000000000", word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]]]]], criticality := [("Traffic Mapping Information > BAP layer BH RLC channel Mapping Info > BAP layer BH RLC channel Mapping Info To Add > Ingress Non-F1-terminating IAB-donor Topology Indicator", .ignore), ("Traffic Mapping Information > BAP layer BH RLC channel Mapping Info > BAP layer BH RLC channel Mapping Info To Add > Egress Non-F1-terminating IAB-donor Topology Indicator", .ignore)] }]
def trafficMappingInformationIeSubject : Subject where
  title := "F1AP elements: Traffic Mapping Information, IP-to-layer-2 traffic mapping Information List, IP Header Information, BAP layer BH RLC channel mapping Information List"
  members := [⟨trafficMappingInformationIeComposition.watch⟩, ⟨trafficMappingInformationIeSaysWhatIsSo.watch⟩, ⟨ipToLayer2TrafficMappingInformationListIeComposition.watch⟩, ⟨ipToLayer2TrafficMappingInformationListIeIesDiscouraged.watch⟩, ⟨ipToLayer2TrafficMappingInformationListIeSaysWhatIsSo.watch⟩, ⟨ipHeaderInformationIeComposition.watch⟩, ⟨ipHeaderInformationIeSaysWhatIsSo.watch⟩, ⟨bapLayerBhRlcChannelMappingInformationListIeComposition.watch⟩, ⟨bapLayerBhRlcChannelMappingInformationListIeIesInTheirCase.watch⟩, ⟨bapLayerBhRlcChannelMappingInformationListIeSaysWhatIsSo.watch⟩]
  scenario := trafficMappingInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def mappingInformationToRemoveIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "the mapping configuration with these indexes is to be removed", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Remove"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Remove" [[word "Mapping Information Index" "00000000000000000000000000"]]]]] },
    knows 3 3 "gNB-CU1" 2 "BAP MAPPING CONFIGURATION" { what := "it is the index of one mapping entry at the IAB-donor-DU or at an IAB-DU", ie := ["Traffic Mapping Information", "IP to layer2 Traffic Mapping Info", "IP to layer2 Traffic Mapping Info To Add", "Mapping Information Index"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[word "Mapping Information Index" "00000000000000000000000000", num "IP header information" 7, num "BH Information" 7]]]]] },
    knows 5 5 "gNB-CU1" 3 "IAB TNL ADDRESS REQUEST" { what := "this is how many IPv4 addresses, IPv6 addresses or IPv6 prefixes are asked for, and for which use", ie := ["IAB IPv4 Addresses Requested"] },
    knows 6 6 "gNB-CU1" 3 "IAB TNL ADDRESS REQUEST" { what := "this many TNL addresses or IPv6 prefixes are asked for, for all traffic", ie := ["IAB IPv4 Addresses Requested", "TNL Addresses or Prefixes Requested - All Traffic"] },
    knows 7 7 "gNB-CU1" 3 "IAB TNL ADDRESS REQUEST" { what := "this many TNL addresses or IPv6 prefixes are asked for, for F1-C traffic", ie := ["IAB IPv4 Addresses Requested", "TNL Addresses or Prefixes Requested - F1-C traffic"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 1, group "IAB IPv4 Addresses Requested" [num "TNL Addresses or Prefixes Requested - All Traffic" 1, num "TNL Addresses or Prefixes Requested - F1-C traffic" 1]] },
    knows 9 9 "gNB-CU1" 4 "IAB TNL ADDRESS REQUEST" { what := "this IPv4 address, IPv6 address or IPv6 prefix is assigned to an IAB-node", ie := ["IAB TNL Addresses To Remove List", "IAB TNL Address"], place := [1] },
    knows 10 10 "gNB-CU1" 4 "IAB TNL ADDRESS REQUEST" { what := "this IPv4 address is allocated to an IAB-node", ie := ["IAB TNL Addresses To Remove List", "IAB TNL Address", "IPv4 Address"], place := [1] },
    sends 11 11 "gNB-CU1" "gNB-DU1" 4 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 1, list "IAB TNL Addresses To Remove List" [[group "IAB TNL Address" [word "IPv4 Address" "00000000000000000000000000000000"]]]] }]
def mappingInformationToRemoveIeSubject : Subject where
  title := "F1AP elements: Mapping Information to Remove, Mapping Information Index, IAB TNL Addresses Requested, IAB TNL Address"
  members := [⟨mappingInformationToRemoveIeComposition.watch⟩, ⟨mappingInformationToRemoveIeSaysWhatIsSo.watch⟩, ⟨mappingInformationIndexIeComposition.watch⟩, ⟨mappingInformationIndexIeSaysWhatIsSo.watch⟩, ⟨iabTnlAddressesRequestedIeComposition.watch⟩, ⟨iabTnlAddressesRequestedIeSaysWhatIsSo.watch⟩, ⟨iabTnlAddressIeComposition.watch⟩, ⟨iabTnlAddressIeSaysWhatIsSo.watch⟩]
  scenario := mappingInformationToRemoveIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def uplinkBhNonUpTrafficMappingIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the uplink traffic other than UP is mapped to this BH RLC channel and this BAP Routing ID", ie := ["Uplink BH Non-UP Traffic Mapping"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, list "Uplink BH Non-UP Traffic Mapping" [[word "Non-UP Traffic Type" "UE-associated F1AP", num "BH Information" 7]]] },
    knows 3 3 "gNB-CU1" 2 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "this is the type of the traffic other than UP", ie := ["Uplink BH Non-UP Traffic Mapping", "Non-UP Traffic Type"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, list "Uplink BH Non-UP Traffic Mapping" [[word "Non-UP Traffic Type" "UE-associated F1AP", num "BH Information" 7]]] },
    knows 5 5 "gNB-CU1" 3 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the IAB-donor-CU sends this about a cell to an IAB-DU or an IAB-donor-DU, for IAB", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU"], place := [1] },
    knows 6 6 "gNB-CU1" 3 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU", ie := ["Cells to be Activated List", "IAB Info IAB-donor-CU", "IAB STC Info"], place := [1] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, list "Cells to be Activated List" [[num "NR CGI" 7, group "IAB Info IAB-donor-CU" [list "IAB STC Info" [[num "SSB Frequency Info" 1, word "SSB Subcarrier Spacing" "kHz15", word "SSB Transmission Periodicity" "sf10", num "SSB Transmission Timing Offset" 1, word "Short Bitmap" "0000"]]]]]] },
    knows 8 8 "gNB-DU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "an IAB-DU or an IAB-donor-DU sends this about a cell to an IAB-donor-CU, for IAB", ie := ["Served Cells To Add List", "Served Cell Information", "IAB Info IAB-DU"], place := [1] },
    knows 9 9 "gNB-DU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "it is about multiplexing with the cells configured for the IAB-MT beside the IAB-DU", ie := ["Served Cells To Add List", "Served Cell Information", "IAB Info IAB-DU", "Multiplexing Info"], place := [1] },
    knows 10 10 "gNB-DU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "it is the STC configuration of the IAB-DU or of the IAB-donor-DU", ie := ["Served Cells To Add List", "Served Cell Information", "IAB Info IAB-DU", "IAB STC Info"], place := [1] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 4 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], group "IAB Info IAB-DU" [list "Multiplexing Info" [[word "NR Cell Identity" "000000000000000000000000000000000000", word "DU_RX/MT_RX" "supported", word "DU_TX/MT_TX" "supported", word "DU_RX/MT_TX" "supported", word "DU_TX/MT_RX" "supported"]], list "IAB STC Info" [[num "SSB Frequency Info" 1, word "SSB Subcarrier Spacing" "kHz15", word "SSB Transmission Periodicity" "sf10", num "SSB Transmission Timing Offset" 1, word "Short Bitmap" "0000"]]]]]]] },
    does 12 12 "gNB-CU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "applies the IE though the sender is not an IAB-DU", yes := false, ie := ["Served Cells To Add List", "Served Cell Information", "IAB Info IAB-DU", "Multiplexing Info"], place := [1] }]
def uplinkBhNonUpTrafficMappingIeSubject : Subject where
  title := "F1AP elements: Uplink BH Non-UP Traffic Mapping, Non-UP Traffic Type, IAB Info IAB-donor-CU, IAB Info IAB-DU"
  members := [⟨uplinkBhNonUpTrafficMappingIeComposition.watch⟩, ⟨uplinkBhNonUpTrafficMappingIeSaysWhatIsSo.watch⟩, ⟨nonUpTrafficTypeIeComposition.watch⟩, ⟨nonUpTrafficTypeIeSaysWhatIsSo.watch⟩, ⟨iabInfoIabDonorCuIeComposition.watch⟩, ⟨iabInfoIabDonorCuIeSaysWhatIsSo.watch⟩, ⟨iabInfoIabDuIeComposition.watch⟩, ⟨iabInfoIabDuIeSaysWhatIsSo.watch⟩, ⟨iabInfoIabDuIeUse.watch⟩]
  scenario := uplinkBhNonUpTrafficMappingIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def bapRoutingIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "this is the BAP Routing ID", ie := ["BH Routing Information Added List", "BAP Routing ID"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, list "BH Routing Information Added List" [[group "BAP Routing ID" [word "BAP Address" "0000000000", word "Path ID" "0000000000"], word "Next-Hop BAP Address" "0000000000"]]] },
    knows 3 3 "gNB-CU1" 2 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the BAP address of an IAB-node or of an IAB-donor-DU, one part of the BAP Routing ID", ie := ["BAP Address"] },
    knows 4 4 "gNB-CU1" 2 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the bap-Address of the RRCReconfiguration message or of the BAP-RoutingID, or the iab-donor-DU-BAP-Address of the RRCReconfiguration message, of TS 38.331", ie := ["BAP Address"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, word "BAP Address" "0000000000"] },
    knows 6 6 "gNB-CU1" 3 "BAP MAPPING CONFIGURATION" { what := "it is the BAP path ID, one part of the BAP Routing ID", ie := ["BH Routing Information Added List", "BAP Routing ID", "Path ID"], place := [1] },
    knows 7 7 "gNB-CU1" 3 "BAP MAPPING CONFIGURATION" { what := "it has the value of bap-Pathid in BAP-RoutingID of TS 38.331", ie := ["BH Routing Information Added List", "BAP Routing ID", "Path ID"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "BAP MAPPING CONFIGURATION", ies := [num "Transaction ID" 1, list "BH Routing Information Added List" [[group "BAP Routing ID" [word "BAP Address" "0000000000", word "Path ID" "0000000000"], word "Next-Hop BAP Address" "0000000000"]]] },
    knows 9 9 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of this BH RLC channel between the IAB-MT of the IAB-node and the IAB-DU of its parent or the IAB-donor-DU", ie := ["BH RLC Channel to be Setup List", "BH RLC CH ID"], place := [1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "BH RLC Channel to be Setup List" [[word "BH RLC CH ID" "0000000000000000", num "BH RLC CH QoS" 7, word "RLC Mode" "RLC-AM"]]] }]
def bapRoutingIdIeSubject : Subject where
  title := "F1AP elements: BAP Routing ID, BAP Address, BAP Path ID, BH RLC Channel ID"
  members := [⟨bapRoutingIdIeComposition.watch⟩, ⟨bapRoutingIdIeSaysWhatIsSo.watch⟩, ⟨bapAddressIeComposition.watch⟩, ⟨bapAddressIeSaysWhatIsSo.watch⟩, ⟨bapPathIdIeComposition.watch⟩, ⟨bapPathIdIeSaysWhatIsSo.watch⟩, ⟨bhRlcChannelIdIeComposition.watch⟩, ⟨bhRlcChannelIdIeSaysWhatIsSo.watch⟩]
  scenario := bapRoutingIdIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def bhInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the backhaul information for the UL or for the DL", ie := ["Uplink BH Non-UP Traffic Mapping", "BH Information"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "for UL F1-U traffic, its BAP address is also that of the IAB-donor-DU through which the DL traffic goes", ie := ["Uplink BH Non-UP Traffic Mapping", "BH Information", "BAP Routing ID"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "it is the next node on the backhaul path, which receives the packet", ie := ["Uplink BH Non-UP Traffic Mapping", "BH Information", "Egress BH RLC CH List", "Next-Hop BAP Address"], place := [1, 1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, list "Uplink BH Non-UP Traffic Mapping" [[word "Non-UP Traffic Type" "UE-associated F1AP", group "BH Information" [num "BAP Routing ID" 7, list "Egress BH RLC CH List" [[word "Next-Hop BAP Address" "0000000000", word "Egress BH RLC CH ID" "0000000000000000"]]]]]], criticality := [("Uplink BH Non-UP Traffic Mapping > BH Information > Non-F1-Terminating IAB-donor Topology Indicator", .ignore)] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the type of control plane traffic on a BH RLC channel, by its priority: 1 is the highest", ie := ["BH RLC Channel to be Setup List", "Control Plane Traffic Type"], place := [1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "BH RLC Channel to be Setup List" [[word "BH RLC CH ID" "0000000000000000", num "Control Plane Traffic Type" 1, word "RLC Mode" "RLC-AM"]]] },
    knows 7 7 "gNB-DU1" 3 "GNB-DU STATUS INDICATION" { what := "the IAB downlink is congested", ie := ["IAB Congestion Indication"] },
    knows 8 8 "gNB-DU1" 3 "GNB-DU STATUS INDICATION" { what := "the link to this child node is congested", ie := ["IAB Congestion Indication", "Child Node Identifier"], place := [1] },
    knows 9 9 "gNB-DU1" 3 "GNB-DU STATUS INDICATION" { what := "this BH RLC channel on the link to the node of the Child Node Identifier is congested", ie := ["IAB Congestion Indication", "BH RLC CH List", "BH RLC CH ID"], place := [1, 1] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 3 { name := "GNB-DU STATUS INDICATION", ies := [num "Transaction ID" 1, word "gNB-DU Overload Information" "overloaded", list "IAB Congestion Indication" [[word "Child Node Identifier" "0000000000", list "BH RLC CH List" [[word "BH RLC CH ID" "0000000000000000"]]]]] },
    does 11 11 "gNB-CU1" 3 "GNB-DU STATUS INDICATION" { what := "applies the IE though the gNB-DU is neither an IAB-DU nor an IAB-donor-DU", yes := false, ie := ["IAB Congestion Indication"] },
    knows 12 12 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the path of the F1-C traffic in NR-DC", ie := ["F1-C Transfer Path NRDC"] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "F1-C Transfer Path NRDC" "mcg"] },
    does 14 14 "gNB-DU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE though the UE is not an IAB-MT", yes := false, ie := ["F1-C Transfer Path NRDC"] }]
def bhInformationIeSubject : Subject where
  title := "F1AP elements: BH Information, Control Plane Traffic Type, IAB Congestion Indication, F1-C Transfer Path NRDC"
  members := [⟨bhInformationIeComposition.watch⟩, ⟨bhInformationIeNoTwoAlike.watch⟩, ⟨bhInformationIeSaysWhatIsSo.watch⟩, ⟨controlPlaneTrafficTypeIeComposition.watch⟩, ⟨controlPlaneTrafficTypeIeSaysWhatIsSo.watch⟩, ⟨iabCongestionIndicationIeComposition.watch⟩, ⟨iabCongestionIndicationIeSaysWhatIsSo.watch⟩, ⟨iabCongestionIndicationIeUse.watch⟩, ⟨f1CTransferPathNrdcIeComposition.watch⟩, ⟨f1CTransferPathNrdcIeSaysWhatIsSo.watch⟩, ⟨f1CTransferPathNrdcIeUse.watch⟩]
  scenario := bhInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def iabTnlAddressExceptionIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "IAB TNL ADDRESS REQUEST" { what := "the IAB-donor-DU forwards the packets of these TNL addresses through the tunnel between IAB-donor-DUs", ie := ["IAB TNL Address Exception"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "IAB TNL ADDRESS REQUEST", ies := [num "Transaction ID" 1, list "IAB TNL Address Exception" [[num "IAB TNL Address" 7]]] },
    knows 3 3 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "it is about the IAB-donor where the RRC connection of a mobile IAB-node ends", ie := ["RRC Terminating IAB-Donor Related Info"] },
    knows 4 4 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "it is the Global gNB ID of that IAB-donor", ie := ["RRC Terminating IAB-Donor Related Info", "RRC Terminating IAB-Donor gNB-ID"] },
    knows 5 5 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "that IAB-donor assigned this BAP address to the mobile IAB-node", ie := ["RRC Terminating IAB-Donor Related Info", "Mobile IAB-MT BAP Address"] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 2 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, group "RRC Terminating IAB-Donor Related Info" [num "RRC Terminating IAB-Donor gNB-ID" 7, word "Mobile IAB-MT BAP Address" "0000000000"]] },
    knows 7 7 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "it is where the mobile IAB-MT beside the mobile IAB-DU is, as a user", ie := ["Mobile IAB-MT User Location Information"] },
    knows 8 8 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "it is that of the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE", ie := ["Mobile IAB-MT User Location Information", "NR CGI"] },
    knows 9 9 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "the serving cell of the mobile IAB-MT beside the mobile IAB-DU that serves the UE supports it", ie := ["Mobile IAB-MT User Location Information", "TAI"] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 3 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, group "Mobile IAB-MT User Location Information" [num "NR CGI" 7, num "TAI" 7]] }]
def iabTnlAddressExceptionIeSubject : Subject where
  title := "F1AP elements: IAB TNL Address Exception, RRC Terminating IAB-Donor Related Info, Mobile IAB-MT User Location Information"
  members := [⟨iabTnlAddressExceptionIeComposition.watch⟩, ⟨iabTnlAddressExceptionIeSaysWhatIsSo.watch⟩, ⟨rrcTerminatingIabDonorRelatedInfoIeComposition.watch⟩, ⟨rrcTerminatingIabDonorRelatedInfoIeSaysWhatIsSo.watch⟩, ⟨mobileIabMtUserLocationInformationIeComposition.watch⟩, ⟨mobileIabMtUserLocationInformationIeSaysWhatIsSo.watch⟩]
  scenario := iabTnlAddressExceptionIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
