import FiveG.F1ap.Sidelink

/-! F1AP, sidelink, ProSe, A2X and relaying between UEs: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def nrV2xServicesAuthorizedIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about what the UE may do on the NR sidelink for V2X services", ie := ["NR V2X Services Authorized"] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as a Vehicle UE", ie := ["NR V2X Services Authorized", "Vehicle UE"] },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as a Pedestrian UE", ie := ["NR V2X Services Authorized", "Pedestrian UE"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "NR V2X Services Authorized" [word "Vehicle UE" "authorized", word "Pedestrian UE" "authorized"]] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about what the UE may do on the LTE sidelink for V2X services", ie := ["LTE V2X Services Authorized"] },
    knows 6 6 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as a Vehicle UE", ie := ["LTE V2X Services Authorized", "Vehicle UE"] },
    knows 7 7 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as a Pedestrian UE", ie := ["LTE V2X Services Authorized", "Pedestrian UE"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTE V2X Services Authorized" [word "Vehicle UE" "authorized", word "Pedestrian UE" "authorized"]] },
    knows 9 9 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the aggregate maximum bit rate of what the UE sends and receives on the LTE sidelink", ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "LTE UE Sidelink Aggregate Maximum Bit Rate" 0] },
    does 11 11 "gNB-DU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "considers the value 0 as a logical error", ie := ["LTE UE Sidelink Aggregate Maximum Bit Rate"] },
    knows 12 12 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the aggregate maximum bit rate of what the UE sends and receives on the NR sidelink", ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "NR UE Sidelink Aggregate Maximum Bit Rate" 0] },
    does 14 14 "gNB-DU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "considers the value 0 as a logical error", ie := ["NR UE Sidelink Aggregate Maximum Bit Rate"] }]
def nrV2xServicesAuthorizedIeSubject : Subject where
  title := "F1AP elements: NR V2X Services Authorized, LTE V2X Services Authorized, LTE UE Sidelink Aggregate Maximum Bit Rate, NR UE Sidelink Aggregate Maximum Bit Rate"
  members := [⟨nrV2xServicesAuthorizedIeComposition.watch⟩, ⟨nrV2xServicesAuthorizedIeSaysWhatIsSo.watch⟩, ⟨lteV2xServicesAuthorizedIeComposition.watch⟩, ⟨lteV2xServicesAuthorizedIeSaysWhatIsSo.watch⟩, ⟨lteUeSidelinkAggregateMaximumBitRateIeComposition.watch⟩, ⟨lteUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo.watch⟩, ⟨lteUeSidelinkAggregateMaximumBitRateIeUseOfNumber.watch⟩, ⟨nrUeSidelinkAggregateMaximumBitRateIeComposition.watch⟩, ⟨nrUeSidelinkAggregateMaximumBitRateIeSaysWhatIsSo.watch⟩, ⟨nrUeSidelinkAggregateMaximumBitRateIeUseOfNumber.watch⟩]
  scenario := nrV2xServicesAuthorizedIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def slDrbIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of this SL DRB of the UE", ie := ["SL DRB to Be Setup List", "SL DRB ID"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of SLRB-Uu-ConfigIndex of TS 38.331", ie := ["SL DRB to Be Setup List", "SL DRB ID"], place := [1] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "SL DRB to Be Setup List" [[num "SL DRB ID" 1, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 1]]]]]] },
    knows 4 4 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number, for this UE, of a sidelink QoS flow between the UE and the network", ie := ["SL DRB to Be Setup List", "SL DRB Information", "Flows Mapped to SL DRB Item", "PC5 QoS Flow Identifier"], place := [1, 1] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of SL-QoS-FlowIdentity of TS 38.331", ie := ["SL DRB to Be Setup List", "SL DRB Information", "Flows Mapped to SL DRB Item", "PC5 QoS Flow Identifier"], place := [1, 1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "SL DRB to Be Setup List" [[num "SL DRB ID" 1, group "SL DRB Information" [num "SL DRB QoS" 7, list "Flows Mapped to SL DRB Item" [[num "PC5 QoS Flow Identifier" 1]]]]]] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the QoS of an SL DRB, or of a PC5 Relay RLC channel for L2 U2U relaying", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS"], place := [1] },
    knows 8 8 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the bit rate guaranteed to the PC5 QoS flow", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "PC5 QoS Flow Bit Rates", "Guaranteed Flow Bit Rate"], place := [1] },
    knows 9 9 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the greatest bit rate of the PC5 QoS flow", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "PC5 QoS Flow Bit Rates", "Maximum Flow Bit Rate"], place := [1] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 1, group "U2U RLC Channel QoS" [group "Non-dynamic PQI" [num "Non Dynamic PQI Descriptor" 7], group "PC5 QoS Flow Bit Rates" [num "Guaranteed Flow Bit Rate" 1, num "Maximum Flow Bit Rate" 1]], word "RLC Mode" "RLC-AM"]]] },
    does 11 11 "gNB-DU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE though the QoS flow is not a GBR one", yes := false, ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "PC5 QoS Flow Bit Rates"], place := [1] },
    knows 12 12 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the QoS characteristics of a standardized or pre-configured PQI for the sidelink", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Non-dynamic PQI", "Non Dynamic PQI Descriptor"], place := [1] },
    knows 13 13 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the standardized or pre-configured PQI of TS 23.287", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Non-dynamic PQI", "Non Dynamic PQI Descriptor", "5QI"], place := [1] },
    knows 14 14 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it takes the place of the standardized or pre-configured value", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Non-dynamic PQI", "Non Dynamic PQI Descriptor", "QoS Priority Level"], place := [1] },
    sends 15 15 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 1, group "U2U RLC Channel QoS" [group "Non-dynamic PQI" [group "Non Dynamic PQI Descriptor" [num "5QI" 1, num "QoS Priority Level" 1]]], word "RLC Mode" "RLC-AM"]]] }]
def slDrbIdIeSubject : Subject where
  title := "F1AP elements: SL DRB ID, PC5 QoS Flow Identifier, PC5 QoS Parameters, Non Dynamic PQI Descriptor"
  members := [⟨slDrbIdIeComposition.watch⟩, ⟨slDrbIdIeSaysWhatIsSo.watch⟩, ⟨pc5QosFlowIdentifierIeComposition.watch⟩, ⟨pc5QosFlowIdentifierIeSaysWhatIsSo.watch⟩, ⟨pc5QosParametersIeComposition.watch⟩, ⟨pc5QosParametersIeSaysWhatIsSo.watch⟩, ⟨pc5QosParametersIeUse.watch⟩, ⟨nonDynamicPqiDescriptorIeComposition.watch⟩, ⟨nonDynamicPqiDescriptorIeSaysWhatIsSo.watch⟩]
  scenario := slDrbIdIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def dynamicPqiDescriptorIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the QoS characteristics of a PQI for the sidelink that is not standardized or not pre-configured", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Dynamic PQI", "Dynamic PQI Descriptor"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "for a PC5 Relay RLC channel, it is the longest that a packet may be delayed between the L2 U2U relay UE and the L2 U2U remote UE", ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Dynamic PQI", "Dynamic PQI Descriptor", "Packet Delay Budget"], place := [1] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 1, group "U2U RLC Channel QoS" [group "Dynamic PQI" [group "Dynamic PQI Descriptor" [word "Resource Type" "delay critical GBR", num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "Averaging Window" 1, num "Maximum Data Burst Volume" 1]], group "PC5 QoS Flow Bit Rates" [num "Guaranteed Flow Bit Rate" 1, num "Maximum Flow Bit Rate" 1]], word "RLC Mode" "RLC-AM"]]] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 1, group "U2U RLC Channel QoS" [group "Dynamic PQI" [group "Dynamic PQI Descriptor" [num "QoS Priority Level" 1, num "Packet Delay Budget" 1, num "Packet Error Rate" 7, num "Maximum Data Burst Volume" 1]]], word "RLC Mode" "RLC-AM"]]] },
    does 5 5 "gNB-DU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "uses the IE", yes := false, ie := ["PC5 RLC Channel to Be Setup List", "U2U RLC Channel QoS", "Dynamic PQI", "Dynamic PQI Descriptor", "Maximum Data Burst Volume"], place := [1] },
    knows 6 6 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the switch from a direct path or a single-hop indirect one to an indirect path of one or several hops, for the switch from a multi-hop indirect path to a single-hop one, or for the release of the direct path alone during multi-path", ie := ["Path Switch Configuration"] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the targetRelayUE-Identity of the CellGroupConfig of TS 38.331; for the switch to a multi-hop indirect path, it is the L2 ID of the First U2N Relay UE", ie := ["Path Switch Configuration", "Target Relay UE ID"] },
    knows 8 8 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of t420 in CellGroupConfig of TS 38.331", ie := ["Path Switch Configuration", "T420"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Path Switch Configuration" [word "Target Relay UE ID" "000000000000000000000000", num "Remote UE Local ID" 1, word "T420" "ms50"]] },
    knows 10 10 "gNB-DU1" 4 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it is about a U2N Remote UE that reaches the network through a U2N Relay UE", ie := ["Sidelink Relay Configuration"] },
    knows 11 11 "gNB-DU1" 4 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it carries the configuration of the PC5 Relay RLC channel for the SRB1 of the Remote UE", ie := ["Sidelink Relay Configuration", "Sidelink Configuration Container"] },
    sends 12 12 "gNB-DU1" "gNB-CU1" 4 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 1, num "NR CGI" 7, num "C-RNTI" 1, raw "RRC-Container" [1], num "Transaction ID" 1, group "Sidelink Relay Configuration" [num "gNB-DU UE F1AP ID of Relay UE" 1, num "Remote UE Local ID" 1, group "Sidelink Configuration Container" [group "SL-ConfigDedicatedNR" []]]] },
    knows 13 13 "gNB-CU1" 5 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of this PC5 Relay RLC channel on a PC5 link between an L2 U2N Remote UE and an L2 U2N Relay UE, an L2 U2U Remote UE and an L2 U2U Relay UE, or two L2 U2N Relay UEs of a multi-hop relay", ie := ["PC5 RLC Channel to Be Setup List", "PC5 RLC Channel ID"], place := [1] },
    sends 14 14 "gNB-CU1" "gNB-DU1" 5 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PC5 RLC Channel to Be Setup List" [[num "PC5 RLC Channel ID" 1, num "PC5 RLC Channel QoS" 7, word "RLC Mode" "RLC-AM"]]] }]
def dynamicPqiDescriptorIeSubject : Subject where
  title := "F1AP elements: Dynamic PQI Descriptor, Path Switch Configuration, Sidelink Relay Configuration, PC5 RLC Channel ID"
  members := [⟨dynamicPqiDescriptorIeComposition.watch⟩, ⟨dynamicPqiDescriptorIeIesInTheirCase.watch⟩, ⟨dynamicPqiDescriptorIeIesWhenCalled.watch⟩, ⟨dynamicPqiDescriptorIeSaysWhatIsSo.watch⟩, ⟨dynamicPqiDescriptorIeUse.watch⟩, ⟨pathSwitchConfigurationIeComposition.watch⟩, ⟨pathSwitchConfigurationIeSaysWhatIsSo.watch⟩, ⟨sidelinkRelayConfigurationIeComposition.watch⟩, ⟨sidelinkRelayConfigurationIeContentAsSaid.watch⟩, ⟨sidelinkRelayConfigurationIeSaysWhatIsSo.watch⟩, ⟨pc5RlcChannelIdIeComposition.watch⟩, ⟨pc5RlcChannelIdIeSaysWhatIsSo.watch⟩]
  scenario := dynamicPqiDescriptorIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def uuRlcChannelIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "it is the one number of this Uu Relay RLC channel of an L2 U2N Relay UE, or of an L2 MP Relay UE with N3C", ie := ["SRB Mapping Info"] },
    knows 2 2 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "it has the value of Uu-RelayRLC-ChannelID of TS 38.331", ie := ["SRB Mapping Info"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "SRB ID" 1, raw "RRC-Container" [1], num "SRB Mapping Info" 1] },
    knows 4 4 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of this L2 U2N Remote UE within the Relay UE that it is connected to, or within the Last U2N Relay UE of a multi-hop relay", ie := ["Updated Remote UE Local ID"] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of sl-LocalIdentity in SL-SRAP-Config of TS 38.331", ie := ["Updated Remote UE Local ID"] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "Updated Remote UE Local ID" 1] },
    knows 7 7 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about what the UE may do for NR ProSe services", ie := ["5G ProSe Authorized"] },
    knows 8 8 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised for 5G ProSe Direct Discovery", ie := ["5G ProSe Authorized", "5G ProSe Direct Discovery"] },
    knows 9 9 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised for 5G ProSe Direct Communication", ie := ["5G ProSe Authorized", "5G ProSe Direct Communication"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "5G ProSe Authorized" [word "5G ProSe Direct Discovery" "authorized", word "5G ProSe Direct Communication" "authorized"]], criticality := [("5G ProSe Authorized > 5G ProSe Layer-2 Multi-path", .ignore), ("5G ProSe Authorized > 5G ProSe Layer-2 UE-to-UE Relay", .ignore)] },
    knows 11 11 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the addition of a path in multi-path", ie := ["Path Addition Information"] },
    knows 12 12 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the gNB-DU UE F1AP ID of the MP Relay UE with N3C", ie := ["Path Addition Information", "N3C Indirect Path Addition", "Target Relay UE ID"] },
    sends 13 13 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Path Addition Information" [group "N3C Indirect Path Addition" [num "Target Relay UE ID" 1]]] }]
def uuRlcChannelIdIeSubject : Subject where
  title := "F1AP elements: Uu RLC Channel ID, Remote UE Local ID, 5G ProSe Authorized, Path Addition Information"
  members := [⟨uuRlcChannelIdIeComposition.watch⟩, ⟨uuRlcChannelIdIeSaysWhatIsSo.watch⟩, ⟨remoteUeLocalIdIeComposition.watch⟩, ⟨remoteUeLocalIdIeSaysWhatIsSo.watch⟩, ⟨fivegProseAuthorizedIeComposition.watch⟩, ⟨fivegProseAuthorizedIeSaysWhatIsSo.watch⟩, ⟨pathAdditionInformationIeComposition.watch⟩, ⟨pathAdditionInformationIeSaysWhatIsSo.watch⟩]
  scenario := uuRlcChannelIdIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def nrA2xServicesAuthorizedIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about what the UE may do on the NR sidelink for A2X services", ie := ["NR A2X Services Authorized"] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as an Aerial UE", ie := ["NR A2X Services Authorized", "Aerial UE"] },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as an Aerial Controller UE", ie := ["NR A2X Services Authorized", "Aerial Controller UE"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "NR A2X Services Authorized" [word "Aerial UE" "authorized", word "Aerial Controller UE" "authorized"]] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is about what the UE may do on the LTE sidelink for A2X services", ie := ["LTE A2X Services Authorized"] },
    knows 6 6 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as an Aerial UE", ie := ["LTE A2X Services Authorized", "Aerial UE"] },
    knows 7 7 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised as an Aerial Controller UE", ie := ["LTE A2X Services Authorized", "Aerial Controller UE"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTE A2X Services Authorized" [word "Aerial UE" "authorized", word "Aerial Controller UE" "authorized"]] },
    knows 9 9 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is for the Ranging and Sidelink Positioning service of the UE", ie := ["Ranging and Sidelink Positioning Service Information"] },
    knows 10 10 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE is authorised for the communication resources of RSPP and the SL-PRS resources", yes := false, ie := ["Ranging and Sidelink Positioning Service Information", "Sidelink Positioning and Ranging Authorized"] },
    sends 11 11 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Ranging and Sidelink Positioning Service Information" [word "Sidelink Positioning and Ranging Authorized" "not authorized", num "RSPP Transport QoS Parameters" 7]] },
    does 12 12 "gNB-DU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE", yes := false, ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters"] },
    knows 13 13 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "these are the QoS parameters of the RSPP transport", ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters"] },
    knows 14 14 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is a special 5QI, as TS 23.501 has it", ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters", "RSPP Transport QoS Flow List", "PQI"], place := [1] },
    knows 15 15 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the guaranteed bit rate of TS 23.501 of the RSPP QoS flow", ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters", "RSPP Transport QoS Flow List", "RSPP Transport Bit Rates", "Guaranteed Flow Bit Rate"], place := [1] },
    sends 16 16 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Ranging and Sidelink Positioning Service Information" [word "Sidelink Positioning and Ranging Authorized" "authorized", group "RSPP Transport QoS Parameters" [list "RSPP Transport QoS Flow List" [[num "PQI" 1, group "RSPP Transport Bit Rates" [num "Guaranteed Flow Bit Rate" 1, num "Maximum Flow Bit Rate" 1], word "Range" "m50"]], num "RSPP Transport Link Aggregate Bit Rates" 1]]] },
    does 17 17 "gNB-DU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE though the QoS flow is not a GBR one", yes := false, ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters", "RSPP Transport QoS Flow List", "RSPP Transport Bit Rates"], place := [1] },
    does 18 18 "gNB-DU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE though the traffic is not groupcast", yes := false, ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters", "RSPP Transport QoS Flow List", "Range"], place := [1] },
    does 19 19 "gNB-DU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "applies the IE though the QoS flow is a GBR one", yes := false, ie := ["Ranging and Sidelink Positioning Service Information", "RSPP Transport QoS Parameters", "RSPP Transport Link Aggregate Bit Rates"] }]
def nrA2xServicesAuthorizedIeSubject : Subject where
  title := "F1AP elements: NR A2X Services Authorized, LTE A2X Services Authorized, Ranging and Sidelink Positioning Service Information, RSPP Transport QoS Parameters"
  members := [⟨nrA2xServicesAuthorizedIeComposition.watch⟩, ⟨nrA2xServicesAuthorizedIeSaysWhatIsSo.watch⟩, ⟨lteA2xServicesAuthorizedIeComposition.watch⟩, ⟨lteA2xServicesAuthorizedIeSaysWhatIsSo.watch⟩, ⟨rangingAndSidelinkPositioningServiceInformationIeComposition.watch⟩, ⟨rangingAndSidelinkPositioningServiceInformationIeSaysWhatIsSo.watch⟩, ⟨rangingAndSidelinkPositioningServiceInformationIeUse.watch⟩, ⟨rsppTransportQosParametersIeComposition.watch⟩, ⟨rsppTransportQosParametersIeSaysWhatIsSo.watch⟩, ⟨rsppTransportQosParametersIeUse.watch⟩]
  scenario := nrA2xServicesAuthorizedIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
