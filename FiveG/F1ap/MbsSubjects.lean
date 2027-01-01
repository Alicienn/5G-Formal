import FiveG.F1ap.Mbs

/-! F1AP, MBS sessions: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def mbsSessionIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST GROUP PAGING" { what := "it identifies an MBS session, and no other", ie := ["MBS Session ID"] },
    knows 2 2 "gNB-CU1" 1 "MULTICAST GROUP PAGING" { what := "it is coded as the TMGI of TS 23.003", ie := ["MBS Session ID", "TMGI"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST GROUP PAGING", ies := [group "MBS Session ID" [raw "TMGI" [1, 1, 1, 1, 1, 1]]] },
    knows 4 4 "gNB-CU1" 2 "ERROR INDICATION" { what := "it is the one number of this MBS association over the F1 interface within the gNB-CU", ie := ["gNB-CU MBS F1AP ID"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, num "gNB-CU MBS F1AP ID" 1] },
    knows 6 6 "gNB-CU1" 3 "ERROR INDICATION" { what := "it is the one number of this MBS association over the F1 interface within the gNB-DU", ie := ["gNB-DU MBS F1AP ID"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, num "gNB-DU MBS F1AP ID" 1] },
    knows 8 8 "gNB-CU1" 4 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "this is the Area Session ID of an MBS session whose content depends on the location", ie := ["MBS Multicast F1-U Context Descriptor", "MBS Area Session ID"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 4 { name := "MULTICAST DISTRIBUTION SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 1, group "MBS Multicast F1-U Context Descriptor" [raw "Multicast F1-U Context Reference F1" [1, 1, 1, 1], word "MC F1-U Context usage" "ptm", num "MBS Area Session ID" 1], num "Cause" 7] }]
def mbsSessionIdIeSubject : Subject where
  title := "F1AP elements: MBS Session ID, gNB-CU MBS F1AP ID, gNB-DU MBS F1AP ID, MBS Area Session ID"
  members := [⟨mbsSessionIdIeComposition.watch⟩, ⟨mbsSessionIdIeSaysWhatIsSo.watch⟩, ⟨gnbCuMbsF1apIdIeComposition.watch⟩, ⟨gnbCuMbsF1apIdIeSaysWhatIsSo.watch⟩, ⟨gnbDuMbsF1apIdIeComposition.watch⟩, ⟨gnbDuMbsF1apIdIeSaysWhatIsSo.watch⟩, ⟨mbsAreaSessionIdIeComposition.watch⟩, ⟨mbsAreaSessionIdIeSaysWhatIsSo.watch⟩]
  scenario := mbsSessionIdIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def mbsServiceAreaIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "this is the MBS service area", ie := ["MBS Service Area"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "MBS Service Area" [group "location independent" [num "MBS Service Area Information" 7]]] },
    knows 3 3 "gNB-CU1" 2 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "it is about the MBS service area", ie := ["MBS Service Area", "location independent", "MBS Service Area Information"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "MBS Service Area" [group "location independent" [group "MBS Service Area Information" [list "MBS Service Area Cell List" [[num "NR CGI" 7]]]]]] },
    knows 5 5 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the MRB ID of TS 38.401", ie := ["UE Multicast MRB to Be Setup at Modify List", "MRB ID"], place := [1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "UE Multicast MRB to Be Setup at Modify List" [[num "MRB ID" 1]]] },
    knows 7 7 "gNB-CU1" 4 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "this is the RRC information for MBS from the gNB-CU to the gNB-DU", ie := ["MBS CU to DU RRC Information"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 4 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "MBS CU to DU RRC Information" [list "MBS Broadcast Cell List" [[num "NR CGI" 7, group "mtch-neighbourCell" [group "mtch-NeighbourCell-r17" []]]], list "MBS Broadcast MRB List" [[num "MRB ID" 1, group "MRB PDCP Config Broadcast" [group "MRB-PDCP-ConfigBroadcast" []]]]]] }]
def mbsServiceAreaIeSubject : Subject where
  title := "F1AP elements: MBS Service Area, MBS Service Area Information, MRB ID, MBS CU to DU RRC Information"
  members := [⟨mbsServiceAreaIeComposition.watch⟩, ⟨mbsServiceAreaIeSaysWhatIsSo.watch⟩, ⟨mbsServiceAreaInformationIeComposition.watch⟩, ⟨mbsServiceAreaInformationIeSaysWhatIsSo.watch⟩, ⟨mrbIdIeComposition.watch⟩, ⟨mrbIdIeSaysWhatIsSo.watch⟩, ⟨mbsCuToDuRrcInformationIeComposition.watch⟩, ⟨mbsCuToDuRrcInformationIeContentAsSaid.watch⟩, ⟨mbsCuToDuRrcInformationIeSaysWhatIsSo.watch⟩]
  scenario := mbsServiceAreaIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def mbsBroadcastNeighbourCellListIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE" { what := "these neighbour cells provide too the MBS sessions that go on over broadcast MRBs in the present cells", ie := ["Cells to be Activated List", "MBS Broadcast Neighbour Cell List"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", ies := [num "Transaction ID" 1, list "Cells to be Activated List" [[num "NR CGI" 7, group "MBS Broadcast Neighbour Cell List" [group "MBS-NeighbourCellList" []]]]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE has joined these multicast MBS sessions", ie := ["Multicast MBS Session Setup List"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "Multicast MBS Session Setup List" [[num "MBS Session ID" 7]]] },
    knows 5 5 "gNB-DU1" 3 "UE CONTEXT MODIFICATION REQUIRED" { what := "the gNB-DU tells how the RLC of the MRB is configured", ie := ["UE Multicast MRB Required to Be Modified List", "MRB Reconfigured RLC mode"], place := [1] },
    knows 6 6 "gNB-DU1" 3 "UE CONTEXT MODIFICATION REQUIRED" { what := "the MRB is a multicast MRB with one RLC-UM configuration for PTP, for DL only or for both directions", ie := ["UE Multicast MRB Required to Be Modified List", "MRB Reconfigured RLC mode"], place := [1] },
    sends 7 7 "gNB-DU1" "gNB-CU1" 3 { name := "UE CONTEXT MODIFICATION REQUIRED", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "Cause" 7, list "UE Multicast MRB Required to Be Modified List" [[num "MRB ID" 1, word "MRB Reconfigured RLC mode" "rlc-um-ptp"]]] },
    knows 8 8 "gNB-DU1" 4 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "the broadcast session is delivered in this area", ie := ["Broadcast Area Scope"] },
    knows 9 9 "gNB-DU1" 4 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "this cell has established the broadcast service", ie := ["Broadcast Area Scope", "PartialSuccess", "Broadcast Cell List", "Cell ID"], place := [1] },
    sends 10 10 "gNB-DU1" "gNB-CU1" 4 { name := "BROADCAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, group "Broadcast Area Scope" [group "PartialSuccess" [list "Broadcast Cell List" [[num "Cell ID" 7]]]]] }]
def mbsBroadcastNeighbourCellListIeSubject : Subject where
  title := "F1AP elements: MBS Broadcast Neighbour Cell List, Multicast MBS Session List, MRB RLC Configuration, Broadcast Area Scope"
  members := [⟨mbsBroadcastNeighbourCellListIeComposition.watch⟩, ⟨mbsBroadcastNeighbourCellListIeContentAsSaid.watch⟩, ⟨mbsBroadcastNeighbourCellListIeSaysWhatIsSo.watch⟩, ⟨multicastMbsSessionListIeComposition.watch⟩, ⟨multicastMbsSessionListIeSaysWhatIsSo.watch⟩, ⟨mrbRlcConfigurationIeComposition.watch⟩, ⟨mrbRlcConfigurationIeSaysWhatIsSo.watch⟩, ⟨broadcastAreaScopeIeComposition.watch⟩, ⟨broadcastAreaScopeIeSaysWhatIsSo.watch⟩]
  scenario := mbsBroadcastNeighbourCellListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def supportedUeTypeListIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these types of UE are supported for the MBS session", ie := ["Supported UE Type List"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, num "MBS CU to DU RRC Information" 7, list "Supported UE Type List" [[word "Supported UE type" "Non-(e)RedCap-UE"]]] },
    knows 3 3 "gNB-CU1" 2 "BROADCAST CONTEXT SETUP REQUEST" { what := "the MBS Session IDs with it provide the same user data", ie := ["Associated Session ID"] },
    knows 4 4 "gNB-CU1" 2 "BROADCAST CONTEXT SETUP REQUEST" { what := "it is coded as the AssociatedSessionId of TS 29.571", ie := ["Associated Session ID"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 1, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 1, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 1, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], raw "Associated Session ID" [1]] },
    does 6 6 "gNB-DU1" 2 "BROADCAST CONTEXT SETUP REQUEST" { what := "interprets the content of the IE", yes := false, ie := ["Associated Session ID"] },
    knows 7 7 "gNB-DU1" 3 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it is about the F1-U TNL of an MBS session, for each Area Session ID if the session depends on the location", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
    knows 8 8 "gNB-DU1" 3 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "the F1-U tunnel is not established for this MBS session", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU", "location independent", "F1-U Tunnel Not Established"], place := [1] },
    sends 9 9 "gNB-DU1" "gNB-CU1" 3 { name := "BROADCAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, list "Broadcast MRB Setup List" [[num "MRB ID" 1, group "BC Bearer Context F1-U TNL Info at DU" [group "location independent" [num "MBS F1-U Information" 7, word "F1-U Tunnel Not Established" "true"]]]]], criticality := [("Broadcast MRB Setup List > BC Bearer Context F1-U TNL Info at DU > location independent > F1-U Tunnel Not Established", .ignore), ("Broadcast MRB Setup List > BC Bearer Context F1-U TNL Info at DU > location dependent > F1-U Tunnel Not Established", .ignore)] },
    knows 10 10 "gNB-CU1" 4 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "it refers to a Multicast F1-U Context and tells what this context is used for", ie := ["MBS Multicast F1-U Context Descriptor"] },
    knows 11 11 "gNB-CU1" 4 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "the Multicast F1-U Context is set up for ptm transmissions, as the gNB-DU decided", ie := ["MBS Multicast F1-U Context Descriptor", "MC F1-U Context usage"] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 4 { name := "MULTICAST DISTRIBUTION SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 1, group "MBS Multicast F1-U Context Descriptor" [raw "Multicast F1-U Context Reference F1" [1, 1, 1, 1], word "MC F1-U Context usage" "ptm"], num "Cause" 7] }]
def supportedUeTypeListIeSubject : Subject where
  title := "F1AP elements: Supported UE Type List, Associated Session ID, BC Bearer Context F1-U TNL Info, MBS Multicast F1-U Context Descriptor"
  members := [⟨supportedUeTypeListIeComposition.watch⟩, ⟨supportedUeTypeListIeSaysWhatIsSo.watch⟩, ⟨associatedSessionIdIeComposition.watch⟩, ⟨associatedSessionIdIeSaysWhatIsSo.watch⟩, ⟨associatedSessionIdIeUse.watch⟩, ⟨bcBearerContextF1UTnlInfoIeComposition.watch⟩, ⟨bcBearerContextF1UTnlInfoIeSaysWhatIsSo.watch⟩, ⟨mbsMulticastF1UContextDescriptorIeComposition.watch⟩, ⟨mbsMulticastF1UContextDescriptorIeSaysWhatIsSo.watch⟩]
  scenario := supportedUeTypeListIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def mbsPtpRetransmissionTunnelRequiredIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "a PTP retransmission F1-U tunnel is asked for, to send user data of a multicast MBS session again", ie := ["UE Multicast MRB to Be Setup at Modify List", "MBS PTP Retransmission Tunnel Required"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "UE Multicast MRB to Be Setup at Modify List" [[num "MRB ID" 1, word "MBS PTP Retransmission Tunnel Required" "true"]]] },
    knows 3 3 "gNB-CU1" 2 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "it refers to a Multicast F1-U Context that goes with an MBS session context in a gNB-DU", ie := ["MBS Multicast F1-U Context Descriptor", "Multicast F1-U Context Reference F1"] },
    knows 4 4 "gNB-CU1" 2 "MULTICAST DISTRIBUTION SETUP FAILURE" { what := "it denotes this Multicast F1-U Context, and no other, within an MBS-associated logical F1 connection", ie := ["MBS Multicast F1-U Context Descriptor", "Multicast F1-U Context Reference F1"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 2 { name := "MULTICAST DISTRIBUTION SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 1, group "MBS Multicast F1-U Context Descriptor" [raw "Multicast F1-U Context Reference F1" [1, 1, 1, 1], word "MC F1-U Context usage" "ptm"], num "Cause" 7] },
    knows 6 6 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the progress of the MRB", ie := ["UE Multicast MRB to Be Setup at Modify List", "MBS PTP Forwarding Tunnel Required Information"], place := [1] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "UE Multicast MRB to Be Setup at Modify List" [[num "MRB ID" 1, group "MBS PTP Forwarding Tunnel Required Information" [group "12bits" [num "PDCP SN Length 12" 1]]]]] },
    knows 8 8 "gNB-CU1" 4 "MULTICAST DISTRIBUTION SETUP RESPONSE" { what := "it refers to a Multicast F1-U Context that goes with the MBS session resources allocated in the gNB-CU", ie := ["Multicast F1-U Context Reference CU"] },
    knows 9 9 "gNB-CU1" 4 "MULTICAST DISTRIBUTION SETUP RESPONSE" { what := "it denotes this Multicast F1-U Context, and no other, among those of the multicast MBS session resources allocated in the gNB-CU", ie := ["Multicast F1-U Context Reference CU"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "MULTICAST DISTRIBUTION SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 1, num "gNB-DU MBS F1AP ID" 1, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context Setup List" [[num "MRB ID" 1, num "MRB F1-U TNL Info at CU" 7]], raw "Multicast F1-U Context Reference CU" [1, 1, 1, 1]] }]
def mbsPtpRetransmissionTunnelRequiredIeSubject : Subject where
  title := "F1AP elements: MBS PTP Retransmission Tunnel Required, Multicast F1-U Context Reference F1, MRB Progress Information, Multicast F1-U Context Reference CU"
  members := [⟨mbsPtpRetransmissionTunnelRequiredIeComposition.watch⟩, ⟨mbsPtpRetransmissionTunnelRequiredIeSaysWhatIsSo.watch⟩, ⟨multicastF1UContextReferenceF1IeComposition.watch⟩, ⟨multicastF1UContextReferenceF1IeSaysWhatIsSo.watch⟩, ⟨mrbProgressInformationIeComposition.watch⟩, ⟨mrbProgressInformationIeSaysWhatIsSo.watch⟩, ⟨multicastF1UContextReferenceCuIeComposition.watch⟩, ⟨multicastF1UContextReferenceCuIeSaysWhatIsSo.watch⟩]
  scenario := mbsPtpRetransmissionTunnelRequiredIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
