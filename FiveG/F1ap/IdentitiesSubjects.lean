import FiveG.F1ap.Identities

/-! F1AP, identities of UEs, nodes, cells and bearers, causes: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def causeIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "ERROR INDICATION" { what := "the error is about IAB", yes := false },
    knows 2 2 "gNB-CU1" 1 "ERROR INDICATION" { what := "this is why the event happened", ie := ["Cause"] },
    knows 3 3 "gNB-CU1" 1 "ERROR INDICATION" { what := "no other value fits, and the cause is one of the Radio Network Layer", ie := ["Cause", "Radio Network Layer", "Radio Network Layer Cause"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, group "Cause" [group "Radio Network Layer" [word "Radio Network Layer Cause" "Unspecified"]]] },
    knows 5 5 "gNB-CU1" 2 "ERROR INDICATION" { what := "parts of a message that the sender received were missing or not understood, or the message had logical errors", ie := ["Criticality Diagnostics"] },
    knows 6 6 "gNB-CU1" 2 "ERROR INDICATION" { what := "this is the criticality of the procedure of the message that set it off", ie := ["Criticality Diagnostics", "Procedure Criticality"] },
    knows 7 7 "gNB-CU1" 2 "ERROR INDICATION" { what := "this is the criticality of the IE that set it off", ie := ["Criticality Diagnostics", "Information Element Criticality Diagnostics", "IE Criticality"], place := [1] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 2 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, group "Criticality Diagnostics" [num "Procedure Code" 1, word "Triggering Message" "initiating message", word "Procedure Criticality" "reject", list "Information Element Criticality Diagnostics" [[word "IE Criticality" "reject", num "IE ID" 1, word "Type of Error" "not understood"]]]] },
    knows 9 9 "gNB-CU1" 3 "ERROR INDICATION" { what := "it is the one number of this UE association on the F1 interface within the gNB-CU", ie := ["gNB-CU UE F1AP ID"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 3 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, num "gNB-CU UE F1AP ID" 1] },
    knows 11 11 "gNB-CU1" 4 "ERROR INDICATION" { what := "it is the one number of this UE association on the F1 interface within the gNB-DU", ie := ["gNB-DU UE F1AP ID"] },
    sends 12 12 "gNB-CU1" "gNB-DU1" 4 { name := "ERROR INDICATION", ies := [num "Transaction ID" 1, num "gNB-DU UE F1AP ID" 1] }]
def causeIeSubject : Subject where
  title := "F1AP elements: Cause, Criticality Diagnostics, gNB-CU UE F1AP ID, gNB-DU UE F1AP ID"
  members := [⟨causeIeComposition.watch⟩, ⟨causeIeContentAsSaid.watch⟩, ⟨causeIeSaysWhatIsSo.watch⟩, ⟨criticalityDiagnosticsIeComposition.watch⟩, ⟨criticalityDiagnosticsIeIesInTheirCase.watch⟩, ⟨criticalityDiagnosticsIeContentAsSaid.watch⟩, ⟨criticalityDiagnosticsIeSaysWhatIsSo.watch⟩, ⟨gnbCuUeF1apIdIeComposition.watch⟩, ⟨gnbCuUeF1apIdIeSaysWhatIsSo.watch⟩, ⟨gnbDuUeF1apIdIeComposition.watch⟩, ⟨gnbDuUeF1apIdIeSaysWhatIsSo.watch⟩]
  scenario := causeIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def srbIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "it is the one number of this SRB of the UE", ie := ["SRB ID"] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the number is that of the SRB in TS 38.331: 0 for SRB0, 1 for SRB1, and so on", ie := ["SRB ID"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT RELEASE COMMAND", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "Cause" 7, num "SRB ID" 1] },
    knows 4 4 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of this DRB of the UE", ie := ["DRB to Be Setup List", "DRB ID"], place := [1] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of DRB-Identity of TS 38.331", ie := ["DRB to Be Setup List", "DRB ID"], place := [1] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "DRB to Be Setup List" [[num "DRB ID" 1, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], word "RLC Mode" "RLC-AM"]]] },
    knows 7 7 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "it is the one number of this gNB-DU, at least within a gNB-CU", ie := ["gNB-DU ID"] },
    knows 8 8 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "it is configured on its own, without a link to the cell identifiers", ie := ["gNB-DU ID"] },
    sends 9 9 "gNB-DU1" "gNB-CU1" 3 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, num "gNB-DU ID" 1] },
    knows 10 10 "gNB-DU1" 4 "UE CONTEXT SETUP FAILURE" { what := "it identifies the cell in all the world", ie := ["Requested Target Cell ID"] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 4 { name := "UE CONTEXT SETUP FAILURE", ies := [num "gNB-CU UE F1AP ID" 1, num "Cause" 7, group "Requested Target Cell ID" [raw "PLMN Identity" [1, 1, 1], word "NR Cell Identity" "000000000000000000000000000000000000"]] }]
def srbIdIeSubject : Subject where
  title := "F1AP elements: SRB ID, DRB ID, gNB-DU ID, NR CGI"
  members := [⟨srbIdIeComposition.watch⟩, ⟨srbIdIeSaysWhatIsSo.watch⟩, ⟨drbIdIeComposition.watch⟩, ⟨drbIdIeSaysWhatIsSo.watch⟩, ⟨gnbDuIdIeComposition.watch⟩, ⟨gnbDuIdIeSaysWhatIsSo.watch⟩, ⟨nrCgiIeComposition.watch⟩, ⟨nrCgiIeSaysWhatIsSo.watch⟩]
  scenario := srbIdIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def timeToWaitIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "F1 SETUP FAILURE" { what := "this is the least time to wait", ie := ["Time to wait"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "F1 SETUP FAILURE", ies := [num "Transaction ID" 1, num "Cause" 7, word "Time to wait" "1s"] },
    knows 3 3 "gNB-CU1" 2 "DL RRC MESSAGE TRANSFER" { what := "this is the PLMN", ie := ["PLMN Assistance Info for Network Sharing"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "DL RRC MESSAGE TRANSFER", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "SRB ID" 1, raw "RRC-Container" [1], raw "PLMN Assistance Info for Network Sharing" [1, 1, 1]] },
    knows 5 5 "gNB-DU1" 3 "RESET ACKNOWLEDGE" { what := "it tells the procedure apart from all the others of its type that the same peer has started and that are going on; the messages of a procedure have the same one, which the peer that starts the procedure chooses", ie := ["Transaction ID"] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 3 { name := "RESET ACKNOWLEDGE", ies := [num "Transaction ID" 1] },
    knows 7 7 "gNB-DU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "this is a Tracking Area Code", ie := ["Served Cells To Add List", "Served Cell Information", "5GS TAC"], place := [1] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 4 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, raw "5GS TAC" [1, 1, 1], list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1]]]]] }]
def timeToWaitIeSubject : Subject where
  title := "F1AP elements: Time To wait, PLMN Identity, Transaction ID, 5GS TAC"
  members := [⟨timeToWaitIeComposition.watch⟩, ⟨timeToWaitIeSaysWhatIsSo.watch⟩, ⟨plmnIdentityIeComposition.watch⟩, ⟨plmnIdentityIeSaysWhatIsSo.watch⟩, ⟨transactionIdIeComposition.watch⟩, ⟨transactionIdIeSaysWhatIsSo.watch⟩, ⟨fivegsTacIeComposition.watch⟩, ⟨fivegsTacIeSaysWhatIsSo.watch⟩]
  scenario := timeToWaitIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def configuredEpsTacIeCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "this is the EPS Tracking Area Code configured for the cell and not broadcast, so that roaming and access restrictions can be applied for EN-DC as TS 37.340 has it", ie := ["Served Cells To Add List", "Served Cell Information", "Configured EPS TAC"], place := [1] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, raw "Configured EPS TAC" [1, 1], list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1]]]]] },
    knows 3 3 "gNB-DU1" 2 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the C-RNTI of TS 38.331", ie := ["C-RNTI"] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 2 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "C-RNTI" 1] },
    knows 5 5 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the one number of the logical channel of this SRB or DRB", ie := ["RLC Failure Indication"] },
    knows 6 6 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of LogicalChannelIdentity of TS 38.331", ie := ["RLC Failure Indication"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, num "RLC Failure Indication" 1] },
    knows 8 8 "gNB-CU1" 4 "PAGING" { what := "the gNB-DU works out the paging frame from it", ie := ["UE Identity Index value"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 4 { name := "PAGING", ies := [group "UE Identity Index value" [group "Length-10" [word "Index Length 10" "0000000000"]], word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]]] },
    does 10 10 "gNB-DU1" 4 "PAGING" { what := "works out the paging frame from it, as the gNB-DU", ie := ["UE Identity Index value"] }]
def configuredEpsTacIeSubject : Subject where
  title := "F1AP elements: Configured EPS TAC, C-RNTI, LCID, UE Identity Index value"
  members := [⟨configuredEpsTacIeComposition.watch⟩, ⟨configuredEpsTacIeSaysWhatIsSo.watch⟩, ⟨cRntiIeComposition.watch⟩, ⟨cRntiIeSaysWhatIsSo.watch⟩, ⟨lcidIeComposition.watch⟩, ⟨lcidIeSaysWhatIsSo.watch⟩, ⟨ueIdentityIndexValueIeComposition.watch⟩, ⟨ueIdentityIndexValueIeSaysWhatIsSo.watch⟩, ⟨ueIdentityIndexValueIeUse.watch⟩]
  scenario := configuredEpsTacIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def maskedImeisvIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it is the IMEISV of TS 23.003, its first digit in the first four bits and so on, with all the bits of the last 4 digits of the SNR set to 1: it tells the model of the terminal, not which one it is", ie := ["Masked IMEISV"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, word "Masked IMEISV" "0000000000000000000000000000000000000000000000000000000000000000"] },
    knows 3 3 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "this is a RAN Area Code", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 2 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 1]]]] },
    knows 5 5 "gNB-DU1" 3 "GNB-DU CONFIGURATION UPDATE" { what := "the TAC that this IE goes with is configured for the cell but not broadcast", ie := ["Served Cells To Add List", "Served Cell Information", "Configured TAC Indication"], place := [1] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 3 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], word "Configured TAC Indication" "true"]]]] },
    knows 7 7 "gNB-DU1" 4 "GNB-DU CONFIGURATION UPDATE" { what := "it is a longer name of the gNB-DU, for people to read", ie := ["Extended gNB-DU Name"] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 4 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, group "Extended gNB-DU Name" [word "gNB-DU Name Visible" "node 1"]] }]
def maskedImeisvIeSubject : Subject where
  title := "F1AP elements: Masked IMEISV, RAN Area Code, Configured TAC Indication, Extended gNB-DU Name"
  members := [⟨maskedImeisvIeComposition.watch⟩, ⟨maskedImeisvIeSaysWhatIsSo.watch⟩, ⟨ranAreaCodeIeComposition.watch⟩, ⟨ranAreaCodeIeSaysWhatIsSo.watch⟩, ⟨configuredTacIndicationIeComposition.watch⟩, ⟨configuredTacIndicationIeSaysWhatIsSo.watch⟩, ⟨extendedGnbDuNameIeComposition.watch⟩, ⟨extendedGnbDuNameIeSaysWhatIsSo.watch⟩]
  scenario := maskedImeisvIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def extendedGnbCuNameIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "it is a longer name of the gNB-CU, for people to read", ie := ["Extended gNB-CU Name"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "GNB-CU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, group "Extended gNB-CU Name" [word "gNB-CU Name Visible" "node 1"]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT SETUP REQUEST" { what := "it identifies a CG-SDT session of a UE", ie := ["Old CG-SDT Session Info"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "SpCell ID" 7, num "ServCellIndex" 1, num "CU to DU RRC Information" 7, group "Old CG-SDT Session Info" [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1]] },
    knows 5 5 "gNB-CU1" 3 "PAGING" { what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI that is based on the UE_ID, as TS 38.304 has them", ie := ["Extended UE Identity Index Value"] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "Extended UE Identity Index Value" "0000000000000000"] },
    knows 7 7 "gNB-CU1" 4 "PAGING" { what := "these are the 13 most significant bits of the Hashed ID of TS 38.304", ie := ["Hashed UE Identity Index Value"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 4 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "Hashed UE Identity Index Value" "0000000000000"] }]
def extendedGnbCuNameIeSubject : Subject where
  title := "F1AP elements: Extended gNB-CU Name, CG-SDT Session Info, Extended UE Identity Index Value, Hashed UE Identity Index Value"
  members := [⟨extendedGnbCuNameIeComposition.watch⟩, ⟨extendedGnbCuNameIeSaysWhatIsSo.watch⟩, ⟨cgSdtSessionInfoIeComposition.watch⟩, ⟨cgSdtSessionInfoIeSaysWhatIsSo.watch⟩, ⟨extendedUeIdentityIndexValueIeComposition.watch⟩, ⟨extendedUeIdentityIndexValueIeSaysWhatIsSo.watch⟩, ⟨hashedUeIdentityIndexValueIeComposition.watch⟩, ⟨hashedUeIdentityIndexValueIeSaysWhatIsSo.watch⟩]
  scenario := extendedGnbCuNameIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def globalGnbIdIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "MIAB F1 SETUP TRIGGERING" { what := "it identifies this gNB, and no other in the world, as TS 38.300 has it", ie := ["Target gNB ID"] },
    knows 2 2 "gNB-CU1" 1 "MIAB F1 SETUP TRIGGERING" { what := "it is the leftmost bits of the NR Cell Identity in the NR CGI of each cell that the gNB serves", ie := ["Target gNB ID", "gNB ID"] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "MIAB F1 SETUP TRIGGERING", ies := [num "Transaction ID" 1, group "Target gNB ID" [raw "PLMN Identity" [1, 1, 1], word "gNB ID" "0000000000000000000000"]] },
    knows 4 4 "gNB-DU1" 2 "GNB-DU CONFIGURATION UPDATE" { what := "it identifies this tracking area, and no other", ie := ["Mobile IAB-MT User Location Information", "TAI"] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 2 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 1, group "Mobile IAB-MT User Location Information" [num "NR CGI" 7, group "TAI" [raw "PLMN Identity" [1, 1, 1], raw "5GS TAC" [1, 1, 1]]]] },
    knows 6 6 "gNB-CU1" 3 "PAGING" { what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI and LP-WUS that is based on the UE_ID, as TS 38.304 has them", ie := ["Further Extended UE Identity Index Value"] },
    knows 7 7 "gNB-CU1" 3 "PAGING" { what := "it is the 5G-S-TMSI modulo 1048576", ie := ["Further Extended UE Identity Index Value"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "Further Extended UE Identity Index Value" "00000000000000000000"] },
    knows 9 9 "gNB-CU1" 4 "ACCESS AND MOBILITY INDICATION" { what := "it is the one number of this UE association over the F1 interface within the gNB-CU or the gNB-DU", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 4 { name := "ACCESS AND MOBILITY INDICATION", ies := [num "Transaction ID" 1, group "MRO for LTM Information" [num "gNB-CU or gNB-DU UE F1AP ID" 1]] }]
def globalGnbIdIeSubject : Subject where
  title := "F1AP elements: Global gNB ID, TAI, Further Extended UE Identity Index Value, gNB-CU or cNB-DU UE F1AP ID"
  members := [⟨globalGnbIdIeComposition.watch⟩, ⟨globalGnbIdIeSaysWhatIsSo.watch⟩, ⟨taiIeComposition.watch⟩, ⟨taiIeSaysWhatIsSo.watch⟩, ⟨furtherExtendedUeIdentityIndexValueIeComposition.watch⟩, ⟨furtherExtendedUeIdentityIndexValueIeSaysWhatIsSo.watch⟩, ⟨gnbCuOrCnbDuUeF1apIdIeComposition.watch⟩, ⟨gnbCuOrCnbDuUeF1apIdIeSaysWhatIsSo.watch⟩]
  scenario := globalGnbIdIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
