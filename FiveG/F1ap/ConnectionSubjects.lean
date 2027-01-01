import FiveG.F1ap.Connection

/-! F1AP, duplication, SDT, SCG and other states of a UE: the rules of these information elements, a few elements together, each subject with a course where all its rules are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- A message for each element, or several. -/
def rlcDuplicationInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the DRB is configured with more than two RLC entities, and this is about their duplication", ie := ["DRB to Be Setup List", "RLC Duplication Information"], place := [1] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "each item is a secondary RLC entity, those of the MCG before those of the SCG, by rising logical channel ID; with multi-path relay, those of the direct path by rising logical channel ID, then that of the indirect path", ie := ["DRB to Be Setup List", "RLC Duplication Information", "RLC Duplication State List"], place := [1] },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the primary path is at the gNB-DU, for DC-based PDCP duplication or for multi-path relay", ie := ["DRB to Be Setup List", "RLC Duplication Information", "Primary Path Indication"], place := [1] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "DRB to Be Setup List" [[num "DRB ID" 1, num "E-UTRAN QoS" 7, list "UL UP TNL Information to be setup List" [[num "UL UP TNL Information" 7]], word "RLC Mode" "RLC-AM", group "RLC Duplication Information" [list "RLC Duplication State List" [[word "Duplication State" "Active"]], word "Primary Path Indication" "True"]]]] },
    knows 5 5 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the path of the F1-C traffic", ie := ["F1-C Transfer Path"] },
    knows 6 6 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the path of the F1-C traffic in EN-DC", ie := ["F1-C Transfer Path"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "F1-C Transfer Path" "lte"] },
    knows 8 8 "gNB-CU1" 3 "UE CONTEXT MODIFICATION REQUEST" { what := "the SCG resources have to be activated", ie := ["SCG Activation Request"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 3 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "SCG Activation Request" "activate SCG"] },
    knows 10 10 "gNB-DU1" 4 "UE CONTEXT MODIFICATION RESPONSE" { what := "the SCG resources are active", ie := ["SCG Activation Status"] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 4 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "SCG Activation Status" "SCG activated"] }]
def rlcDuplicationInformationIeSubject : Subject where
  title := "F1AP elements: RLC Duplication Information, F1-C Transfer Path, SCG Activation Request, SCG Activation Status"
  members := [⟨rlcDuplicationInformationIeComposition.watch⟩, ⟨rlcDuplicationInformationIeSaysWhatIsSo.watch⟩, ⟨f1CTransferPathIeComposition.watch⟩, ⟨f1CTransferPathIeSaysWhatIsSo.watch⟩, ⟨scgActivationRequestIeComposition.watch⟩, ⟨scgActivationRequestIeSaysWhatIsSo.watch⟩, ⟨scgActivationStatusIeComposition.watch⟩, ⟨scgActivationStatusIeSaysWhatIsSo.watch⟩]
  scenario := rlcDuplicationInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def qoeMetricsIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "QOE INFORMATION TRANSFER" { what := "this is the QoE measurement report that the RAN can see, for the gNB-DU", ie := ["QoE Information List", "QoE Metrics"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "QOE INFORMATION TRANSFER", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "QoE Information List" [[group "QoE Metrics" [raw "Application Layer Buffer Level List" [1]]]]] },
    knows 3 3 "gNB-DU1" 2 "INITIAL UL RRC MESSAGE TRANSFER" { what := "an SDT transaction takes place, and this is what the UE says to assist it", ie := ["SDT Information"] },
    knows 4 4 "gNB-DU1" 2 "INITIAL UL RRC MESSAGE TRANSFER" { what := "no further SDT transmission is expected", ie := ["SDT Information", "SDT Assistant Information"] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 2 { name := "INITIAL UL RRC MESSAGE TRANSFER", ies := [num "gNB-DU UE F1AP ID" 1, num "NR CGI" 7, num "C-RNTI" 1, raw "RRC-Container" [1], num "Transaction ID" 1, group "SDT Information" [word "SDT Indicator" "true", word "SDT Assistant Information" "single packet"]] },
    knows 6 6 "gNB-DU1" 3 "UE CONTEXT MODIFICATION RESPONSE" { what := "this is the configuration of the RLC bearer of each SDT bearer", ie := ["SDT Bearer Configuration Info"] },
    sends 7 7 "gNB-DU1" "gNB-CU1" 3 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "SDT Bearer Configuration Info" [[group "SRB" [num "SRB ID" 1], group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]]] },
    knows 8 8 "gNB-CU1" 4 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE configured this Uplink TxDirectCurrentTwoCarrierList information", ie := ["Uplink TxDirectCurrentTwoCarrierList Information"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 4 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Uplink TxDirectCurrentTwoCarrierList Information" [group "UplinkTxDirectCurrentTwoCarrierList" []]] }]
def qoeMetricsIeSubject : Subject where
  title := "F1AP elements: QoE Metrics, SDT Information, SDT Bearer Configuration Info, Uplink TxDirectCurrentTwoCarrierList Information"
  members := [⟨qoeMetricsIeComposition.watch⟩, ⟨qoeMetricsIeSaysWhatIsSo.watch⟩, ⟨sdtInformationIeComposition.watch⟩, ⟨sdtInformationIeSaysWhatIsSo.watch⟩, ⟨sdtBearerConfigurationInfoIeComposition.watch⟩, ⟨sdtBearerConfigurationInfoIeContentAsSaid.watch⟩, ⟨sdtBearerConfigurationInfoIeSaysWhatIsSo.watch⟩, ⟨uplinkTxdirectcurrenttwocarrierlistInformationIeComposition.watch⟩, ⟨uplinkTxdirectcurrenttwocarrierlistInformationIeContentAsSaid.watch⟩, ⟨uplinkTxdirectcurrenttwocarrierlistInformationIeSaysWhatIsSo.watch⟩]
  scenario := qoeMetricsIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "the UE configured this Uplink TxDirectCurrentMoreCarrierList information", ie := ["Uplink TxDirectCurrentMoreCarrierList Information"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Uplink TxDirectCurrentMoreCarrierList Information" [group "UplinkTxDirectCurrentMoreCarrierList" []]] },
    knows 3 3 "gNB-CU1" 2 "UE CONTEXT MODIFICATION REQUEST" { what := "the Network Controlled Repeater is authorised", ie := ["Network Controlled Repeater Authorized"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 2 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, word "Network Controlled Repeater Authorized" "authorized"] },
    knows 5 5 "gNB-CU1" 3 "PAGING" { what := "it is about MT-SDT", ie := ["MT-SDT Information"] },
    sends 6 6 "gNB-CU1" "gNB-DU1" 3 { name := "PAGING", ies := [num "UE Identity Index value" 7, word "RAN UE Paging identity" "0000000000000000000000000000000000000000", list "Paging Cell List" [[num "NR CGI" 7]], word "MT-SDT Information" "true"] },
    knows 7 7 "gNB-DU1" 4 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "it is about the DL LBT failures at the target gNB-DU", ie := ["DL LBT Failure Information List", "DL LBT Failure Information"], place := [1] },
    knows 8 8 "gNB-DU1" 4 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this many DL LBT failures occurred at the target gNB-DU", ie := ["DL LBT Failure Information List", "DL LBT Failure Information", "Number of DL LBT Failures"], place := [1] },
    sends 9 9 "gNB-DU1" "gNB-CU1" 4 { name := "DU-CU ACCESS AND MOBILITY INDICATION", ies := [num "Transaction ID" 1, list "DL LBT Failure Information List" [[group "DL LBT Failure Information" [num "UE Assistant Identifier" 1, num "Number of DL LBT Failures" 1]]]] }]
def uplinkTxdirectcurrentmorecarrierlistInformationIeSubject : Subject where
  title := "F1AP elements: Uplink TxDirectCurrentMoreCarrierList Information, Network Controlled Repeater Authorized, MT-SDT Information, DL LBT Failure Information"
  members := [⟨uplinkTxdirectcurrentmorecarrierlistInformationIeComposition.watch⟩, ⟨uplinkTxdirectcurrentmorecarrierlistInformationIeContentAsSaid.watch⟩, ⟨uplinkTxdirectcurrentmorecarrierlistInformationIeSaysWhatIsSo.watch⟩, ⟨networkControlledRepeaterAuthorizedIeComposition.watch⟩, ⟨networkControlledRepeaterAuthorizedIeSaysWhatIsSo.watch⟩, ⟨mtSdtInformationIeComposition.watch⟩, ⟨mtSdtInformationIeSaysWhatIsSo.watch⟩, ⟨dlLbtFailureInformationIeComposition.watch⟩, ⟨dlLbtFailureInformationIeSaysWhatIsSo.watch⟩]
  scenario := uplinkTxdirectcurrentmorecarrierlistInformationIeCourse
  together := Or.inr (by decide +kernel)

/-- A message for each element, or several. -/
def nonIntegerDrxCycleIeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "this is the non-integer DRX cycle that is wished for", ie := ["Non-Integer DRX Cycle"] },
    knows 2 2 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it is the drx-NonIntegerLongCycle of TS 38.331: the length in the drx-NonIntegerLongCycleStartOffset of the DRX-Config", ie := ["Non-Integer DRX Cycle", "Long Non-Integer DRX Cycle Length"] },
    knows 3 3 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "it has the value of drx-NonIntegerShortCycle in DRX-Config of TS 38.331", ie := ["Non-Integer DRX Cycle", "Short Non-Integer DRX Cycle Length"] },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Non-Integer DRX Cycle" [word "Long Non-Integer DRX Cycle Length" "ms1001over240", word "Short Non-Integer DRX Cycle Length" "ms1001over240"]] }]
def nonIntegerDrxCycleIeSubject : Subject where
  title := "F1AP elements: Non-Integer DRX Cycle"
  members := [⟨nonIntegerDrxCycleIeComposition.watch⟩, ⟨nonIntegerDrxCycleIeSaysWhatIsSo.watch⟩]
  scenario := nonIntegerDrxCycleIeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
