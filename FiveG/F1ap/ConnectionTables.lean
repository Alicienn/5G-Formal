import FiveG.F1ap.Elements

/-! F1AP, duplication, SDT, SCG and other states of a UE: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.146 RLC Duplication Information -/

/-- The table of 9.3.1.146. -/
def rlcDuplicationInformationIeTable : List Row := [
  .list "RLC Duplication State List" .mandatory none "RLC Duplication State Items" none 1 3 [
    must_ "Duplication State" (.words ["Active", "Inactive"])],
  may_ "Primary Path Indication" (.words ["True", "False"])]

/-- The IEs of the messages that are this element. -/
def rlcDuplicationInformationIePlaces : ElementPlaces := { ends := [["RLC Duplication Information"]] }

/-- What the sender says by the element of 9.3.1.146. -/
def rlcDuplicationInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the DRB is configured with more than two RLC entities, and this is about their duplication" },
    { ie := ["RLC Duplication State List"], written := .any, fact := "each item is a secondary RLC entity, those of the MCG before those of the SCG, by rising logical channel ID; with multi-path relay, those of the direct path by rising logical channel ID, then that of the indirect path" },
    { ie := ["Primary Path Indication"], written := (.word "True"), fact := "the primary path is at the gNB-DU, for DC-based PDCP duplication or for multi-path relay" },
    { ie := ["Primary Path Indication"], written := (.word "False"), fact := "the primary path is at the gNB-DU, for DC-based PDCP duplication or for multi-path relay", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def rlcDuplicationInformationIeExample : ElementSent "RLC Duplication Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "RLC Duplication State List" [[word "Duplication State" "Active"]], word "Primary Path Indication" "True"]
  facts := [
    { what := "the DRB is configured with more than two RLC entities, and this is about their duplication" },
    { what := "each item is a secondary RLC entity, those of the MCG before those of the SCG, by rising logical channel ID; with multi-path relay, those of the direct path by rising logical channel ID, then that of the indirect path", ie := ["RLC Duplication State List"] },
    { what := "the primary path is at the gNB-DU, for DC-based PDCP duplication or for multi-path relay", ie := ["Primary Path Indication"] }]

/-! ## 9.3.1.207 F1-C Transfer Path -/

/-- The table of 9.3.1.207. The element is this row: the message writes it once, under its own name for it. -/
def f1CTransferPathIeTable : List Row := [
  must_ "F1-C Path NSA" (.words ["lte", "nr", "both"])]

/-- The IEs of the messages that are this element. -/
def f1CTransferPathIePlaces : ElementPlaces := { ends := [["F1-C Transfer Path"]], shape := .single "F1-C Path NSA" }

/-- What the sender says by the element of 9.3.1.207. -/
def f1CTransferPathIeMeanings : List MessageMeaning := [
    { ie := ["F1-C Path NSA"], written := .any, fact := "this is the path of the F1-C traffic" },
    { ie := ["F1-C Path NSA"], written := .any, fact := "this is the path of the F1-C traffic in EN-DC" }]

/-- An example of this element, with what the sender of the message knows. -/
def f1CTransferPathIeExample : ElementSent "F1-C Transfer Path" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "F1-C Path NSA" "lte"]
  facts := [
    { what := "this is the path of the F1-C traffic", ie := ["F1-C Path NSA"] },
    { what := "this is the path of the F1-C traffic in EN-DC", ie := ["F1-C Path NSA"] }]

/-! ## 9.3.1.233 SCG Activation Request -/

/-- The table of 9.3.1.233. The element is this row: the message writes it once, under its own name for it. -/
def scgActivationRequestIeTable : List Row := [
  must_ "SCG Activation Request" (.words ["activate SCG", "deactivate SCG"])]

/-- The IEs of the messages that are this element. -/
def scgActivationRequestIePlaces : ElementPlaces := { ends := [["SCG Activation Request"]], shape := .single "SCG Activation Request" }

/-- What the sender says by the element of 9.3.1.233. -/
def scgActivationRequestIeMeanings : List MessageMeaning := [
    { ie := ["SCG Activation Request"], written := (.word "activate SCG"), fact := "the SCG resources have to be activated" },
    { ie := ["SCG Activation Request"], written := (.word "deactivate SCG"), fact := "the SCG resources have to be deactivated" }]

/-- An example of this element, with what the sender of the message knows. -/
def scgActivationRequestIeExample : ElementSent "SCG Activation Request" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "SCG Activation Request" "activate SCG"]
  facts := [
    { what := "the SCG resources have to be activated", ie := ["SCG Activation Request"] }]

/-! ## 9.3.1.234 SCG Activation Status -/

/-- The table of 9.3.1.234. The element is this row: the message writes it once, under its own name for it. -/
def scgActivationStatusIeTable : List Row := [
  must_ "SCG Activation Status" (.words ["SCG activated", "SCG deactivated"])]

/-- The IEs of the messages that are this element. -/
def scgActivationStatusIePlaces : ElementPlaces := { ends := [["SCG Activation Status"]], shape := .single "SCG Activation Status" }

/-- What the sender says by the element of 9.3.1.234. -/
def scgActivationStatusIeMeanings : List MessageMeaning := [
    { ie := ["SCG Activation Status"], written := (.word "SCG activated"), fact := "the SCG resources are active" },
    { ie := ["SCG Activation Status"], written := (.word "SCG deactivated"), fact := "the SCG resources are deactivated" }]

/-- An example of this element, with what the sender of the message knows. -/
def scgActivationStatusIeExample : ElementSent "SCG Activation Status" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "SCG Activation Status" "SCG activated"]
  facts := [
    { what := "the SCG resources are active", ie := ["SCG Activation Status"] }]

/-! ## 9.3.1.260 QoE Metrics -/

/-- The table of 9.3.1.260. -/
def qoeMetricsIeTable : List Row := [
  may_ "Application Layer Buffer Level List" (.octets none),
  may_ "Playout Delay for Media Startup" (.octets none)]

/-- The IEs of the messages that are this element. -/
def qoeMetricsIePlaces : ElementPlaces := { ends := [["QoE Metrics"]] }

/-- What the sender says by the element of 9.3.1.260. -/
def qoeMetricsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the QoE measurement report that the RAN can see, for the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def qoeMetricsIeExample : ElementSent "QoE Metrics" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "Application Layer Buffer Level List" [1]]
  facts := [
    { what := "this is the QoE measurement report that the RAN can see, for the gNB-DU" }]

/-! ## 9.3.1.262 SDT Information -/

/-- The table of 9.3.1.262. -/
def sdtInformationIeTable : List Row := [
  must_ "SDT Indicator" (.words ["true"]),
  may_ "SDT Assistant Information" (.words ["single packet", "multiple packets"])]

/-- The IEs of the messages that are this element. -/
def sdtInformationIePlaces : ElementPlaces := { ends := [["SDT Information"]] }

/-- What the sender says by the element of 9.3.1.262. -/
def sdtInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "an SDT transaction takes place, and this is what the UE says to assist it" },
    { ie := ["SDT Assistant Information"], written := (.word "single packet"), fact := "no further SDT transmission is expected" },
    { ie := ["SDT Assistant Information"], written := (.word "multiple packets"), fact := "a further SDT transmission is expected" }]

/-- An example of this element, with what the sender of the message knows. -/
def sdtInformationIeExample : ElementSent "SDT Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "SDT Indicator" "true", word "SDT Assistant Information" "single packet"]
  facts := [
    { what := "an SDT transaction takes place, and this is what the UE says to assist it" },
    { what := "no further SDT transmission is expected", ie := ["SDT Assistant Information"] }]

/-! ## 9.3.1.277 SDT Bearer Configuration Info -/

/-- The table of 9.3.1.277. The element is this row: the message writes it once, under its own name for it. -/
def sdtBearerConfigurationInfoIeTable : List Row := [
  .list "SDT Bearer Config List" .mandatory none "SDT Bearer Config Item IEs" none 1 72 [
    .choice "SDT Bearer Type" .mandatory none [
      .group "SRB" .alternative none [
        must_ "SRB ID" (.elsewhere "38.473 9.3.1.7")],
      .group "DRB" .alternative none [
        must_ "DRB ID" (.elsewhere "38.473 9.3.1.8")]],
    must_ "SDT RLC Bearer Configuration" (.octets none)]]

/-- The IEs of the messages that are this element. -/
def sdtBearerConfigurationInfoIePlaces : ElementPlaces := { ends := [["SDT Bearer Configuration Info"]], shape := .listed "SDT Bearer Config List" }

/-- What these IEs of 9.3.1.277 have in them. -/
def sdtBearerConfigurationInfoIeContents : List Content := [
    { ie := ["SDT Bearer Config List", "SDT RLC Bearer Configuration"], held := (.holds ["RLC-BearerConfig"]) }]

/-- What the sender says by the element of 9.3.1.277. -/
def sdtBearerConfigurationInfoIeMeanings : List MessageMeaning := [
    { ie := ["SDT Bearer Config List"], written := .any, fact := "this is the configuration of the RLC bearer of each SDT bearer" }]

/-- An example of this element, with what the sender of the message knows. -/
def sdtBearerConfigurationInfoIeExample : ElementSent "SDT Bearer Configuration Info" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "SDT Bearer Config List" [[group "SRB" [num "SRB ID" 1], group "SDT RLC Bearer Configuration" [group "RLC-BearerConfig" []]]]]
  facts := [
    { what := "this is the configuration of the RLC bearer of each SDT bearer", ie := ["SDT Bearer Config List"] }]

/-! ## 9.3.1.283 Uplink TxDirectCurrentTwoCarrierList Information -/

/-- The table of 9.3.1.283. The element is this row: the message writes it once, under its own name for it. -/
def uplinkTxdirectcurrenttwocarrierlistInformationIeTable : List Row := [
  must_ "Uplink TxDirectCurrentTwoCarrierList Information" (.octets none)]

/-- The IEs of the messages that are this element. -/
def uplinkTxdirectcurrenttwocarrierlistInformationIePlaces : ElementPlaces := { ends := [["Uplink TxDirectCurrentTwoCarrierList Information"]], shape := .single "Uplink TxDirectCurrentTwoCarrierList Information" }

/-- What these IEs of 9.3.1.283 have in them. -/
def uplinkTxdirectcurrenttwocarrierlistInformationIeContents : List Content := [
    { ie := ["Uplink TxDirectCurrentTwoCarrierList Information"], held := (.holds ["UplinkTxDirectCurrentTwoCarrierList"]) }]

/-- What the sender says by the element of 9.3.1.283. -/
def uplinkTxdirectcurrenttwocarrierlistInformationIeMeanings : List MessageMeaning := [
    { ie := ["Uplink TxDirectCurrentTwoCarrierList Information"], written := .any, fact := "the UE configured this Uplink TxDirectCurrentTwoCarrierList information" }]

/-- An example of this element, with what the sender of the message knows. -/
def uplinkTxdirectcurrenttwocarrierlistInformationIeExample : ElementSent "Uplink TxDirectCurrentTwoCarrierList Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Uplink TxDirectCurrentTwoCarrierList Information" [group "UplinkTxDirectCurrentTwoCarrierList" []]]
  facts := [
    { what := "the UE configured this Uplink TxDirectCurrentTwoCarrierList information", ie := ["Uplink TxDirectCurrentTwoCarrierList Information"] }]

/-! ## 9.3.1.284 Uplink TxDirectCurrentMoreCarrierList Information -/

/-- The table of 9.3.1.284. The element is this row: the message writes it once, under its own name for it. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIeTable : List Row := [
  must_ "Uplink TxDirectCurrentMoreCarrierList Information" (.octets none)]

/-- The IEs of the messages that are this element. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIePlaces : ElementPlaces := { ends := [["Uplink TxDirectCurrentMoreCarrierList Information"]], shape := .single "Uplink TxDirectCurrentMoreCarrierList Information" }

/-- What these IEs of 9.3.1.284 have in them. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIeContents : List Content := [
    { ie := ["Uplink TxDirectCurrentMoreCarrierList Information"], held := (.holds ["UplinkTxDirectCurrentMoreCarrierList"]) }]

/-- What the sender says by the element of 9.3.1.284. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIeMeanings : List MessageMeaning := [
    { ie := ["Uplink TxDirectCurrentMoreCarrierList Information"], written := .any, fact := "the UE configured this Uplink TxDirectCurrentMoreCarrierList information" }]

/-- An example of this element, with what the sender of the message knows. -/
def uplinkTxdirectcurrentmorecarrierlistInformationIeExample : ElementSent "Uplink TxDirectCurrentMoreCarrierList Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Uplink TxDirectCurrentMoreCarrierList Information" [group "UplinkTxDirectCurrentMoreCarrierList" []]]
  facts := [
    { what := "the UE configured this Uplink TxDirectCurrentMoreCarrierList information", ie := ["Uplink TxDirectCurrentMoreCarrierList Information"] }]

/-! ## 9.3.1.288 Network Controlled Repeater Authorized -/

/-- The table of 9.3.1.288. The element is this row: the message writes it once, under its own name for it. -/
def networkControlledRepeaterAuthorizedIeTable : List Row := [
  must_ "Network Controlled Repeater Authorized" (.words ["authorized", "not authorized"])]

/-- The IEs of the messages that are this element. -/
def networkControlledRepeaterAuthorizedIePlaces : ElementPlaces := { ends := [["Network Controlled Repeater Authorized"]], shape := .single "Network Controlled Repeater Authorized" }

/-- What the sender says by the element of 9.3.1.288. -/
def networkControlledRepeaterAuthorizedIeMeanings : List MessageMeaning := [
    { ie := ["Network Controlled Repeater Authorized"], written := (.word "authorized"), fact := "the Network Controlled Repeater is authorised" },
    { ie := ["Network Controlled Repeater Authorized"], written := (.word "not authorized"), fact := "the Network Controlled Repeater is authorised", so := false }]

/-- An example of this element, with what the sender of the message knows. -/
def networkControlledRepeaterAuthorizedIeExample : ElementSent "Network Controlled Repeater Authorized" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Network Controlled Repeater Authorized" "authorized"]
  facts := [
    { what := "the Network Controlled Repeater is authorised", ie := ["Network Controlled Repeater Authorized"] }]

/-! ## 9.3.1.289 MT-SDT Information -/

/-- The table of 9.3.1.289. The element is this row: the message writes it once, under its own name for it. -/
def mtSdtInformationIeTable : List Row := [
  must_ "MT-SDT Indicator" (.words ["true"])]

/-- The IEs of the messages that are this element. -/
def mtSdtInformationIePlaces : ElementPlaces := { ends := [["MT-SDT Information"]], shape := .single "MT-SDT Indicator" }

/-- What the sender says by the element of 9.3.1.289. -/
def mtSdtInformationIeMeanings : List MessageMeaning := [
    { ie := ["MT-SDT Indicator"], written := .any, fact := "it is about MT-SDT" }]

/-- An example of this element, with what the sender of the message knows. -/
def mtSdtInformationIeExample : ElementSent "MT-SDT Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "MT-SDT Indicator" "true"]
  facts := [
    { what := "it is about MT-SDT", ie := ["MT-SDT Indicator"] }]

/-! ## 9.3.1.327 DL LBT Failure Information -/

/-- The table of 9.3.1.327. -/
def dlLbtFailureInformationIeTable : List Row := [
  must_ "UE Assistant Identifier" (.elsewhere "38.473 9.3.1.4"),
  may_ "Number of DL LBT Failures" (.integer [(1, 1000)])]

/-- The IEs of the messages that are this element. -/
def dlLbtFailureInformationIePlaces : ElementPlaces := { ends := [["DL LBT Failure Information"]] }

/-- What the sender says by the element of 9.3.1.327. -/
def dlLbtFailureInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the DL LBT failures at the target gNB-DU" },
    { ie := ["Number of DL LBT Failures"], written := .any, fact := "this many DL LBT failures occurred at the target gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def dlLbtFailureInformationIeExample : ElementSent "DL LBT Failure Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "UE Assistant Identifier" 1, num "Number of DL LBT Failures" 1]
  facts := [
    { what := "it is about the DL LBT failures at the target gNB-DU" },
    { what := "this many DL LBT failures occurred at the target gNB-DU", ie := ["Number of DL LBT Failures"] }]

/-! ## 9.3.1.344 Non-Integer DRX Cycle -/

/-- The table of 9.3.1.344. -/
def nonIntegerDrxCycleIeTable : List Row := [
  must_ "Long Non-Integer DRX Cycle Length" (.words ["ms1001over240", "ms25over6", "ms25over3", "ms1001over120", "ms100over9", "ms25over2", "ms40over3", "ms125over9", "ms50over3", "ms1001over60", "ms125over6", "ms200over9", "ms250over9", "ms100over3", "ms1001over30", "ms75over2", "ms125over3", "ms1001over24", "ms200over3", "ms1001over15", "ms250over3", "ms1001over12", "ms400over3"]),
  may_ "Short Non-Integer DRX Cycle Length" (.words ["ms1001over240", "ms25over6", "ms25over3", "ms1001over120", "ms100over9", "ms25over2", "ms40over3", "ms125over9", "ms50over3", "ms1001over60", "ms125over6", "ms200over9", "ms100over3", "ms1001over30", "ms125over3", "ms1001over24", "ms200over3"]),
  may_ "Short DRX Cycle Timer" (.integer [(1, 16)])]

/-- The IEs of the messages that are this element. -/
def nonIntegerDrxCycleIePlaces : ElementPlaces := { ends := [["Non-Integer DRX Cycle"]] }

/-- What the sender says by the element of 9.3.1.344. -/
def nonIntegerDrxCycleIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the non-integer DRX cycle that is wished for" },
    { ie := ["Long Non-Integer DRX Cycle Length"], written := .any, fact := "it is the drx-NonIntegerLongCycle of TS 38.331: the length in the drx-NonIntegerLongCycleStartOffset of the DRX-Config" },
    { ie := ["Short Non-Integer DRX Cycle Length"], written := .any, fact := "it has the value of drx-NonIntegerShortCycle in DRX-Config of TS 38.331" },
    { ie := ["Short DRX Cycle Timer"], written := .any, fact := "it has the value of drx-ShortCycleTimer in DRX-Config of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def nonIntegerDrxCycleIeExample : ElementSent "Non-Integer DRX Cycle" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Long Non-Integer DRX Cycle Length" "ms1001over240", word "Short Non-Integer DRX Cycle Length" "ms1001over240"]
  facts := [
    { what := "this is the non-integer DRX cycle that is wished for" },
    { what := "it is the drx-NonIntegerLongCycle of TS 38.331: the length in the drx-NonIntegerLongCycleStartOffset of the DRX-Config", ie := ["Long Non-Integer DRX Cycle Length"] },
    { what := "it has the value of drx-NonIntegerShortCycle in DRX-Config of TS 38.331", ie := ["Short Non-Integer DRX Cycle Length"] }]

end FiveG.F1ap
