import FiveG.F1ap.Elements

/-! F1AP, identities of UEs, nodes, cells and bearers, causes: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.2 Cause -/

/-- The table of 9.3.1.2. -/
def causeIeTable : List Row := [
  .choice "Cause Group" .mandatory none [
    .group "Radio Network Layer" .alternative none [
      must_ "Radio Network Layer Cause" (.words ["Unspecified", "RL failure-RLC", "Unknown or already allocated gNB-CU UE F1AP ID", "Unknown or already allocated gNB-DU UE F1AP ID", "Unknown or inconsistent pair of UE F1AP ID", "Interaction with other procedure", "Not supported QCI Value", "Action Desirable for Radio Reasons", "No Radio Resources Available", "Procedure cancelled", "Normal Release", "Cell not available", "RL failure-others", "UE rejection", "Resources not available for the slice(s)", "AMF initiated abnormal release", "Release due to Pre-Emption", "PLMN not served by the gNB-CU", "Multiple DRB ID Instances", "Unknown DRB ID", "Multiple BH RLC CH ID Instances", "Unknown BH RLC CH ID", "CHO-CPC resources to be changed", "NPN not supported", "NPN access denied", "gNB-CU Cell Capacity Exceeded", "Report Characteristics Empty", "Existing Measurement ID", "Measurement Temporarily not Available", "Measurement not Supported For The Object", "Unknown BAP address", "Unknown BAP routing ID", "Insufficient UE Capabilities", "SCG activation deactivation failure", "SCG deactivation failure due to data transmission", "Requested Item not Supported on Time", "Unknown or already allocated gNB-CU MBS F1AP ID", "Unknown or already allocated gNB-DU MBS F1AP ID", "Unknown or inconsistent pair of MBS F1AP ID", "Unknown or inconsistent MRB ID", "TAT-SDT expiry", "LTM command triggered", "SSB not Available"])],
    .group "Transport Layer" .alternative none [
      must_ "Transport Layer Cause" (.words ["Unspecified", "Transport Resource Unavailable", "Unknown TNL address for IAB", "Unknown UP TNL information for IAB"])],
    .group "Protocol" .alternative none [
      must_ "Protocol Cause" (.words ["Transfer Syntax Error", "Abstract Syntax Error (Reject)", "Abstract Syntax Error (Ignore and Notify)", "Message not Compatible with Receiver State", "Semantic Error", "Abstract Syntax Error (Falsely Constructed Message)", "Unspecified"])],
    .group "Misc" .alternative none [
      must_ "Miscellaneous Cause" (.words ["Control Processing Overload", "Not enough User Plane Processing Resources", "Hardware Failure", "O&M Intervention", "Unspecified"])]]]

/-- The IEs of the messages that are this element. -/
def causeIePlaces : ElementPlaces := { ends := [["Cause"], ["cause"]] }

/-- What these IEs of 9.3.1.2 have in them. -/
def causeIeContents : List Content := [
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], held := (.noneOf [.word "Multiple BH RLC CH ID Instances", .word "Unknown BH RLC CH ID", .word "Unknown BAP address", .word "Unknown BAP routing ID"]), when := (.not (.fact "the error is about IAB")) },
    { ie := ["Transport Layer", "Transport Layer Cause"], held := (.noneOf [.word "Unknown TNL address for IAB", .word "Unknown UP TNL information for IAB"]), when := (.not (.fact "the error is about IAB")) }]

/-- What the sender says by the element of 9.3.1.2. -/
def causeIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is why the event happened" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unspecified"), fact := "no other value fits, and the cause is one of the Radio Network Layer" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "RL failure-RLC"), fact := "a radio link failure caused it: the RLC reached its greatest number of ARQ retransmissions" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or already allocated gNB-CU UE F1AP ID"), fact := "the action failed: this gNB-CU UE F1AP ID is not known or, in a first message that the gNB-DU received, belongs to a context already" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or already allocated gNB-DU UE F1AP ID"), fact := "the action failed: this gNB-DU UE F1AP ID is not known or, in a first message that the gNB-CU received, belongs to a context already" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or inconsistent pair of UE F1AP ID"), fact := "the action failed: neither UE F1AP ID is known, or the two do not lead to one UE context" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Interaction with other procedure"), fact := "another procedure that is going on caused it" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Not supported QCI Value"), fact := "the action failed: the QCI that was asked for is not supported" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Action Desirable for Radio Reasons"), fact := "the action is asked for because of the radio" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "No Radio Resources Available"), fact := "the cells of the node that was asked lack radio resources" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Procedure cancelled"), fact := "the sender cancelled the procedure for something more urgent" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Normal Release"), fact := "the UE is released normally, and nothing went wrong" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Cell not available"), fact := "the action failed: the node that was asked has no cell available" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "RL failure-others"), fact := "a radio link failure caused it, another one than too many ARQ retransmissions" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "UE rejection"), fact := "the gNB-CU turned down the access request of the UE" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Resources not available for the slice(s)"), fact := "the slices lack the resources that were asked for" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "AMF initiated abnormal release"), fact := "an error in the AMF or in the NAS layer led to the release" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Release due to Pre-Emption"), fact := "the release comes from a pre-emption" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "PLMN not served by the gNB-CU"), fact := "the gNB-CU does not serve the PLMN that the UE indicated" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Multiple DRB ID Instances"), fact := "the action failed: the same DRB was given more than once" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown DRB ID"), fact := "the action failed: the DRB ID is not known" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Multiple BH RLC CH ID Instances"), fact := "the action failed: the same BH RLC CH ID was given more than once" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown BH RLC CH ID"), fact := "the action failed: the BH RLC CH ID is not known" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "CHO-CPC resources to be changed"), fact := "the gNB-DU needs the gNB-CU to replace the configuration of the candidate target cell indicated" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "NPN not supported"), fact := "the action fails: the node does not support the SNPN indicated" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "NPN access denied"), fact := "an access request of a UE for an NPN was turned down" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "gNB-CU Cell Capacity Exceeded"), fact := "more cells were to be added than the gNB-CU can hold" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Report Characteristics Empty"), fact := "the action failed: the report characteristics name no measurement object" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Existing Measurement ID"), fact := "the action failed: this measurement ID is in use already" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Measurement Temporarily not Available"), fact := "the gNB-DU cannot give the measurement object for the time being" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Measurement not Supported For The Object"), fact := "at least one of the objects does not support the measurement" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown BAP address"), fact := "the action failed: the BAP address is not known" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown BAP routing ID"), fact := "the action failed: the BAP routing ID is not known" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Insufficient UE Capabilities"), fact := "the setup cannot go on: the UE is not capable enough" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "SCG activation deactivation failure"), fact := "the action failed: the request to activate or to deactivate the SCG was turned down" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "SCG deactivation failure due to data transmission"), fact := "the SCG was not deactivated because data is being sent or is arriving" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Requested Item not Supported on Time"), fact := "the gNB-DU cannot give the measurement results in time" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or already allocated gNB-CU MBS F1AP ID"), fact := "the action failed: this gNB-CU MBS F1AP ID is not known or, in a first message that the gNB-CU received, belongs to a context already" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or already allocated gNB-DU MBS F1AP ID"), fact := "the action failed: this gNB-DU MBS F1AP ID is not known or, in a first message that the gNB-DU received, belongs to a context already" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or inconsistent pair of MBS F1AP ID"), fact := "the action failed: neither MBS F1AP ID is known, or the two do not lead to one MBS context" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Unknown or inconsistent MRB ID"), fact := "the action failed: the MRB ID is not known or does not fit" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "TAT-SDT expiry"), fact := "the gNB-DU asks to release the UE context because the Timing Alignment timer for CG-SDT ran out" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "LTM command triggered"), fact := "the action failed: the LTM command has been triggered" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "SSB not Available"), fact := "the action failed: the node that was asked has no SSB available" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Not supported QCI Value"), fact := "the capability that it takes is missing" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "NPN not supported"), fact := "the capability that it takes is missing" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Measurement not Supported For The Object"), fact := "the capability that it takes is missing" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Cell not available"), fact := "the capability is there, but not enough resources for the action" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Resources not available for the slice(s)"), fact := "the capability is there, but not enough resources for the action" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "Measurement Temporarily not Available"), fact := "the capability is there, but not enough resources for the action" },
    { ie := ["Radio Network Layer", "Radio Network Layer Cause"], written := (.word "SSB not Available"), fact := "the capability is there, but not enough resources for the action" },
    { ie := ["Transport Layer", "Transport Layer Cause"], written := (.word "Unspecified"), fact := "no other value fits, and the cause is one of the Transport Network Layer" },
    { ie := ["Transport Layer", "Transport Layer Cause"], written := (.word "Transport Resource Unavailable"), fact := "the transport resources that it takes are not available" },
    { ie := ["Transport Layer", "Transport Layer Cause"], written := (.word "Unknown TNL address for IAB"), fact := "the action failed: the TNL address is not known" },
    { ie := ["Transport Layer", "Transport Layer Cause"], written := (.word "Unknown UP TNL information for IAB"), fact := "the action failed: the UP TNL information is not known" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Transfer Syntax Error"), fact := "the message that was received had a transfer syntax error" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Abstract Syntax Error (Reject)"), fact := "the message that was received had an abstract syntax error whose criticality was reject" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Abstract Syntax Error (Ignore and Notify)"), fact := "the message that was received had an abstract syntax error whose criticality was ignore and notify" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Message not Compatible with Receiver State"), fact := "the message that was received did not fit the state of the receiver" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Semantic Error"), fact := "the message that was received had a semantic error" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Abstract Syntax Error (Falsely Constructed Message)"), fact := "the message that was received had IEs or groups of IEs in a wrong order or too often" },
    { ie := ["Protocol", "Protocol Cause"], written := (.word "Unspecified"), fact := "no other value fits, and the cause is one of the protocol" },
    { ie := ["Misc", "Miscellaneous Cause"], written := (.word "Control Processing Overload"), fact := "the control processing is overloaded" },
    { ie := ["Misc", "Miscellaneous Cause"], written := (.word "Not enough User Plane Processing Resources"), fact := "the resources for user plane processing do not suffice" },
    { ie := ["Misc", "Miscellaneous Cause"], written := (.word "Hardware Failure"), fact := "the action has to do with a hardware failure" },
    { ie := ["Misc", "Miscellaneous Cause"], written := (.word "O&M Intervention"), fact := "O&M intervened" },
    { ie := ["Misc", "Miscellaneous Cause"], written := (.word "Unspecified"), fact := "no other value fits, and the cause is not one of the radio network layer, of the transport network layer or of the protocol" }]

/-- An example of this element, with what the sender of the message knows. -/
def causeIeExample : ElementSent "Cause" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Radio Network Layer" [word "Radio Network Layer Cause" "Unspecified"]]
  facts := [
    { what := "the error is about IAB", yes := false },
    { what := "this is why the event happened" },
    { what := "no other value fits, and the cause is one of the Radio Network Layer", ie := ["Radio Network Layer", "Radio Network Layer Cause"] }]

/-! ## 9.3.1.3 Criticality Diagnostics -/

/-- The table of 9.3.1.3. -/
def criticalityDiagnosticsIeTable : List Row := [
  may_ "Procedure Code" (.integer [(0, 255)]),
  may_ "Triggering Message" (.words ["initiating message", "successful outcome", "unsuccessful outcome"]),
  may_ "Procedure Criticality" (.words ["reject", "ignore", "notify"]),
  may_ "Transaction ID" (.elsewhere "38.473 9.3.1.23"),
  .list "Information Element Criticality Diagnostics" .optional none "" none 1 256 [
    must_ "IE Criticality" (.words ["reject", "ignore", "notify"]),
    must_ "IE ID" (.integer [(0, 65535)]),
    must_ "Type of Error" (.words ["not understood", "missing"])]]

/-- The IEs of the messages that are this element. -/
def criticalityDiagnosticsIePlaces : ElementPlaces := { ends := [["Criticality Diagnostics"]], looksAround := true }

/-- When these IEs of 9.3.1.3 are there. -/
def criticalityDiagnosticsIeConditions : List PresenceCondition := [
    { ie := ["Procedure Code"], when := (.top (.is "the message" ["ERROR INDICATION"])), whenever := false },
    { ie := ["Triggering Message"], when := (.top (.is "the message" ["ERROR INDICATION"])), whenever := false }]

/-- What these IEs of 9.3.1.3 have in them. -/
def criticalityDiagnosticsIeContents : List Content := [
    { ie := ["Information Element Criticality Diagnostics", "IE Criticality"], held := (.noneOf [.word "ignore"]) }]

/-- What the sender says by the element of 9.3.1.3. -/
def criticalityDiagnosticsIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "parts of a message that the sender received were missing or not understood, or the message had logical errors" },
    { ie := ["Procedure Criticality"], written := .any, fact := "this is the criticality of the procedure of the message that set it off" },
    { ie := ["Information Element Criticality Diagnostics", "IE Criticality"], written := .any, fact := "this is the criticality of the IE that set it off" },
    { ie := ["Information Element Criticality Diagnostics", "IE ID"], written := .any, fact := "this is the IE ID of the IE that was missing or not understood" },
    { ie := ["Information Element Criticality Diagnostics"], written := .any, fact := "these are IEs of the message received that were missing or not understood" }]

/-- An example of this element, with what the sender of the message knows. -/
def criticalityDiagnosticsIeExample : ElementSent "Criticality Diagnostics" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "Procedure Code" 1, word "Triggering Message" "initiating message", word "Procedure Criticality" "reject", list "Information Element Criticality Diagnostics" [[word "IE Criticality" "reject", num "IE ID" 1, word "Type of Error" "not understood"]], word "the message" "ERROR INDICATION", group "around it" [num "Transaction ID" 1]]
  facts := [
    { what := "parts of a message that the sender received were missing or not understood, or the message had logical errors" },
    { what := "this is the criticality of the procedure of the message that set it off", ie := ["Procedure Criticality"] },
    { what := "this is the criticality of the IE that set it off", ie := ["Information Element Criticality Diagnostics", "IE Criticality"], place := [1] }]

/-! ## 9.3.1.4 gNB-CU UE F1AP ID -/

/-- The table of 9.3.1.4. The element is this row: the message writes it once, under its own name for it. -/
def gnbCuUeF1apIdIeTable : List Row := [
  must_ "gNB-CU UE F1AP ID" (.integer [(0, 4294967295)])]

/-- The IEs of the messages that are this element. -/
def gnbCuUeF1apIdIePlaces : ElementPlaces := { ends := [["gNB-CU UE F1AP ID"], ["New gNB-CU UE F1AP ID"], ["DL LBT Failure Information", "UE Assistant Identifier"]], shape := .single "gNB-CU UE F1AP ID" }

/-- What the sender says by the element of 9.3.1.4. -/
def gnbCuUeF1apIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-CU UE F1AP ID"], written := .any, fact := "it is the one number of this UE association on the F1 interface within the gNB-CU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbCuUeF1apIdIeExample : ElementSent "gNB-CU UE F1AP ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 1]
  facts := [
    { what := "it is the one number of this UE association on the F1 interface within the gNB-CU", ie := ["gNB-CU UE F1AP ID"] }]

/-! ## 9.3.1.5 gNB-DU UE F1AP ID -/

/-- The table of 9.3.1.5. The element is this row: the message writes it once, under its own name for it. -/
def gnbDuUeF1apIdIeTable : List Row := [
  must_ "gNB-DU UE F1AP ID" (.integer [(0, 4294967295)])]

/-- The IEs of the messages that are this element. -/
def gnbDuUeF1apIdIePlaces : ElementPlaces := { ends := [["gNB-DU UE F1AP ID"], ["Target gNB-DU UE F1AP ID"], ["N3C Indirect Path Addition", "Target Relay UE ID"], ["old gNB-DU UE F1AP ID"], ["gNB-DU UE F1AP ID of Relay UE"], ["New gNB-DU UE F1AP ID"], ["Confirmed UE ID"], ["RA Report List", "UE Assistant Identifier"], ["RLF Report Information List", "UE Assistant Identifier"]], shape := .single "gNB-DU UE F1AP ID" }

/-- What the sender says by the element of 9.3.1.5. -/
def gnbDuUeF1apIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-DU UE F1AP ID"], written := .any, fact := "it is the one number of this UE association on the F1 interface within the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbDuUeF1apIdIeExample : ElementSent "gNB-DU UE F1AP ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-DU UE F1AP ID" 1]
  facts := [
    { what := "it is the one number of this UE association on the F1 interface within the gNB-DU", ie := ["gNB-DU UE F1AP ID"] }]

/-! ## 9.3.1.7 SRB ID -/

/-- The table of 9.3.1.7. The element is this row: the message writes it once, under its own name for it. -/
def srbIdIeTable : List Row := [
  must_ "SRB ID" (.integer [(0, 6)])]

/-- The IEs of the messages that are this element. -/
def srbIdIePlaces : ElementPlaces := { ends := [["SRB ID"]], shape := .single "SRB ID" }

/-- What the sender says by the element of 9.3.1.7. -/
def srbIdIeMeanings : List MessageMeaning := [
    { ie := ["SRB ID"], written := .any, fact := "it is the one number of this SRB of the UE" },
    { ie := ["SRB ID"], written := .any, fact := "the number is that of the SRB in TS 38.331: 0 for SRB0, 1 for SRB1, and so on" }]

/-- An example of this element, with what the sender of the message knows. -/
def srbIdIeExample : ElementSent "SRB ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "SRB ID" 1]
  facts := [
    { what := "it is the one number of this SRB of the UE", ie := ["SRB ID"] },
    { what := "the number is that of the SRB in TS 38.331: 0 for SRB0, 1 for SRB1, and so on", ie := ["SRB ID"] }]

/-! ## 9.3.1.8 DRB ID -/

/-- The table of 9.3.1.8. The element is this row: the message writes it once, under its own name for it. -/
def drbIdIeTable : List Row := [
  must_ "DRB ID" (.integer [(1, 32)])]

/-- The IEs of the messages that are this element. -/
def drbIdIePlaces : ElementPlaces := { ends := [["DRB ID"]], shape := .single "DRB ID" }

/-- What the sender says by the element of 9.3.1.8. -/
def drbIdIeMeanings : List MessageMeaning := [
    { ie := ["DRB ID"], written := .any, fact := "it is the one number of this DRB of the UE" },
    { ie := ["DRB ID"], written := .any, fact := "it has the value of DRB-Identity of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def drbIdIeExample : ElementSent "DRB ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "DRB ID" 1]
  facts := [
    { what := "it is the one number of this DRB of the UE", ie := ["DRB ID"] },
    { what := "it has the value of DRB-Identity of TS 38.331", ie := ["DRB ID"] }]

/-! ## 9.3.1.9 gNB-DU ID -/

/-- The table of 9.3.1.9. The element is this row: the message writes it once, under its own name for it. -/
def gnbDuIdIeTable : List Row := [
  must_ "gNB-DU ID" (.integer [(0, 68719476735)])]

/-- The IEs of the messages that are this element. -/
def gnbDuIdIePlaces : ElementPlaces := { ends := [["gNB-DU ID"], ["Source gNB-DU ID"], ["LTM gNB-DU ID"]], shape := .single "gNB-DU ID" }

/-- What the sender says by the element of 9.3.1.9. -/
def gnbDuIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-DU ID"], written := .any, fact := "it is the one number of this gNB-DU, at least within a gNB-CU" },
    { ie := ["gNB-DU ID"], written := .any, fact := "it is configured on its own, without a link to the cell identifiers" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbDuIdIeExample : ElementSent "gNB-DU ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-DU ID" 1]
  facts := [
    { what := "it is the one number of this gNB-DU, at least within a gNB-CU", ie := ["gNB-DU ID"] },
    { what := "it is configured on its own, without a link to the cell identifiers", ie := ["gNB-DU ID"] }]

/-! ## 9.3.1.12 NR CGI -/

/-- The table of 9.3.1.12. -/
def nrCgiIeTable : List Row := [
  must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
  must_ "NR Cell Identity" (.bits 36 36)]

/-- The IEs of the messages that are this element. -/
def nrCgiIePlaces : ElementPlaces := { ends := [["NR CGI"], ["Old NCGI"], ["New NCGI"], ["Old NR CGI"], ["Cell ID"], ["Candidate Cell ID"], ["SpCell ID"], ["Candidate SpCell ID"], ["SCell ID"], ["LTM Cell ID"], ["Requested Target Cell ID"], ["Potential SpCell ID"], ["Target Cell ID"], ["PSCell ID"], ["Serving Cell ID"], ["Aggressor Cell ID"], ["NR CGI for Target Logical gNB-DU"], ["NR CGI for Source Logical gNB-DU"], ["Re-establishment or Recovery cell ID"]] }

/-- What the sender says by the element of 9.3.1.12. -/
def nrCgiIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies the cell in all the world" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrCgiIeExample : ElementSent "NR CGI" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "PLMN Identity" [1, 1, 1], word "NR Cell Identity" "000000000000000000000000000000000000"]
  facts := [
    { what := "it identifies the cell in all the world" }]

/-! ## 9.3.1.13 Time To wait -/

/-- The table of 9.3.1.13. The element is this row: the message writes it once, under its own name for it. -/
def timeToWaitIeTable : List Row := [
  must_ "Time to wait" (.words ["1s", "2s", "5s", "10s", "20s", "60s"])]

/-- The IEs of the messages that are this element. -/
def timeToWaitIePlaces : ElementPlaces := { ends := [["Time to wait"]], shape := .single "Time to wait" }

/-- What the sender says by the element of 9.3.1.13. -/
def timeToWaitIeMeanings : List MessageMeaning := [
    { ie := ["Time to wait"], written := .any, fact := "this is the least time to wait" }]

/-- An example of this element, with what the sender of the message knows. -/
def timeToWaitIeExample : ElementSent "Time To wait" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Time to wait" "1s"]
  facts := [
    { what := "this is the least time to wait", ie := ["Time to wait"] }]

/-! ## 9.3.1.14 PLMN Identity -/

/-- The table of 9.3.1.14. The element is this row: the message writes it once, under its own name for it. -/
def plmnIdentityIeTable : List Row := [
  must_ "PLMN Identity" (.octets (some (3, 3)))]

/-- The IEs of the messages that are this element. -/
def plmnIdentityIePlaces : ElementPlaces := { ends := [["PLMN Identity"], ["Serving PLMN"], ["PLMN Assistance Info for Network Sharing"], ["Selected PLMN ID"]], shape := .single "PLMN Identity" }

/-- What the sender says by the element of 9.3.1.14. -/
def plmnIdentityIeMeanings : List MessageMeaning := [
    { ie := ["PLMN Identity"], written := .any, fact := "this is the PLMN" }]

/-- An example of this element, with what the sender of the message knows. -/
def plmnIdentityIeExample : ElementSent "PLMN Identity" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "PLMN Identity" [1, 1, 1]]
  facts := [
    { what := "this is the PLMN", ie := ["PLMN Identity"] }]

/-! ## 9.3.1.23 Transaction ID -/

/-- The table of 9.3.1.23. The element is this row: the message writes it once, under its own name for it. -/
def transactionIdIeTable : List Row := [
  must_ "Transaction ID" (.integer [(0, 255)])]

/-- The IEs of the messages that are this element. -/
def transactionIdIePlaces : ElementPlaces := { ends := [["Transaction ID"]], shape := .single "Transaction ID" }

/-- What the sender says by the element of 9.3.1.23. -/
def transactionIdIeMeanings : List MessageMeaning := [
    { ie := ["Transaction ID"], written := .any, fact := "it tells the procedure apart from all the others of its type that the same peer has started and that are going on; the messages of a procedure have the same one, which the peer that starts the procedure chooses" }]

/-- An example of this element, with what the sender of the message knows. -/
def transactionIdIeExample : ElementSent "Transaction ID" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "Transaction ID" 1]
  facts := [
    { what := "it tells the procedure apart from all the others of its type that the same peer has started and that are going on; the messages of a procedure have the same one, which the peer that starts the procedure chooses", ie := ["Transaction ID"] }]

/-! ## 9.3.1.29 5GS TAC -/

/-- The table of 9.3.1.29. The element is this row: the message writes it once, under its own name for it. -/
def fivegsTacIeTable : List Row := [
  must_ "5GS TAC" (.octets (some (3, 3)))]

/-- The IEs of the messages that are this element. -/
def fivegsTacIePlaces : ElementPlaces := { ends := [["5GS TAC"]], shape := .single "5GS TAC" }

/-- What the sender says by the element of 9.3.1.29. -/
def fivegsTacIeMeanings : List MessageMeaning := [
    { ie := ["5GS TAC"], written := .any, fact := "this is a Tracking Area Code" }]

/-- An example of this element, with what the sender of the message knows. -/
def fivegsTacIeExample : ElementSent "5GS TAC" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "5GS TAC" [1, 1, 1]]
  facts := [
    { what := "this is a Tracking Area Code", ie := ["5GS TAC"] }]

/-! ## 9.3.1.29a Configured EPS TAC -/

/-- The table of 9.3.1.29a. The element is this row: the message writes it once, under its own name for it. -/
def configuredEpsTacIeTable : List Row := [
  must_ "Configured EPS TAC" (.octets (some (2, 2)))]

/-- The IEs of the messages that are this element. -/
def configuredEpsTacIePlaces : ElementPlaces := { ends := [["Configured EPS TAC"]], shape := .single "Configured EPS TAC" }

/-- What the sender says by the element of 9.3.1.29a. -/
def configuredEpsTacIeMeanings : List MessageMeaning := [
    { ie := ["Configured EPS TAC"], written := .any, fact := "this is the EPS Tracking Area Code configured for the cell and not broadcast, so that roaming and access restrictions can be applied for EN-DC as TS 37.340 has it" }]

/-- An example of this element, with what the sender of the message knows. -/
def configuredEpsTacIeExample : ElementSent "Configured EPS TAC" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "Configured EPS TAC" [1, 1]]
  facts := [
    { what := "this is the EPS Tracking Area Code configured for the cell and not broadcast, so that roaming and access restrictions can be applied for EN-DC as TS 37.340 has it", ie := ["Configured EPS TAC"] }]

/-! ## 9.3.1.32 C-RNTI -/

/-- The table of 9.3.1.32. The element is this row: the message writes it once, under its own name for it. -/
def cRntiIeTable : List Row := [
  must_ "C-RNTI" (.integer [(0, 65535)])]

/-- The IEs of the messages that are this element. -/
def cRntiIePlaces : ElementPlaces := { ends := [["C-RNTI"]], shape := .single "C-RNTI" }

/-- What the sender says by the element of 9.3.1.32. -/
def cRntiIeMeanings : List MessageMeaning := [
    { ie := ["C-RNTI"], written := .any, fact := "this is the C-RNTI of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def cRntiIeExample : ElementSent "C-RNTI" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "C-RNTI" 1]
  facts := [
    { what := "this is the C-RNTI of TS 38.331", ie := ["C-RNTI"] }]

/-! ## 9.3.1.35 LCID -/

/-- The table of 9.3.1.35. The element is this row: the message writes it once, under its own name for it. -/
def lcidIeTable : List Row := [
  must_ "LCID" (.integer [(1, 32)])]

/-- The IEs of the messages that are this element. -/
def lcidIePlaces : ElementPlaces := { ends := [["LCID"], ["RLC Failure Indication"]], shape := .single "LCID" }

/-- What the sender says by the element of 9.3.1.35. -/
def lcidIeMeanings : List MessageMeaning := [
    { ie := ["LCID"], written := .any, fact := "it is the one number of the logical channel of this SRB or DRB" },
    { ie := ["LCID"], written := .any, fact := "it has the value of LogicalChannelIdentity of TS 38.331" }]

/-- An example of this element, with what the sender of the message knows. -/
def lcidIeExample : ElementSent "LCID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "LCID" 1]
  facts := [
    { what := "it is the one number of the logical channel of this SRB or DRB", ie := ["LCID"] },
    { what := "it has the value of LogicalChannelIdentity of TS 38.331", ie := ["LCID"] }]

/-! ## 9.3.1.39 UE Identity Index value -/

/-- The table of 9.3.1.39. -/
def ueIdentityIndexValueIeTable : List Row := [
  .choice "UE Identity Index Value" .mandatory none [
    .group "Length-10" .alternative none [
      must_ "Index Length 10" (.bits 10 10)]]]

/-- The IEs of the messages that are this element. -/
def ueIdentityIndexValueIePlaces : ElementPlaces := { ends := [["UE Identity Index value"]] }

/-- What the sender says by the element of 9.3.1.39. -/
def ueIdentityIndexValueIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU works out the paging frame from it" }]

/-- What the receiver does with the element of 9.3.1.39, or with these IEs of it. -/
def ueIdentityIndexValueIeDuties : List ReceiverDuty := [
    { ie := [], deed := "works out the paging frame from it, as the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def ueIdentityIndexValueIeExample : ElementSent "UE Identity Index value" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "Length-10" [word "Index Length 10" "0000000000"]]
  facts := [
    { what := "the gNB-DU works out the paging frame from it" }]

/-! ## 9.3.1.55 Masked IMEISV -/

/-- The table of 9.3.1.55. The element is this row: the message writes it once, under its own name for it. -/
def maskedImeisvIeTable : List Row := [
  must_ "Masked IMEISV" (.bits 64 64)]

/-- The IEs of the messages that are this element. -/
def maskedImeisvIePlaces : ElementPlaces := { ends := [["Masked IMEISV"]], shape := .single "Masked IMEISV" }

/-- What the sender says by the element of 9.3.1.55. -/
def maskedImeisvIeMeanings : List MessageMeaning := [
    { ie := ["Masked IMEISV"], written := .any, fact := "it is the IMEISV of TS 23.003, its first digit in the first four bits and so on, with all the bits of the last 4 digits of the SNR set to 1: it tells the model of the terminal, not which one it is" }]

/-- An example of this element, with what the sender of the message knows. -/
def maskedImeisvIeExample : ElementSent "Masked IMEISV" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Masked IMEISV" "0000000000000000000000000000000000000000000000000000000000000000"]
  facts := [
    { what := "it is the IMEISV of TS 23.003, its first digit in the first four bits and so on, with all the bits of the last 4 digits of the SNR set to 1: it tells the model of the terminal, not which one it is", ie := ["Masked IMEISV"] }]

/-! ## 9.3.1.57 RAN Area Code -/

/-- The table of 9.3.1.57. The element is this row: the message writes it once, under its own name for it. -/
def ranAreaCodeIeTable : List Row := [
  must_ "RANAC" (.integer [(0, 255)])]

/-- The IEs of the messages that are this element. -/
def ranAreaCodeIePlaces : ElementPlaces := { ends := [["RANAC"]], shape := .single "RANAC" }

/-- What the sender says by the element of 9.3.1.57. -/
def ranAreaCodeIeMeanings : List MessageMeaning := [
    { ie := ["RANAC"], written := .any, fact := "this is a RAN Area Code" }]

/-- An example of this element, with what the sender of the message knows. -/
def ranAreaCodeIeExample : ElementSent "RAN Area Code" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "RANAC" 1]
  facts := [
    { what := "this is a RAN Area Code", ie := ["RANAC"] }]

/-! ## 9.3.1.87a Configured TAC Indication -/

/-- The table of 9.3.1.87a. The element is this row: the message writes it once, under its own name for it. -/
def configuredTacIndicationIeTable : List Row := [
  must_ "Configured TAC Indication" (.words ["true"])]

/-- The IEs of the messages that are this element. -/
def configuredTacIndicationIePlaces : ElementPlaces := { ends := [["Configured TAC Indication"]], shape := .single "Configured TAC Indication" }

/-- What the sender says by the element of 9.3.1.87a. -/
def configuredTacIndicationIeMeanings : List MessageMeaning := [
    { ie := ["Configured TAC Indication"], written := .any, fact := "the TAC that this IE goes with is configured for the cell but not broadcast" }]

/-- An example of this element, with what the sender of the message knows. -/
def configuredTacIndicationIeExample : ElementSent "Configured TAC Indication" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Configured TAC Indication" "true"]
  facts := [
    { what := "the TAC that this IE goes with is configured for the cell but not broadcast", ie := ["Configured TAC Indication"] }]

/-! ## 9.3.1.205 Extended gNB-DU Name -/

/-- The table of 9.3.1.205. -/
def extendedGnbDuNameIeTable : List Row := [
  may_ "gNB-DU Name Visible" (.text 1 150),
  may_ "gNB-DU Name UTF8" (.text 1 150)]

/-- The IEs of the messages that are this element. -/
def extendedGnbDuNameIePlaces : ElementPlaces := { ends := [["Extended gNB-DU Name"]] }

/-- What the sender says by the element of 9.3.1.205. -/
def extendedGnbDuNameIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a longer name of the gNB-DU, for people to read" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedGnbDuNameIeExample : ElementSent "Extended gNB-DU Name" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "gNB-DU Name Visible" "node 1"]
  facts := [
    { what := "it is a longer name of the gNB-DU, for people to read" }]

/-! ## 9.3.1.206 Extended gNB-CU Name -/

/-- The table of 9.3.1.206. -/
def extendedGnbCuNameIeTable : List Row := [
  may_ "gNB-CU Name Visible" (.text 1 150),
  may_ "gNB-CU Name UTF8" (.text 1 150)]

/-- The IEs of the messages that are this element. -/
def extendedGnbCuNameIePlaces : ElementPlaces := { ends := [["Extended gNB-CU Name"]] }

/-- What the sender says by the element of 9.3.1.206. -/
def extendedGnbCuNameIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is a longer name of the gNB-CU, for people to read" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedGnbCuNameIeExample : ElementSent "Extended gNB-CU Name" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "gNB-CU Name Visible" "node 1"]
  facts := [
    { what := "it is a longer name of the gNB-CU, for people to read" }]

/-! ## 9.3.1.261 CG-SDT Session Info -/

/-- The table of 9.3.1.261. -/
def cgSdtSessionInfoIeTable : List Row := [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4"),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5")]

/-- The IEs of the messages that are this element. -/
def cgSdtSessionInfoIePlaces : ElementPlaces := { ends := [["Old CG-SDT Session Info"]] }

/-- What the sender says by the element of 9.3.1.261. -/
def cgSdtSessionInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies a CG-SDT session of a UE" }]

/-- An example of this element, with what the sender of the message knows. -/
def cgSdtSessionInfoIeExample : ElementSent "CG-SDT Session Info" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1]
  facts := [
    { what := "it identifies a CG-SDT session of a UE" }]

/-! ## 9.3.1.285 Extended UE Identity Index Value -/

/-- The table of 9.3.1.285. The element is this row: the message writes it once, under its own name for it. -/
def extendedUeIdentityIndexValueIeTable : List Row := [
  must_ "Extended UE Identity Index Value" (.bits 16 16)]

/-- The IEs of the messages that are this element. -/
def extendedUeIdentityIndexValueIePlaces : ElementPlaces := { ends := [["Extended UE Identity Index Value"]], shape := .single "Extended UE Identity Index Value" }

/-- What the sender says by the element of 9.3.1.285. -/
def extendedUeIdentityIndexValueIeMeanings : List MessageMeaning := [
    { ie := ["Extended UE Identity Index Value"], written := .any, fact := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI that is based on the UE_ID, as TS 38.304 has them" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedUeIdentityIndexValueIeExample : ElementSent "Extended UE Identity Index Value" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Extended UE Identity Index Value" "0000000000000000"]
  facts := [
    { what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI that is based on the UE_ID, as TS 38.304 has them", ie := ["Extended UE Identity Index Value"] }]

/-! ## 9.3.1.286 Hashed UE Identity Index Value -/

/-- The table of 9.3.1.286. The element is this row: the message writes it once, under its own name for it. -/
def hashedUeIdentityIndexValueIeTable : List Row := [
  must_ "Hashed UE Identity Index Value" (.bits 13 13)]

/-- The IEs of the messages that are this element. -/
def hashedUeIdentityIndexValueIePlaces : ElementPlaces := { ends := [["Hashed UE Identity Index Value"]], shape := .single "Hashed UE Identity Index Value" }

/-- What the sender says by the element of 9.3.1.286. -/
def hashedUeIdentityIndexValueIeMeanings : List MessageMeaning := [
    { ie := ["Hashed UE Identity Index Value"], written := .any, fact := "these are the 13 most significant bits of the Hashed ID of TS 38.304" }]

/-- An example of this element, with what the sender of the message knows. -/
def hashedUeIdentityIndexValueIeExample : ElementSent "Hashed UE Identity Index Value" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Hashed UE Identity Index Value" "0000000000000"]
  facts := [
    { what := "these are the 13 most significant bits of the Hashed ID of TS 38.304", ie := ["Hashed UE Identity Index Value"] }]

/-! ## 9.3.1.305 Global gNB ID -/

/-- The table of 9.3.1.305. -/
def globalGnbIdIeTable : List Row := [
  must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
  .choice "gNB ID" .mandatory none [
    or_ "gNB ID" (.bits 22 32)]]

/-- The IEs of the messages that are this element. -/
def globalGnbIdIePlaces : ElementPlaces := { ends := [["RRC Terminating IAB-Donor gNB-ID"], ["LTM gNB ID"], ["Early Sync Information Release", "gNB ID"], ["Target gNB ID"], ["Target F1 Terminating IAB-Donor gNB ID"]] }

/-- What the sender says by the element of 9.3.1.305. -/
def globalGnbIdIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies this gNB, and no other in the world, as TS 38.300 has it" },
    { ie := ["gNB ID"], written := .any, fact := "it is the leftmost bits of the NR Cell Identity in the NR CGI of each cell that the gNB serves" }]

/-- An example of this element, with what the sender of the message knows. -/
def globalGnbIdIeExample : ElementSent "Global gNB ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "PLMN Identity" [1, 1, 1], word "gNB ID" "0000000000000000000000"]
  facts := [
    { what := "it identifies this gNB, and no other in the world, as TS 38.300 has it" },
    { what := "it is the leftmost bits of the NR Cell Identity in the NR CGI of each cell that the gNB serves", ie := ["gNB ID"] }]

/-! ## 9.3.1.308 TAI -/

/-- The table of 9.3.1.308. -/
def taiIeTable : List Row := [
  must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
  must_ "5GS TAC" (.elsewhere "38.473 9.3.1.29")]

/-- The IEs of the messages that are this element. -/
def taiIePlaces : ElementPlaces := { ends := [["TAI"]] }

/-- What the sender says by the element of 9.3.1.308. -/
def taiIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it identifies this tracking area, and no other" }]

/-- An example of this element, with what the sender of the message knows. -/
def taiIeExample : ElementSent "TAI" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [raw "PLMN Identity" [1, 1, 1], raw "5GS TAC" [1, 1, 1]]
  facts := [
    { what := "it identifies this tracking area, and no other" }]

/-! ## 9.3.1.355 Further Extended UE Identity Index Value -/

/-- The table of 9.3.1.355. The element is this row: the message writes it once, under its own name for it. -/
def furtherExtendedUeIdentityIndexValueIeTable : List Row := [
  must_ "Further Extended UE Identity Index Value" (.bits 20 20)]

/-- The IEs of the messages that are this element. -/
def furtherExtendedUeIdentityIndexValueIePlaces : ElementPlaces := { ends := [["Further Extended UE Identity Index Value"]], shape := .single "Further Extended UE Identity Index Value" }

/-- What the sender says by the element of 9.3.1.355. -/
def furtherExtendedUeIdentityIndexValueIeMeanings : List MessageMeaning := [
    { ie := ["Further Extended UE Identity Index Value"], written := .any, fact := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI and LP-WUS that is based on the UE_ID, as TS 38.304 has them" },
    { ie := ["Further Extended UE Identity Index Value"], written := .any, fact := "it is the 5G-S-TMSI modulo 1048576" }]

/-- An example of this element, with what the sender of the message knows. -/
def furtherExtendedUeIdentityIndexValueIeExample : ElementSent "Further Extended UE Identity Index Value" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Further Extended UE Identity Index Value" "00000000000000000000"]
  facts := [
    { what := "the gNB-DU works out with it the paging frame and the paging occasion for eDRX, and the subgroup ID for PEI and LP-WUS that is based on the UE_ID, as TS 38.304 has them", ie := ["Further Extended UE Identity Index Value"] },
    { what := "it is the 5G-S-TMSI modulo 1048576", ie := ["Further Extended UE Identity Index Value"] }]

/-! ## 9.3.1.371 gNB-CU or cNB-DU UE F1AP ID -/

/-- The table of 9.3.1.371. The element is this row: the message writes it once, under its own name for it. -/
def gnbCuOrCnbDuUeF1apIdIeTable : List Row := [
  must_ "gNB-CU of gNB-DU UE F1AP ID" (.integer [(0, 4294967295)])]

/-- The IEs of the messages that are this element. -/
def gnbCuOrCnbDuUeF1apIdIePlaces : ElementPlaces := { ends := [["gNB-CU or gNB-DU UE F1AP ID"]], shape := .single "gNB-CU of gNB-DU UE F1AP ID" }

/-- What the sender says by the element of 9.3.1.371. -/
def gnbCuOrCnbDuUeF1apIdIeMeanings : List MessageMeaning := [
    { ie := ["gNB-CU of gNB-DU UE F1AP ID"], written := .any, fact := "it is the one number of this UE association over the F1 interface within the gNB-CU or the gNB-DU" }]

/-- An example of this element, with what the sender of the message knows. -/
def gnbCuOrCnbDuUeF1apIdIeExample : ElementSent "gNB-CU or cNB-DU UE F1AP ID" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU of gNB-DU UE F1AP ID" 1]
  facts := [
    { what := "it is the one number of this UE association over the F1 interface within the gNB-CU or the gNB-DU", ie := ["gNB-CU of gNB-DU UE F1AP ID"] }]

end FiveG.F1ap
