import FiveG.Xnap.Events

/-! XnAP, setup, update, reset and removal of the interface, and activation of cells: the tables of 38.423 9.1.3.1 to 9.1.3.15, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. Where the ASN.1 of 9.3 differs from a table, its value is taken, as 9.3.1 says; the comment of the table names the difference, which `problems/problems.json` has. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)
open FiveG.F1ap (Row Table must_ may_ if_ or_ PresenceCondition Content MessageMeaning ReceiverDuty)

/-! ## 9.1.3.1 XN SETUP REQUEST -/

/-- The table of 9.1.3.1. A list whose range starts from 0 has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def xnSetupRequestTable : Table := ⟨.reject, [
  must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  must_ "TAI Support List" (.elsewhere "38.423 9.2.3.20") (some .reject),
  must_ "AMF Region Information" (.elsewhere "38.423 9.2.3.83") (some .reject),
  .list "List of Served Cells NR" .optional (some .reject) "" none 1 16384 [
    must_ "Served Cell Information NR" (.elsewhere "38.423 9.2.2.11"),
    may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
    may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
    may_ "Served Cell Specific Info Request" (.elsewhere "38.423 9.2.2.102") (some .ignore)],
  .list "List of Served Cells E-UTRA" .optional (some .reject) "" none 1 16384 [
    must_ "Served Cell Information E-UTRA" (.elsewhere "38.423 9.2.2.12"),
    may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
    may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
    may_ "SFN Offset" (.elsewhere "38.423 9.2.2.75") (some .ignore)],
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject),
  may_ "TNL Configuration Info" (.elsewhere "38.423 9.2.3.96") (some .ignore),
  may_ "Partial List Indicator NR" (.elsewhere "38.423 9.2.2.46") (some .ignore),
  may_ "Cell and Capacity Assistance Information NR" (.elsewhere "38.423 9.2.2.41") (some .ignore),
  may_ "Partial List Indicator E-UTRA" (.elsewhere "38.423 9.2.2.46") (some .ignore),
  may_ "Cell and Capacity Assistance Information E-UTRA" (.elsewhere "38.423 9.2.2.42") (some .ignore),
  may_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  .list "Neighbour NG-RAN Node List" .optional (some .ignore) "" none 0 256 [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101")],
  may_ "WAB-MT Identifier" (.elsewhere "38.423 9.2.2.109") (some .ignore)]⟩

/-- What the message of 9.1.3.1, and the values of its IEs, say. -/
def xnSetupRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the application data of the sender for an Xn-C interface instance" },
    { ie := ["TAI Support List"], written := .any, fact := "these are the TAs that are supported, with their characteristics" },
    { ie := ["AMF Region Information"], written := .any, fact := "these are all the AMF Regions to which the sender belongs" },
    { ie := ["List of Served Cells NR"], written := .any, fact := "these are cells that the gNB serves" },
    { ie := ["List of Served Cells NR"], written := .any, fact := "the list has all the cells, or, as a partial list, at least one for each carrier configured at the gNB" },
    { ie := ["List of Served Cells E-UTRA"], written := .any, fact := "these are cells that the ng-eNB serves" },
    { ie := ["List of Served Cells E-UTRA"], written := .any, fact := "the list has all the cells, or, as a partial list, at least one for each carrier configured at the ng-eNB" },
    { ie := ["List of Served Cells E-UTRA", "SFN Offset"], written := .any, fact := "it belongs to the ECGI of the Served Cell Information E-UTRA" },
    { ie := ["Partial List Indicator NR"], written := (.word "partial"), fact := "the List of Served Cells NR has only a part of the cells" },
    { ie := ["Cell and Capacity Assistance Information NR"], written := .any, fact := "this is assistance information on NR cells" },
    { ie := ["Partial List Indicator E-UTRA"], written := (.word "partial"), fact := "the List of Served Cells E-UTRA has only a part of the cells" },
    { ie := ["Cell and Capacity Assistance Information E-UTRA"], written := .any, fact := "this is assistance information on E-UTRA cells" },
    { ie := ["WAB-MT Identifier"], written := .any, fact := "it identifies the WAB-MT at the same place as the WAB-gNB that sends the message" }]

/-- An example of this message, with what its sender knows. -/
def xnSetupRequestExample : MessageSent "XN SETUP REQUEST" where
  ies := [num "Global NG-RAN Node ID" 7, num "TAI Support List" 7, num "AMF Region Information" 7]
  criticality := [("Message Type", .reject), ("Global NG-RAN Node ID", .reject), ("TAI Support List", .reject)]
  facts := [
    { what := "this is the application data of the sender for an Xn-C interface instance" },
    { what := "these are the TAs that are supported, with their characteristics", ie := ["TAI Support List"] }]

/-! ## 9.1.3.2 XN SETUP RESPONSE -/

/-- The table of 9.1.3.2. A list whose range starts from 0 has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def xnSetupResponseTable : Table := ⟨.reject, [
  must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  must_ "TAI Support List" (.elsewhere "38.423 9.2.3.20") (some .reject),
  .list "List of Served Cells NR" .optional (some .reject) "" none 1 16384 [
    must_ "Served Cell Information NR" (.elsewhere "38.423 9.2.2.11"),
    may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
    may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
    may_ "Served Cell Specific Info Request" (.elsewhere "38.423 9.2.2.102") (some .ignore)],
  .list "List of Served Cells E-UTRA" .optional (some .reject) "" none 1 16384 [
    must_ "Served Cell Information E-UTRA" (.elsewhere "38.423 9.2.2.12"),
    may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
    may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
    may_ "SFN Offset" (.elsewhere "38.423 9.2.2.75") (some .ignore)],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "AMF Region Information" (.elsewhere "38.423 9.2.3.83") (some .reject),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject),
  may_ "TNL Configuration Info" (.elsewhere "38.423 9.2.3.96") (some .ignore),
  may_ "Partial List Indicator NR" (.elsewhere "38.423 9.2.2.46") (some .ignore),
  may_ "Cell and Capacity Assistance Information NR" (.elsewhere "38.423 9.2.2.41") (some .ignore),
  may_ "Partial List Indicator E-UTRA" (.elsewhere "38.423 9.2.2.46") (some .ignore),
  may_ "Cell and Capacity Assistance Information E-UTRA" (.elsewhere "38.423 9.2.2.42") (some .ignore),
  may_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  .list "Neighbour NG-RAN Node List" .optional (some .ignore) "" none 0 256 [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101")],
  may_ "WAB-MT Identifier" (.elsewhere "38.423 9.2.2.109") (some .ignore)]⟩

/-- What the message of 9.1.3.2, and the values of its IEs, say. -/
def xnSetupResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the application data of the sender for an Xn-C interface instance" },
    { ie := ["TAI Support List"], written := .any, fact := "these are the TAs that are supported, with their characteristics" },
    { ie := ["List of Served Cells NR"], written := .any, fact := "these are cells that the gNB serves" },
    { ie := ["List of Served Cells NR"], written := .any, fact := "the list has all the cells, or, as a partial list, at least one for each carrier configured at the gNB" },
    { ie := ["List of Served Cells E-UTRA"], written := .any, fact := "these are cells that the ng-eNB serves" },
    { ie := ["List of Served Cells E-UTRA"], written := .any, fact := "the list has all the cells, or, as a partial list, at least one for each carrier configured at the gNB" },
    { ie := ["List of Served Cells E-UTRA", "SFN Offset"], written := .any, fact := "it belongs to the ECGI of the Served Cell Information E-UTRA" },
    { ie := ["AMF Region Information"], written := .any, fact := "these are all the AMF Regions to which the sender belongs" },
    { ie := ["Partial List Indicator NR"], written := (.word "partial"), fact := "the List of Served Cells NR has only a part of the cells" },
    { ie := ["Cell and Capacity Assistance Information NR"], written := .any, fact := "this is assistance information on NR cells" },
    { ie := ["Partial List Indicator E-UTRA"], written := (.word "partial"), fact := "the List of Served Cells E-UTRA has only a part of the cells" },
    { ie := ["Cell and Capacity Assistance Information E-UTRA"], written := .any, fact := "this is assistance information on E-UTRA cells" },
    { ie := ["WAB-MT Identifier"], written := .any, fact := "it identifies the WAB-MT at the same place as the WAB-gNB that sends the message" }]

/-- What the receiver does with these IEs of 9.1.3.2, or does not do. -/
def xnSetupResponseDuties : List ReceiverDuty := [
    { ie := ["List of Served Cells NR", "Served Cell Specific Info Request"], deed := "uses the IE", yes := false }]

/-- An example of this message, with what its sender knows. -/
def xnSetupResponseExample : MessageSent "XN SETUP RESPONSE" where
  ies := [num "Global NG-RAN Node ID" 7, num "TAI Support List" 7]
  criticality := [("Message Type", .reject), ("Global NG-RAN Node ID", .reject), ("TAI Support List", .reject)]
  facts := [
    { what := "this is the application data of the sender for an Xn-C interface instance" },
    { what := "these are the TAs that are supported, with their characteristics", ie := ["TAI Support List"] }]

/-! ## 9.1.3.3 XN SETUP FAILURE -/

/-- The table of 9.1.3.3. -/
def xnSetupFailureTable : Table := ⟨.reject, [
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Time To Wait" (.elsewhere "38.423 9.2.3.56") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject),
  may_ "Message Oversize Notification" (.elsewhere "38.423 9.2.2.45") (some .ignore)]⟩

/-- What the message of 9.1.3.3, and the values of its IEs, say. -/
def xnSetupFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the Xn Setup has failed" }]

/-- An example of this message, with what its sender knows. -/
def xnSetupFailureExample : MessageSent "XN SETUP FAILURE" where
  ies := [num "Cause" 7]
  criticality := [("Message Type", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the Xn Setup has failed" }]

/-! ## 9.1.3.4 NG-RAN NODE CONFIGURATION UPDATE -/

/-- The table of 9.1.3.4. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the Global NG-RAN Cell Identity of a replacing cell, the list of Replacing Cells in the Cell Replacing Info and the SSB Coverage Modification List are always there (38.423/6). -/
def ngRanNodeConfigurationUpdateTable : Table := ⟨.reject, [
  may_ "TAI Support List" (.elsewhere "38.423 9.2.3.20") (some .reject),
  .choice "Initiating NodeType" .mandatory (some .ignore) [
    .group "gNB" .alternative none [
      may_ "Served Cells To Update NR" (.elsewhere "38.423 9.2.2.15") (some .ignore),
      may_ "Cell Assistance Information NR" (.elsewhere "38.423 9.2.2.17") (some .ignore),
      may_ "Cell Assistance Information E-UTRA" (.elsewhere "38.423 9.2.2.43") (some .ignore),
      may_ "Served Cell Specific Info Request" (.elsewhere "38.423 9.2.2.102") (some .ignore)],
    .group "ng-eNB" .alternative none [
      may_ "Served Cells to Update E-UTRA" (.elsewhere "38.423 9.2.2.16") (some .ignore),
      may_ "Cell Assistance Information NR" (.elsewhere "38.423 9.2.2.17") (some .ignore),
      may_ "Cell Assistance Information E-UTRA" (.elsewhere "38.423 9.2.2.43") (some .ignore)]],
  .list "TNLA To Add List" .optional (some .ignore) "" none 1 32 [
    must_ "TNLA Transport Layer Information" (.elsewhere "38.423 9.2.3.31"),
    must_ "TNL Association Usage" (.elsewhere "38.423 9.2.3.84")],
  .list "TNLA To Remove List" .optional (some .ignore) "" none 1 32 [
    must_ "TNLA Transport Layer Information" (.elsewhere "38.423 9.2.3.31")],
  .list "TNLA To Update List" .optional (some .ignore) "" none 1 32 [
    must_ "TNLA Transport Layer Information" (.elsewhere "38.423 9.2.3.31"),
    may_ "TNL Association Usage" (.elsewhere "38.423 9.2.3.84")],
  may_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  may_ "AMF Region Information To Add" (.elsewhere "38.423 9.2.3.83") (some .reject),
  may_ "AMF Region Information To Delete" (.elsewhere "38.423 9.2.3.83") (some .reject),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject),
  may_ "TNL Configuration Info" (.elsewhere "38.423 9.2.3.96") (some .ignore),
  .list "Coverage Modification List" .optional (some .reject) "" none 0 16384 [
    must_ "Global NG-RAN Cell Identity" (.elsewhere "38.423 9.2.2.73"),
    must_ "Cell Coverage State" (.integer [(0, 63)]),
    may_ "Cell Deployment Status Indicator" (.words ["pre-change-notification"]),
    .group "Cell Replacing Info" .conditional none [
      .list "Replacing Cells" .mandatory none "" none 0 16384 [
        must_ "Global NG-RAN Cell Identity" (.elsewhere "38.423 9.2.2.73")]],
    .list "SSB Coverage Modification List" .mandatory none "" none 0 64 [
      must_ "SSB Index" (.integer [(0, 63)]),
      must_ "SSB Coverage State" (.integer [(0, 15)])],
    may_ "Coverage Modification Cause" (.words ["coverage", "cell edge capacity", "network energy saving"]) (some .ignore)],
  may_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  .list "Neighbour NG-RAN Node List" .optional (some .ignore) "" none 0 256 [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101")],
  may_ "Local NG-RAN Node Identifier Removal" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  may_ "WAB-MT Identifier" (.elsewhere "38.423 9.2.2.109") (some .ignore),
  .list "Future Coverage Modification List" .optional (some .ignore) "" none 1 16384 [
    must_ "NR CGI" (.elsewhere "38.423 9.2.2.7"),
    must_ "Future Cell Coverage State" (.integer [(0, 63)]),
    .list "Future SSB Coverage Modification List" .optional none "" none 1 64 [
      must_ "SSB index" (.integer [(0, 63)]),
      must_ "Future SSB Coverage State" (.integer [(0, 15)])],
    must_ "Predicted Coverage Modification Cause" (.words ["coverage", "cell edge capacity", "cancel"]),
    if_ "Time for Future Coverage State" (.integer [(1, 60)])]]⟩

/-- When these IEs of 9.1.3.4 are there, and that they are not there otherwise. -/
def ngRanNodeConfigurationUpdateConditions : List PresenceCondition := [
    { ie := ["Coverage Modification List", "Global NG-RAN Cell Identity", "E-UTRAN"], when := (.not .always), whenever := false },
    { ie := ["Coverage Modification List", "Cell Replacing Info"], when := (.has "Cell Deployment Status Indicator") },
    { ie := ["Coverage Modification List", "Cell Replacing Info", "Replacing Cells", "Global NG-RAN Cell Identity", "E-UTRAN"], when := (.not .always), whenever := false },
    { ie := ["Future Coverage Modification List", "Time for Future Coverage State"], when := (.is "Predicted Coverage Modification Cause" ["coverage", "cell edge capacity"]) }]

/-- What the message of 9.1.3.4, and the values of its IEs, say. -/
def ngRanNodeConfigurationUpdateMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is updated information of the sender for an Xn-C interface instance" },
    { ie := ["TAI Support List"], written := .any, fact := "these are the TAs that are supported, with their characteristics" },
    { ie := ["TNLA To Add List", "TNLA Transport Layer Information"], written := .any, fact := "this is the CP Transport Layer Information of NG-RAN node1" },
    { ie := ["TNLA To Update List", "TNLA Transport Layer Information"], written := .any, fact := "this is the CP Transport Layer Information of NG-RAN node1" },
    { ie := ["TNLA To Remove List", "TNLA Transport Layer Information"], written := .any, fact := "this is the CP Transport Layer Information of NG-RAN node1" },
    { ie := ["AMF Region Information To Add"], written := .any, fact := "these are all the added AMF Regions to which the sender belongs" },
    { ie := ["AMF Region Information To Delete"], written := .any, fact := "these are all the deleted AMF Regions to which the sender belongs" },
    { ie := ["Coverage Modification List"], written := .any, fact := "these are cells with a modified coverage" },
    { ie := ["Coverage Modification List", "Global NG-RAN Cell Identity"], written := .any, fact := "this is the cell to modify" },
    { ie := ["Coverage Modification List", "Cell Coverage State"], written := (.number 0), fact := "the cell is inactive" },
    { ie := ["Coverage Modification List", "Cell Coverage State"], written := .any, fact := "for another value than 0, the cell is active, and has the coverage configuration of this number" },
    { ie := ["Coverage Modification List", "Cell Deployment Status Indicator"], written := .any, fact := "the Cell Coverage State is planned for the next reconfiguration" },
    { ie := ["Coverage Modification List", "Cell Replacing Info", "Replacing Cells", "Global NG-RAN Cell Identity"], written := .any, fact := "this cell may replace the coverage of the cell to modify, in part or as a whole" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List"], written := .any, fact := "these are SSB beams with a modified coverage" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List", "SSB Index"], written := .any, fact := "this is the SSB beam to modify" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List", "SSB Coverage State"], written := (.number 0), fact := "the SSB beam is inactive" },
    { ie := ["Coverage Modification List", "SSB Coverage Modification List", "SSB Coverage State"], written := .any, fact := "for another value than 0, the SSB beam is active, and has the coverage configuration of this number" },
    { ie := ["Coverage Modification List", "Coverage Modification Cause"], written := .any, fact := "this is why the coverage in NG-RAN node1 is modified" },
    { ie := ["WAB-MT Identifier"], written := .any, fact := "it identifies the WAB-MT at the same place as the WAB-gNB that sends the message" },
    { ie := ["Future Coverage Modification List"], written := .any, fact := "these are cells whose coverage will be modified" },
    { ie := ["Future Coverage Modification List", "NR CGI"], written := .any, fact := "this is the NR cell whose coverage will be modified" },
    { ie := ["Future Coverage Modification List", "Future Cell Coverage State"], written := (.number 0), fact := "the cell will be inactive" },
    { ie := ["Future Coverage Modification List", "Future Cell Coverage State"], written := .any, fact := "for another value than 0, the cell will be active, and will have the coverage configuration of this number" },
    { ie := ["Future Coverage Modification List", "Future SSB Coverage Modification List"], written := .any, fact := "these are SSB beams whose coverage will be modified" },
    { ie := ["Future Coverage Modification List", "Future SSB Coverage Modification List", "SSB index"], written := .any, fact := "this is the SSB beam whose coverage will be modified" },
    { ie := ["Future Coverage Modification List", "Future SSB Coverage Modification List", "Future SSB Coverage State"], written := (.number 0), fact := "the SSB beam will be inactive" },
    { ie := ["Future Coverage Modification List", "Future SSB Coverage Modification List", "Future SSB Coverage State"], written := .any, fact := "for another value than 0, the SSB beam will be active, and will have the coverage configuration of this number" },
    { ie := ["Future Coverage Modification List", "Predicted Coverage Modification Cause"], written := (.word "coverage"), fact := "this is why the coverage in NG-RAN node1 is predicted to be modified" },
    { ie := ["Future Coverage Modification List", "Predicted Coverage Modification Cause"], written := (.word "cell edge capacity"), fact := "this is why the coverage in NG-RAN node1 is predicted to be modified" },
    { ie := ["Future Coverage Modification List", "Predicted Coverage Modification Cause"], written := (.word "cancel"), fact := "a Future Coverage Modification List sent before is cancelled" },
    { ie := ["Future Coverage Modification List", "Time for Future Coverage State"], written := .any, fact := "NG-RAN node1 will apply the future coverage states of the cell and of its SSB beams so many seconds after this information is received" }]

/-- An example of this message, with what its sender knows. -/
def ngRanNodeConfigurationUpdateExample : MessageSent "NG-RAN NODE CONFIGURATION UPDATE" where
  ies := [group "gNB" [], list "Coverage Modification List" [[num "Global NG-RAN Cell Identity" 7, num "Cell Coverage State" 1, word "Cell Deployment Status Indicator" "pre-change-notification", group "Cell Replacing Info" [list "Replacing Cells" [[num "Global NG-RAN Cell Identity" 7]]], list "SSB Coverage Modification List" [[num "SSB Index" 1, num "SSB Coverage State" 1]]]]]
  criticality := [("Message Type", .reject), ("CHOICE Initiating NodeType", .ignore)]
  facts := [
    { what := "this is updated information of the sender for an Xn-C interface instance" },
    { what := "these are cells with a modified coverage", ie := ["Coverage Modification List"] }]

/-! ## 9.1.3.5 NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE -/

/-- The table of 9.1.3.5. A list whose range starts from 0 has at least one item when it is there, as in the ASN.1: a range from 0 is its absence. -/
def ngRanNodeConfigurationUpdateAcknowledgeTable : Table := ⟨.reject, [
  .choice "Responding NodeType" .mandatory (some .ignore) [
    .group "ng-eNB" .alternative none [
      .list "Served E-UTRA Cells" .optional (some .ignore) "" none 1 16384 [
        must_ "Served Cell Information E-UTRA" (.elsewhere "38.423 9.2.2.12"),
        may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
        may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
        may_ "SFN Offset" (.elsewhere "38.423 9.2.2.75") (some .ignore)],
      may_ "Partial List Indicator E-UTRA" (.elsewhere "38.423 9.2.2.46") (some .ignore),
      may_ "Cell and Capacity Assistance Information E-UTRA" (.elsewhere "38.423 9.2.2.42") (some .ignore)],
    .group "gNB" .alternative none [
      .list "Served NR Cells" .optional none "" none 1 16384 [
        must_ "Served Cell Information NR" (.elsewhere "38.423 9.2.2.11"),
        may_ "Neighbour Information NR" (.elsewhere "38.423 9.2.2.13"),
        may_ "Neighbour Information E-UTRA" (.elsewhere "38.423 9.2.2.14"),
        may_ "Served Cell Specific Info Request" (.elsewhere "38.423 9.2.2.102") (some .ignore)],
      may_ "Partial List Indicator NR" (.elsewhere "38.423 9.2.2.46") (some .ignore),
      may_ "Cell and Capacity Assistance Information NR" (.elsewhere "38.423 9.2.2.41") (some .ignore)]],
  .list "TNLA Setup List" .optional (some .ignore) "" none 1 32 [
    must_ "TNLA Transport Layer Address" (.elsewhere "38.423 9.2.3.31")],
  .list "TNLA Failed to Setup List" .optional (some .ignore) "" none 1 32 [
    must_ "TNLA Transport Layer Address" (.elsewhere "38.423 9.2.3.31"),
    must_ "Cause" (.elsewhere "38.423 9.2.3.2")],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject),
  may_ "TNL Configuration Info" (.elsewhere "38.423 9.2.3.96") (some .ignore),
  may_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  .list "Neighbour NG-RAN Node List" .optional (some .ignore) "" none 0 256 [
    must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3"),
    must_ "Local NG-RAN Node Identifier" (.elsewhere "38.423 9.2.2.101")],
  may_ "Local NG-RAN Node Identifier Removal" (.elsewhere "38.423 9.2.2.101") (some .ignore),
  may_ "WAB-MT Identifier" (.elsewhere "38.423 9.2.2.109") (some .ignore)]⟩

/-- What the message of 9.1.3.5, and the values of its IEs, say. -/
def ngRanNodeConfigurationUpdateAcknowledgeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges the update of the information for a TNL association" },
    { ie := ["ng-eNB", "Served E-UTRA Cells"], written := .any, fact := "these are all the cells that the ng-eNB serves, or a limited list of them, and NG-RAN node1 asked for it" },
    { ie := ["ng-eNB", "Served E-UTRA Cells", "Neighbour Information NR"], written := .any, fact := "these are NR neighbours" },
    { ie := ["ng-eNB", "Served E-UTRA Cells", "Neighbour Information E-UTRA"], written := .any, fact := "these are E-UTRA neighbours" },
    { ie := ["ng-eNB", "Served E-UTRA Cells", "SFN Offset"], written := .any, fact := "it belongs to the ECGI of the Served Cell Information E-UTRA" },
    { ie := ["ng-eNB", "Partial List Indicator E-UTRA"], written := (.word "partial"), fact := "the Served E-UTRA Cells IE has only a part of the cells" },
    { ie := ["ng-eNB", "Cell and Capacity Assistance Information E-UTRA"], written := .any, fact := "this is assistance information on E-UTRA cells" },
    { ie := ["gNB", "Served NR Cells"], written := .any, fact := "these are all the cells that the gNB serves, or a limited list of them, and NG-RAN node1 asked for it" },
    { ie := ["gNB", "Served NR Cells", "Neighbour Information NR"], written := .any, fact := "these are NR neighbours" },
    { ie := ["gNB", "Served NR Cells", "Neighbour Information E-UTRA"], written := .any, fact := "these are E-UTRA neighbours" },
    { ie := ["gNB", "Partial List Indicator NR"], written := (.word "partial"), fact := "the Served NR Cells IE has only a part of the cells" },
    { ie := ["gNB", "Cell and Capacity Assistance Information NR"], written := .any, fact := "this is assistance information on NR cells" },
    { ie := ["TNLA Setup List", "TNLA Transport Layer Address"], written := .any, fact := "this is the CP Transport Layer Information as it came from NG-RAN node1" },
    { ie := ["TNLA Failed to Setup List", "TNLA Transport Layer Address"], written := .any, fact := "this is the CP Transport Layer Information as it came from NG-RAN node1" },
    { ie := ["WAB-MT Identifier"], written := .any, fact := "it identifies the WAB-MT at the same place as the WAB-gNB that sends the message" }]

/-- An example of this message, with what its sender knows. -/
def ngRanNodeConfigurationUpdateAcknowledgeExample : MessageSent "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE" where
  ies := [group "ng-eNB" []]
  criticality := [("Message Type", .reject), ("CHOICE Responding NodeType", .ignore)]
  facts := [
    { what := "the sender acknowledges the update of the information for a TNL association" }]

/-! ## 9.1.3.6 NG-RAN NODE CONFIGURATION UPDATE FAILURE -/

/-- The table of 9.1.3.6. -/
def ngRanNodeConfigurationUpdateFailureTable : Table := ⟨.reject, [
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Time To Wait" (.elsewhere "38.423 9.2.3.56") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.6, and the values of its IEs, say. -/
def ngRanNodeConfigurationUpdateFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the NG-RAN node Configuration Update has failed" }]

/-- An example of this message, with what its sender knows. -/
def ngRanNodeConfigurationUpdateFailureExample : MessageSent "NG-RAN NODE CONFIGURATION UPDATE FAILURE" where
  ies := [num "Cause" 7]
  criticality := [("Message Type", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the NG-RAN node Configuration Update has failed" }]

/-! ## 9.1.3.7 CELL ACTIVATION REQUEST -/

/-- The table of 9.1.3.7. -/
def cellActivationRequestTable : Table := ⟨.reject, [
  .choice "Served Cells To Activate" .mandatory (some .reject) [
    .group "NR Cells" .alternative none [
      .list "NR Cells List" .mandatory none "" none 1 16384 [
        must_ "NR CGI" (.elsewhere "38.423 9.2.2.7")]],
    .group "E-UTRA Cells" .alternative none [
      .list "E-UTRA Cells List" .mandatory none "" none 1 16384 [
        must_ "E-UTRA CGI" (.elsewhere "38.423 9.2.2.8")]],
    .group "NR Cells and SSBs" .alternative (some .ignore) [
      .list "To Be Activated NR Cells and SSBs List" .mandatory none "" none 1 16384 [
        must_ "NR CGI" (.elsewhere "38.423 9.2.2.7"),
        .list "SSBs to be Activated List" .optional none "" none 1 64 [
          must_ "SSB Index" (.integer [(0, 63)])]]]],
  must_ "Activation ID" (.integer [(0, 255)]) (some .reject),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.7, and the values of its IEs, say. -/
def cellActivationRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks to activate again cells or SSB beams, one or more, that were switched off before" },
    { ie := ["NR Cells and SSBs", "To Be Activated NR Cells and SSBs List", "SSBs to be Activated List", "SSB Index"], written := .any, fact := "this is an SSB beam that the sender asks to activate" },
    { ie := ["Activation ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def cellActivationRequestExample : MessageSent "CELL ACTIVATION REQUEST" where
  ies := [group "NR Cells" [list "NR Cells List" [[num "NR CGI" 7]]], num "Activation ID" 1]
  criticality := [("Message Type", .reject), ("CHOICE Served Cells To Activate", .reject), ("Activation ID", .reject)]
  facts := [
    { what := "the sender asks to activate again cells or SSB beams, one or more, that were switched off before" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] }]

/-! ## 9.1.3.8 CELL ACTIVATION RESPONSE -/

/-- The table of 9.1.3.8. -/
def cellActivationResponseTable : Table := ⟨.reject, [
  .choice "Activated Served Cells" .mandatory (some .reject) [
    .group "NR Cells" .alternative none [
      .list "NR Cells List" .mandatory none "" none 1 16384 [
        must_ "NR CGI" (.elsewhere "38.423 9.2.2.7")]],
    .group "E-UTRA Cells" .alternative none [
      .list "E-UTRA Cells List" .mandatory none "" none 1 16384 [
        must_ "E-UTRA CGI" (.elsewhere "38.423 9.2.2.8")]],
    .group "NR Cells and SSBs" .alternative (some .ignore) [
      .list "Activated NR Cells and SSBs List" .mandatory none "" none 1 16384 [
        must_ "NR CGI" (.elsewhere "38.423 9.2.2.7"),
        .list "SSBs Activated List" .optional none "" none 1 64 [
          must_ "SSB Index" (.integer [(0, 63)])]]]],
  must_ "Activation ID" (.integer [(0, 255)]) (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.8, and the values of its IEs, say. -/
def cellActivationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "cells, one or more, that were switched off before are activated" },
    { ie := ["NR Cells and SSBs", "Activated NR Cells and SSBs List", "SSBs Activated List", "SSB Index"], written := .any, fact := "this is an SSB beam that is activated" },
    { ie := ["Activation ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def cellActivationResponseExample : MessageSent "CELL ACTIVATION RESPONSE" where
  ies := [group "NR Cells" [list "NR Cells List" [[num "NR CGI" 7]]], num "Activation ID" 1]
  criticality := [("Message Type", .reject), ("CHOICE Activated Served Cells", .reject), ("Activation ID", .reject)]
  facts := [
    { what := "cells, one or more, that were switched off before are activated" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] }]

/-! ## 9.1.3.9 CELL ACTIVATION FAILURE -/

/-- The table of 9.1.3.9. -/
def cellActivationFailureTable : Table := ⟨.reject, [
  must_ "Activation ID" (.integer [(0, 255)]) (some .reject),
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.9, and the values of its IEs, say. -/
def cellActivationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the activation of the cells has failed" },
    { ie := ["Activation ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def cellActivationFailureExample : MessageSent "CELL ACTIVATION FAILURE" where
  ies := [num "Activation ID" 1, num "Cause" 7]
  criticality := [("Message Type", .reject), ("Activation ID", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the activation of the cells has failed" },
    { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] }]

/-! ## 9.1.3.10 RESET REQUEST -/

/-- The table of 9.1.3.10. -/
def resetRequestTable : Table := ⟨.reject, [
  .choice "Reset Request TypeInfo" .mandatory (some .reject) [
    .group "Full Reset" .alternative none [],
    .group "Partial Reset" .alternative none [
      .list "UE contexts to be released List" .mandatory none "" none 1 8192 [
        may_ "NG-RAN node1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
        may_ "NG-RAN node2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16")]]],
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.10, and the values of its IEs, say. -/
def resetRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender asks for the Xn interface to be reset" },
    { ie := ["Partial Reset", "UE contexts to be released List", "NG-RAN node1 UE XnAP ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["Partial Reset", "UE contexts to be released List", "NG-RAN node2 UE XnAP ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resetRequestExample : MessageSent "RESET REQUEST" where
  ies := [group "Full Reset" [], num "Cause" 7]
  criticality := [("Message Type", .reject), ("CHOICE Reset Request TypeInfo", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender asks for the Xn interface to be reset" }]

/-! ## 9.1.3.11 RESET RESPONSE -/

/-- The table of 9.1.3.11. The ASN.1 of 9.3 counts where it differs from the table (9.3.1): the criticality of the Reset Response Type Info is reject (38.423/5). -/
def resetResponseTable : Table := ⟨.reject, [
  .choice "Reset Response Type Info" .mandatory (some .reject) [
    .group "Full Reset" .alternative none [],
    .group "Partial Reset" .alternative none [
      .list "Admitted UE contexts to be released List" .mandatory none "" none 1 8192 [
        may_ "NG-RAN node1 UE XnAP ID" (.elsewhere "38.423 9.2.3.16"),
        may_ "NG-RAN node2 UE XnAP ID" (.elsewhere "38.423 9.2.3.16")]]],
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.11, and the values of its IEs, say. -/
def resetResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the response to a request to reset the Xn interface" },
    { ie := ["Partial Reset", "Admitted UE contexts to be released List", "NG-RAN node1 UE XnAP ID"], written := .any, fact := "the NG-RAN node1 allocated this ID" },
    { ie := ["Partial Reset", "Admitted UE contexts to be released List", "NG-RAN node2 UE XnAP ID"], written := .any, fact := "the NG-RAN node2 allocated this ID" }]

/-- An example of this message, with what its sender knows. -/
def resetResponseExample : MessageSent "RESET RESPONSE" where
  ies := [group "Full Reset" []]
  criticality := [("Message Type", .reject), ("CHOICE Reset Response Type Info", .reject)]
  facts := [
    { what := "this is the response to a request to reset the Xn interface" }]

/-! ## 9.1.3.12 ERROR INDICATION -/

/-- The table of 9.1.3.12. -/
def errorIndicationTable : Table := ⟨.ignore, [
  may_ "Old NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "New NG-RAN node UE XnAP ID" (.elsewhere "38.423 9.2.3.16") (some .ignore),
  may_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.12, and the values of its IEs, say. -/
def errorIndicationMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "an error was detected in the NG-RAN node" },
    { ie := ["Old NG-RAN node UE XnAP ID"], written := .any, fact := "this ID was allocated by the source NG-RAN node for a handover, by the S-NG-RAN node for dual connectivity, or for an SN Status Transfer by the node from which a DRB is offloaded" },
    { ie := ["New NG-RAN node UE XnAP ID"], written := .any, fact := "this ID was allocated by the target NG-RAN node for a handover, by the M-NG-RAN node for dual connectivity, or for an SN Status Transfer by the node to which a DRB is offloaded" }]

/-- An example of this message, with what its sender knows. -/
def errorIndicationExample : MessageSent "ERROR INDICATION" where
  ies := []
  criticality := [("Message Type", .ignore)]
  facts := [
    { what := "an error was detected in the NG-RAN node" }]

/-! ## 9.1.3.13 XN REMOVAL REQUEST -/

/-- The table of 9.1.3.13. -/
def xnRemovalRequestTable : Table := ⟨.reject, [
  must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  may_ "Xn Removal Threshold" (.elsewhere "38.423 9.2.3.54") (some .reject),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.13, and the values of its IEs, say. -/
def xnRemovalRequestMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender starts the removal of the interface instance" }]

/-- An example of this message, with what its sender knows. -/
def xnRemovalRequestExample : MessageSent "XN REMOVAL REQUEST" where
  ies := [num "Global NG-RAN Node ID" 7]
  criticality := [("Message Type", .reject), ("Global NG-RAN Node ID", .reject)]
  facts := [
    { what := "the sender starts the removal of the interface instance" }]

/-! ## 9.1.3.14 XN REMOVAL RESPONSE -/

/-- The table of 9.1.3.14. -/
def xnRemovalResponseTable : Table := ⟨.reject, [
  must_ "Global NG-RAN Node ID" (.elsewhere "38.423 9.2.2.3") (some .reject),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.14, and the values of its IEs, say.
Differs: FiveG.F1ap.f1RemovalResponseMeanings, of another clause: a correction of one leaves the other -/
def xnRemovalResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender acknowledges that the removal of the interface instance begins" }]

/-- An example of this message, with what its sender knows. -/
def xnRemovalResponseExample : MessageSent "XN REMOVAL RESPONSE" where
  ies := [num "Global NG-RAN Node ID" 7]
  criticality := [("Message Type", .reject), ("Global NG-RAN Node ID", .reject)]
  facts := [
    { what := "the sender acknowledges that the removal of the interface instance begins" }]

/-! ## 9.1.3.15 XN REMOVAL FAILURE -/

/-- The table of 9.1.3.15. -/
def xnRemovalFailureTable : Table := ⟨.reject, [
  must_ "Cause" (.elsewhere "38.423 9.2.3.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.423 9.2.3.3") (some .ignore),
  may_ "Interface Instance Indication" (.elsewhere "38.423 9.2.2.39") (some .reject)]⟩

/-- What the message of 9.1.3.15, and the values of its IEs, say.
Differs: FiveG.F1ap.f1RemovalFailureMeanings, of another clause: a correction of one leaves the other -/
def xnRemovalFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the sender cannot accept the removal of the interface instance" }]

/-- An example of this message, with what its sender knows. -/
def xnRemovalFailureExample : MessageSent "XN REMOVAL FAILURE" where
  ies := [num "Cause" 7]
  criticality := [("Message Type", .reject), ("Cause", .ignore)]
  facts := [
    { what := "the sender cannot accept the removal of the interface instance" }]

end FiveG.Xnap
