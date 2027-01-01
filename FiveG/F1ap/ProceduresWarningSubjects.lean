import FiveG.F1ap.ProceduresWarning

/-! F1AP, the warnings, the system information and the paging: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def writeReplaceWarningProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "WRITE-REPLACE WARNING REQUEST", ies := [num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7] },
  does 2 2 "gNB-DU1" 0 "WRITE-REPLACE WARNING REQUEST" { what := "gives priority in its resources to the processing of the warning message" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "WRITE-REPLACE WARNING RESPONSE", ies := [list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] },
  does 4 4 "gNB-CU1" 0 "WRITE-REPLACE WARNING RESPONSE" { what := "takes it into account when it tells the UE of the updated system information by a dedicated RRC message", ie := ["Dedicated SI Delivery Needed UE List"] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 0 { name := "WRITE-REPLACE WARNING REQUEST", ies := [group "PWS System Information" [num "SIB type" 6, raw "SIB message" [1]], num "Repetition Period" 7, num "Number of Broadcasts Requested" 7] },
  does 6 6 "gNB-DU1" 0 "WRITE-REPLACE WARNING REQUEST" { what := "treats the message as one with a logical error", ie := ["PWS System Information"] },
  knows 7 7 "gNB-CU1" 0 "WRITE-REPLACE WARNING REQUEST" { what := "it has the system information for public warning of TS 38.331", ie := ["PWS System Information"] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 0 { name := "WRITE-REPLACE WARNING REQUEST", ies := [num "Transaction ID" 7, num "PWS System Information" 7, num "Repetition Period" 7, num "Number of Broadcasts Requested" 7] },
  knows 9 9 "gNB-DU1" 0 "WRITE-REPLACE WARNING RESPONSE" { what := "the gNB-DU acknowledges the request to start or to overwrite a warning message" },
  knows 10 10 "gNB-DU1" 0 "WRITE-REPLACE WARNING RESPONSE" { what := "these UEs cannot receive the system information that is broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 11 11 "gNB-DU1" 0 "WRITE-REPLACE WARNING RESPONSE" { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 12 12 "gNB-DU1" 0 "WRITE-REPLACE WARNING RESPONSE" { what := "the UEs of the list are those that cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  sends 13 13 "gNB-DU1" "gNB-CU1" 0 { name := "WRITE-REPLACE WARNING RESPONSE", ies := [num "Transaction ID" 7, list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] }]
def writeReplaceWarningProcedureSubject : Subject where
  title := "F1AP: Write-Replace Warning"
  members := [⟨writeReplaceWarningRequestSignallingInGeneral.watch⟩, ⟨writeReplaceWarningRequestPasses.watch⟩, ⟨writeReplaceWarningRequestHandling.watch⟩, ⟨writeReplaceWarningResponseIncludes.watch⟩, ⟨writeReplaceWarningResponseTells.watch⟩, ⟨writeReplaceWarningResponseHandlingAdvised.watch⟩, ⟨writeReplaceWarningRequestHandlingAbnormally.watch⟩]
  scenario := writeReplaceWarningProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pwsCancelProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "PWS CANCEL REQUEST", ies := [num "Number of Broadcasts Requested" 7] },
  sends 2 2 "gNB-DU1" "gNB-CU1" 0 { name := "PWS CANCEL RESPONSE", ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 0]]] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, list "Cell Broadcast To Be Cancelled List" [[num "NR CGI" 7]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 0 { name := "PWS CANCEL RESPONSE", ies := [list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]]] },
  finds 5 5 "gNB-CU1" 0 "PWS CANCEL RESPONSE" { what := "an area of the Cell Broadcast To Be Cancelled List of the request is not in the Cell Broadcast Cancelled List" },
  does 6 6 "gNB-CU1" 0 "PWS CANCEL RESPONSE" { what := "considers that the gNB-DU had in that area no broadcast to stop for the warning message of the Notification Information of the request" },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "PWS CANCEL REQUEST", ies := [num "Number of Broadcasts Requested" 7] },
  does 8 8 "gNB-DU1" 0 "PWS CANCEL REQUEST" { what := "treats the message as one with a logical error" },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true", group "Notification Information" [num "Message Identifier" 7, num "Serial Number" 7]] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 0 { name := "PWS CANCEL REQUEST", ies := [num "Transaction ID" 7, num "Number of Broadcasts Requested" 7, word "Cancel-all Warning Messages Indicator" "true"] },
  knows 11 11 "gNB-DU1" 0 "PWS CANCEL RESPONSE" { what := "no valid result is known or available for the cell" },
  knows 12 12 "gNB-DU1" 0 "PWS CANCEL RESPONSE" { what := "there is an area to report where a broadcast that went on was stopped", ie := ["Cell Broadcast Cancelled List"] },
  sends 13 13 "gNB-DU1" "gNB-CU1" 0 { name := "PWS CANCEL RESPONSE", ies := [num "Transaction ID" 7, list "Cell Broadcast Cancelled List" [[num "NR CGI" 7, num "Number of Broadcasts" 0]]] }]
def pwsCancelProcedureSubject : Subject where
  title := "F1AP: PWS Cancel"
  members := [⟨pwsCancelRequestSignallingInGeneral.watch⟩, ⟨pwsCancelRequestPasses.watch⟩, ⟨pwsCancelRequestHandling.watch⟩, ⟨pwsCancelResponseIncludes.watch⟩, ⟨pwsCancelResponseValues.watch⟩, ⟨pwsCancelResponseHandling.watch⟩, ⟨pwsCancelRequestHandlingUnsuccessfully.watch⟩]
  scenario := pwsCancelProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pwsRestartIndicationProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "PWS RESTART INDICATION" { what := "PWS information for cells of the gNB-DU is available if it is needed" },
  knows 2 2 "gNB-DU1" 0 "PWS RESTART INDICATION" { what := "the PWS information of this cell can be loaded again from the CBC if that is needed", ie := ["NR CGI List for Restart List", "NR CGI"], place := [1] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "PWS RESTART INDICATION", ies := [num "Transaction ID" 7, list "NR CGI List for Restart List" [[num "NR CGI" 7]]] }]
def pwsRestartIndicationProcedureSubject : Subject where
  title := "F1AP: PWS Restart Indication"
  members := [⟨pwsRestartIndicationSignallingInGeneral.watch⟩, ⟨pwsRestartIndicationTellsInGeneral.watch⟩, ⟨pwsRestartIndicationPasses.watch⟩]
  scenario := pwsRestartIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pwsFailureIndicationProcedureCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "PWS FAILURE INDICATION" { what := "the PWS operation under way has failed in cells of the gNB-DU" },
  knows 2 2 "gNB-DU1" 0 "PWS FAILURE INDICATION" { what := "the PWS operation that went on in this cell has failed", ie := ["PWS failed NR CGI List", "NR CGI"], place := [1] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "PWS FAILURE INDICATION", ies := [num "Transaction ID" 7, list "PWS failed NR CGI List" [[num "NR CGI" 7, num "Number of Broadcasts" 1]]] }]
def pwsFailureIndicationProcedureSubject : Subject where
  title := "F1AP: PWS Failure Indication"
  members := [⟨pwsFailureIndicationSignallingInGeneral.watch⟩, ⟨pwsFailureIndicationTellsInGeneral.watch⟩, ⟨pwsFailureIndicationPasses.watch⟩]
  scenario := pwsFailureIndicationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def systemInformationDeliveryProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7] },
  does 2 2 "gNB-DU1" 0 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "broadcasts the SystemInformation messages that it names, the Other SI included", ie := ["SIType List"] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7] },
  does 4 4 "gNB-DU1" 0 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "starts the gNB-DU Configuration Update procedure" },
  knows 5 5 "gNB-CU1" 0 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "this identifies the NR cell", ie := ["NR CGI"] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 0 { name := "SYSTEM INFORMATION DELIVERY COMMAND", ies := [num "Transaction ID" 7, num "NR CGI" 7, num "SIType List" 7, num "Confirmed UE ID" 7] },
  knows 7 7 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was added", ie := ["Served Cells To Add List"] },
  knows 8 8 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU serves and that was modified", ie := ["Served Cells To Modify List"] },
  knows 9 9 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every cell that the gNB-DU served and that was deleted", ie := ["Served Cells To Delete List"] },
  knows 10 10 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has every active cell", ie := ["Cells Status List"] },
  knows 11 11 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a POSITIONING SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 12 12 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "some UEs cannot receive the system information by broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 13 13 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "gNB-DU System Information"], place := [1] },
  knows 14 14 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the update follows a SYSTEM INFORMATION DELIVERY COMMAND", ie := ["Dedicated SI Delivery Needed UE List"] },
  knows 15 15 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "RANAC"], place := [1] },
  knows 16 16 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 17 17 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "RANAC"], place := [1] },
  knows 18 18 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], place := [1, 1] },
  knows 19 19 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Add List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 20 20 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "the interface is one of the NG-RAN, not of an en-gNB", ie := ["Served Cells To Modify List", "Served Cell Information", "Supported MBS FSA ID List"], place := [1] },
  knows 21 21 "gNB-DU1" 0 "GNB-DU CONFIGURATION UPDATE" { what := "it has just taken into operational use the data that the message updates" },
  sends 22 22 "gNB-DU1" "gNB-CU1" 0 { name := "GNB-DU CONFIGURATION UPDATE", ies := [num "Transaction ID" 7, list "Served Cells To Add List" [[group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]], num "gNB-DU System Information" 7]], list "Served Cells To Modify List" [[num "Old NR CGI" 7, group "Served Cell Information" [num "NR CGI" 7, num "NR PCI" 1, list "Served PLMNs" [[num "PLMN Identity" 7]], group "FDD" [group "FDD Info" [num "UL FreqInfo" 7, num "DL FreqInfo" 7, num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7]], raw "Measurement Timing Configuration" [1], num "RANAC" 7, list "Broadcast PLMN Identity Info List" [[num "PLMN Identity List" 7, word "NR Cell Identity" "000000000000000000000000000000000000", num "RANAC" 7]], group "NR PRACH Configuration" [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]], list "SUL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15", num "Root Sequence Index" 1]], num "Zero Correlation Zone Config" 1]]], list "Supported MBS FSA ID List" [[raw "MBS Frequency Selection Area Identity" [1, 1, 1]]]]]], list "Served Cells To Delete List" [[num "Old NR CGI" 7]], list "Cells Status List" [[num "NR CGI" 7, num "Service Status" 7]], list "Dedicated SI Delivery Needed UE List" [[num "gNB-CU UE F1AP ID" 7, num "NR CGI" 7]]] }]
def systemInformationDeliveryProcedureSubject : Subject where
  title := "F1AP: System Information Delivery"
  members := [⟨systemInformationDeliveryCommandSignallingInGeneral.watch⟩, ⟨systemInformationDeliveryCommandPasses.watch⟩, ⟨systemInformationDeliveryCommandHandling.watch⟩, ⟨systemInformationDeliveryCommandHandlingAllowed.watch⟩, ⟨gnbDuConfigurationUpdateInWarningIncludes.watch⟩]
  scenario := systemInformationDeliveryProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def pagingProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "PAGING", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, list "Paging Cell List" [[num "NR CGI" 7]]] },
  does 2 2 "gNB-DU1" 0 "PAGING" { what := "pages the UE in this cell", ie := ["Paging Cell List", "NR CGI"], place := [1] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "PAGING", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, list "Paging Cell List" [[num "NR CGI" 7]]] },
  does 4 4 "gNB-DU1" 0 "PAGING" { what := "determines with it the final paging cycle of the UE", ie := ["Paging DRX"] },
  knows 5 5 "gNB-CU1" 0 "PAGING" { what := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX", ie := ["Paging DRX"] },
  knows 6 6 "gNB-CU1" 0 "PAGING" { what := "the SSB beam with this index is recommended for the paging", ie := ["Paging Cell List", "Recommended SSBs List", "SSB Index"], place := [1, 1] },
  knows 7 7 "gNB-CU1" 0 "PAGING" { what := "it is the RAN paging cycle of TS 38.304", ie := ["RAN UE Paging DRX"] },
  knows 8 8 "gNB-CU1" 0 "PAGING" { what := "it is the UE specific paging cycle of TS 38.304", ie := ["CN UE Paging DRX"] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 0 { name := "PAGING", ies := [num "UE Identity Index value" 7, num "RAN UE Paging identity" 7, num "Paging DRX" 7, num "Paging Priority" 7, list "Paging Cell List" [[num "NR CGI" 7, word "Last Used Cell Indication" "true", word "PEI Subgrouping Support Indication" "true", list "Recommended SSBs List" [[num "SSB Index" 1]], word "LP-WUS Subgrouping Support Indication" "true", word "PEI Subgrouping Support Indication - Paging Adaptation" "true", num "LP-WUS Supported Band Information" 7]], num "Paging Origin" 7, num "RAN UE Paging DRX" 7, num "CN UE Paging DRX" 7, num "NR Paging eDRX Information" 7, num "NR Paging eDRX Information for RRC INACTIVE" 7, word "Paging Cause" "voice", num "PEIPS Assistance Information" 7, group "UE Paging Capability" [word "RedCap Indication" "true", word "Paging Adaptation Indication" "supported"], num "Extended UE Identity Index Value" 7, num "Hashed UE Identity Index Value" 7, num "MT-SDT Information" 7, num "NR Paging Long eDRX Information for RRC INACTIVE" 7, num "LP-WUSPS Assistance Information" 7, num "Further Extended UE Identity Index Value" 7] }]
def pagingProcedureSubject : Subject where
  title := "F1AP: Paging"
  members := [⟨pagingSignallingInGeneral.watch⟩, ⟨pagingPasses.watch⟩, ⟨pagingHandling.watch⟩, ⟨pagingMayInclude.watch⟩, ⟨pagingHandlingAllowed.watch⟩]
  scenario := pagingProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem writeReplaceWarningRequestHandlingOrWriteReplaceWarningRequestHandlingAbnormally : Apart writeReplaceWarningRequestHandling writeReplaceWarningRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pwsCancelRequestHandlingOrPwsCancelRequestHandlingUnsuccessfully : Apart pwsCancelRequestHandling pwsCancelRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem systemInformationDeliveryCommandHandlingOrSystemInformationDeliveryCommandHandlingAllowed : Apart systemInformationDeliveryCommandHandling systemInformationDeliveryCommandHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem pagingHandlingOrPagingHandlingAllowed : Apart pagingHandling pagingHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
