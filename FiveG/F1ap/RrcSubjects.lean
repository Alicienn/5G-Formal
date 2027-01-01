import FiveG.F1ap.Rrc

/-! F1AP, RRC messages, warnings and system information: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- One message of each kind. -/
def initialUlRrcMessageTransferCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "INITIAL UL RRC MESSAGE TRANSFER" { what := "this is the cell where the UE is, by its NG-RAN Cell Global Identifier", ie := ["NR CGI"] },
    knows 2 2 "gNB-DU1" 1 "INITIAL UL RRC MESSAGE TRANSFER" { what := "the gNB-DU allocated this C-RNTI", ie := ["C-RNTI"] },
    knows 3 3 "gNB-DU1" 1 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it has at least the configuration of SRB1, and no ReconfigurationWithSync", ie := ["DU to CU RRC Container"] },
    knows 4 4 "gNB-DU1" 1 "INITIAL UL RRC MESSAGE TRANSFER" { what := "the UL-DCCH-Message in it includes an RRCSetupComplete message", ie := ["RRC-Container-RRCSetupComplete"] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 initialUlRrcMessageTransferExample.message,
    knows 6 6 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "what it has of a DL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    knows 7 7 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "the RRC DELIVERY REPORT procedure is requested for the RRC message", ie := ["RRC Delivery Status Request"] },
    knows 8 8 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "SRB0 or SRB1 of the Remote UE is mapped to this Uu Relay RLC channel", ie := ["SRB Mapping Info"] },
    knows 9 9 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "this is the index, in SIB1, of the PLMN or of the NPN", ie := ["PLMN Index NR Assistance Info for Network Sharing"] },
    sends 10 10 "gNB-CU1" "gNB-DU1" 1 dlRrcMessageTransferExample.message,
    does 11 11 "gNB-DU1" 1 "DL RRC MESSAGE TRANSFER" { what := "uses the IE", yes := false, ie := ["PLMN Assistance Info for Network Sharing"] },
    knows 12 12 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "the message is for a CG-SDT" },
    knows 13 13 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "what it has of a UL-DCCH-Message is encapsulated in a PDCP PDU", ie := ["RRC-Container"] },
    sends 14 14 "gNB-DU1" "gNB-CU1" 1 ulRrcMessageTransferExample.message,
    knows 15 15 "gNB-DU1" 1 "RRC DELIVERY REPORT" { what := "this is how the delivery of DL RRC messages went" },
    sends 16 16 "gNB-DU1" "gNB-CU1" 1 rrcDeliveryReportExample.message]
def initialUlRrcMessageTransferSubject : Subject where
  title := "F1AP: INITIAL UL RRC MESSAGE TRANSFER, DL RRC MESSAGE TRANSFER, UL RRC MESSAGE TRANSFER, RRC DELIVERY REPORT"
  members := [⟨initialUlRrcMessageTransferPassage.watch⟩, ⟨initialUlRrcMessageTransferComposition.watch⟩, ⟨initialUlRrcMessageTransferContentAsSaid.watch⟩, ⟨initialUlRrcMessageTransferSaysWhatIsSo.watch⟩, ⟨dlRrcMessageTransferPassage.watch⟩, ⟨dlRrcMessageTransferComposition.watch⟩, ⟨dlRrcMessageTransferContentAsSaid.watch⟩, ⟨dlRrcMessageTransferSaysWhatIsSo.watch⟩, ⟨dlRrcMessageTransferUse.watch⟩, ⟨ulRrcMessageTransferPassage.watch⟩, ⟨ulRrcMessageTransferComposition.watch⟩, ⟨ulRrcMessageTransferContentAsSaid.watch⟩, ⟨ulRrcMessageTransferSaysWhatIsSo.watch⟩, ⟨rrcDeliveryReportPassage.watch⟩, ⟨rrcDeliveryReportComposition.watch⟩, ⟨rrcDeliveryReportSaysWhatIsSo.watch⟩]
  scenario := initialUlRrcMessageTransferCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def writeReplaceWarningRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "WRITE-REPLACE WARNING REQUEST" { what := "it has the system information for public warning of TS 38.331", ie := ["PWS System Information"] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 writeReplaceWarningRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "WRITE-REPLACE WARNING RESPONSE" { what := "the gNB-DU acknowledges the request to start or to overwrite a warning message" },
    knows 4 4 "gNB-DU1" 1 "WRITE-REPLACE WARNING RESPONSE" { what := "these UEs cannot receive the system information that is broadcast", ie := ["Dedicated SI Delivery Needed UE List"] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 writeReplaceWarningResponseExample.message]
def writeReplaceWarningRequestSubject : Subject where
  title := "F1AP: WRITE-REPLACE WARNING REQUEST, WRITE-REPLACE WARNING RESPONSE"
  members := [⟨writeReplaceWarningRequestPassage.watch⟩, ⟨writeReplaceWarningRequestComposition.watch⟩, ⟨writeReplaceWarningRequestSaysWhatIsSo.watch⟩, ⟨writeReplaceWarningResponsePassage.watch⟩, ⟨writeReplaceWarningResponseComposition.watch⟩, ⟨writeReplaceWarningResponseSaysWhatIsSo.watch⟩, ⟨writeReplaceWarningResponseAnswers.watch⟩]
  scenario := writeReplaceWarningRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def pwsCancelRequestCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 pwsCancelRequestExample.message,
    does 2 2 "gNB-DU1" 1 "PWS CANCEL REQUEST" { what := "uses the IE", yes := false, ie := ["Number of Broadcasts Requested"] },
    does 3 3 "gNB-DU1" 1 "PWS CANCEL REQUEST" { what := "uses the IE", yes := false, ie := ["Notification Information"] },
    knows 4 4 "gNB-DU1" 1 "PWS CANCEL RESPONSE" { what := "no valid result is known or available for the cell" },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 pwsCancelResponseExample.message]
def pwsCancelRequestSubject : Subject where
  title := "F1AP: PWS CANCEL REQUEST, PWS CANCEL RESPONSE"
  members := [⟨pwsCancelRequestPassage.watch⟩, ⟨pwsCancelRequestComposition.watch⟩, ⟨pwsCancelRequestUse.watch⟩, ⟨pwsCancelResponsePassage.watch⟩, ⟨pwsCancelResponseComposition.watch⟩, ⟨pwsCancelResponseContentAsSaid.watch⟩, ⟨pwsCancelResponseAnswers.watch⟩]
  scenario := pwsCancelRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def pwsRestartIndicationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "PWS RESTART INDICATION" { what := "PWS information for cells of the gNB-DU is available if it is needed" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 pwsRestartIndicationExample.message,
    knows 3 3 "gNB-DU1" 1 "PWS FAILURE INDICATION" { what := "the PWS operation under way has failed in cells of the gNB-DU" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 pwsFailureIndicationExample.message,
    does 5 5 "gNB-CU1" 1 "PWS FAILURE INDICATION" { what := "uses the IE", yes := false, ie := ["PWS failed NR CGI List", "Number of Broadcasts"], place := [1] },
    knows 6 6 "gNB-CU1" 1 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "this identifies the NR cell", ie := ["NR CGI"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 systemInformationDeliveryCommandExample.message]
def pwsRestartIndicationSubject : Subject where
  title := "F1AP: PWS RESTART INDICATION, PWS FAILURE INDICATION, SYSTEM INFORMATION DELIVERY COMMAND"
  members := [⟨pwsRestartIndicationPassage.watch⟩, ⟨pwsRestartIndicationComposition.watch⟩, ⟨pwsRestartIndicationSaysWhatIsSo.watch⟩, ⟨pwsFailureIndicationPassage.watch⟩, ⟨pwsFailureIndicationComposition.watch⟩, ⟨pwsFailureIndicationSaysWhatIsSo.watch⟩, ⟨pwsFailureIndicationUse.watch⟩, ⟨systemInformationDeliveryCommandPassage.watch⟩, ⟨systemInformationDeliveryCommandComposition.watch⟩, ⟨systemInformationDeliveryCommandSaysWhatIsSo.watch⟩]
  scenario := pwsRestartIndicationCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
