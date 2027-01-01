import FiveG.F1ap.ProceduresUeEvents

/-! F1AP, what the two nodes tell each other about a UE: activity, quality, cells and beams: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def ueInactivityNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "UE INACTIVITY NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"] },
  finds 2 2 "gNB-CU1" 1 "UE INACTIVITY NOTIFICATION" { what := "supports it", ie := ["SDT Termination Request"] },
  does 3 3 "gNB-CU1" 1 "UE INACTIVITY NOTIFICATION" { what := "considers that the gNB-DU asks to end the SDT transaction of the UE, and acts as TS 38.300 says", ie := ["SDT Termination Request"] },
  knows 4 4 "gNB-DU1" 1 "UE INACTIVITY NOTIFICATION" { what := "for this reason, the end of the SDT under way is asked for", ie := ["SDT Termination Request"] },
  knows 5 5 "gNB-DU1" 1 "UE INACTIVITY NOTIFICATION" { what := "it tells of an event in the activity of the UE, or asks to end an SDT session" },
  sends 6 6 "gNB-DU1" "gNB-CU1" 1 { name := "UE INACTIVITY NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Activity List" [[num "DRB ID" 7, word "DRB Activity" "Active"]], word "SDT Termination Request" "radio link problem"] }]
def ueInactivityNotificationProcedureSubject : Subject where
  title := "F1AP: UE Inactivity Notification"
  members := [⟨ueInactivityNotificationSignallingInGeneral.watch⟩, ⟨ueInactivityNotificationTellsInGeneral.watch⟩, ⟨ueInactivityNotificationPasses.watch⟩, ⟨ueInactivityNotificationIncludes.watch⟩, ⟨ueInactivityNotificationHandling.watch⟩]
  scenario := ueInactivityNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def notifyProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "NOTIFY", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled"]]] },
  does 2 2 "gNB-CU1" 1 "NOTIFY" { what := "finds out which PDU sessions and QoS flows are concerned", ie := ["DRB Notify List", "DRB ID"], place := [1] },
  knows 3 3 "gNB-DU1" 1 "NOTIFY" { what := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again" },
  knows 4 4 "gNB-DU1" 1 "NOTIFY" { what := "this alternative set of QoS parameters is the one fulfilled now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
  knows 5 5 "gNB-DU1" 1 "NOTIFY" { what := "the NG-RAN cannot fulfil even the lowest alternative set of parameters", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
  knows 6 6 "gNB-DU1" 1 "NOTIFY" { what := "it is a GBR DRB with notification control whose QoS is no longer fulfilled, or is fulfilled again", ie := ["DRB Notify List", "DRB ID"], place := [1] },
  knows 7 7 "gNB-DU1" 1 "NOTIFY" { what := "it has all the GBR DRBs with notification control whose QoS has come to be fulfilled or not fulfilled", ie := ["DRB Notify List"] },
  knows 8 8 "gNB-DU1" 1 "NOTIFY" { what := "it is an alternative set of QoS parameters that the gNB-DU can fulfil now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
  sends 9 9 "gNB-DU1" "gNB-CU1" 1 { name := "NOTIFY", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "DRB Notify List" [[num "DRB ID" 7, word "Notification Cause" "Fulfilled", num "Current QoS Parameters Set Index" 0, num "TSC Traffic Characteristics Feedback" 7]]] }]
def notifyProcedureSubject : Subject where
  title := "F1AP: Notify"
  members := [⟨notifySignallingInGeneral.watch⟩, ⟨notifyPasses.watch⟩, ⟨notifyTells.watch⟩, ⟨notifyMayInclude.watch⟩, ⟨notifyHandlingAllowed.watch⟩]
  scenario := notifyProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def accessSuccessProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "ACCESS SUCCESS", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7] },
  finds 2 2 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "the context that the message names exists", ie := ["NR CGI"] },
  does 3 3 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "considers that the UE has accessed this cell of the gNB-DU", ie := ["NR CGI"] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "ACCESS SUCCESS", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7] },
  finds 5 5 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "the UE has other signalling connections, or other candidate gNB-DUs" },
  does 6 6 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "starts the UE Context Release procedure towards them" },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "ACCESS SUCCESS", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7] },
  finds 8 8 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "the context that the message names exists", yes := false },
  does 9 9 "gNB-CU1" 1 "ACCESS SUCCESS" { what := "ignores the message" },
  knows 10 10 "gNB-DU1" 1 "ACCESS SUCCESS" { what := "the UE has successfully accessed this cell" },
  sends 11 11 "gNB-DU1" "gNB-CU1" 1 { name := "ACCESS SUCCESS", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "NR CGI" 7] }]
def accessSuccessProcedureSubject : Subject where
  title := "F1AP: Access Success"
  members := [⟨accessSuccessSignallingInGeneral.watch⟩, ⟨accessSuccessPasses.watch⟩, ⟨accessSuccessHandling.watch⟩, ⟨accessSuccessHandlingAllowed.watch⟩, ⟨accessSuccessHandlingAbnormally.watch⟩]
  scenario := accessSuccessProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def duCuCellSwitchNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "DU-CU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7] },
  finds 2 2 "gNB-CU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "supports it", ie := ["Cell ID"] },
  does 3 3 "gNB-CU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "considers that the UE was sent a command to switch to this cell", ie := ["Cell ID"] },
  knows 4 4 "gNB-DU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
  knows 5 5 "gNB-DU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 1 { name := "DU-CU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]] }]
def duCuCellSwitchNotificationProcedureSubject : Subject where
  title := "F1AP: DU-CU Cell Switch Notification"
  members := [⟨duCuCellSwitchNotificationSignallingInGeneral.watch⟩, ⟨duCuCellSwitchNotificationPasses.watch⟩, ⟨duCuCellSwitchNotificationHandling.watch⟩]
  scenario := duCuCellSwitchNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cuDuCellSwitchNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7] },
  finds 2 2 "gNB-DU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "supports it", ie := ["Cell ID"] },
  does 3 3 "gNB-DU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "considers that the UE was sent a command to switch to this cell", ie := ["Cell ID"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "Last Visited LTM Cells" [list "Last Visited LTM Cell List" [[num "Cell ID" 7, num "Time UE Stayed in Cell" 1]], word "Mobility Issue" "ping-pong"]] },
  does 5 5 "gNB-DU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "takes it into account to solve the mobility problem that the gNB-CU has detected", ie := ["Last Visited LTM Cells", "Mobility Issue"] },
  knows 6 6 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
  knows 7 7 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "TCI-StateId" []], group "UL TCI State ID" [group "TCI-UL-StateId" []]], list "TA Information List" [[num "Candidate Cell ID" 7, num "TA Value" 1, group "Tag ID Pointer" [group "tag-Id-ptr" []]]]] }]
def cuDuCellSwitchNotificationProcedureSubject : Subject where
  title := "F1AP: CU-DU Cell Switch Notification"
  members := [⟨cuDuCellSwitchNotificationSignallingInGeneral.watch⟩, ⟨cuDuCellSwitchNotificationPasses.watch⟩, ⟨cuDuCellSwitchNotificationHandling.watch⟩, ⟨cuDuCellSwitchNotificationHandlingAllowed.watch⟩]
  scenario := cuDuCellSwitchNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cuDuMobilityInitiationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]] },
  finds 2 2 "gNB-DU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "all the bits of the Triggering Indication are 0", yes := false, ie := ["Mobility Trigger"] },
  does 3 3 "gNB-DU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "triggers the LTM procedures that it indicates", ie := ["Mobility Trigger"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00000000"]] },
  finds 5 5 "gNB-DU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "all the bits of the Triggering Indication are 0", ie := ["Mobility Trigger", "Triggering Indication"] },
  does 6 6 "gNB-DU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "sends an ERROR INDICATION with an appropriate cause", ie := ["Mobility Trigger", "Triggering Indication"] },
  knows 7 7 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for an early UL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
  knows 8 8 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for an early DL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
  knows 9 9 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for a cell switch", ie := ["Mobility Trigger", "Triggering Indication"] },
  knows 10 10 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the mobility is a conditional LTM", ie := ["Mobility Trigger"] },
  knows 11 11 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "it triggers the early synchronisation for the UE", ie := ["Mobility Trigger"] },
  sends 12 12 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "11100000", group "Cell Switch Information" [num "Candidate Cell with Beam Information" 7], group "Early UL Sync Information" [num "Candidate Cell with Beam Information List" 7], group "Early DL Sync Information" [num "Candidate Cell with Beam Information List" 7]]] }]
def cuDuMobilityInitiationProcedureSubject : Subject where
  title := "F1AP: CU-DU Mobility Initiation"
  members := [⟨cuDuMobilityInitiationRequestSignallingInGeneral.watch⟩, ⟨cuDuMobilityInitiationRequestTellsInGeneral.watch⟩, ⟨cuDuMobilityInitiationRequestPasses.watch⟩, ⟨cuDuMobilityInitiationRequestHandling.watch⟩, ⟨cuDuMobilityInitiationRequestHandlingAbnormally.watch⟩]
  scenario := cuDuMobilityInitiationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def duCuCsiRsCoordinationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "DU-CU CSI-RS COORDINATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]] },
  finds 2 2 "gNB-CU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "supports it", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"] },
  does 3 3 "gNB-CU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "uses it to activate the Semi-Persistent CSI-RS", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] },
  knows 4 4 "gNB-DU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 1 { name := "DU-CU CSI-RS COORDINATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]] }]
def duCuCsiRsCoordinationProcedureSubject : Subject where
  title := "F1AP: DU-CU CSI-RS Coordination"
  members := [⟨duCuCsiRsCoordinationRequestSignallingInGeneral.watch⟩, ⟨duCuCsiRsCoordinationRequestPasses.watch⟩, ⟨duCuCsiRsCoordinationRequestHandling.watch⟩]
  scenario := duCuCsiRsCoordinationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def cuDuCsiRsCoordinationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CSI-RS COORDINATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[raw "Joint or DL TCI State ID" [1]]]]]] },
  finds 2 2 "gNB-DU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "supports it", ie := ["CSI-RS Coordination Request List", "TCI State Information List"] },
  does 3 3 "gNB-DU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "uses it to activate the Semi-Persistent CSI-RS", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] },
  knows 4 4 "gNB-CU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "CU-DU CSI-RS COORDINATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "TCI-StateId" []]]]]]] }]
def cuDuCsiRsCoordinationProcedureSubject : Subject where
  title := "F1AP: CU-DU CSI-RS Coordination"
  members := [⟨cuDuCsiRsCoordinationRequestSignallingInGeneral.watch⟩, ⟨cuDuCsiRsCoordinationRequestPasses.watch⟩, ⟨cuDuCsiRsCoordinationRequestHandling.watch⟩]
  scenario := cuDuCsiRsCoordinationProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem accessSuccessHandlingOrAccessSuccessHandlingAllowed : Apart accessSuccessHandling accessSuccessHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem accessSuccessHandlingOrAccessSuccessHandlingAbnormally : Apart accessSuccessHandling accessSuccessHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem accessSuccessHandlingAllowedOrAccessSuccessHandlingAbnormally : Apart accessSuccessHandlingAllowed accessSuccessHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem cuDuCellSwitchNotificationHandlingOrCuDuCellSwitchNotificationHandlingAllowed : Apart cuDuCellSwitchNotificationHandling cuDuCellSwitchNotificationHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem cuDuMobilityInitiationRequestHandlingOrCuDuMobilityInitiationRequestHandlingAbnormally : Apart cuDuMobilityInitiationRequestHandling cuDuMobilityInitiationRequestHandlingAbnormally := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
