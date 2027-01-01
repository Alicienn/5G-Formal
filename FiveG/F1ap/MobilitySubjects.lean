import FiveG.F1ap.Mobility

/-! F1AP, activity, mobility and CSI-RS coordination of the UE: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- One message of each kind. -/
def ueInactivityNotificationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "UE INACTIVITY NOTIFICATION" { what := "for this reason, the end of the SDT under way is asked for", ie := ["SDT Termination Request"] },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 ueInactivityNotificationExample.message,
    knows 3 3 "gNB-DU1" 1 "NOTIFY" { what := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again" },
    knows 4 4 "gNB-DU1" 1 "NOTIFY" { what := "this alternative set of QoS parameters is the one fulfilled now", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
    knows 5 5 "gNB-DU1" 1 "NOTIFY" { what := "the NG-RAN cannot fulfil even the lowest alternative set of parameters", ie := ["DRB Notify List", "Current QoS Parameters Set Index"], place := [1] },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 notifyExample.message,
    knows 7 7 "gNB-DU1" 1 "ACCESS SUCCESS" { what := "the UE has successfully accessed this cell" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 accessSuccessExample.message,
    knows 9 9 "gNB-DU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
    knows 10 10 "gNB-DU1" 1 "DU-CU CELL SWITCH NOTIFICATION" { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 1 duCuCellSwitchNotificationExample.message]
def ueInactivityNotificationSubject : Subject where
  title := "F1AP: UE INACTIVITY NOTIFICATION, NOTIFY, ACCESS SUCCESS, DU-CU CELL SWITCH NOTIFICATION"
  members := [⟨ueInactivityNotificationPassage.watch⟩, ⟨ueInactivityNotificationComposition.watch⟩, ⟨ueInactivityNotificationSaysWhatIsSo.watch⟩, ⟨notifyPassage.watch⟩, ⟨notifyComposition.watch⟩, ⟨notifySaysWhatIsSo.watch⟩, ⟨accessSuccessPassage.watch⟩, ⟨accessSuccessComposition.watch⟩, ⟨accessSuccessSaysWhatIsSo.watch⟩, ⟨duCuCellSwitchNotificationPassage.watch⟩, ⟨duCuCellSwitchNotificationComposition.watch⟩, ⟨duCuCellSwitchNotificationContentAsSaid.watch⟩, ⟨duCuCellSwitchNotificationSaysWhatIsSo.watch⟩]
  scenario := ueInactivityNotificationCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def cuDuCellSwitchNotificationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
    knows 2 2 "gNB-CU1" 1 "CU-DU CELL SWITCH NOTIFICATION" { what := "this is the TA value that TS 38.213 defines", ie := ["TA Information List", "TA Value"], place := [1] },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 cuDuCellSwitchNotificationExample.message,
    knows 4 4 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for an early UL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
    knows 5 5 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for an early DL synchronisation", ie := ["Mobility Trigger", "Triggering Indication"] },
    knows 6 6 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the procedure is triggered for a cell switch", ie := ["Mobility Trigger", "Triggering Indication"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 cuDuMobilityInitiationRequestExample.message,
    knows 8 8 "gNB-DU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 duCuCsiRsCoordinationRequestExample.message,
    does 10 10 "gNB-CU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 duCuCsiRsCoordinationResponseExample.message]
def cuDuCellSwitchNotificationSubject : Subject where
  title := "F1AP: CU-DU CELL SWITCH NOTIFICATION, CU-DU MOBILITY INITIATION REQUEST, DU-CU CSI-RS COORDINATION REQUEST, DU-CU CSI-RS COORDINATION RESPONSE"
  members := [⟨cuDuCellSwitchNotificationPassage.watch⟩, ⟨cuDuCellSwitchNotificationComposition.watch⟩, ⟨cuDuCellSwitchNotificationContentAsSaid.watch⟩, ⟨cuDuCellSwitchNotificationSaysWhatIsSo.watch⟩, ⟨cuDuMobilityInitiationRequestPassage.watch⟩, ⟨cuDuMobilityInitiationRequestComposition.watch⟩, ⟨cuDuMobilityInitiationRequestIesInTheirCase.watch⟩, ⟨cuDuMobilityInitiationRequestSaysWhatIsSo.watch⟩, ⟨duCuCsiRsCoordinationRequestPassage.watch⟩, ⟨duCuCsiRsCoordinationRequestComposition.watch⟩, ⟨duCuCsiRsCoordinationRequestContentAsSaid.watch⟩, ⟨duCuCsiRsCoordinationRequestSaysWhatIsSo.watch⟩, ⟨duCuCsiRsCoordinationRequestUse.watch⟩, ⟨duCuCsiRsCoordinationResponsePassage.watch⟩, ⟨duCuCsiRsCoordinationResponseComposition.watch⟩]
  scenario := cuDuCellSwitchNotificationCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def cuDuCsiRsCoordinationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 cuDuCsiRsCoordinationRequestExample.message,
    does 3 3 "gNB-DU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 cuDuCsiRsCoordinationResponseExample.message]
def cuDuCsiRsCoordinationRequestSubject : Subject where
  title := "F1AP: CU-DU CSI-RS COORDINATION REQUEST, CU-DU CSI-RS COORDINATION RESPONSE"
  members := [⟨cuDuCsiRsCoordinationRequestPassage.watch⟩, ⟨cuDuCsiRsCoordinationRequestComposition.watch⟩, ⟨cuDuCsiRsCoordinationRequestContentAsSaid.watch⟩, ⟨cuDuCsiRsCoordinationRequestSaysWhatIsSo.watch⟩, ⟨cuDuCsiRsCoordinationRequestUse.watch⟩, ⟨cuDuCsiRsCoordinationResponsePassage.watch⟩, ⟨cuDuCsiRsCoordinationResponseComposition.watch⟩]
  scenario := cuDuCsiRsCoordinationRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
