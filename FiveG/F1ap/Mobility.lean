import FiveG.F1ap.MobilityTables

/-! F1AP, activity, mobility and CSI-RS coordination of the UE: the rules of 38.473 9.2.2.12 to 9.2.2.21. For each message: who sends it to whom; its table; then, where the clause says it, when an IE is there, what an IE contains, what the message says, what the receiver does with an IE, and what the message answers. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.2.12 UE INACTIVITY NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev ueInactivityNotificationPassage : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ueInactivityNotificationExample
  broken := { ueInactivityNotificationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationPassage.watch : Watch ueInactivityNotificationPassage where read := sent "UE INACTIVITY NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev ueInactivityNotificationComposition : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := ueInactivityNotificationTable.missing x.ies = [] ∧ ueInactivityNotificationTable.outside x.ies = [] ∧ ueInactivityNotificationTable.invalid x.ies = [] ∧ ueInactivityNotificationTable.misassigned x.criticality = []
  respected := ueInactivityNotificationExample
  broken := { ueInactivityNotificationExample with ies := ueInactivityNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationComposition.watch : Watch ueInactivityNotificationComposition where read := sent "UE INACTIVITY NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev ueInactivityNotificationSaysWhatIsSo : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueInactivityNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said ueInactivityNotificationMeanings, s.2 = s.1
  respected := ueInactivityNotificationExample
  broken := { ueInactivityNotificationExample with facts := [{ what := "for this reason, the end of the SDT under way is asked for", yes := false, ie := ["SDT Termination Request"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationSaysWhatIsSo.watch : Watch ueInactivityNotificationSaysWhatIsSo where read := sent "UE INACTIVITY NOTIFICATION"

/-! ## 9.2.2.13 NOTIFY -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev notifyPassage : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "9.2.2.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := notifyExample
  broken := { notifyExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyPassage.watch : Watch notifyPassage where read := sent "NOTIFY"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev notifyComposition : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "9.2.2.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := notifyTable.missing x.ies = [] ∧ notifyTable.outside x.ies = [] ∧ notifyTable.invalid x.ies = [] ∧ notifyTable.misassigned x.criticality = []
  respected := notifyExample
  broken := { notifyExample with ies := notifyExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifyComposition.watch : Watch notifyComposition where read := sent "NOTIFY"

/-- What the message says is so for its sender. -/
abbrev notifySaysWhatIsSo : Rule (MessageSent "NOTIFY") where
  sources := [⟨"38.473", "9.2.2.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said notifyMeanings ≠ []
  demands x := ∀ s ∈ x.said notifyMeanings, s.2 = s.1
  respected := notifyExample
  broken := { notifyExample with facts := [{ what := "the QoS of established DRBs with notification control is no longer fulfilled, or is fulfilled again", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifySaysWhatIsSo.watch : Watch notifySaysWhatIsSo where read := sent "NOTIFY"

/-! ## 9.2.2.14 ACCESS SUCCESS -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev accessSuccessPassage : Rule (MessageSent "ACCESS SUCCESS") where
  sources := [⟨"38.473", "9.2.2.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := accessSuccessExample
  broken := { accessSuccessExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessPassage.watch : Watch accessSuccessPassage where read := sent "ACCESS SUCCESS"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev accessSuccessComposition : Rule (MessageSent "ACCESS SUCCESS") where
  sources := [⟨"38.473", "9.2.2.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := accessSuccessTable.missing x.ies = [] ∧ accessSuccessTable.outside x.ies = [] ∧ accessSuccessTable.invalid x.ies = [] ∧ accessSuccessTable.misassigned x.criticality = []
  respected := accessSuccessExample
  broken := { accessSuccessExample with ies := accessSuccessExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessComposition.watch : Watch accessSuccessComposition where read := sent "ACCESS SUCCESS"

/-- What the message says is so for its sender. -/
abbrev accessSuccessSaysWhatIsSo : Rule (MessageSent "ACCESS SUCCESS") where
  sources := [⟨"38.473", "9.2.2.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said accessSuccessMeanings ≠ []
  demands x := ∀ s ∈ x.said accessSuccessMeanings, s.2 = s.1
  respected := accessSuccessExample
  broken := { accessSuccessExample with facts := [{ what := "the UE has successfully accessed this cell", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSuccessSaysWhatIsSo.watch : Watch accessSuccessSaysWhatIsSo where read := sent "ACCESS SUCCESS"

/-! ## 9.2.2.15 DU-CU CELL SWITCH NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuCellSwitchNotificationPassage : Rule (MessageSent "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuCellSwitchNotificationExample
  broken := { duCuCellSwitchNotificationExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationPassage.watch : Watch duCuCellSwitchNotificationPassage where read := sent "DU-CU CELL SWITCH NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev duCuCellSwitchNotificationComposition : Rule (MessageSent "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := duCuCellSwitchNotificationTable.missing x.ies = [] ∧ duCuCellSwitchNotificationTable.outside x.ies = [] ∧ duCuCellSwitchNotificationTable.invalid x.ies = [] ∧ duCuCellSwitchNotificationTable.misassigned x.criticality = []
  respected := duCuCellSwitchNotificationExample
  broken := { duCuCellSwitchNotificationExample with ies := duCuCellSwitchNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationComposition.watch : Watch duCuCellSwitchNotificationComposition where read := sent "DU-CU CELL SWITCH NOTIFICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev duCuCellSwitchNotificationContentAsSaid : Rule (MessageSent "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duCuCellSwitchNotificationContents, c.cases x ≠ []
  demands x := x.misfilled duCuCellSwitchNotificationContents = []
  respected := duCuCellSwitchNotificationExample
  broken := { duCuCellSwitchNotificationExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationContentAsSaid.watch : Watch duCuCellSwitchNotificationContentAsSaid where read := sent "DU-CU CELL SWITCH NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev duCuCellSwitchNotificationSaysWhatIsSo : Rule (MessageSent "DU-CU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.15"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuCellSwitchNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said duCuCellSwitchNotificationMeanings, s.2 = s.1
  respected := duCuCellSwitchNotificationExample
  broken := { duCuCellSwitchNotificationExample with facts := [{ what := "the cell switch command to the UE is initiated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCellSwitchNotificationSaysWhatIsSo.watch : Watch duCuCellSwitchNotificationSaysWhatIsSo where read := sent "DU-CU CELL SWITCH NOTIFICATION"

/-! ## 9.2.2.16 CU-DU CELL SWITCH NOTIFICATION -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuCellSwitchNotificationPassage : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuCellSwitchNotificationExample
  broken := { cuDuCellSwitchNotificationExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationPassage.watch : Watch cuDuCellSwitchNotificationPassage where read := sent "CU-DU CELL SWITCH NOTIFICATION"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/21 in problems.json. -/
abbrev cuDuCellSwitchNotificationComposition : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := cuDuCellSwitchNotificationTable.missing x.ies = [] ∧ cuDuCellSwitchNotificationTable.outside x.ies = [] ∧ cuDuCellSwitchNotificationTable.invalid x.ies = [] ∧ cuDuCellSwitchNotificationTable.misassigned x.criticality = []
  respected := cuDuCellSwitchNotificationExample
  broken := { cuDuCellSwitchNotificationExample with ies := cuDuCellSwitchNotificationExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationComposition.watch : Watch cuDuCellSwitchNotificationComposition where read := sent "CU-DU CELL SWITCH NOTIFICATION"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev cuDuCellSwitchNotificationContentAsSaid : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuDuCellSwitchNotificationContents, c.cases x ≠ []
  demands x := x.misfilled cuDuCellSwitchNotificationContents = []
  respected := cuDuCellSwitchNotificationExample
  broken := { cuDuCellSwitchNotificationExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cell ID" 7, group "LTM Cell Switch Information" [group "Joint or DL TCI State ID" [group "something else" []]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationContentAsSaid.watch : Watch cuDuCellSwitchNotificationContentAsSaid where read := sent "CU-DU CELL SWITCH NOTIFICATION"

/-- What the message says is so for its sender. -/
abbrev cuDuCellSwitchNotificationSaysWhatIsSo : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuCellSwitchNotificationMeanings ≠ []
  demands x := ∀ s ∈ x.said cuDuCellSwitchNotificationMeanings, s.2 = s.1
  respected := cuDuCellSwitchNotificationExample
  broken := { cuDuCellSwitchNotificationExample with facts := [{ what := "the cell switch command to the UE is initiated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCellSwitchNotificationSaysWhatIsSo.watch : Watch cuDuCellSwitchNotificationSaysWhatIsSo where read := sent "CU-DU CELL SWITCH NOTIFICATION"

/-! ## 9.2.2.17 CU-DU MOBILITY INITIATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuMobilityInitiationRequestPassage : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuMobilityInitiationRequestExample
  broken := { cuDuMobilityInitiationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestPassage.watch : Watch cuDuMobilityInitiationRequestPassage where read := sent "CU-DU MOBILITY INITIATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/22 in problems.json. -/
abbrev cuDuMobilityInitiationRequestComposition : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := cuDuMobilityInitiationRequestTable.missing x.ies = [] ∧ cuDuMobilityInitiationRequestTable.outside x.ies = [] ∧ cuDuMobilityInitiationRequestTable.invalid x.ies = [] ∧ cuDuMobilityInitiationRequestTable.misassigned x.criticality = []
  respected := cuDuMobilityInitiationRequestExample
  broken := { cuDuMobilityInitiationRequestExample with ies := cuDuMobilityInitiationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestComposition.watch : Watch cuDuMobilityInitiationRequestComposition where read := sent "CU-DU MOBILITY INITIATION REQUEST"

/-- An IE with a condition is there when the condition holds, unless the text only allows it then, and is not there when it does not hold. -/
abbrev cuDuMobilityInitiationRequestIesInTheirCase : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuDuMobilityInitiationRequestConditions, c.cases x ≠ []
  demands x := x.withheld cuDuMobilityInitiationRequestConditions = [] ∧ x.uncalled cuDuMobilityInitiationRequestConditions = []
  respected := cuDuMobilityInitiationRequestExample
  broken := { cuDuMobilityInitiationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Mobility Trigger" [word "Triggering Indication" "00100000"]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestIesInTheirCase.watch : Watch cuDuMobilityInitiationRequestIesInTheirCase where read := sent "CU-DU MOBILITY INITIATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev cuDuMobilityInitiationRequestSaysWhatIsSo : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuMobilityInitiationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said cuDuMobilityInitiationRequestMeanings, s.2 = s.1
  respected := cuDuMobilityInitiationRequestExample
  broken := { cuDuMobilityInitiationRequestExample with facts := [{ what := "the procedure is triggered for an early UL synchronisation", yes := false, ie := ["Mobility Trigger", "Triggering Indication"] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestSaysWhatIsSo.watch : Watch cuDuMobilityInitiationRequestSaysWhatIsSo where read := sent "CU-DU MOBILITY INITIATION REQUEST"

/-! ## 9.2.2.18 DU-CU CSI-RS COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuCsiRsCoordinationRequestPassage : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := duCuCsiRsCoordinationRequestExample
  broken := { duCuCsiRsCoordinationRequestExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestPassage.watch : Watch duCuCsiRsCoordinationRequestPassage where read := sent "DU-CU CSI-RS COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev duCuCsiRsCoordinationRequestComposition : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := duCuCsiRsCoordinationRequestTable.missing x.ies = [] ∧ duCuCsiRsCoordinationRequestTable.outside x.ies = [] ∧ duCuCsiRsCoordinationRequestTable.invalid x.ies = [] ∧ duCuCsiRsCoordinationRequestTable.misassigned x.criticality = []
  respected := duCuCsiRsCoordinationRequestExample
  broken := { duCuCsiRsCoordinationRequestExample with ies := duCuCsiRsCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestComposition.watch : Watch duCuCsiRsCoordinationRequestComposition where read := sent "DU-CU CSI-RS COORDINATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev duCuCsiRsCoordinationRequestContentAsSaid : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ duCuCsiRsCoordinationRequestContents, c.cases x ≠ []
  demands x := x.misfilled duCuCsiRsCoordinationRequestContents = []
  respected := duCuCsiRsCoordinationRequestExample
  broken := { duCuCsiRsCoordinationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Resource Coordination List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "something else" []]]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestContentAsSaid.watch : Watch duCuCsiRsCoordinationRequestContentAsSaid where read := sent "DU-CU CSI-RS COORDINATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev duCuCsiRsCoordinationRequestSaysWhatIsSo : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuCsiRsCoordinationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said duCuCsiRsCoordinationRequestMeanings, s.2 = s.1
  respected := duCuCsiRsCoordinationRequestExample
  broken := { duCuCsiRsCoordinationRequestExample with facts := [{ what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", yes := false, ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestSaysWhatIsSo.watch : Watch duCuCsiRsCoordinationRequestSaysWhatIsSo where read := sent "DU-CU CSI-RS COORDINATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev duCuCsiRsCoordinationRequestUse : Rule (Handled "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.due duCuCsiRsCoordinationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due duCuCsiRsCoordinationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-CU", duCuCsiRsCoordinationRequestExample.ies, { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] }⟩
  broken := ⟨"gNB-CU", duCuCsiRsCoordinationRequestExample.ies, { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", yes := false, ie := ["CSI-RS Resource Coordination List", "TCI State Information List"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestUse.watch : Watch duCuCsiRsCoordinationRequestUse where read := handled "DU-CU CSI-RS COORDINATION REQUEST"

/-! ## 9.2.2.19 DU-CU CSI-RS COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev duCuCsiRsCoordinationResponsePassage : Rule (MessageSent "DU-CU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := duCuCsiRsCoordinationResponseExample
  broken := { duCuCsiRsCoordinationResponseExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationResponsePassage.watch : Watch duCuCsiRsCoordinationResponsePassage where read := sent "DU-CU CSI-RS COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev duCuCsiRsCoordinationResponseComposition : Rule (MessageSent "DU-CU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := duCuCsiRsCoordinationResponseTable.missing x.ies = [] ∧ duCuCsiRsCoordinationResponseTable.outside x.ies = [] ∧ duCuCsiRsCoordinationResponseTable.invalid x.ies = [] ∧ duCuCsiRsCoordinationResponseTable.misassigned x.criticality = []
  respected := duCuCsiRsCoordinationResponseExample
  broken := { duCuCsiRsCoordinationResponseExample with ies := duCuCsiRsCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationResponseComposition.watch : Watch duCuCsiRsCoordinationResponseComposition where read := sent "DU-CU CSI-RS COORDINATION RESPONSE"

/-! ## 9.2.2.20 CU-DU CSI-RS COORDINATION REQUEST -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuCsiRsCoordinationRequestPassage : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := cuDuCsiRsCoordinationRequestExample
  broken := { cuDuCsiRsCoordinationRequestExample with target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestPassage.watch : Watch cuDuCsiRsCoordinationRequestPassage where read := sent "CU-DU CSI-RS COORDINATION REQUEST"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. -/
abbrev cuDuCsiRsCoordinationRequestComposition : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := cuDuCsiRsCoordinationRequestTable.missing x.ies = [] ∧ cuDuCsiRsCoordinationRequestTable.outside x.ies = [] ∧ cuDuCsiRsCoordinationRequestTable.invalid x.ies = [] ∧ cuDuCsiRsCoordinationRequestTable.misassigned x.criticality = []
  respected := cuDuCsiRsCoordinationRequestExample
  broken := { cuDuCsiRsCoordinationRequestExample with ies := cuDuCsiRsCoordinationRequestExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestComposition.watch : Watch cuDuCsiRsCoordinationRequestComposition where read := sent "CU-DU CSI-RS COORDINATION REQUEST"

/-- What is in an IE, and the values that it takes, are as the semantics column says. -/
abbrev cuDuCsiRsCoordinationRequestContentAsSaid : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := ∃ c ∈ cuDuCsiRsCoordinationRequestContents, c.cases x ≠ []
  demands x := x.misfilled cuDuCsiRsCoordinationRequestContents = []
  respected := cuDuCsiRsCoordinationRequestExample
  broken := { cuDuCsiRsCoordinationRequestExample with ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, list "CSI-RS Coordination Request List" [[num "LTM CSI Resource Configuration ID" 1, word "Transmission Request" "activate", list "TCI State Information List" [[group "Joint or DL TCI State ID" [group "something else" []]]]]]], facts := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestContentAsSaid.watch : Watch cuDuCsiRsCoordinationRequestContentAsSaid where read := sent "CU-DU CSI-RS COORDINATION REQUEST"

/-- What the message says is so for its sender. -/
abbrev cuDuCsiRsCoordinationRequestSaysWhatIsSo : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuCsiRsCoordinationRequestMeanings ≠ []
  demands x := ∀ s ∈ x.said cuDuCsiRsCoordinationRequestMeanings, s.2 = s.1
  respected := cuDuCsiRsCoordinationRequestExample
  broken := { cuDuCsiRsCoordinationRequestExample with facts := [{ what := "the semi-persistent CSI-RS resource is transmitted in these TCI states", yes := false, ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestSaysWhatIsSo.watch : Watch cuDuCsiRsCoordinationRequestSaysWhatIsSo where read := sent "CU-DU CSI-RS COORDINATION REQUEST"

/-- What the receiver does with an IE, or does not do, as the semantics column says. -/
abbrev cuDuCsiRsCoordinationRequestUse : Rule (Handled "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due cuDuCsiRsCoordinationRequestDuties ≠ []
  demands x := ∀ yes ∈ x.due cuDuCsiRsCoordinationRequestDuties, x.deed.yes = yes
  respected := ⟨"gNB-DU", cuDuCsiRsCoordinationRequestExample.ies, { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] }⟩
  broken := ⟨"gNB-DU", cuDuCsiRsCoordinationRequestExample.ies, { what := "maps the CSI-RS resource of the LTM CSI Resource Configuration ID IE to the TCI state as TS 38.321 defines", yes := false, ie := ["CSI-RS Coordination Request List", "TCI State Information List"], place := [1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestUse.watch : Watch cuDuCsiRsCoordinationRequestUse where read := handled "CU-DU CSI-RS COORDINATION REQUEST"

/-! ## 9.2.2.21 CU-DU CSI-RS COORDINATION RESPONSE -/

/-- Between which nodes this message goes, and in which direction. -/
abbrev cuDuCsiRsCoordinationResponsePassage : Rule (MessageSent "CU-DU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := cuDuCsiRsCoordinationResponseExample
  broken := { cuDuCsiRsCoordinationResponseExample with target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationResponsePassage.watch : Watch cuDuCsiRsCoordinationResponsePassage where read := sent "CU-DU CSI-RS COORDINATION RESPONSE"

/-- The message has every mandatory row of its table, no row more often than its range allows nor fewer items than it asks for, no value outside its type, and, where it gives a criticality, the one assigned to the row. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/5 in problems.json. -/
abbrev cuDuCsiRsCoordinationResponseComposition : Rule (MessageSent "CU-DU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.21"⟩, ⟨"38.473", "9.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := cuDuCsiRsCoordinationResponseTable.missing x.ies = [] ∧ cuDuCsiRsCoordinationResponseTable.outside x.ies = [] ∧ cuDuCsiRsCoordinationResponseTable.invalid x.ies = [] ∧ cuDuCsiRsCoordinationResponseTable.misassigned x.criticality = []
  respected := cuDuCsiRsCoordinationResponseExample
  broken := { cuDuCsiRsCoordinationResponseExample with ies := cuDuCsiRsCoordinationResponseExample.ies.drop 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationResponseComposition.watch : Watch cuDuCsiRsCoordinationResponseComposition where read := sent "CU-DU CSI-RS COORDINATION RESPONSE"

end FiveG.F1ap
