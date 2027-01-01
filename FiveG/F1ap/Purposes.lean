import FiveG.F1ap.ContextTables
import FiveG.F1ap.CoordinationTables
import FiveG.F1ap.IabTables
import FiveG.F1ap.InterfaceTables
import FiveG.F1ap.MobilityTables
import FiveG.F1ap.ModificationTables
import FiveG.F1ap.PagingTables
import FiveG.F1ap.RrcTables

/-! F1AP, what a message of 38.473 clause 9.2 is for, as the first sentence of its clause says: the procedures of the interface, of the UE context, of RRC, of warnings, of paging, of traces, of IAB and of time. Each rule is the same one over the row, or the two rows, of its own clause, so that a correction of a row touches no other clause. The messages whose clause has its meaning among the rules of its message are not here. -/
namespace FiveG.F1ap

/-- What F1 SETUP REQUEST is for, by 9.2.1.4. -/
def f1SetupRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the information of the gNB-DU on an F1-C interface instance" }]

/-- By sending F1 SETUP REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev f1SetupRequestPurpose : Rule (MessageSent "F1 SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.1.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said f1SetupRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said f1SetupRequestPurposeRows, s.2 = s.1
  respected := { f1SetupRequestExample with facts := f1SetupRequestExample.facts ++ [{ what := "this is the information of the gNB-DU on an F1-C interface instance" }] }
  broken := { f1SetupRequestExample with facts := [{ what := "this is the information of the gNB-DU on an F1-C interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupRequestPurpose.watch : Watch f1SetupRequestPurpose where read := sent "F1 SETUP REQUEST"

/-- What F1 SETUP RESPONSE is for, by 9.2.1.5. -/
def f1SetupResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the information of the gNB-CU on an F1-C interface instance" }]

/-- By sending F1 SETUP RESPONSE, the gNB-CU says what the message is for, and it is so. -/
abbrev f1SetupResponsePurpose : Rule (MessageSent "F1 SETUP RESPONSE") where
  sources := [⟨"38.473", "9.2.1.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said f1SetupResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said f1SetupResponsePurposeRows, s.2 = s.1
  respected := { f1SetupResponseExample with facts := f1SetupResponseExample.facts ++ [{ what := "this is the information of the gNB-CU on an F1-C interface instance" }] }
  broken := { f1SetupResponseExample with facts := [{ what := "this is the information of the gNB-CU on an F1-C interface instance", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1SetupResponsePurpose.watch : Watch f1SetupResponsePurpose where read := sent "F1 SETUP RESPONSE"

/-- What GNB-DU CONFIGURATION UPDATE is for, by 9.2.1.7. -/
def gnbDuConfigurationUpdatePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information of the gNB-DU on an F1-C interface instance that has been updated" }]

/-- By sending GNB-DU CONFIGURATION UPDATE, the gNB-DU says what the message is for, and it is so. -/
abbrev gnbDuConfigurationUpdatePurpose : Rule (MessageSent "GNB-DU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.7"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuConfigurationUpdatePurposeRows ≠ []
  demands x := ∀ s ∈ x.said gnbDuConfigurationUpdatePurposeRows, s.2 = s.1
  respected := { gnbDuConfigurationUpdateExample with facts := gnbDuConfigurationUpdateExample.facts ++ [{ what := "this is information of the gNB-DU on an F1-C interface instance that has been updated" }] }
  broken := { gnbDuConfigurationUpdateExample with facts := [{ what := "this is information of the gNB-DU on an F1-C interface instance that has been updated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuConfigurationUpdatePurpose.watch : Watch gnbDuConfigurationUpdatePurpose where read := sent "GNB-DU CONFIGURATION UPDATE"

/-- What GNB-CU CONFIGURATION UPDATE is for, by 9.2.1.10. -/
def gnbCuConfigurationUpdatePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information of the gNB-CU on an F1-C interface instance that has been updated" }]

/-- By sending GNB-CU CONFIGURATION UPDATE, the gNB-CU says what the message is for, and it is so. -/
abbrev gnbCuConfigurationUpdatePurpose : Rule (MessageSent "GNB-CU CONFIGURATION UPDATE") where
  sources := [⟨"38.473", "9.2.1.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbCuConfigurationUpdatePurposeRows ≠ []
  demands x := ∀ s ∈ x.said gnbCuConfigurationUpdatePurposeRows, s.2 = s.1
  respected := { gnbCuConfigurationUpdateExample with facts := gnbCuConfigurationUpdateExample.facts ++ [{ what := "this is information of the gNB-CU on an F1-C interface instance that has been updated" }] }
  broken := { gnbCuConfigurationUpdateExample with facts := [{ what := "this is information of the gNB-CU on an F1-C interface instance that has been updated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbCuConfigurationUpdatePurpose.watch : Watch gnbCuConfigurationUpdatePurpose where read := sent "GNB-CU CONFIGURATION UPDATE"

/-- What GNB-DU RESOURCE COORDINATION REQUEST is for, by 9.2.1.13. -/
def gnbDuResourceCoordinationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the resource allocation for data traffic that the gNB-CU desires, so that the resources are coordinated" },
  { ie := [], written := .whole, fact := "it starts a coordination that NR initiates, or gives the first offer of the E-UTRA node in one that E-UTRA initiates, or gives the agreed allocation that is to be executed" }]

/-- By sending GNB-DU RESOURCE COORDINATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev gnbDuResourceCoordinationRequestPurpose : Rule (MessageSent "GNB-DU RESOURCE COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.1.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuResourceCoordinationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceCoordinationRequestPurposeRows, s.2 = s.1
  respected := { gnbDuResourceCoordinationRequestExample with facts := gnbDuResourceCoordinationRequestExample.facts ++ [{ what := "this is the resource allocation for data traffic that the gNB-CU desires, so that the resources are coordinated" }, { what := "it starts a coordination that NR initiates, or gives the first offer of the E-UTRA node in one that E-UTRA initiates, or gives the agreed allocation that is to be executed" }] }
  broken := { gnbDuResourceCoordinationRequestExample with facts := [{ what := "this is the resource allocation for data traffic that the gNB-CU desires, so that the resources are coordinated", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationRequestPurpose.watch : Watch gnbDuResourceCoordinationRequestPurpose where read := sent "GNB-DU RESOURCE COORDINATION REQUEST"

/-- What GNB-DU RESOURCE COORDINATION RESPONSE is for, by 9.2.1.14. -/
def gnbDuResourceCoordinationResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the resource allocation for data traffic that the gNB-DU desires, in answer to the request" }]

/-- By sending GNB-DU RESOURCE COORDINATION RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev gnbDuResourceCoordinationResponsePurpose : Rule (MessageSent "GNB-DU RESOURCE COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.1.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said gnbDuResourceCoordinationResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceCoordinationResponsePurposeRows, s.2 = s.1
  respected := { gnbDuResourceCoordinationResponseExample with facts := gnbDuResourceCoordinationResponseExample.facts ++ [{ what := "this is the resource allocation for data traffic that the gNB-DU desires, in answer to the request" }] }
  broken := { gnbDuResourceCoordinationResponseExample with facts := [{ what := "this is the resource allocation for data traffic that the gNB-DU desires, in answer to the request", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceCoordinationResponsePurpose.watch : Watch gnbDuResourceCoordinationResponsePurpose where read := sent "GNB-DU RESOURCE COORDINATION RESPONSE"

/-- What F1 REMOVAL REQUEST is for, by 9.2.1.16. -/
def f1RemovalRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the sender starts the removal of the interface instance and of the resources that go with it" }]

/-- By sending F1 REMOVAL REQUEST, the node that sends it says what the message is for, and it is so. -/
abbrev f1RemovalRequestPurpose : Rule (MessageSent "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "9.2.1.16"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said f1RemovalRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said f1RemovalRequestPurposeRows, s.2 = s.1
  respected := { f1RemovalRequestExample with facts := f1RemovalRequestExample.facts ++ [{ what := "the sender starts the removal of the interface instance and of the resources that go with it" }] }
  broken := { f1RemovalRequestExample with facts := [{ what := "the sender starts the removal of the interface instance and of the resources that go with it", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def f1RemovalRequestPurpose.watch : Watch f1RemovalRequestPurpose where read := sent "F1 REMOVAL REQUEST"

/-- What RESOURCE STATUS REQUEST is for, by 9.2.1.20. -/
def resourceStatusRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to start the measurement that the parameters of the message describe" }]

/-- By sending RESOURCE STATUS REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev resourceStatusRequestPurpose : Rule (MessageSent "RESOURCE STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.1.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said resourceStatusRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said resourceStatusRequestPurposeRows, s.2 = s.1
  respected := { resourceStatusRequestExample with facts := resourceStatusRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to start the measurement that the parameters of the message describe" }] }
  broken := { resourceStatusRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to start the measurement that the parameters of the message describe", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourceStatusRequestPurpose.watch : Watch resourceStatusRequestPurpose where read := sent "RESOURCE STATUS REQUEST"

/-- What DU-CU TA INFORMATION TRANSFER is for, by 9.2.1.24. -/
def duCuTaInformationTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is what the gNB-DU has to tell about the TA" }]

/-- By sending DU-CU TA INFORMATION TRANSFER, the gNB-DU says what the message is for, and it is so. -/
abbrev duCuTaInformationTransferPurpose : Rule (MessageSent "DU-CU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.24"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuTaInformationTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said duCuTaInformationTransferPurposeRows, s.2 = s.1
  respected := { duCuTaInformationTransferExample with facts := duCuTaInformationTransferExample.facts ++ [{ what := "this is what the gNB-DU has to tell about the TA" }] }
  broken := { duCuTaInformationTransferExample with facts := [{ what := "this is what the gNB-DU has to tell about the TA", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuTaInformationTransferPurpose.watch : Watch duCuTaInformationTransferPurpose where read := sent "DU-CU TA INFORMATION TRANSFER"

/-- What CU-DU TA INFORMATION TRANSFER is for, by 9.2.1.25. -/
def cuDuTaInformationTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is what the gNB-CU has to tell about the TA" }]

/-- By sending CU-DU TA INFORMATION TRANSFER, the gNB-CU says what the message is for, and it is so. -/
abbrev cuDuTaInformationTransferPurpose : Rule (MessageSent "CU-DU TA INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.1.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuTaInformationTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said cuDuTaInformationTransferPurposeRows, s.2 = s.1
  respected := { cuDuTaInformationTransferExample with facts := cuDuTaInformationTransferExample.facts ++ [{ what := "this is what the gNB-CU has to tell about the TA" }] }
  broken := { cuDuTaInformationTransferExample with facts := [{ what := "this is what the gNB-CU has to tell about the TA", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuTaInformationTransferPurpose.watch : Watch cuDuTaInformationTransferPurpose where read := sent "CU-DU TA INFORMATION TRANSFER"

/-- What UE CONTEXT SETUP REQUEST is for, by 9.2.2.1. -/
def ueContextSetupRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for a UE context to be set up" }]

/-- By sending UE CONTEXT SETUP REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev ueContextSetupRequestPurpose : Rule (MessageSent "UE CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.2.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextSetupRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueContextSetupRequestPurposeRows, s.2 = s.1
  respected := { ueContextSetupRequestExample with facts := ueContextSetupRequestExample.facts ++ [{ what := "the gNB-CU asks for a UE context to be set up" }] }
  broken := { ueContextSetupRequestExample with facts := [{ what := "the gNB-CU asks for a UE context to be set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextSetupRequestPurpose.watch : Watch ueContextSetupRequestPurpose where read := sent "UE CONTEXT SETUP REQUEST"

/-- What UE CONTEXT RELEASE REQUEST is for, by 9.2.2.4. -/
def ueContextReleaseRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" }]

/-- By sending UE CONTEXT RELEASE REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev ueContextReleaseRequestPurpose : Rule (MessageSent "UE CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.2.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextReleaseRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueContextReleaseRequestPurposeRows, s.2 = s.1
  respected := { ueContextReleaseRequestExample with facts := ueContextReleaseRequestExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" }] }
  broken := { ueContextReleaseRequestExample with facts := [{ what := "the gNB-DU asks the gNB-CU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseRequestPurpose.watch : Watch ueContextReleaseRequestPurpose where read := sent "UE CONTEXT RELEASE REQUEST"

/-- What UE CONTEXT RELEASE COMMAND is for, by 9.2.2.5. -/
def ueContextReleaseCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" }]

/-- By sending UE CONTEXT RELEASE COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev ueContextReleaseCommandPurpose : Rule (MessageSent "UE CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.2.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextReleaseCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueContextReleaseCommandPurposeRows, s.2 = s.1
  respected := { ueContextReleaseCommandExample with facts := ueContextReleaseCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" }] }
  broken := { ueContextReleaseCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextReleaseCommandPurpose.watch : Watch ueContextReleaseCommandPurpose where read := sent "UE CONTEXT RELEASE COMMAND"

/-- What UE CONTEXT MODIFICATION REQUEST is for, by 9.2.2.7. -/
def ueContextModificationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "these are changes of the UE context that the gNB-CU gives to the gNB-DU" }]

/-- By sending UE CONTEXT MODIFICATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev ueContextModificationRequestPurpose : Rule (MessageSent "UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said ueContextModificationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationRequestPurposeRows, s.2 = s.1
  respected := { ueContextModificationRequestExample with facts := ueContextModificationRequestExample.facts ++ [{ what := "these are changes of the UE context that the gNB-CU gives to the gNB-DU" }] }
  broken := { ueContextModificationRequestExample with facts := [{ what := "these are changes of the UE context that the gNB-CU gives to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequestPurpose.watch : Watch ueContextModificationRequestPurpose where read := sent "UE CONTEXT MODIFICATION REQUEST"

/-- What UE CONTEXT MODIFICATION REQUIRED is for, by 9.2.2.10. -/
def ueContextModificationRequiredPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks for a UE context to be modified" }]

/-- By sending UE CONTEXT MODIFICATION REQUIRED, the gNB-DU says what the message is for, and it is so. -/
abbrev ueContextModificationRequiredPurpose : Rule (MessageSent "UE CONTEXT MODIFICATION REQUIRED") where
  sources := [⟨"38.473", "9.2.2.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueContextModificationRequiredPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueContextModificationRequiredPurposeRows, s.2 = s.1
  respected := { ueContextModificationRequiredExample with facts := ueContextModificationRequiredExample.facts ++ [{ what := "the gNB-DU asks for a UE context to be modified" }] }
  broken := { ueContextModificationRequiredExample with facts := [{ what := "the gNB-DU asks for a UE context to be modified", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueContextModificationRequiredPurpose.watch : Watch ueContextModificationRequiredPurpose where read := sent "UE CONTEXT MODIFICATION REQUIRED"

/-- What UE INACTIVITY NOTIFICATION is for, by 9.2.2.12. -/
def ueInactivityNotificationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is what the gNB-DU has to tell about the activity of the UE" }]

/-- By sending UE INACTIVITY NOTIFICATION, the gNB-DU says what the message is for, and it is so. -/
abbrev ueInactivityNotificationPurpose : Rule (MessageSent "UE INACTIVITY NOTIFICATION") where
  sources := [⟨"38.473", "9.2.2.12"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ueInactivityNotificationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ueInactivityNotificationPurposeRows, s.2 = s.1
  respected := { ueInactivityNotificationExample with facts := ueInactivityNotificationExample.facts ++ [{ what := "this is what the gNB-DU has to tell about the activity of the UE" }] }
  broken := { ueInactivityNotificationExample with facts := [{ what := "this is what the gNB-DU has to tell about the activity of the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInactivityNotificationPurpose.watch : Watch ueInactivityNotificationPurpose where read := sent "UE INACTIVITY NOTIFICATION"

/-- What CU-DU MOBILITY INITIATION REQUEST is for, by 9.2.2.17. -/
def cuDuMobilityInitiationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU triggers a cell switch command for the UE, an early synchronisation for it, or both" }]

/-- By sending CU-DU MOBILITY INITIATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev cuDuMobilityInitiationRequestPurpose : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.17"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuMobilityInitiationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said cuDuMobilityInitiationRequestPurposeRows, s.2 = s.1
  respected := { cuDuMobilityInitiationRequestExample with facts := cuDuMobilityInitiationRequestExample.facts ++ [{ what := "the gNB-CU triggers a cell switch command for the UE, an early synchronisation for it, or both" }] }
  broken := { cuDuMobilityInitiationRequestExample with facts := [{ what := "the gNB-CU triggers a cell switch command for the UE, an early synchronisation for it, or both", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuMobilityInitiationRequestPurpose.watch : Watch cuDuMobilityInitiationRequestPurpose where read := sent "CU-DU MOBILITY INITIATION REQUEST"

/-- What DU-CU CSI-RS COORDINATION REQUEST is for, by 9.2.2.18. -/
def duCuCsiRsCoordinationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU for something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" }]

/-- By sending DU-CU CSI-RS COORDINATION REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev duCuCsiRsCoordinationRequestPurpose : Rule (MessageSent "DU-CU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.18"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuCsiRsCoordinationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said duCuCsiRsCoordinationRequestPurposeRows, s.2 = s.1
  respected := { duCuCsiRsCoordinationRequestExample with facts := duCuCsiRsCoordinationRequestExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU for something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" }] }
  broken := { duCuCsiRsCoordinationRequestExample with facts := [{ what := "the gNB-DU asks the gNB-CU for something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationRequestPurpose.watch : Watch duCuCsiRsCoordinationRequestPurpose where read := sent "DU-CU CSI-RS COORDINATION REQUEST"

/-- What DU-CU CSI-RS COORDINATION RESPONSE is for, by 9.2.2.19. -/
def duCuCsiRsCoordinationResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU tells the gNB-DU what has come of its request on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" }]

/-- By sending DU-CU CSI-RS COORDINATION RESPONSE, the gNB-CU says what the message is for, and it is so. -/
abbrev duCuCsiRsCoordinationResponsePurpose : Rule (MessageSent "DU-CU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said duCuCsiRsCoordinationResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said duCuCsiRsCoordinationResponsePurposeRows, s.2 = s.1
  respected := { duCuCsiRsCoordinationResponseExample with facts := duCuCsiRsCoordinationResponseExample.facts ++ [{ what := "the gNB-CU tells the gNB-DU what has come of its request on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" }] }
  broken := { duCuCsiRsCoordinationResponseExample with facts := [{ what := "the gNB-CU tells the gNB-DU what has come of its request on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuCsiRsCoordinationResponsePurpose.watch : Watch duCuCsiRsCoordinationResponsePurpose where read := sent "DU-CU CSI-RS COORDINATION RESPONSE"

/-- What CU-DU CSI-RS COORDINATION REQUEST is for, by 9.2.2.20. -/
def cuDuCsiRsCoordinationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU coordinates with the gNB-DU something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" }]

/-- By sending CU-DU CSI-RS COORDINATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev cuDuCsiRsCoordinationRequestPurpose : Rule (MessageSent "CU-DU CSI-RS COORDINATION REQUEST") where
  sources := [⟨"38.473", "9.2.2.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuCsiRsCoordinationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said cuDuCsiRsCoordinationRequestPurposeRows, s.2 = s.1
  respected := { cuDuCsiRsCoordinationRequestExample with facts := cuDuCsiRsCoordinationRequestExample.facts ++ [{ what := "the gNB-CU coordinates with the gNB-DU something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" }] }
  broken := { cuDuCsiRsCoordinationRequestExample with facts := [{ what := "the gNB-CU coordinates with the gNB-DU something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationRequestPurpose.watch : Watch cuDuCsiRsCoordinationRequestPurpose where read := sent "CU-DU CSI-RS COORDINATION REQUEST"

/-- What CU-DU CSI-RS COORDINATION RESPONSE is for, by 9.2.2.21. -/
def cuDuCsiRsCoordinationResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU tells the gNB-CU what has come of the coordination on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" }]

/-- By sending CU-DU CSI-RS COORDINATION RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev cuDuCsiRsCoordinationResponsePurpose : Rule (MessageSent "CU-DU CSI-RS COORDINATION RESPONSE") where
  sources := [⟨"38.473", "9.2.2.21"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cuDuCsiRsCoordinationResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said cuDuCsiRsCoordinationResponsePurposeRows, s.2 = s.1
  respected := { cuDuCsiRsCoordinationResponseExample with facts := cuDuCsiRsCoordinationResponseExample.facts ++ [{ what := "the gNB-DU tells the gNB-CU what has come of the coordination on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" }] }
  broken := { cuDuCsiRsCoordinationResponseExample with facts := [{ what := "the gNB-DU tells the gNB-CU what has come of the coordination on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuCsiRsCoordinationResponsePurpose.watch : Watch cuDuCsiRsCoordinationResponsePurpose where read := sent "CU-DU CSI-RS COORDINATION RESPONSE"

/-- What INITIAL UL RRC MESSAGE TRANSFER is for, by 9.2.3.1. -/
def initialUlRrcMessageTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "it carries the initial layer 3 message to the gNB-CU" }]

/-- By sending INITIAL UL RRC MESSAGE TRANSFER, the gNB-DU says what the message is for, and it is so. -/
abbrev initialUlRrcMessageTransferPurpose : Rule (MessageSent "INITIAL UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said initialUlRrcMessageTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said initialUlRrcMessageTransferPurposeRows, s.2 = s.1
  respected := { initialUlRrcMessageTransferExample with facts := initialUlRrcMessageTransferExample.facts ++ [{ what := "it carries the initial layer 3 message to the gNB-CU" }] }
  broken := { initialUlRrcMessageTransferExample with facts := [{ what := "it carries the initial layer 3 message to the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialUlRrcMessageTransferPurpose.watch : Watch initialUlRrcMessageTransferPurpose where read := sent "INITIAL UL RRC MESSAGE TRANSFER"

/-- What DL RRC MESSAGE TRANSFER is for, by 9.2.3.2. -/
def dlRrcMessageTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "it carries the layer 3 message to the gNB-DU" }]

/-- By sending DL RRC MESSAGE TRANSFER, the gNB-CU says what the message is for, and it is so. -/
abbrev dlRrcMessageTransferPurpose : Rule (MessageSent "DL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said dlRrcMessageTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said dlRrcMessageTransferPurposeRows, s.2 = s.1
  respected := { dlRrcMessageTransferExample with facts := dlRrcMessageTransferExample.facts ++ [{ what := "it carries the layer 3 message to the gNB-DU" }] }
  broken := { dlRrcMessageTransferExample with facts := [{ what := "it carries the layer 3 message to the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRrcMessageTransferPurpose.watch : Watch dlRrcMessageTransferPurpose where read := sent "DL RRC MESSAGE TRANSFER"

/-- What UL RRC MESSAGE TRANSFER is for, by 9.2.3.3. -/
def ulRrcMessageTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "it carries the layer 3 message to the gNB-CU" }]

/-- By sending UL RRC MESSAGE TRANSFER, the gNB-DU says what the message is for, and it is so. -/
abbrev ulRrcMessageTransferPurpose : Rule (MessageSent "UL RRC MESSAGE TRANSFER") where
  sources := [⟨"38.473", "9.2.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said ulRrcMessageTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said ulRrcMessageTransferPurposeRows, s.2 = s.1
  respected := { ulRrcMessageTransferExample with facts := ulRrcMessageTransferExample.facts ++ [{ what := "it carries the layer 3 message to the gNB-CU" }] }
  broken := { ulRrcMessageTransferExample with facts := [{ what := "it carries the layer 3 message to the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRrcMessageTransferPurpose.watch : Watch ulRrcMessageTransferPurpose where read := sent "UL RRC MESSAGE TRANSFER"

/-- What WRITE-REPLACE WARNING REQUEST is for, by 9.2.4.1. -/
def writeReplaceWarningRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for the broadcast of a warning message to be started or overwritten" }]

/-- By sending WRITE-REPLACE WARNING REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev writeReplaceWarningRequestPurpose : Rule (MessageSent "WRITE-REPLACE WARNING REQUEST") where
  sources := [⟨"38.473", "9.2.4.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said writeReplaceWarningRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said writeReplaceWarningRequestPurposeRows, s.2 = s.1
  respected := { writeReplaceWarningRequestExample with facts := writeReplaceWarningRequestExample.facts ++ [{ what := "the gNB-CU asks for the broadcast of a warning message to be started or overwritten" }] }
  broken := { writeReplaceWarningRequestExample with facts := [{ what := "the gNB-CU asks for the broadcast of a warning message to be started or overwritten", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def writeReplaceWarningRequestPurpose.watch : Watch writeReplaceWarningRequestPurpose where read := sent "WRITE-REPLACE WARNING REQUEST"

/-- What PWS CANCEL REQUEST is for, by 9.2.4.3. -/
def pwsCancelRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU has the broadcast of a warning message cancelled that is already under way" }]

/-- By sending PWS CANCEL REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev pwsCancelRequestPurpose : Rule (MessageSent "PWS CANCEL REQUEST") where
  sources := [⟨"38.473", "9.2.4.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pwsCancelRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said pwsCancelRequestPurposeRows, s.2 = s.1
  respected := { pwsCancelRequestExample with facts := pwsCancelRequestExample.facts ++ [{ what := "the gNB-CU has the broadcast of a warning message cancelled that is already under way" }] }
  broken := { pwsCancelRequestExample with facts := [{ what := "the gNB-CU has the broadcast of a warning message cancelled that is already under way", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelRequestPurpose.watch : Watch pwsCancelRequestPurpose where read := sent "PWS CANCEL REQUEST"

/-- What PWS CANCEL RESPONSE is for, by 9.2.4.4. -/
def pwsCancelResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "it lists the warning areas where the broadcast of the message was cancelled with success and those where it was not" }]

/-- By sending PWS CANCEL RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev pwsCancelResponsePurpose : Rule (MessageSent "PWS CANCEL RESPONSE") where
  sources := [⟨"38.473", "9.2.4.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said pwsCancelResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said pwsCancelResponsePurposeRows, s.2 = s.1
  respected := { pwsCancelResponseExample with facts := pwsCancelResponseExample.facts ++ [{ what := "it lists the warning areas where the broadcast of the message was cancelled with success and those where it was not" }] }
  broken := { pwsCancelResponseExample with facts := [{ what := "it lists the warning areas where the broadcast of the message was cancelled with success and those where it was not", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pwsCancelResponsePurpose.watch : Watch pwsCancelResponsePurpose where read := sent "PWS CANCEL RESPONSE"

/-- What SYSTEM INFORMATION DELIVERY COMMAND is for, by 9.2.5.1. -/
def systemInformationDeliveryCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to broadcast the SystemInformation messages that it requests, the Other SI included" }]

/-- By sending SYSTEM INFORMATION DELIVERY COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev systemInformationDeliveryCommandPurpose : Rule (MessageSent "SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.5.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said systemInformationDeliveryCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said systemInformationDeliveryCommandPurposeRows, s.2 = s.1
  respected := { systemInformationDeliveryCommandExample with facts := systemInformationDeliveryCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to broadcast the SystemInformation messages that it requests, the Other SI included" }] }
  broken := { systemInformationDeliveryCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to broadcast the SystemInformation messages that it requests, the Other SI included", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def systemInformationDeliveryCommandPurpose.watch : Watch systemInformationDeliveryCommandPurpose where read := sent "SYSTEM INFORMATION DELIVERY COMMAND"

/-- What PAGING is for, by 9.2.6.1. -/
def pagingPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to page UEs" }]

/-- By sending PAGING, the gNB-CU says what the message is for, and it is so. -/
abbrev pagingPurpose : Rule (MessageSent "PAGING") where
  sources := [⟨"38.473", "9.2.6.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pagingPurposeRows ≠ []
  demands x := ∀ s ∈ x.said pagingPurposeRows, s.2 = s.1
  respected := { pagingExample with facts := pagingExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to page UEs" }] }
  broken := { pagingExample with facts := [{ what := "the gNB-CU asks the gNB-DU to page UEs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPurpose.watch : Watch pagingPurpose where read := sent "PAGING"

/-- What TRACE START is for, by 9.2.7.1. -/
def traceStartPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU starts a trace session for a UE" }]

/-- By sending TRACE START, the gNB-CU says what the message is for, and it is so. -/
abbrev traceStartPurpose : Rule (MessageSent "TRACE START") where
  sources := [⟨"38.473", "9.2.7.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said traceStartPurposeRows ≠ []
  demands x := ∀ s ∈ x.said traceStartPurposeRows, s.2 = s.1
  respected := { traceStartExample with facts := traceStartExample.facts ++ [{ what := "the gNB-CU starts a trace session for a UE" }] }
  broken := { traceStartExample with facts := [{ what := "the gNB-CU starts a trace session for a UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceStartPurpose.watch : Watch traceStartPurpose where read := sent "TRACE START"

/-- What DEACTIVATE TRACE is for, by 9.2.7.2. -/
def deactivateTracePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU deactivates a trace session" }]

/-- By sending DEACTIVATE TRACE, the gNB-CU says what the message is for, and it is so. -/
abbrev deactivateTracePurpose : Rule (MessageSent "DEACTIVATE TRACE") where
  sources := [⟨"38.473", "9.2.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said deactivateTracePurposeRows ≠ []
  demands x := ∀ s ∈ x.said deactivateTracePurposeRows, s.2 = s.1
  respected := { deactivateTraceExample with facts := deactivateTraceExample.facts ++ [{ what := "the gNB-CU deactivates a trace session" }] }
  broken := { deactivateTraceExample with facts := [{ what := "the gNB-CU deactivates a trace session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivateTracePurpose.watch : Watch deactivateTracePurpose where read := sent "DEACTIVATE TRACE"

/-- What CELL TRAFFIC TRACE is for, by 9.2.7.3. -/
def cellTrafficTracePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information that belongs to a trace" }]

/-- By sending CELL TRAFFIC TRACE, the gNB-DU says what the message is for, and it is so. -/
abbrev cellTrafficTracePurpose : Rule (MessageSent "CELL TRAFFIC TRACE") where
  sources := [⟨"38.473", "9.2.7.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said cellTrafficTracePurposeRows ≠ []
  demands x := ∀ s ∈ x.said cellTrafficTracePurposeRows, s.2 = s.1
  respected := { cellTrafficTraceExample with facts := cellTrafficTraceExample.facts ++ [{ what := "this is information that belongs to a trace" }] }
  broken := { cellTrafficTraceExample with facts := [{ what := "this is information that belongs to a trace", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellTrafficTracePurpose.watch : Watch cellTrafficTracePurpose where read := sent "CELL TRAFFIC TRACE"

/-- What DU-CU RADIO INFORMATION TRANSFER is for, by 9.2.8.1. -/
def duCuRadioInformationTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information of the gNB-DU that has to do with the radio" }]

/-- By sending DU-CU RADIO INFORMATION TRANSFER, the gNB-DU says what the message is for, and it is so. -/
abbrev duCuRadioInformationTransferPurpose : Rule (MessageSent "DU-CU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuRadioInformationTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said duCuRadioInformationTransferPurposeRows, s.2 = s.1
  respected := { duCuRadioInformationTransferExample with facts := duCuRadioInformationTransferExample.facts ++ [{ what := "this is information of the gNB-DU that has to do with the radio" }] }
  broken := { duCuRadioInformationTransferExample with facts := [{ what := "this is information of the gNB-DU that has to do with the radio", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuRadioInformationTransferPurpose.watch : Watch duCuRadioInformationTransferPurpose where read := sent "DU-CU RADIO INFORMATION TRANSFER"

/-- What CU-DU RADIO INFORMATION TRANSFER is for, by 9.2.8.2. -/
def cuDuRadioInformationTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information of the gNB-CU that has to do with the radio" }]

/-- By sending CU-DU RADIO INFORMATION TRANSFER, the gNB-CU says what the message is for, and it is so. -/
abbrev cuDuRadioInformationTransferPurpose : Rule (MessageSent "CU-DU RADIO INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.8.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said cuDuRadioInformationTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said cuDuRadioInformationTransferPurposeRows, s.2 = s.1
  respected := { cuDuRadioInformationTransferExample with facts := cuDuRadioInformationTransferExample.facts ++ [{ what := "this is information of the gNB-CU that has to do with the radio" }] }
  broken := { cuDuRadioInformationTransferExample with facts := [{ what := "this is information of the gNB-CU that has to do with the radio", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cuDuRadioInformationTransferPurpose.watch : Watch cuDuRadioInformationTransferPurpose where read := sent "CU-DU RADIO INFORMATION TRANSFER"

/-- What BAP MAPPING CONFIGURATION is for, by 9.2.9.1. -/
def bapMappingConfigurationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information on the routing in the backhaul, on the mapping of the traffic, or on both, for the gNB-DU" }]

/-- By sending BAP MAPPING CONFIGURATION, the gNB-CU says what the message is for, and it is so. -/
abbrev bapMappingConfigurationPurpose : Rule (MessageSent "BAP MAPPING CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said bapMappingConfigurationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said bapMappingConfigurationPurposeRows, s.2 = s.1
  respected := { bapMappingConfigurationExample with facts := bapMappingConfigurationExample.facts ++ [{ what := "this is information on the routing in the backhaul, on the mapping of the traffic, or on both, for the gNB-DU" }] }
  broken := { bapMappingConfigurationExample with facts := [{ what := "this is information on the routing in the backhaul, on the mapping of the traffic, or on both, for the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapMappingConfigurationPurpose.watch : Watch bapMappingConfigurationPurpose where read := sent "BAP MAPPING CONFIGURATION"

/-- What GNB-DU RESOURCE CONFIGURATION is for, by 9.2.9.3. -/
def gnbDuResourceConfigurationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the resource configuration for a gNB-DU" }]

/-- By sending GNB-DU RESOURCE CONFIGURATION, the gNB-CU says what the message is for, and it is so. -/
abbrev gnbDuResourceConfigurationPurpose : Rule (MessageSent "GNB-DU RESOURCE CONFIGURATION") where
  sources := [⟨"38.473", "9.2.9.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said gnbDuResourceConfigurationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said gnbDuResourceConfigurationPurposeRows, s.2 = s.1
  respected := { gnbDuResourceConfigurationExample with facts := gnbDuResourceConfigurationExample.facts ++ [{ what := "this is the resource configuration for a gNB-DU" }] }
  broken := { gnbDuResourceConfigurationExample with facts := [{ what := "this is the resource configuration for a gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDuResourceConfigurationPurpose.watch : Watch gnbDuResourceConfigurationPurpose where read := sent "GNB-DU RESOURCE CONFIGURATION"

/-- What IAB TNL ADDRESS REQUEST is for, by 9.2.9.5. -/
def iabTnlAddressRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for IP addresses to be allocated for one or more IAB-nodes" }]

/-- By sending IAB TNL ADDRESS REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev iabTnlAddressRequestPurpose : Rule (MessageSent "IAB TNL ADDRESS REQUEST") where
  sources := [⟨"38.473", "9.2.9.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabTnlAddressRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said iabTnlAddressRequestPurposeRows, s.2 = s.1
  respected := { iabTnlAddressRequestExample with facts := iabTnlAddressRequestExample.facts ++ [{ what := "the gNB-CU asks for IP addresses to be allocated for one or more IAB-nodes" }] }
  broken := { iabTnlAddressRequestExample with facts := [{ what := "the gNB-CU asks for IP addresses to be allocated for one or more IAB-nodes", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTnlAddressRequestPurpose.watch : Watch iabTnlAddressRequestPurpose where read := sent "IAB TNL ADDRESS REQUEST"

/-- What IAB UP CONFIGURATION UPDATE REQUEST is for, by 9.2.9.7. -/
def iabUpConfigurationUpdateRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is updated UL BH Information, or an updated UL UP TNL Information or address, for the gNB-DU" }]

/-- By sending IAB UP CONFIGURATION UPDATE REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev iabUpConfigurationUpdateRequestPurpose : Rule (MessageSent "IAB UP CONFIGURATION UPDATE REQUEST") where
  sources := [⟨"38.473", "9.2.9.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said iabUpConfigurationUpdateRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said iabUpConfigurationUpdateRequestPurposeRows, s.2 = s.1
  respected := { iabUpConfigurationUpdateRequestExample with facts := iabUpConfigurationUpdateRequestExample.facts ++ [{ what := "this is updated UL BH Information, or an updated UL UP TNL Information or address, for the gNB-DU" }] }
  broken := { iabUpConfigurationUpdateRequestExample with facts := [{ what := "this is updated UL BH Information, or an updated UL UP TNL Information or address, for the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateRequestPurpose.watch : Watch iabUpConfigurationUpdateRequestPurpose where read := sent "IAB UP CONFIGURATION UPDATE REQUEST"

/-- What IAB UP CONFIGURATION UPDATE RESPONSE is for, by 9.2.9.8. -/
def iabUpConfigurationUpdateResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "these are the updated TNL addresses of the GTP tunnels of F1-U for the DL" }]

/-- By sending IAB UP CONFIGURATION UPDATE RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev iabUpConfigurationUpdateResponsePurpose : Rule (MessageSent "IAB UP CONFIGURATION UPDATE RESPONSE") where
  sources := [⟨"38.473", "9.2.9.8"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said iabUpConfigurationUpdateResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said iabUpConfigurationUpdateResponsePurposeRows, s.2 = s.1
  respected := { iabUpConfigurationUpdateResponseExample with facts := iabUpConfigurationUpdateResponseExample.facts ++ [{ what := "these are the updated TNL addresses of the GTP tunnels of F1-U for the DL" }] }
  broken := { iabUpConfigurationUpdateResponseExample with facts := [{ what := "these are the updated TNL addresses of the GTP tunnels of F1-U for the DL", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabUpConfigurationUpdateResponsePurpose.watch : Watch iabUpConfigurationUpdateResponsePurpose where read := sent "IAB UP CONFIGURATION UPDATE RESPONSE"

/-- What MIAB F1 SETUP TRIGGERING is for, by 9.2.9.10. -/
def miabF1SetupTriggeringPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU triggers the F1 setup from the target logical gNB-DU that is co-located with the gNB-DU to the target F1-terminating IAB-donor-CU" }]

/-- By sending MIAB F1 SETUP TRIGGERING, the gNB-CU says what the message is for, and it is so. -/
abbrev miabF1SetupTriggeringPurpose : Rule (MessageSent "MIAB F1 SETUP TRIGGERING") where
  sources := [⟨"38.473", "9.2.9.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said miabF1SetupTriggeringPurposeRows ≠ []
  demands x := ∀ s ∈ x.said miabF1SetupTriggeringPurposeRows, s.2 = s.1
  respected := { miabF1SetupTriggeringExample with facts := miabF1SetupTriggeringExample.facts ++ [{ what := "the gNB-CU triggers the F1 setup from the target logical gNB-DU that is co-located with the gNB-DU to the target F1-terminating IAB-donor-CU" }] }
  broken := { miabF1SetupTriggeringExample with facts := [{ what := "the gNB-CU triggers the F1 setup from the target logical gNB-DU that is co-located with the gNB-DU to the target F1-terminating IAB-donor-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def miabF1SetupTriggeringPurpose.watch : Watch miabF1SetupTriggeringPurpose where read := sent "MIAB F1 SETUP TRIGGERING"

/-- What ACCESS AND MOBILITY INDICATION is for, by 9.2.10.1. -/
def accessAndMobilityIndicationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information on access and mobility for the gNB-DU" }]

/-- By sending ACCESS AND MOBILITY INDICATION, the gNB-CU says what the message is for, and it is so. -/
abbrev accessAndMobilityIndicationPurpose : Rule (MessageSent "ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said accessAndMobilityIndicationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said accessAndMobilityIndicationPurposeRows, s.2 = s.1
  respected := { accessAndMobilityIndicationExample with facts := accessAndMobilityIndicationExample.facts ++ [{ what := "this is information on access and mobility for the gNB-DU" }] }
  broken := { accessAndMobilityIndicationExample with facts := [{ what := "this is information on access and mobility for the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessAndMobilityIndicationPurpose.watch : Watch accessAndMobilityIndicationPurpose where read := sent "ACCESS AND MOBILITY INDICATION"

/-- What DU-CU ACCESS AND MOBILITY INDICATION is for, by 9.2.10.2. -/
def duCuAccessAndMobilityIndicationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information on access and mobility for the gNB-CU" }]

/-- By sending DU-CU ACCESS AND MOBILITY INDICATION, the gNB-DU says what the message is for, and it is so. -/
abbrev duCuAccessAndMobilityIndicationPurpose : Rule (MessageSent "DU-CU ACCESS AND MOBILITY INDICATION") where
  sources := [⟨"38.473", "9.2.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said duCuAccessAndMobilityIndicationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said duCuAccessAndMobilityIndicationPurposeRows, s.2 = s.1
  respected := { duCuAccessAndMobilityIndicationExample with facts := duCuAccessAndMobilityIndicationExample.facts ++ [{ what := "this is information on access and mobility for the gNB-CU" }] }
  broken := { duCuAccessAndMobilityIndicationExample with facts := [{ what := "this is information on access and mobility for the gNB-CU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duCuAccessAndMobilityIndicationPurpose.watch : Watch duCuAccessAndMobilityIndicationPurpose where read := sent "DU-CU ACCESS AND MOBILITY INDICATION"

/-- What REFERENCE TIME INFORMATION REPORTING CONTROL is for, by 9.2.11.1. -/
def referenceTimeInformationReportingControlPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to deliver the accurate reference time" }]

/-- By sending REFERENCE TIME INFORMATION REPORTING CONTROL, the gNB-CU says what the message is for, and it is so. -/
abbrev referenceTimeInformationReportingControlPurpose : Rule (MessageSent "REFERENCE TIME INFORMATION REPORTING CONTROL") where
  sources := [⟨"38.473", "9.2.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said referenceTimeInformationReportingControlPurposeRows ≠ []
  demands x := ∀ s ∈ x.said referenceTimeInformationReportingControlPurposeRows, s.2 = s.1
  respected := { referenceTimeInformationReportingControlExample with facts := referenceTimeInformationReportingControlExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to deliver the accurate reference time" }] }
  broken := { referenceTimeInformationReportingControlExample with facts := [{ what := "the gNB-CU asks the gNB-DU to deliver the accurate reference time", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportingControlPurpose.watch : Watch referenceTimeInformationReportingControlPurpose where read := sent "REFERENCE TIME INFORMATION REPORTING CONTROL"

/-- What REFERENCE TIME INFORMATION REPORT is for, by 9.2.11.2. -/
def referenceTimeInformationReportPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the accurate reference time that the gNB-DU reports" }]

/-- By sending REFERENCE TIME INFORMATION REPORT, the gNB-DU says what the message is for, and it is so. -/
abbrev referenceTimeInformationReportPurpose : Rule (MessageSent "REFERENCE TIME INFORMATION REPORT") where
  sources := [⟨"38.473", "9.2.11.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said referenceTimeInformationReportPurposeRows ≠ []
  demands x := ∀ s ∈ x.said referenceTimeInformationReportPurposeRows, s.2 = s.1
  respected := { referenceTimeInformationReportExample with facts := referenceTimeInformationReportExample.facts ++ [{ what := "this is the accurate reference time that the gNB-DU reports" }] }
  broken := { referenceTimeInformationReportExample with facts := [{ what := "this is the accurate reference time that the gNB-DU reports", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referenceTimeInformationReportPurpose.watch : Watch referenceTimeInformationReportPurpose where read := sent "REFERENCE TIME INFORMATION REPORT"

end FiveG.F1ap
