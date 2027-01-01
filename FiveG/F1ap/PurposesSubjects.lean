import FiveG.F1ap.Purposes

/-! F1AP, what the messages are for: the rules by section of 38.473 clause 9.2, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- Each message once, with what its sender knew. -/
def purposesInterfaceManagement1Course : List Event := [
    knows 1 1 "gNB-DU1" 1 "F1 SETUP REQUEST" { what := "this is the information of the gNB-DU on an F1-C interface instance" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 f1SetupRequestExample.message,
    knows 3 3 "gNB-CU1" 1 "F1 SETUP RESPONSE" { what := "this is the information of the gNB-CU on an F1-C interface instance" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 f1SetupResponseExample.message,
    knows 5 5 "gNB-DU1" 1 "GNB-DU CONFIGURATION UPDATE" { what := "this is information of the gNB-DU on an F1-C interface instance that has been updated" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 gnbDuConfigurationUpdateExample.message,
    knows 7 7 "gNB-CU1" 1 "GNB-CU CONFIGURATION UPDATE" { what := "this is information of the gNB-CU on an F1-C interface instance that has been updated" },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 gnbCuConfigurationUpdateExample.message,
    knows 9 9 "gNB-CU1" 1 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "this is the resource allocation for data traffic that the gNB-CU desires, so that the resources are coordinated" },
    knows 10 10 "gNB-CU1" 1 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "it starts a coordination that NR initiates, or gives the first offer of the E-UTRA node in one that E-UTRA initiates, or gives the agreed allocation that is to be executed" },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 gnbDuResourceCoordinationRequestExample.message,
    knows 12 12 "gNB-DU1" 1 "GNB-DU RESOURCE COORDINATION RESPONSE" { what := "this is the resource allocation for data traffic that the gNB-DU desires, in answer to the request" },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 gnbDuResourceCoordinationResponseExample.message,
    knows 14 14 "gNB-DU1" 1 "F1 REMOVAL REQUEST" { what := "the sender starts the removal of the interface instance and of the resources that go with it" },
    sends 15 15 "gNB-DU1" "gNB-CU1" 1 f1RemovalRequestExample.message]
def purposesInterfaceManagement1Subject : Subject where
  title := "F1AP: what the messages are for, interface management (1)"
  members := [⟨f1SetupRequestPurpose.watch⟩, ⟨f1SetupResponsePurpose.watch⟩, ⟨gnbDuConfigurationUpdatePurpose.watch⟩, ⟨gnbCuConfigurationUpdatePurpose.watch⟩, ⟨gnbDuResourceCoordinationRequestPurpose.watch⟩, ⟨gnbDuResourceCoordinationResponsePurpose.watch⟩, ⟨f1RemovalRequestPurpose.watch⟩]
  scenario := purposesInterfaceManagement1Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesInterfaceManagement2Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "RESOURCE STATUS REQUEST" { what := "the gNB-CU asks the gNB-DU to start the measurement that the parameters of the message describe" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 resourceStatusRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "DU-CU TA INFORMATION TRANSFER" { what := "this is what the gNB-DU has to tell about the TA" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 duCuTaInformationTransferExample.message,
    knows 5 5 "gNB-CU1" 1 "CU-DU TA INFORMATION TRANSFER" { what := "this is what the gNB-CU has to tell about the TA" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 cuDuTaInformationTransferExample.message]
def purposesInterfaceManagement2Subject : Subject where
  title := "F1AP: what the messages are for, interface management (2)"
  members := [⟨resourceStatusRequestPurpose.watch⟩, ⟨duCuTaInformationTransferPurpose.watch⟩, ⟨cuDuTaInformationTransferPurpose.watch⟩]
  scenario := purposesInterfaceManagement2Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesUEContextManagement1Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "UE CONTEXT SETUP REQUEST" { what := "the gNB-CU asks for a UE context to be set up" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 ueContextSetupRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "UE CONTEXT RELEASE REQUEST" { what := "the gNB-DU asks the gNB-CU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 ueContextReleaseRequestExample.message,
    knows 5 5 "gNB-CU1" 1 "UE CONTEXT RELEASE COMMAND" { what := "the gNB-CU asks the gNB-DU to release the UE-associated logical F1-connection, or candidate cells of a conditional handover, of a conditional PSCell addition or change, of LTM or of subsequent CPAC" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 ueContextReleaseCommandExample.message,
    knows 7 7 "gNB-CU1" 1 "UE CONTEXT MODIFICATION REQUEST" { what := "these are changes of the UE context that the gNB-CU gives to the gNB-DU" },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 ueContextModificationRequestExample.message,
    knows 9 9 "gNB-DU1" 1 "UE CONTEXT MODIFICATION REQUIRED" { what := "the gNB-DU asks for a UE context to be modified" },
    sends 10 10 "gNB-DU1" "gNB-CU1" 1 ueContextModificationRequiredExample.message,
    knows 11 11 "gNB-DU1" 1 "UE INACTIVITY NOTIFICATION" { what := "this is what the gNB-DU has to tell about the activity of the UE" },
    sends 12 12 "gNB-DU1" "gNB-CU1" 1 ueInactivityNotificationExample.message,
    knows 13 13 "gNB-CU1" 1 "CU-DU MOBILITY INITIATION REQUEST" { what := "the gNB-CU triggers a cell switch command for the UE, an early synchronisation for it, or both" },
    sends 14 14 "gNB-CU1" "gNB-DU1" 1 cuDuMobilityInitiationRequestExample.message]
def purposesUEContextManagement1Subject : Subject where
  title := "F1AP: what the messages are for, UE context management (1)"
  members := [⟨ueContextSetupRequestPurpose.watch⟩, ⟨ueContextReleaseRequestPurpose.watch⟩, ⟨ueContextReleaseCommandPurpose.watch⟩, ⟨ueContextModificationRequestPurpose.watch⟩, ⟨ueContextModificationRequiredPurpose.watch⟩, ⟨ueInactivityNotificationPurpose.watch⟩, ⟨cuDuMobilityInitiationRequestPurpose.watch⟩]
  scenario := purposesUEContextManagement1Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesUEContextManagement2Course : List Event := [
    knows 1 1 "gNB-DU1" 1 "DU-CU CSI-RS COORDINATION REQUEST" { what := "the gNB-DU asks the gNB-CU for something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 duCuCsiRsCoordinationRequestExample.message,
    knows 3 3 "gNB-CU1" 1 "DU-CU CSI-RS COORDINATION RESPONSE" { what := "the gNB-CU tells the gNB-DU what has come of its request on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 duCuCsiRsCoordinationResponseExample.message,
    knows 5 5 "gNB-CU1" 1 "CU-DU CSI-RS COORDINATION REQUEST" { what := "the gNB-CU coordinates with the gNB-DU something on CSI-RS, such as to start or to stop the SP CSI-RS transmissions of certain cells" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 cuDuCsiRsCoordinationRequestExample.message,
    knows 7 7 "gNB-DU1" 1 "CU-DU CSI-RS COORDINATION RESPONSE" { what := "the gNB-DU tells the gNB-CU what has come of the coordination on CSI-RS, such as whether the SP CSI-RS transmissions have been started or stopped" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 cuDuCsiRsCoordinationResponseExample.message]
def purposesUEContextManagement2Subject : Subject where
  title := "F1AP: what the messages are for, UE context management (2)"
  members := [⟨duCuCsiRsCoordinationRequestPurpose.watch⟩, ⟨duCuCsiRsCoordinationResponsePurpose.watch⟩, ⟨cuDuCsiRsCoordinationRequestPurpose.watch⟩, ⟨cuDuCsiRsCoordinationResponsePurpose.watch⟩]
  scenario := purposesUEContextManagement2Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesRRCMessageTransferCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "INITIAL UL RRC MESSAGE TRANSFER" { what := "it carries the initial layer 3 message to the gNB-CU" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 initialUlRrcMessageTransferExample.message,
    knows 3 3 "gNB-CU1" 1 "DL RRC MESSAGE TRANSFER" { what := "it carries the layer 3 message to the gNB-DU" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 dlRrcMessageTransferExample.message,
    knows 5 5 "gNB-DU1" 1 "UL RRC MESSAGE TRANSFER" { what := "it carries the layer 3 message to the gNB-CU" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 ulRrcMessageTransferExample.message]
def purposesRRCMessageTransferSubject : Subject where
  title := "F1AP: what the messages are for, RRC message transfer"
  members := [⟨initialUlRrcMessageTransferPurpose.watch⟩, ⟨dlRrcMessageTransferPurpose.watch⟩, ⟨ulRrcMessageTransferPurpose.watch⟩]
  scenario := purposesRRCMessageTransferCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesWarningMessagesCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "WRITE-REPLACE WARNING REQUEST" { what := "the gNB-CU asks for the broadcast of a warning message to be started or overwritten" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 writeReplaceWarningRequestExample.message,
    knows 3 3 "gNB-CU1" 1 "PWS CANCEL REQUEST" { what := "the gNB-CU has the broadcast of a warning message cancelled that is already under way" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 pwsCancelRequestExample.message,
    knows 5 5 "gNB-DU1" 1 "PWS CANCEL RESPONSE" { what := "it lists the warning areas where the broadcast of the message was cancelled with success and those where it was not" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 pwsCancelResponseExample.message]
def purposesWarningMessagesSubject : Subject where
  title := "F1AP: what the messages are for, warning messages"
  members := [⟨writeReplaceWarningRequestPurpose.watch⟩, ⟨pwsCancelRequestPurpose.watch⟩, ⟨pwsCancelResponsePurpose.watch⟩]
  scenario := purposesWarningMessagesCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesSystemInformationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "SYSTEM INFORMATION DELIVERY COMMAND" { what := "the gNB-CU asks the gNB-DU to broadcast the SystemInformation messages that it requests, the Other SI included" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 systemInformationDeliveryCommandExample.message]
def purposesSystemInformationSubject : Subject where
  title := "F1AP: what the messages are for, system information"
  members := [⟨systemInformationDeliveryCommandPurpose.watch⟩]
  scenario := purposesSystemInformationCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesPagingCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PAGING" { what := "the gNB-CU asks the gNB-DU to page UEs" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 pagingExample.message]
def purposesPagingSubject : Subject where
  title := "F1AP: what the messages are for, paging"
  members := [⟨pagingPurpose.watch⟩]
  scenario := purposesPagingCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesTracesCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "TRACE START" { what := "the gNB-CU starts a trace session for a UE" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 traceStartExample.message,
    knows 3 3 "gNB-CU1" 1 "DEACTIVATE TRACE" { what := "the gNB-CU deactivates a trace session" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 deactivateTraceExample.message,
    knows 5 5 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "this is information that belongs to a trace" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 cellTrafficTraceExample.message]
def purposesTracesSubject : Subject where
  title := "F1AP: what the messages are for, traces"
  members := [⟨traceStartPurpose.watch⟩, ⟨deactivateTracePurpose.watch⟩, ⟨cellTrafficTracePurpose.watch⟩]
  scenario := purposesTracesCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesRadioInformationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "DU-CU RADIO INFORMATION TRANSFER" { what := "this is information of the gNB-DU that has to do with the radio" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 duCuRadioInformationTransferExample.message,
    knows 3 3 "gNB-CU1" 1 "CU-DU RADIO INFORMATION TRANSFER" { what := "this is information of the gNB-CU that has to do with the radio" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 cuDuRadioInformationTransferExample.message]
def purposesRadioInformationSubject : Subject where
  title := "F1AP: what the messages are for, radio information"
  members := [⟨duCuRadioInformationTransferPurpose.watch⟩, ⟨cuDuRadioInformationTransferPurpose.watch⟩]
  scenario := purposesRadioInformationCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesIABCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BAP MAPPING CONFIGURATION" { what := "this is information on the routing in the backhaul, on the mapping of the traffic, or on both, for the gNB-DU" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 bapMappingConfigurationExample.message,
    knows 3 3 "gNB-CU1" 1 "GNB-DU RESOURCE CONFIGURATION" { what := "this is the resource configuration for a gNB-DU" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 gnbDuResourceConfigurationExample.message,
    knows 5 5 "gNB-CU1" 1 "IAB TNL ADDRESS REQUEST" { what := "the gNB-CU asks for IP addresses to be allocated for one or more IAB-nodes" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 iabTnlAddressRequestExample.message,
    knows 7 7 "gNB-CU1" 1 "IAB UP CONFIGURATION UPDATE REQUEST" { what := "this is updated UL BH Information, or an updated UL UP TNL Information or address, for the gNB-DU" },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 iabUpConfigurationUpdateRequestExample.message,
    knows 9 9 "gNB-DU1" 1 "IAB UP CONFIGURATION UPDATE RESPONSE" { what := "these are the updated TNL addresses of the GTP tunnels of F1-U for the DL" },
    sends 10 10 "gNB-DU1" "gNB-CU1" 1 iabUpConfigurationUpdateResponseExample.message,
    knows 11 11 "gNB-CU1" 1 "MIAB F1 SETUP TRIGGERING" { what := "the gNB-CU triggers the F1 setup from the target logical gNB-DU that is co-located with the gNB-DU to the target F1-terminating IAB-donor-CU" },
    sends 12 12 "gNB-CU1" "gNB-DU1" 1 miabF1SetupTriggeringExample.message]
def purposesIABSubject : Subject where
  title := "F1AP: what the messages are for, IAB"
  members := [⟨bapMappingConfigurationPurpose.watch⟩, ⟨gnbDuResourceConfigurationPurpose.watch⟩, ⟨iabTnlAddressRequestPurpose.watch⟩, ⟨iabUpConfigurationUpdateRequestPurpose.watch⟩, ⟨iabUpConfigurationUpdateResponsePurpose.watch⟩, ⟨miabF1SetupTriggeringPurpose.watch⟩]
  scenario := purposesIABCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesAccessAndMobilityCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "this is information on access and mobility for the gNB-DU" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 accessAndMobilityIndicationExample.message,
    knows 3 3 "gNB-DU1" 1 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this is information on access and mobility for the gNB-CU" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 duCuAccessAndMobilityIndicationExample.message]
def purposesAccessAndMobilitySubject : Subject where
  title := "F1AP: what the messages are for, access and mobility"
  members := [⟨accessAndMobilityIndicationPurpose.watch⟩, ⟨duCuAccessAndMobilityIndicationPurpose.watch⟩]
  scenario := purposesAccessAndMobilityCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesReferenceTimeCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "REFERENCE TIME INFORMATION REPORTING CONTROL" { what := "the gNB-CU asks the gNB-DU to deliver the accurate reference time" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 referenceTimeInformationReportingControlExample.message,
    knows 3 3 "gNB-DU1" 1 "REFERENCE TIME INFORMATION REPORT" { what := "this is the accurate reference time that the gNB-DU reports" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 referenceTimeInformationReportExample.message]
def purposesReferenceTimeSubject : Subject where
  title := "F1AP: what the messages are for, reference time"
  members := [⟨referenceTimeInformationReportingControlPurpose.watch⟩, ⟨referenceTimeInformationReportPurpose.watch⟩]
  scenario := purposesReferenceTimeCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
