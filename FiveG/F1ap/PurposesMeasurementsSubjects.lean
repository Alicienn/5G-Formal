import FiveG.F1ap.PurposesMeasurements

/-! F1AP, what the messages are for: the rules by section of 38.473 clause 9.2, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- Each message once, with what its sender knew. -/
def purposesPositioning1Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "POSITIONING ASSISTANCE INFORMATION CONTROL" { what := "this is assistance information for positioning" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 positioningAssistanceInformationControlExample.message,
    knows 3 3 "gNB-DU1" 1 "POSITIONING ASSISTANCE INFORMATION FEEDBACK" { what := "this is the feedback of the gNB-DU on the broadcast of assistance information for positioning" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 positioningAssistanceInformationFeedbackExample.message,
    knows 5 5 "gNB-CU1" 1 "POSITIONING MEASUREMENT REQUEST" { what := "the gNB-CU asks the gNB-DU to configure a positioning measurement" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementRequestExample.message,
    knows 7 7 "gNB-DU1" 1 "POSITIONING MEASUREMENT RESPONSE" { what := "these are positioning measurements that the gNB-DU reports in its answer" },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementResponseExample.message,
    knows 9 9 "gNB-DU1" 1 "POSITIONING MEASUREMENT REPORT" { what := "these are positioning measurements for the target UE that the gNB-DU reports" },
    sends 10 10 "gNB-DU1" "gNB-CU1" 1 positioningMeasurementReportExample.message,
    knows 11 11 "gNB-CU1" 1 "POSITIONING MEASUREMENT ABORT" { what := "the gNB-CU asks the gNB-DU to abort a positioning measurement" },
    sends 12 12 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementAbortExample.message,
    knows 13 13 "gNB-CU1" 1 "POSITIONING MEASUREMENT UPDATE" { what := "the gNB-CU updates a measurement that was configured before" },
    sends 14 14 "gNB-CU1" "gNB-DU1" 1 positioningMeasurementUpdateExample.message]
def purposesPositioning1Subject : Subject where
  title := "F1AP: what the messages are for, positioning (1)"
  members := [⟨positioningAssistanceInformationControlPurpose.watch⟩, ⟨positioningAssistanceInformationFeedbackPurpose.watch⟩, ⟨positioningMeasurementRequestPurpose.watch⟩, ⟨positioningMeasurementResponsePurpose.watch⟩, ⟨positioningMeasurementReportPurpose.watch⟩, ⟨positioningMeasurementAbortPurpose.watch⟩, ⟨positioningMeasurementUpdatePurpose.watch⟩]
  scenario := purposesPositioning1Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesPositioning2Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "TRP INFORMATION REQUEST" { what := "the gNB-CU asks for information on TRPs that the gNB-DU hosts" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 trpInformationRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "TRP INFORMATION RESPONSE" { what := "this is information of the gNB-DU on TRPs" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 trpInformationResponseExample.message,
    knows 5 5 "gNB-CU1" 1 "POSITIONING INFORMATION REQUEST" { what := "the UE needs to be configured to transmit SRS for an uplink positioning measurement" },
    knows 6 6 "gNB-CU1" 1 "POSITIONING INFORMATION REQUEST" { what := "the gNB-CU asks the gNB-DU for the SRS configuration" },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 positioningInformationRequestExample.message,
    knows 8 8 "gNB-DU1" 1 "POSITIONING INFORMATION RESPONSE" { what := "this is the information on the SRS that is configured" },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 positioningInformationResponseExample.message,
    knows 10 10 "gNB-CU1" 1 "POSITIONING ACTIVATION REQUEST" { what := "the gNB-CU has the gNB-DU activate or trigger the UL SRS transmission of the UE" },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 positioningActivationRequestExample.message,
    knows 12 12 "gNB-CU1" 1 "POSITIONING DEACTIVATION" { what := "the gNB-CU has the receiver deactivate the UL SRS transmission of the UE, or release all of its transmission" },
    sends 13 13 "gNB-CU1" "gNB-DU1" 1 positioningDeactivationExample.message,
    knows 14 14 "gNB-CU1" 1 "E-CID MEASUREMENT INITIATION REQUEST" { what := "the gNB-CU starts E-CID measurements" },
    sends 15 15 "gNB-CU1" "gNB-DU1" 1 eCidMeasurementInitiationRequestExample.message]
def purposesPositioning2Subject : Subject where
  title := "F1AP: what the messages are for, positioning (2)"
  members := [⟨trpInformationRequestPurpose.watch⟩, ⟨trpInformationResponsePurpose.watch⟩, ⟨positioningInformationRequestPurpose.watch⟩, ⟨positioningInformationResponsePurpose.watch⟩, ⟨positioningActivationRequestPurpose.watch⟩, ⟨positioningDeactivationPurpose.watch⟩, ⟨eCidMeasurementInitiationRequestPurpose.watch⟩]
  scenario := purposesPositioning2Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesPositioning3Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "E-CID MEASUREMENT TERMINATION COMMAND" { what := "the gNB-CU ends the E-CID measurement that was asked for" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 eCidMeasurementTerminationCommandExample.message,
    knows 3 3 "gNB-CU1" 1 "PRS CONFIGURATION REQUEST" { what := "the gNB-CU asks the gNB-DU to configure or to update PRS transmissions" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 prsConfigurationRequestExample.message,
    knows 5 5 "gNB-CU1" 1 "MEASUREMENT PRECONFIGURATION REQUIRED" { what := "it gives the PRS configuration of several TRPs" },
    knows 6 6 "gNB-CU1" 1 "MEASUREMENT PRECONFIGURATION REQUIRED" { what := "the gNB-CU asks for a measurement gap or a PRS processing window of the UE to be configured" },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 measurementPreconfigurationRequiredExample.message,
    knows 8 8 "gNB-CU1" 1 "MEASUREMENT ACTIVATION" { what := "the gNB-CU asks the gNB-DU to activate or to deactivate for the UE the preconfigured measurement gap or PRS processing window" },
    sends 9 9 "gNB-CU1" "gNB-DU1" 1 measurementActivationExample.message,
    knows 10 10 "gNB-CU1" 1 "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND" { what := "the gNB-CU asks the gNB-DU to broadcast the positioning SI message that it indicates" },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 positioningSystemInformationDeliveryCommandExample.message,
    knows 12 12 "gNB-CU1" 1 "SRS INFORMATION RESERVATION NOTIFICATION" { what := "the gNB-CU notifies the gNB-DU to reserve or to release SRS resources in a Validity Area" },
    sends 13 13 "gNB-CU1" "gNB-DU1" 1 srsInformationReservationNotificationExample.message]
def purposesPositioning3Subject : Subject where
  title := "F1AP: what the messages are for, positioning (3)"
  members := [⟨eCidMeasurementTerminationCommandPurpose.watch⟩, ⟨prsConfigurationRequestPurpose.watch⟩, ⟨measurementPreconfigurationRequiredPurpose.watch⟩, ⟨measurementActivationPurpose.watch⟩, ⟨positioningSystemInformationDeliveryCommandPurpose.watch⟩, ⟨srsInformationReservationNotificationPurpose.watch⟩]
  scenario := purposesPositioning3Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesBroadcastCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "the gNB-CU asks for an MBS session context to be set up for a broadcast session" },
    knows 2 2 "gNB-CU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "the gNB-CU establishes an MBS-associated logical F1-connection for the broadcast session" },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 broadcastContextSetupRequestExample.message,
    knows 4 4 "gNB-CU1" 1 "BROADCAST CONTEXT RELEASE COMMAND" { what := "the gNB-CU asks the gNB-DU to release the broadcast context of this broadcast service" },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 broadcastContextReleaseCommandExample.message,
    knows 6 6 "gNB-DU1" 1 "BROADCAST CONTEXT RELEASE REQUEST" { what := "the gNB-DU asks the gNB-CU to trigger the Broadcast Context Release procedure" },
    sends 7 7 "gNB-DU1" "gNB-CU1" 1 broadcastContextReleaseRequestExample.message,
    knows 8 8 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "the gNB-CU asks the gNB-DU to modify information of the broadcast context" },
    sends 9 9 "gNB-CU1" "gNB-DU1" 1 broadcastContextModificationRequestExample.message,
    knows 10 10 "gNB-DU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "the gNB-DU asks the gNB-CU to establish the F1-U resources of the broadcast session" },
    sends 11 11 "gNB-DU1" "gNB-CU1" 1 broadcastTransportResourceRequestExample.message]
def purposesBroadcastSubject : Subject where
  title := "F1AP: what the messages are for, broadcast"
  members := [⟨broadcastContextSetupRequestPurpose.watch⟩, ⟨broadcastContextReleaseCommandPurpose.watch⟩, ⟨broadcastContextReleaseRequestPurpose.watch⟩, ⟨broadcastContextModificationRequestPurpose.watch⟩, ⟨broadcastTransportResourceRequestPurpose.watch⟩]
  scenario := purposesBroadcastCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesMulticast1Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST GROUP PAGING" { what := "the gNB-CU asks the gNB-DU to page UEs by their multicast group" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 multicastGroupPagingExample.message,
    knows 3 3 "gNB-CU1" 1 "MULTICAST CONTEXT SETUP REQUEST" { what := "the gNB-CU asks for an MBS session context to be set up for a multicast session" },
    knows 4 4 "gNB-CU1" 1 "MULTICAST CONTEXT SETUP REQUEST" { what := "the gNB-CU establishes an MBS-associated logical F1-connection for the multicast session" },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 multicastContextSetupRequestExample.message,
    knows 6 6 "gNB-CU1" 1 "MULTICAST CONTEXT RELEASE COMMAND" { what := "the gNB-CU asks the gNB-DU to release the multicast context of this multicast service" },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 multicastContextReleaseCommandExample.message,
    knows 8 8 "gNB-DU1" 1 "MULTICAST CONTEXT RELEASE REQUEST" { what := "the gNB-DU asks the gNB-CU to trigger the Multicast Context Release procedure" },
    sends 9 9 "gNB-DU1" "gNB-CU1" 1 multicastContextReleaseRequestExample.message,
    knows 10 10 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "the gNB-CU asks the gNB-DU to modify information of the multicast context" },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 multicastContextModificationRequestExample.message,
    knows 12 12 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "the gNB-DU asks for a Multicast F1-U Context to be set up" },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 multicastDistributionSetupRequestExample.message,
    knows 14 14 "gNB-DU1" 1 "MULTICAST DISTRIBUTION RELEASE COMMAND" { what := "the gNB-DU asks the gNB-CU to release the Multicast F1-U Context of this multicast MBS session" },
    sends 15 15 "gNB-DU1" "gNB-CU1" 1 multicastDistributionReleaseCommandExample.message]
def purposesMulticast1Subject : Subject where
  title := "F1AP: what the messages are for, multicast (1)"
  members := [⟨multicastGroupPagingPurpose.watch⟩, ⟨multicastContextSetupRequestPurpose.watch⟩, ⟨multicastContextReleaseCommandPurpose.watch⟩, ⟨multicastContextReleaseRequestPurpose.watch⟩, ⟨multicastContextModificationRequestPurpose.watch⟩, ⟨multicastDistributionSetupRequestPurpose.watch⟩, ⟨multicastDistributionReleaseCommandPurpose.watch⟩]
  scenario := purposesMulticast1Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesMulticast2Course : List Event := [
    knows 1 1 "gNB-CU1" 1 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "the gNB-CU asks the gNB-DU to configure common items in the gNB-DU" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 multicastCommonConfigurationRequestExample.message]
def purposesMulticast2Subject : Subject where
  title := "F1AP: what the messages are for, multicast (2)"
  members := [⟨multicastCommonConfigurationRequestPurpose.watch⟩]
  scenario := purposesMulticast2Course
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesPropagationDelayCompensationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PDC MEASUREMENT INITIATION REQUEST" { what := "the gNB-CU starts PDC measurements" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 pdcMeasurementInitiationRequestExample.message,
    knows 3 3 "gNB-CU1" 1 "PDC MEASUREMENT TERMINATION COMMAND" { what := "the gNB-CU asks the gNB-DU to end a periodical PDC measurement that is under way" },
    sends 4 4 "gNB-CU1" "gNB-DU1" 1 pdcMeasurementTerminationCommandExample.message]
def purposesPropagationDelayCompensationSubject : Subject where
  title := "F1AP: what the messages are for, propagation delay compensation"
  members := [⟨pdcMeasurementInitiationRequestPurpose.watch⟩, ⟨pdcMeasurementTerminationCommandPurpose.watch⟩]
  scenario := purposesPropagationDelayCompensationCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesQoECourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "QOE INFORMATION TRANSFER" { what := "this is information that has to do with RAN visible QoE" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 qoeInformationTransferExample.message,
    knows 3 3 "gNB-DU1" 1 "QOE INFORMATION TRANSFER CONTROL" { what := "the gNB-DU controls by it the transfer of QoE information" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 qoeInformationTransferControlExample.message]
def purposesQoESubject : Subject where
  title := "F1AP: what the messages are for, QoE"
  members := [⟨qoeInformationTransferPurpose.watch⟩, ⟨qoeInformationTransferControlPurpose.watch⟩]
  scenario := purposesQoECourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesTimingSynchronisationCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "TIMING SYNCHRONISATION STATUS REQUEST" { what := "the gNB-CU asks the gNB-DU to start or to stop reporting the status of the RAN timing synchronisation" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 timingSynchronisationStatusRequestExample.message,
    knows 3 3 "gNB-DU1" 1 "TIMING SYNCHRONISATION STATUS REPORT" { what := "this is the status of the RAN timing synchronisation that the gNB-DU reports" },
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 timingSynchronisationStatusReportExample.message]
def purposesTimingSynchronisationSubject : Subject where
  title := "F1AP: what the messages are for, timing synchronisation"
  members := [⟨timingSynchronisationStatusRequestPurpose.watch⟩, ⟨timingSynchronisationStatusReportPurpose.watch⟩]
  scenario := purposesTimingSynchronisationCourse
  together := Or.inr (by decide +kernel)

/-- Each message once, with what its sender knew. -/
def purposesCLICourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "CLI INDICATION" { what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 cliIndicationExample.message]
def purposesCLISubject : Subject where
  title := "F1AP: what the messages are for, CLI"
  members := [⟨cliIndicationPurpose.watch⟩]
  scenario := purposesCLICourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
