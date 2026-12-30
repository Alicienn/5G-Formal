import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Authorization
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem noRtpmmiiWithoutSupport_or_rqosBitAtRevocation : Apart noRtpmmiiWithoutSupport rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_sessionTypeFromStack : Apart noRtpmmiiWithoutSupport sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_urspReportsInModification : Apart noRtpmmiiWithoutSupport urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem notAlwaysOnOtherwise_or_releaseCollisionAtUe : Apart notAlwaysOnOtherwise releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem notAlwaysOnOtherwise_or_releaseCommandWinsOverModification : Apart notAlwaysOnOtherwise releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_portContainerInModification : Apart onlyOwnFilters portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_qfiOfRequest : Apart onlyOwnFilters qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_qriOfRequest : Apart onlyOwnFilters qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_rediscoveryAfterS1 : Apart onlyOwnFilters rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_requestsQosHandling : Apart onlyOwnFilters requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_rqosBitAfterS1 : Apart onlyOwnFilters rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_rqosBitAtRevocation : Apart onlyOwnFilters rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_sessionTypeFromStack : Apart onlyOwnFilters sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem onlyOwnFilters_or_urspReportsInModification : Apart onlyOwnFilters urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ownModificationYields_or_releaseCollisionAtUe : Apart ownModificationYields releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ownModificationYields_or_releaseCommandWinsOverModification : Apart ownModificationYields releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesDnMessageUp_or_releaseCollisionAtUe : Apart passesDnMessageUp releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesDnMessageUp_or_releaseCommandWinsOverModification : Apart passesDnMessageUp releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesEdgeInformationUp_or_releaseCollisionAtUe : Apart passesEdgeInformationUp releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesEdgeInformationUp_or_releaseCommandWinsOverModification : Apart passesEdgeInformationUp releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesErrorCauseUp_or_retryTimerFor32And33 : Apart passesErrorCauseUp retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesErrorCauseUp_or_stopsTimerAt31 : Apart passesErrorCauseUp stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesErrorCauseUp_or_takesCongestionBackOff : Apart passesErrorCauseUp takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesErrorCauseUp_or_takesRejectBackOff : Apart passesErrorCauseUp takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesUuaaRevocationUp_or_releaseCollisionAtUe : Apart passesUuaaRevocationUp releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem passesUuaaRevocationUp_or_releaseCommandWinsOverModification : Apart passesUuaaRevocationUp releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingAfterModificationRequest_or_transportsModificationRequest : Apart pendingAfterModificationRequest transportsModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingAfterReleaseRequest_or_releaseCauseForErrors : Apart pendingAfterReleaseRequest releaseCauseForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_qfiOfRequest : Apart portContainerInModification qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_qriOfRequest : Apart portContainerInModification qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_rediscoveryAfterS1 : Apart portContainerInModification rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_requestsQosHandling : Apart portContainerInModification requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_rqosBitAfterS1 : Apart portContainerInModification rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_rqosBitAtRevocation : Apart portContainerInModification rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_sessionTypeFromStack : Apart portContainerInModification sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem portContainerInModification_or_urspReportsInModification : Apart portContainerInModification urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem processesCommandInOrder_or_releaseCollisionAtUe : Apart processesCommandInOrder releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem processesCommandInOrder_or_releaseCommandWinsOverModification : Apart processesCommandInOrder releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_qriOfRequest : Apart qfiOfRequest qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_rediscoveryAfterS1 : Apart qfiOfRequest rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_requestsQosHandling : Apart qfiOfRequest requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_rqosBitAfterS1 : Apart qfiOfRequest rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_rqosBitAtRevocation : Apart qfiOfRequest rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_sessionTypeFromStack : Apart qfiOfRequest sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qfiOfRequest_or_urspReportsInModification : Apart qfiOfRequest urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qriOfRequest_or_rediscoveryAfterS1 : Apart qriOfRequest rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qriOfRequest_or_requestsQosHandling : Apart qriOfRequest requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qriOfRequest_or_rqosBitAfterS1 : Apart qriOfRequest rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qriOfRequest_or_rqosBitAtRevocation : Apart qriOfRequest rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem qriOfRequest_or_sessionTypeFromStack : Apart qriOfRequest sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
