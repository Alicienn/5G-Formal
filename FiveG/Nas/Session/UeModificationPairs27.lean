import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Qos
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem noModificationForEmergency_or_smOnlyWithMmContext : Apart noModificationForEmergency smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_noRdsRequestWithoutSupport : Apart noPortTransferBitWithoutSupport noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_noRenegotiationWithoutOffer : Apart noPortTransferBitWithoutSupport noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_noRtpmmiiWithoutSupport : Apart noPortTransferBitWithoutSupport noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_onlyOwnFilters : Apart noPortTransferBitWithoutSupport onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_portContainerInModification : Apart noPortTransferBitWithoutSupport portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_qfiOfRequest : Apart noPortTransferBitWithoutSupport qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_qriOfRequest : Apart noPortTransferBitWithoutSupport qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_rediscoveryAfterS1 : Apart noPortTransferBitWithoutSupport rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_requestsQosHandling : Apart noPortTransferBitWithoutSupport requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_rqosBitAfterS1 : Apart noPortTransferBitWithoutSupport rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_rqosBitAtRevocation : Apart noPortTransferBitWithoutSupport rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_sessionTypeFromStack : Apart noPortTransferBitWithoutSupport sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortTransferBitWithoutSupport_or_urspReportsInModification : Apart noPortTransferBitWithoutSupport urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_noRenegotiationWithoutOffer : Apart noRdsRequestWithoutSupport noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_noRtpmmiiWithoutSupport : Apart noRdsRequestWithoutSupport noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_onlyOwnFilters : Apart noRdsRequestWithoutSupport onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_portContainerInModification : Apart noRdsRequestWithoutSupport portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_qfiOfRequest : Apart noRdsRequestWithoutSupport qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_qriOfRequest : Apart noRdsRequestWithoutSupport qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_rediscoveryAfterS1 : Apart noRdsRequestWithoutSupport rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_requestsQosHandling : Apart noRdsRequestWithoutSupport requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_rqosBitAfterS1 : Apart noRdsRequestWithoutSupport rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_rqosBitAtRevocation : Apart noRdsRequestWithoutSupport rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRdsRequestWithoutSupport_or_urspReportsInModification : Apart noRdsRequestWithoutSupport urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRejectBackOffForPriority_or_specificRejectCauses : Apart noRejectBackOffForPriority specificRejectCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_noRtpmmiiWithoutSupport : Apart noRenegotiationWithoutOffer noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_onlyOwnFilters : Apart noRenegotiationWithoutOffer onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_portContainerInModification : Apart noRenegotiationWithoutOffer portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_qfiOfRequest : Apart noRenegotiationWithoutOffer qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_qriOfRequest : Apart noRenegotiationWithoutOffer qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_rediscoveryAfterS1 : Apart noRenegotiationWithoutOffer rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_requestsQosHandling : Apart noRenegotiationWithoutOffer requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_rqosBitAfterS1 : Apart noRenegotiationWithoutOffer rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_rqosBitAtRevocation : Apart noRenegotiationWithoutOffer rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_sessionTypeFromStack : Apart noRenegotiationWithoutOffer sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRenegotiationWithoutOffer_or_urspReportsInModification : Apart noRenegotiationWithoutOffer urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRequestTypeForDataOff_or_pendingAfterModificationRequest : Apart noRequestTypeForDataOff pendingAfterModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRequestTypeForDataOff_or_transportsModificationRequest : Apart noRequestTypeForDataOff transportsModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRetryWithoutHandover_or_rejectsAfterUnforwardedCommand : Apart noRetryWithoutHandover rejectsAfterUnforwardedCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRevocationWithoutSupport_or_noRevokingModificationWhileHeld : Apart noRevocationWithoutSupport noRevokingModificationWhileHeld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRevocationWithoutSupport_or_releasesInsteadOfRevoking : Apart noRevocationWithoutSupport releasesInsteadOfRevoking := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRevokingModificationWhileHeld_or_releasesInsteadOfRevoking : Apart noRevokingModificationWhileHeld releasesInsteadOfRevoking := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_onlyOwnFilters : Apart noRtpmmiiWithoutSupport onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_portContainerInModification : Apart noRtpmmiiWithoutSupport portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_qfiOfRequest : Apart noRtpmmiiWithoutSupport qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_qriOfRequest : Apart noRtpmmiiWithoutSupport qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_rediscoveryAfterS1 : Apart noRtpmmiiWithoutSupport rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_requestsQosHandling : Apart noRtpmmiiWithoutSupport requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRtpmmiiWithoutSupport_or_rqosBitAfterS1 : Apart noRtpmmiiWithoutSupport rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
