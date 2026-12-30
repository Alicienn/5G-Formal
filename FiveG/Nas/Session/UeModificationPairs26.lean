import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem mh6BitAfterS1_or_urspReportsInModification : Apart mh6BitAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem modificationRetransmission_or_releaseCollisionAtUe : Apart modificationRetransmission releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem modificationRetransmission_or_releaseCommandWinsOverModification : Apart modificationRetransmission releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_noDelayBudgetOtherwise : Apart neverRqosAgain noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_noPortTransferBitWithoutSupport : Apart neverRqosAgain noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_noRdsRequestWithoutSupport : Apart neverRqosAgain noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_noRenegotiationWithoutOffer : Apart neverRqosAgain noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_noRtpmmiiWithoutSupport : Apart neverRqosAgain noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_onlyOwnFilters : Apart neverRqosAgain onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_portContainerInModification : Apart neverRqosAgain portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_qfiOfRequest : Apart neverRqosAgain qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_qriOfRequest : Apart neverRqosAgain qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_rediscoveryAfterS1 : Apart neverRqosAgain rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_requestsQosHandling : Apart neverRqosAgain requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_rqosBitAfterS1 : Apart neverRqosAgain rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_rqosBitAtRevocation : Apart neverRqosAgain rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_sessionTypeFromStack : Apart neverRqosAgain sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem neverRqosAgain_or_urspReportsInModification : Apart neverRqosAgain urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAuthRetryWhileHeld_or_noCiotWhileCongested : Apart noAuthRetryWhileHeld noCiotWhileCongested := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAuthRetryWhileHeld_or_noModificationAfterS1Refusal : Apart noAuthRetryWhileHeld noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAuthRetryWhileHeld_or_noModificationForEmergency : Apart noAuthRetryWhileHeld noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noBackOffWhenIgnored_or_passesErrorCauseUp : Apart noBackOffWhenIgnored passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noBackOffWhenIgnored_or_retryTimerFor32And33 : Apart noBackOffWhenIgnored retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noBackOffWhenIgnored_or_stopsTimerAt31 : Apart noBackOffWhenIgnored stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noBackOffWhenIgnored_or_takesCongestionBackOff : Apart noBackOffWhenIgnored takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCiotWhileCongested_or_noModificationAfterS1Refusal : Apart noCiotWhileCongested noModificationAfterS1Refusal := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCiotWhileCongested_or_noModificationForEmergency : Apart noCiotWhileCongested noModificationForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCiotWhileCongested_or_smContextFirst : Apart noCiotWhileCongested smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCiotWhileCongested_or_smOnlyWithMmContext : Apart noCiotWhileCongested smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCongestionCauseForDataOff_or_noRejectBackOffForPriority : Apart noCongestionCauseForDataOff noRejectBackOffForPriority := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCongestionCauseForDataOff_or_specificRejectCauses : Apart noCongestionCauseForDataOff specificRejectCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_noPortTransferBitWithoutSupport : Apart noDelayBudgetOtherwise noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_noRdsRequestWithoutSupport : Apart noDelayBudgetOtherwise noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_noRenegotiationWithoutOffer : Apart noDelayBudgetOtherwise noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_noRtpmmiiWithoutSupport : Apart noDelayBudgetOtherwise noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_onlyOwnFilters : Apart noDelayBudgetOtherwise onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_portContainerInModification : Apart noDelayBudgetOtherwise portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_qfiOfRequest : Apart noDelayBudgetOtherwise qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_qriOfRequest : Apart noDelayBudgetOtherwise qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_rediscoveryAfterS1 : Apart noDelayBudgetOtherwise rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_requestsQosHandling : Apart noDelayBudgetOtherwise requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_rqosBitAfterS1 : Apart noDelayBudgetOtherwise rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_rqosBitAtRevocation : Apart noDelayBudgetOtherwise rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_sessionTypeFromStack : Apart noDelayBudgetOtherwise sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDelayBudgetOtherwise_or_urspReportsInModification : Apart noDelayBudgetOtherwise urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def noLocalJoinOutsideArea_with_noRefusedJoin : Agree noLocalJoinOutsideArea noRefusedJoin := ⟨{ facts := [(localMbs, true), (validMbsArea, true), (sameAreaRefused, true), (taiInMbsArea, false), (cellInMbsArea, false)], deed := joinsMbs, done := false }, by decide +kernel⟩
def noModificationAfterS1Refusal_with_noModificationForEmergency : Agree noModificationAfterS1Refusal noModificationForEmergency := ⟨{ facts := [(blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (emergencySession, true), (dataOffChange, false), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩
theorem noModificationAfterS1Refusal_or_smContextFirst : Apart noModificationAfterS1Refusal smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noModificationAfterS1Refusal_or_smOnlyWithMmContext : Apart noModificationAfterS1Refusal smOnlyWithMmContext := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noModificationForEmergency_or_smContextFirst : Apart noModificationForEmergency smContextFirst := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
