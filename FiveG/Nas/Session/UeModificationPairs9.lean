import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.Basics
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Qos
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem checksTftSyntax_or_releaseCommandWinsOverModification : Apart checksTftSyntax releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem completesModification_or_ignoresCommandDuringRelease : Apart completesModification ignoresCommandDuringRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem completesModification_or_releaseCollisionAtUe : Apart completesModification releaseCollisionAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem completesModification_or_releaseCommandWinsOverModification : Apart completesModification releaseCommandWinsOverModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_dataOffStatusInModification : Apart compressionRenegotiation dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_deviceInfoAlone : Apart compressionRenegotiation deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_deviceInfoInModification : Apart compressionRenegotiation deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_dnsRequestAfterS1 : Apart compressionRenegotiation dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_edcAfterS1 : Apart compressionRenegotiation edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_filterNumberAfterS1 : Apart compressionRenegotiation filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_givesDataOffStatusInRequests : Apart compressionRenegotiation givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_indicatesEdgeSupport : Apart compressionRenegotiation indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_indicatesMultiHoming : Apart compressionRenegotiation indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_integrityRateAfterS1 : Apart compressionRenegotiation integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayAskMaUpgrade : Apart compressionRenegotiation mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayAskRedundancy : Apart compressionRenegotiation mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayGiveDelayBudget : Apart compressionRenegotiation mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayIndicatePortTransfer : Apart compressionRenegotiation mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayIndicateRtpmmii : Apart compressionRenegotiation mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayLeaveOutUnchangedStatus : Apart compressionRenegotiation mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mayRequestRds : Apart compressionRenegotiation mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mbsContainerInRequest : Apart compressionRenegotiation mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_mh6BitAfterS1 : Apart compressionRenegotiation mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_neverRqosAgain : Apart compressionRenegotiation neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_noDelayBudgetOtherwise : Apart compressionRenegotiation noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_noPortTransferBitWithoutSupport : Apart compressionRenegotiation noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_noRdsRequestWithoutSupport : Apart compressionRenegotiation noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_noRenegotiationWithoutOffer : Apart compressionRenegotiation noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_noRtpmmiiWithoutSupport : Apart compressionRenegotiation noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_onlyOwnFilters : Apart compressionRenegotiation onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_portContainerInModification : Apart compressionRenegotiation portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_qfiOfRequest : Apart compressionRenegotiation qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_qriOfRequest : Apart compressionRenegotiation qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_rediscoveryAfterS1 : Apart compressionRenegotiation rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_requestsQosHandling : Apart compressionRenegotiation requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_rqosBitAfterS1 : Apart compressionRenegotiation rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_rqosBitAtRevocation : Apart compressionRenegotiation rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_sessionTypeFromStack : Apart compressionRenegotiation sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem compressionRenegotiation_or_urspReportsInModification : Apart compressionRenegotiation urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsDerivedRuleFromRqi_or_ignoresRqiAfterRevocation : Apart createsDerivedRuleFromRqi ignoresRqiAfterRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsModificationRequest_or_noRequestTypeForDataOff : Apart createsModificationRequest noRequestTypeForDataOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsModificationRequest_or_pendingAfterModificationRequest : Apart createsModificationRequest pendingAfterModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsModificationRequest_or_transportsModificationRequest : Apart createsModificationRequest transportsModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsReleaseRequest_or_mayGiveReleaseRequestCause : Apart createsReleaseRequest mayGiveReleaseRequestCause := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsReleaseRequest_or_pendingAfterReleaseRequest : Apart createsReleaseRequest pendingAfterReleaseRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem createsReleaseRequest_or_releaseCauseForErrors : Apart createsReleaseRequest releaseCauseForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_deviceInfoAlone : Apart dataOffStatusInModification deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_deviceInfoInModification : Apart dataOffStatusInModification deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_dnsRequestAfterS1 : Apart dataOffStatusInModification dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dataOffStatusInModification_or_edcAfterS1 : Apart dataOffStatusInModification edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
