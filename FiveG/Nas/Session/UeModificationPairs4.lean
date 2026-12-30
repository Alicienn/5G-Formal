import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem appliesRetryAtRatChange_or_mayReleaseAt31 : Apart appliesRetryAtRatChange mayReleaseAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_mbsOutcomeAtReject : Apart appliesRetryAtRatChange mbsOutcomeAtReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_noBackOffWhenIgnored : Apart appliesRetryAtRatChange noBackOffWhenIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_passesErrorCauseUp : Apart appliesRetryAtRatChange passesErrorCauseUp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_retryTimerFor32And33 : Apart appliesRetryAtRatChange retryTimerFor32And33 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_stopsTimerAt31 : Apart appliesRetryAtRatChange stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_takesCongestionBackOff : Apart appliesRetryAtRatChange takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem appliesRetryAtRatChange_or_takesRejectBackOff : Apart appliesRetryAtRatChange takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_asksSegregation : Apart asksDhcpv4InEpco asksSegregation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_atsssBitsForMa : Apart asksDhcpv4InEpco atsssBitsForMa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_c2ContainerInModification : Apart asksDhcpv4InEpco c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_causeWhenDeletingForErrors : Apart asksDhcpv4InEpco causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_compressionRenegotiation : Apart asksDhcpv4InEpco compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_dataOffStatusInModification : Apart asksDhcpv4InEpco dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_deviceInfoAlone : Apart asksDhcpv4InEpco deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_deviceInfoInModification : Apart asksDhcpv4InEpco deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_dnsRequestAfterS1 : Apart asksDhcpv4InEpco dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_edcAfterS1 : Apart asksDhcpv4InEpco edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_filterNumberAfterS1 : Apart asksDhcpv4InEpco filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_integrityRateAfterS1 : Apart asksDhcpv4InEpco integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mayAskMaUpgrade : Apart asksDhcpv4InEpco mayAskMaUpgrade := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mayGiveDelayBudget : Apart asksDhcpv4InEpco mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mayIndicatePortTransfer : Apart asksDhcpv4InEpco mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mayIndicateRtpmmii : Apart asksDhcpv4InEpco mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mbsContainerInRequest : Apart asksDhcpv4InEpco mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_mh6BitAfterS1 : Apart asksDhcpv4InEpco mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_neverRqosAgain : Apart asksDhcpv4InEpco neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_noDelayBudgetOtherwise : Apart asksDhcpv4InEpco noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_noPortTransferBitWithoutSupport : Apart asksDhcpv4InEpco noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_noRenegotiationWithoutOffer : Apart asksDhcpv4InEpco noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_noRtpmmiiWithoutSupport : Apart asksDhcpv4InEpco noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_onlyOwnFilters : Apart asksDhcpv4InEpco onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_portContainerInModification : Apart asksDhcpv4InEpco portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_qfiOfRequest : Apart asksDhcpv4InEpco qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_qriOfRequest : Apart asksDhcpv4InEpco qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_rediscoveryAfterS1 : Apart asksDhcpv4InEpco rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_requestsQosHandling : Apart asksDhcpv4InEpco requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_rqosBitAfterS1 : Apart asksDhcpv4InEpco rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_rqosBitAtRevocation : Apart asksDhcpv4InEpco rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksDhcpv4InEpco_or_urspReportsInModification : Apart asksDhcpv4InEpco urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_atsssBitsForMa : Apart asksSegregation atsssBitsForMa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_c2ContainerInModification : Apart asksSegregation c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_causeWhenDeletingForErrors : Apart asksSegregation causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_compressionRenegotiation : Apart asksSegregation compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_dataOffStatusInModification : Apart asksSegregation dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_deviceInfoAlone : Apart asksSegregation deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_deviceInfoInModification : Apart asksSegregation deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_dnsRequestAfterS1 : Apart asksSegregation dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_edcAfterS1 : Apart asksSegregation edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSegregation_or_filterNumberAfterS1 : Apart asksSegregation filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
