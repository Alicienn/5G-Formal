import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationRejected
import FiveG.Nas.Session.Services
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

/-- A PDU SESSION MODIFICATION REJECT with #87 and a back-off timer value neither zero nor deactivated: 6.4.2.4.3 leaves #87 out of the causes for which no back-off timer starts, so the UE starts it, and a later paragraph of the same clause has the UE ignore the value for #87. -/
def takesRejectBackOff_against_noBackOffWhenIgnored : Clash takesRejectBackOff noBackOffWhenIgnored where
  situation := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 87, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := startsAsReceived rejectionBackOff, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all

theorem abortsUnforwardedCommand_or_rejectsAfterUnforwardedCommand : Apart abortsUnforwardedCommand rejectsAfterUnforwardedCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsUnforwardedModification_or_abortsUnforwardedRelease : Apart abortsUnforwardedModification abortsUnforwardedRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsUnforwardedModification_or_mayAskAgainAfterUnforwarded : Apart abortsUnforwardedModification mayAskAgainAfterUnforwarded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsUnforwardedModification_or_takesUnforwardedBackOff : Apart abortsUnforwardedModification takesUnforwardedBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsUnforwardedRelease_or_mayAskAgainAfterUnforwarded : Apart abortsUnforwardedRelease mayAskAgainAfterUnforwarded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsUnforwardedRelease_or_takesUnforwardedBackOff : Apart abortsUnforwardedRelease takesUnforwardedBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_alwaysOnAfterS1 : Apart allowsUpgradeWithRequestType alwaysOnAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_apmqfBit : Apart allowsUpgradeWithRequestType apmqfBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_asksDhcpv4InEpco : Apart allowsUpgradeWithRequestType asksDhcpv4InEpco := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_asksSegregation : Apart allowsUpgradeWithRequestType asksSegregation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_atsssBitsForMa : Apart allowsUpgradeWithRequestType atsssBitsForMa := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_c2ContainerInModification : Apart allowsUpgradeWithRequestType c2ContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_causeWhenDeletingForErrors : Apart allowsUpgradeWithRequestType causeWhenDeletingForErrors := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_compressionRenegotiation : Apart allowsUpgradeWithRequestType compressionRenegotiation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_dataOffStatusInModification : Apart allowsUpgradeWithRequestType dataOffStatusInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_deviceInfoAlone : Apart allowsUpgradeWithRequestType deviceInfoAlone := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_deviceInfoInModification : Apart allowsUpgradeWithRequestType deviceInfoInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_dnsRequestAfterS1 : Apart allowsUpgradeWithRequestType dnsRequestAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_edcAfterS1 : Apart allowsUpgradeWithRequestType edcAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_filterNumberAfterS1 : Apart allowsUpgradeWithRequestType filterNumberAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_givesDataOffStatusInRequests : Apart allowsUpgradeWithRequestType givesDataOffStatusInRequests := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_indicatesEdgeSupport : Apart allowsUpgradeWithRequestType indicatesEdgeSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_indicatesMultiHoming : Apart allowsUpgradeWithRequestType indicatesMultiHoming := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_integrityRateAfterS1 : Apart allowsUpgradeWithRequestType integrityRateAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def allowsUpgradeWithRequestType_with_mayAskMaUpgrade : Agree allowsUpgradeWithRequestType mayAskMaUpgrade := ⟨{ facts := [(allowsMaUpgrade, true), (establishedInS1, true), (afterChangeToN1, true), (atsssNetwork, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := maInfoIs "MA PDU session network upgrade is allowed", done := true }, by decide +kernel⟩
theorem allowsUpgradeWithRequestType_or_mayAskRedundancy : Apart allowsUpgradeWithRequestType mayAskRedundancy := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mayGiveDelayBudget : Apart allowsUpgradeWithRequestType mayGiveDelayBudget := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mayIndicatePortTransfer : Apart allowsUpgradeWithRequestType mayIndicatePortTransfer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mayIndicateRtpmmii : Apart allowsUpgradeWithRequestType mayIndicateRtpmmii := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mayLeaveOutUnchangedStatus : Apart allowsUpgradeWithRequestType mayLeaveOutUnchangedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mayRequestRds : Apart allowsUpgradeWithRequestType mayRequestRds := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mbsContainerInRequest : Apart allowsUpgradeWithRequestType mbsContainerInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_mh6BitAfterS1 : Apart allowsUpgradeWithRequestType mh6BitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_neverRqosAgain : Apart allowsUpgradeWithRequestType neverRqosAgain := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_noDelayBudgetOtherwise : Apart allowsUpgradeWithRequestType noDelayBudgetOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_noPortTransferBitWithoutSupport : Apart allowsUpgradeWithRequestType noPortTransferBitWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_noRdsRequestWithoutSupport : Apart allowsUpgradeWithRequestType noRdsRequestWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_noRenegotiationWithoutOffer : Apart allowsUpgradeWithRequestType noRenegotiationWithoutOffer := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_noRtpmmiiWithoutSupport : Apart allowsUpgradeWithRequestType noRtpmmiiWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_onlyOwnFilters : Apart allowsUpgradeWithRequestType onlyOwnFilters := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_portContainerInModification : Apart allowsUpgradeWithRequestType portContainerInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_qfiOfRequest : Apart allowsUpgradeWithRequestType qfiOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_qriOfRequest : Apart allowsUpgradeWithRequestType qriOfRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_rediscoveryAfterS1 : Apart allowsUpgradeWithRequestType rediscoveryAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_requestsQosHandling : Apart allowsUpgradeWithRequestType requestsQosHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_rqosBitAfterS1 : Apart allowsUpgradeWithRequestType rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_rqosBitAtRevocation : Apart allowsUpgradeWithRequestType rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_sessionTypeFromStack : Apart allowsUpgradeWithRequestType sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsUpgradeWithRequestType_or_urspReportsInModification : Apart allowsUpgradeWithRequestType urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnAfterS1_or_apmqfBit : Apart alwaysOnAfterS1 apmqfBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
