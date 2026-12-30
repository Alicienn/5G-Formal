import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Registration.Accepting
import FiveG.Nas.Registration.Capabilities
import FiveG.Nas.Registration.Granting
import FiveG.Nas.Registration.Request
import FiveG.Nas.Registration.Slicing
import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Registration.UpdateRequest
import FiveG.Nas.Registration.UpdateSessions

/-! Pairs of the rules that the reading of 24.501 5.5.1.2.2 and 5.5.1.2.4 added (what the UE and the AMF leave out of a registration) with the rules they meet in a subject -/
namespace FiveG.Nas

theorem allowedShareNssrg_or_noNsagUnasked : Apart allowedShareNssrg noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowedShareNssrg_or_replacementInAccept : Apart allowedShareNssrg replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem allowsNoneOtherwise_or_s1AndRacsWithheld : Apart allowsNoneOtherwise s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersMobileIab_or_noFeatureUnasked : Apart answersMobileIab noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSubjectSlices_or_noNsagUnasked : Apart answersSubjectSlices noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersSubjectSlices_or_replacementInAccept : Apart answersSubjectSlices replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithDefaults_or_noNsagUnasked : Apart answersWithDefaults noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithDefaults_or_replacementInAccept : Apart answersWithDefaults replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithoutNssaa_or_noNsagUnasked : Apart answersWithoutNssaa noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersWithoutNssaa_or_replacementInAccept : Apart answersWithoutNssaa replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksKeysWhenNeeded_or_s1AndRacsWithheld : Apart asksKeysWhenNeeded s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesCiot_or_capabilitiesWithheld : Apart capabilitiesCiot capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesMultiHop_or_capabilitiesWithheld : Apart capabilitiesMultiHop capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesMusim_or_capabilitiesWithheld : Apart capabilitiesMusim capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesNetworks_or_capabilitiesWithheld : Apart capabilitiesNetworks capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesPagingAssistance_or_capabilitiesWithheld : Apart capabilitiesPagingAssistance capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesPositioning_or_capabilitiesWithheld : Apart capabilitiesPositioning capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesProse_or_capabilitiesWithheld : Apart capabilitiesProse capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesRanging_or_capabilitiesWithheld : Apart capabilitiesRanging capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesSlices_or_capabilitiesWithheld : Apart capabilitiesSlices capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesV2xA2x_or_capabilitiesWithheld : Apart capabilitiesV2xA2x capabilitiesWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesWithheld_or_capabilitySorSnpn : Apart capabilitiesWithheld capabilitySorSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem capabilitiesWithheld_or_musimOnlyWhatItSupports : Apart capabilitiesWithheld musimOnlyWhatItSupports := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem containerByContext_or_s1AndRacsWithheld : Apart containerByContext s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem disasterPlmnInRequest_or_s1AndRacsWithheld : Apart disasterPlmnInRequest s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fallbackUplinkStatus_or_s1AndRacsWithheld : Apart fallbackUplinkStatus s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fitsConfiguredToNssrg_or_noNsagUnasked : Apart fitsConfiguredToNssrg noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem fitsConfiguredToNssrg_or_replacementInAccept : Apart fitsConfiguredToNssrg replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem followOnWhenNeeded_or_s1AndRacsWithheld : Apart followOnWhenNeeded s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAllowedToRequest_or_noNsagUnasked : Apart givesAllowedToRequest noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAllowedToRequest_or_replacementInAccept : Apart givesAllowedToRequest replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAllowedWhenPaged_or_s1AndRacsWithheld : Apart givesAllowedWhenPaged s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesFacilityBit_or_noFeatureUnasked : Apart givesFacilityBit noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesFreeDefaults_or_noNsagUnasked : Apart givesFreeDefaults noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesFreeDefaults_or_replacementInAccept : Apart givesFreeDefaults replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesNewConfigured_or_noNsagUnasked : Apart givesNewConfigured noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesNewConfigured_or_replacementInAccept : Apart givesNewConfigured replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPartialNssais_or_noNsagUnasked : Apart givesPartialNssais noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPartialNssais_or_replacementInAccept : Apart givesPartialNssais replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPendingInUpdate_or_noNsagUnasked : Apart givesPendingInUpdate noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPendingInUpdate_or_replacementInAccept : Apart givesPendingInUpdate replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPolicies_or_noPolicyUnasked : Apart givesPolicies noPolicyUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPositioningBits_or_noFeatureUnasked : Apart givesPositioningBits noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesSatelliteForbiddenTais_or_noFeatureUnasked : Apart givesSatelliteForbiddenTais noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesFullSlices_or_noNsagUnasked : Apart handlesFullSlices noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem handlesFullSlices_or_replacementInAccept : Apart handlesFullSlices replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsOwnTechnology_or_noPolicyUnasked : Apart keepsOwnTechnology noPolicyUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsNsagTaiLists_or_noNsagUnasked : Apart limitsNsagTaiLists noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsNsagTaiLists_or_replacementInAccept : Apart limitsNsagTaiLists replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mapsConfiguredSlices_or_noNsagUnasked : Apart mapsConfiguredSlices noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mapsConfiguredSlices_or_replacementInAccept : Apart mapsConfiguredSlices replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem marksAlwaysOn_or_s1AndRacsWithheld : Apart marksAlwaysOn s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskReconnection_or_noFeatureUnasked : Apart mayAskReconnection noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAskReleaseOrRestriction_or_s1AndRacsWithheld : Apart mayAskReleaseOrRestriction s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveCapabilityId_or_noFeatureUnasked : Apart mayGiveCapabilityId noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveDisasterLists_or_noFeatureUnasked : Apart mayGiveDisasterLists noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNewConfigured_or_noNsagUnasked : Apart mayGiveNewConfigured noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNewConfigured_or_replacementInAccept : Apart mayGiveNewConfigured replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNsagInfo_or_noNsagUnasked : Apart mayGiveNsagInfo noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveNsagInfo_or_replacementInAccept : Apart mayGiveNsagInfo replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGivePolicies_or_noPolicyUnasked : Apart mayGivePolicies noPolicyUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveProbability_or_s1AndRacsWithheld : Apart mayGiveProbability s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectedNssai_or_noNsagUnasked : Apart mayGiveRejectedNssai noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRejectedNssai_or_replacementInAccept : Apart mayGiveRejectedNssai replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveSessionStatus_or_s1AndRacsWithheld : Apart mayGiveSessionStatus s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveSliceBackOff_or_noNsagUnasked : Apart mayGiveSliceBackOff noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveSliceBackOff_or_replacementInAccept : Apart mayGiveSliceBackOff replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveUplinkStatus_or_s1AndRacsWithheld : Apart mayGiveUplinkStatus s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayPartlyRejectWithPending_or_noNsagUnasked : Apart mayPartlyRejectWithPending noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayPartlyRejectWithPending_or_replacementInAccept : Apart mayPartlyRejectWithPending replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenewAllowed_or_noNsagUnasked : Apart mayRenewAllowed noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenewAllowed_or_replacementInAccept : Apart mayRenewAllowed replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem networkIdFirst_or_s1AndRacsWithheld : Apart networkIdFirst s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noContainerInRequest_or_s1AndRacsWithheld : Apart noContainerInRequest s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noDisasterListsWithoutMint_or_noFeatureUnasked : Apart noDisasterListsWithoutMint noFeatureUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noFallbackStatusHere_or_s1AndRacsWithheld : Apart noFallbackStatusHere s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noFeatureUnasked_or_oneCapabilityIe : Apart noFeatureUnasked oneCapabilityIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsacDefaults_or_noNsagUnasked : Apart noNsacDefaults noNsagUnasked := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsacDefaults_or_replacementInAccept : Apart noNsacDefaults replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_noRejectedInOnboarding : Apart noNsagUnasked noRejectedInOnboarding := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_pendingIsComplete : Apart noNsagUnasked pendingIsComplete := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_rejectedGoesInItsIe : Apart noNsagUnasked rejectedGoesInItsIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_rejectedNotInOtherIe : Apart noNsagUnasked rejectedNotInOtherIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_replacementInAccept : Apart noNsagUnasked replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_shouldNotAllowFull : Apart noNsagUnasked shouldNotAllowFull := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_shouldRejectFullForArea : Apart noNsagUnasked shouldRejectFullForArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_shouldSpreadSliceBackOffs : Apart noNsagUnasked shouldSpreadSliceBackOffs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_splitSubjectIsNotRejected : Apart noNsagUnasked splitSubjectIsNotRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noNsagUnasked_or_updatesSliceInformation : Apart noNsagUnasked updatesSliceInformation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noProbabilityOtherwise_or_s1AndRacsWithheld : Apart noProbabilityOtherwise s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRejectedInOnboarding_or_replacementInAccept : Apart noRejectedInOnboarding replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRestrictionToLift_or_s1AndRacsWithheld : Apart noRestrictionToLift s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noUplinkStatusHere_or_s1AndRacsWithheld : Apart noUplinkStatusHere s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pendingIsComplete_or_replacementInAccept : Apart pendingIsComplete replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem policySectionsInRequest_or_s1AndRacsWithheld : Apart policySectionsInRequest s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem racsInInitialRequest_or_s1AndRacsWithheld : Apart racsInInitialRequest s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectedGoesInItsIe_or_replacementInAccept : Apart rejectedGoesInItsIe replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectedNotInOtherIe_or_replacementInAccept : Apart rejectedNotInOtherIe replacementInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseAskedInRequest_or_s1AndRacsWithheld : Apart releaseAskedInRequest s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_shouldNotAllowFull : Apart replacementInAccept shouldNotAllowFull := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_shouldRejectFullForArea : Apart replacementInAccept shouldRejectFullForArea := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_shouldSpreadSliceBackOffs : Apart replacementInAccept shouldSpreadSliceBackOffs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_splitSubjectIsNotRejected : Apart replacementInAccept splitSubjectIsNotRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem replacementInAccept_or_updatesSliceInformation : Apart replacementInAccept updatesSliceInformation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem reportsUnavailability_or_s1AndRacsWithheld : Apart reportsUnavailability s1AndRacsWithheld := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_s1ChangeItems : Apart s1AndRacsWithheld s1ChangeItems := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_s1ModeInRequest : Apart s1AndRacsWithheld s1ModeInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_shouldAskKeys : Apart s1AndRacsWithheld shouldAskKeys := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_srvccInRequest : Apart s1AndRacsWithheld srvccInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_switchesNon3gppPath : Apart s1AndRacsWithheld switchesNon3gppPath := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_tellsRadioChange : Apart s1AndRacsWithheld tellsRadioChange := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_uasInRequest : Apart s1AndRacsWithheld uasInRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem s1AndRacsWithheld_or_uplinkStatusLeavesOut : Apart s1AndRacsWithheld uplinkStatusLeavesOut := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
