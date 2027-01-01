import FiveG.Security.Pairs
import FiveG.Security.ServiceSubjects

/-! Pairs of rules of 33.501 12, 14 to 18 and annexes B to D on one occasion. Most never apply together: their deeds differ, or what one supposes is what the other excludes. For the others, a situation where both are followed. -/
namespace FiveG.Security

theorem sliceNeedsAnAuthorization_or_sliceWaitsForTheAuthentication : Apart sliceNeedsAnAuthorization sliceWaitsForTheAuthentication := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ueAsksForSlices_or_ongoingSliceIsNotAskedFor : Apart ueAsksForSlices ongoingSliceIsNotAskedFor := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem initialRequestIsAuthenticated_or_laterRequestMaySkipIt : Apart initialRequestIsAuthenticated laterRequestMaySkipIt := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem initialRequestIsAuthenticated_or_skippingHasItsConditions : Apart initialRequestIsAuthenticated skippingHasItsConditions := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem laterRequestMaySkipIt_or_skippingHasItsConditions : Apart laterRequestMaySkipIt skippingHasItsConditions := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem sliceAuthenticationUsesEap_or_sliceCredentialsAreOther : Apart sliceAuthenticationUsesEap sliceCredentialsAreOther := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem earlierSliceResultMayBeFound_or_secondAccessMaySkipNssaa : Apart earlierSliceResultMayBeFound secondAccessMaySkipNssaa := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem amfTellsTheUeTheSliceResult_or_sliceResultChangesTheConfiguration : Apart amfTellsTheUeTheSliceResult sliceResultChangesTheConfiguration := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem serverAsksForTheSliceAgain_or_serverMayAskDirectly : Apart serverAsksForTheSliceAgain serverMayAskDirectly := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nssaafLooksForTheAmf_or_foreignServerIsNotFollowed : Apart nssaafLooksForTheAmf foreignServerIsNotFollowed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem serverIsAnswered_or_registeredAmfIsNotified : Apart serverIsAnswered registeredAmfIsNotified := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem serverIsAnswered_or_procedureStopsWithoutAnAmf : Apart serverIsAnswered procedureStopsWithoutAnAmf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem registeredAmfIsNotified_or_procedureStopsWithoutAnAmf : Apart registeredAmfIsNotified procedureStopsWithoutAnAmf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem usedSliceIsAuthenticatedAgain_or_unusedSliceIsForgotten : Apart usedSliceIsAuthenticatedAgain unusedSliceIsForgotten := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem defaultSliceMayReplaceIt_or_noSliceBringsADeregistration : Apart defaultSliceMayReplaceIt noSliceBringsADeregistration := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesUseTls_or_monitoringDataIsProtectedAtTransport : Apart exposedInterfacesUseTls monitoringDataIsProtectedAtTransport := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesUseTls_or_exposedInterfacesFollowTheProfiles : Apart exposedInterfacesUseTls exposedInterfacesFollowTheProfiles := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesUseTls_or_certificatesAuthenticateTheAf : Apart exposedInterfacesUseTls certificatesAuthenticateTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesUseTls_or_managementHasTwoKindsOfCredentials : Apart exposedInterfacesUseTls managementHasTwoKindsOfCredentials := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem monitoringDataIsProtectedAtTransport_or_exposedInterfacesFollowTheProfiles : Apart monitoringDataIsProtectedAtTransport exposedInterfacesFollowTheProfiles := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_certificatesAuthenticateTheAf : Apart exposedInterfacesFollowTheProfiles certificatesAuthenticateTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_managementHasTwoKindsOfCredentials : Apart exposedInterfacesFollowTheProfiles managementHasTwoKindsOfCredentials := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem insideAfMayGetTheSlice_or_outsideAfGetsNoSlice : Apart insideAfMayGetTheSlice outsideAfGetsNoSlice := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem afSubscribesAtTheNef_or_outsideAfNamesItsService : Apart afSubscribesAtTheNef outsideAfNamesItsService := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefAnswersTheAf_or_nefChecksTheAfToken : Apart nefAnswersTheAf nefChecksTheAfToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefMayLookForTheNsacf_or_unauthorizedAfGetsNoQuery : Apart nefMayLookForTheNsacf unauthorizedAfGetsNoQuery := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefMayLookForTheNsacf_or_nefForwardsToTheNsacf : Apart nefMayLookForTheNsacf nefForwardsToTheNsacf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem unauthorizedAfGetsNoQuery_or_nefForwardsToTheNsacf : Apart unauthorizedAfGetsNoQuery nefForwardsToTheNsacf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem upfConnectsToTheProxy_or_quicFollowsTheTlsProfile : Apart upfConnectsToTheProxy quicFollowsTheTlsProfile := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mriIsAppended_or_noMriHasLengthZero : Apart mriIsAppended noMriHasLengthZero := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mriIsAppended_or_noMriHasNoOtherField : Apart mriIsAppended noMriHasNoOtherField := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mriIsAppended_or_connectionIdIsReplaced : Apart mriIsAppended connectionIdIsReplaced := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem noMriHasLengthZero_or_noMriHasNoOtherField : Apart noMriHasLengthZero noMriHasNoOtherField := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem noMriHasLengthZero_or_connectionIdIsReplaced : Apart noMriHasLengthZero connectionIdIsReplaced := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem noMriHasNoOtherField_or_connectionIdIsReplaced : Apart noMriHasNoOtherField connectionIdIsReplaced := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mriCounterIsAcceptedOnce_or_reusedCounterIsNotForwarded : Apart mriCounterIsAcceptedOnce reusedCounterIsNotForwarded := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem privateNetworksUseNais_or_realmIsAlwaysThere : Apart privateNetworksUseNais realmIsAlwaysThere := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem additionalMethodBindsTheNetwork_or_emskGivesKausf : Apart additionalMethodBindsTheNetwork emskGivesKausf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ausfChecksTheNetwork_or_unentitledNetworkGetsNoKey : Apart ausfChecksTheNetwork unentitledNetworkGetsNoKey := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem requestHasItsParameters_or_parametersStayTheSame : Apart requestHasItsParameters parametersStayTheSame := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ueRegistersForEapTls_or_onlyTheUsernameIsEncrypted : Apart ueRegistersForEapTls onlyTheUsernameIsEncrypted := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ueRegistersForEapTls_or_realmIsNotEncrypted : Apart ueRegistersForEapTls realmIsNotEncrypted := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem onlyTheUsernameIsEncrypted_or_realmIsNotEncrypted : Apart onlyTheUsernameIsEncrypted realmIsNotEncrypted := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ueSendsItsCertificate_or_falseServerGetsNoCertificate : Apart ueSendsItsCertificate falseServerGetsNoCertificate := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ausfAuthenticatesTheClient_or_foreignCertificateIsNotAccepted : Apart ausfAuthenticatesTheClient foreignCertificateIsNotAccepted := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem verifiedClientGoesOn_or_failedClientDoesNotGoOn : Apart verifiedClientGoesOn failedClientDoesNotGoOn := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nasDoesNotUndoTlsPrivacy_or_nullSchemeMayHaveAnEmptyName : Apart nasDoesNotUndoTlsPrivacy nullSchemeMayHaveAnEmptyName := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem certificateWaitsForTls_or_certificateIsNotInClear : Apart certificateWaitsForTls certificateIsNotInClear := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem akmaDataMayBeGiven_or_akmaDataNeedTheSubscription : Apart akmaDataMayBeGiven akmaDataNeedTheSubscription := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem eciesFollowsItsStandards_or_oldEciesIsNotUsed : Apart eciesFollowsItsStandards oldEciesIsNotUsed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem freshSuciHasItsKeys_or_ephemeralPairIsNotUsedTwice : Apart freshSuciHasItsKeys ephemeralPairIsNotUsedTwice := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nullCipheringIsProcessedAlike_or_nullKeystreamNeedsTheLengthOnly : Apart nullCipheringIsProcessedAlike nullKeystreamNeedsTheLengthOnly := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nullIntegrityIsProcessedAlike_or_nullIntegrityHasNoReplayProtection : Apart nullIntegrityIsProcessedAlike nullIntegrityHasNoReplayProtection := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nullIntegrityIsProcessedAlike_or_nullMacIsNotChecked : Apart nullIntegrityIsProcessedAlike nullMacIsNotChecked := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nullIntegrityHasNoReplayProtection_or_nullMacIsNotChecked : Apart nullIntegrityHasNoReplayProtection nullMacIsNotChecked := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem signallingHasNoNullIntegrity_or_dataHaveNoNullIntegrity : Apart signallingHasNoNullIntegrity dataHaveNoNullIntegrity := ⟨fun _ => casesApart (by decide +kernel)⟩

end FiveG.Security
