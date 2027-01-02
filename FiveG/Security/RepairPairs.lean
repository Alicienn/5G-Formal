import FiveG.Security.AccessPairs
import FiveG.Security.FurtherPairs
import FiveG.Security.SbiPairs
import FiveG.Security.ServicePairs
import FiveG.Security.ClauseRepairs

/-! Pairs of the rules of `ClauseRepairs.lean` with each other and with older ones. Most never apply together; for the others, a situation where both are followed. -/
namespace FiveG.Security

theorem amfUsesNullSecurityForTheFnRg_or_nullSecurityNeedsTheWaiver : Apart amfUsesNullSecurityForTheFnRg nullSecurityNeedsTheWaiver := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ausfVerifiesTheDevice_or_failedDeviceGetsNoKausf : Apart ausfVerifiesTheDevice failedDeviceGetsNoKausf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem ausfVerifiesTheDevice_or_failedDeviceGetsNoMsk : Apart ausfVerifiesTheDevice failedDeviceGetsNoMsk := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem certificatesAuthenticateTheAf_or_nefInterfaceIsProtectedByTls : Apart certificatesAuthenticateTheAf nefInterfaceIsProtectedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem certificatesAuthenticateTheAf_or_outsideAfIsAuthenticatedByTls : Apart certificatesAuthenticateTheAf outsideAfIsAuthenticatedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem concealedIdentityIsLeftAlone_or_rgHidesTheSupiForm : Apart concealedIdentityIsLeftAlone rgHidesTheSupiForm := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem concealedIdentityIsLeftAlone_or_rgRegistersTheDevice : Apart concealedIdentityIsLeftAlone rgRegistersTheDevice := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem controlConnectionCarriesTheParameters_or_policiesMayBeExchanged : Apart controlConnectionCarriesTheParameters policiesMayBeExchanged := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem encryptedElementsAreNowhereInClear_or_protectedRequestGoesByPost : Apart encryptedElementsAreNowhereInClear protectedRequestGoesByPost := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem encryptionIsEndToEnd_or_protectedRequestGoesByPost : Apart encryptionIsEndToEnd protectedRequestGoesByPost := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_nefInterfaceIsProtectedByTls : Apart exposedInterfacesFollowTheProfiles nefInterfaceIsProtectedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_outsideAfIsAuthenticatedByTls : Apart exposedInterfacesFollowTheProfiles outsideAfIsAuthenticatedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_outsideManagementIsAuthenticatedByTls : Apart exposedInterfacesFollowTheProfiles outsideManagementIsAuthenticatedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem exposedInterfacesFollowTheProfiles_or_outsideManagementIsProtectedByTls : Apart exposedInterfacesFollowTheProfiles outsideManagementIsProtectedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failedAuthenticationClearsNothing_or_udmAsksForTheDeletion : Apart failedAuthenticationClearsNothing udmAsksForTheDeletion := ⟨fun _ => casesApart (by decide +kernel)⟩
def failedDeviceGetsNoKausf_and_failedDeviceGetsNoMsk : Agree failedDeviceGetsNoKausf failedDeviceGetsNoMsk := ⟨{ roles := ["AUSF"], facts := [("the verification of the message is successful", false)], deed := "includes the EAP-Success in its answer to the AMF", done := false }, (by show (_ ∧ _) ∧ _ ∧ _; exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩)⟩
theorem failedReauthenticationBringsNoSuccess_or_failureWaitsForTheUpf : Apart failedReauthenticationBringsNoSuccess failureWaitsForTheUpf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failedReauthenticationBringsNoSuccess_or_ueIsToldTheNewSuccess : Apart failedReauthenticationBringsNoSuccess ueIsToldTheNewSuccess := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failedReauthenticationBringsNoSuccess_or_upfIsToldTheFailure : Apart failedReauthenticationBringsNoSuccess upfIsToldTheFailure := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureWaitsForTheUpf_or_ueIsToldTheNewSuccess : Apart failureWaitsForTheUpf ueIsToldTheNewSuccess := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem failureWaitsForTheUpf_or_upfIsToldTheFailure : Apart failureWaitsForTheUpf upfIsToldTheFailure := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem freshPairReplacesTheOthers_or_unusedPairsStayWithoutANewOne : Apart freshPairReplacesTheOthers unusedPairsStayWithoutANewOne := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem imsiSuciHasItsFields_or_usimKeepsToTheCasesOfTheNullScheme : Apart imsiSuciHasItsFields usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem initiatorOffersItsSuites_or_policiesMayBeExchanged : Apart initiatorOffersItsSuites policiesMayBeExchanged := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem intermediaryListsAreExchanged_or_policiesMayBeExchanged : Apart intermediaryListsAreExchanged policiesMayBeExchanged := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem managementHasTwoKindsOfCredentials_or_outsideManagementIsAuthenticatedByTls : Apart managementHasTwoKindsOfCredentials outsideManagementIsAuthenticatedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem managementHasTwoKindsOfCredentials_or_outsideManagementIsProtectedByTls : Apart managementHasTwoKindsOfCredentials outsideManagementIsProtectedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem messageIsPreparedForN32_or_protectedRequestGoesByPost : Apart messageIsPreparedForN32 protectedRequestGoesByPost := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem missingDataMeanTheNullScheme_or_usimKeepsToTheCasesOfTheNullScheme : Apart missingDataMeanTheNullScheme usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem naiSuciHasItsParts_or_usimKeepsToTheCasesOfTheNullScheme : Apart naiSuciHasItsParts usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefForwardsToTheNsacf_or_nsacfIsToldTheEvent : Apart nefForwardsToTheNsacf nsacfIsToldTheEvent := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefInterfaceIsProtectedByTls_or_outsideAfIsAuthenticatedByTls : Apart nefInterfaceIsProtectedByTls outsideAfIsAuthenticatedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefMayLookForTheNsacf_or_nsacfIsToldTheEvent : Apart nefMayLookForTheNsacf nsacfIsToldTheEvent := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nsacfIsToldTheEvent_or_unauthorizedAfGetsNoQuery : Apart nsacfIsToldTheEvent unauthorizedAfGetsNoQuery := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nssaafSpeaksAaa_or_proxyMayBeInTheNssaaf : Apart nssaafSpeaksAaa proxyMayBeInTheNssaaf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nullCommandComesRegardless_or_nullCommandNeedsAFailure : Apart nullCommandComesRegardless nullCommandNeedsAFailure := ⟨fun _ => casesApart (by decide +kernel)⟩
def nullSchemeHasItsCases_and_usimKeepsToTheCasesOfTheNullScheme : Agree nullSchemeHasItsCases usimKeepsToTheCasesOfTheNullScheme := ⟨{ roles := ["UE"], facts := [("the Home Network Public Key is provisioned", true), ("the priority list of protection schemes is provisioned", true), ("the USIM calculates the SUCI", true), ("it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", false), ("the home network has configured the null-scheme", false), ("it answers an Identity Request during a registration for emergency services", false), ("the ME calculates the SUCI", false)], deed := "uses the null-scheme", done := false }, (by show (_ ∧ _) ∧ _ ∧ _; exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩)⟩
theorem otherAccessNodesSecureN2_or_otherAccessNodesSecureN3 : Apart otherAccessNodesSecureN2 otherAccessNodesSecureN3 := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem otherSecurityMayReplaceTls_or_tlsProtectsTheNetwork : Apart otherSecurityMayReplaceTls tlsProtectsTheNetwork := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem otherSecurityMayReplaceTls_or_tokensNeedTransportProtection : Apart otherSecurityMayReplaceTls tokensNeedTransportProtection := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem outsideManagementIsAuthenticatedByTls_or_outsideManagementIsProtectedByTls : Apart outsideManagementIsAuthenticatedByTls outsideManagementIsProtectedByTls := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem parametersMayBeExchanged_or_policiesMayBeExchanged : Apart parametersMayBeExchanged policiesMayBeExchanged := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem policiesMayBeExchanged_or_responderSelectsASuite : Apart policiesMayBeExchanged responderSelectsASuite := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem policiesMayBeExchanged_or_unsharedSuiteIsNotSelected : Apart policiesMayBeExchanged unsharedSuiteIsNotSelected := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem routingStaysVisible_or_usimKeepsToTheCasesOfTheNullScheme : Apart routingStaysVisible usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem schemeOutputIsTheResult_or_usimKeepsToTheCasesOfTheNullScheme : Apart schemeOutputIsTheResult usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem schemeTakesTheSubscriberPart_or_usimKeepsToTheCasesOfTheNullScheme : Apart schemeTakesTheSubscriberPart usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem sliceAuthenticationUsesEap_or_sliceMethodHidesTheEapId : Apart sliceAuthenticationUsesEap sliceMethodHidesTheEapId := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem sliceCredentialsAreOther_or_sliceMethodHidesTheEapId : Apart sliceCredentialsAreOther sliceMethodHidesTheEapId := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem suciUsesTheHomePublicKey_or_usimKeepsToTheCasesOfTheNullScheme : Apart suciUsesTheHomePublicKey usimKeepsToTheCasesOfTheNullScheme := ⟨fun _ => casesApart (by decide +kernel)⟩

end FiveG.Security
