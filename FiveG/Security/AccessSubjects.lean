import FiveG.Security.AccessTrust
import FiveG.Security.UntrustedAccess
import FiveG.Security.TrustedAccess
import FiveG.Security.DevicesWithoutNas
import FiveG.Security.WirelineAccess
import FiveG.Security.DevicesBehindGateway
import FiveG.Security.EmergencySessions
import FiveG.Security.SecondaryAuthentication

/-! The rules of 33.501 7, 7A, 7B, 10 and 11 put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def accessSubject1 : Subject where
  title := "5G security: trust in non-3GPP access networks, trust in the access network (33.501 7.1, 7.1a)"
  members := [⟨udmDecidesTheTrustWhenRoaming.watch⟩, ⟨udmMayWeighTheVisitedPolicy.watch⟩, ⟨visitedNetworkFollowsTheUdm.watch⟩, ⟨oneTrustForAllDataNetworks.watch⟩, ⟨trustedNetworksMayBeConfigured.watch⟩, ⟨usimMayListTrustedNetworks.watch⟩, ⟨usimWithoutTheServiceHasNoList.watch⟩, ⟨usimListGoesFirst.watch⟩]
  scenario := securityCourse 1 udmDecidesTheTrustWhenRoaming.respected ++
    securityCourse 2 udmMayWeighTheVisitedPolicy.respected ++
    securityCourse 3 visitedNetworkFollowsTheUdm.respected ++
    securityCourse 4 oneTrustForAllDataNetworks.respected ++
    securityCourse 5 trustedNetworksMayBeConfigured.respected ++
    securityCourse 6 usimMayListTrustedNetworks.respected ++
    securityCourse 7 usimWithoutTheServiceHasNoList.respected ++
    securityCourse 8 usimListGoesFirst.respected
  together := Or.inr (by decide +kernel)

def accessSubject2 : Subject where
  title := "5G security: untrusted non-3GPP access, who does what in the key exchange (33.501 7.1, 7.2.1)"
  members := [⟨untrustedAccessUsesIkev2.watch⟩, ⟨ueIsTheIkeInitiator.watch⟩, ⟨ikeRolesAreNotExchanged.watch⟩, ⟨eapFiveGCarriesNas.watch⟩]
  scenario := securityCourse 1 untrustedAccessUsesIkev2.respected ++
    securityCourse 2 ueIsTheIkeInitiator.respected ++
    securityCourse 3 ikeRolesAreNotExchanged.respected ++
    securityCourse 4 eapFiveGCarriesNas.respected
  together := Or.inr (by decide +kernel)

def accessSubject3 : Subject where
  title := "5G security: untrusted non-3GPP access, steps 1 to 6: from the choice of an N3IWF to the Registration Request (33.501 7.2.1)"
  members := [⟨ueSelectsAnN3iwf.watch⟩, ⟨laterIkeMessagesAreProtected.watch⟩, ⟨ueStartsIkeAuth.watch⟩, ⟨firstIkeAuthHidesTheUe.watch⟩, ⟨certificateIsAskedFor.watch⟩, ⟨n3iwfOpensEapFiveG.watch⟩, ⟨n3iwfGivesItsCertificate.watch⟩, ⟨ueChecksTheN3iwf.watch⟩, ⟨wrongN3iwfEndsTheConnection.watch⟩, ⟨ueRegistersInsideEap.watch⟩, ⟨ueGivesItsSuciOverUntrustedAccess.watch⟩, ⟨registeredUeGivesItsGuti.watch⟩, ⟨gutiReplacesTheSuci.watch⟩, ⟨firstUplinkCountIsZero.watch⟩, ⟨existingUplinkCountMayBeUsed.watch⟩, ⟨n3iwfAsksNoIdentity.watch⟩, ⟨ueMayIgnoreAnIdentityRequest.watch⟩, ⟨noOtherIdentityIsAnswered.watch⟩, ⟨n3iwfForwardsTheRegistration.watch⟩]
  scenario := securityCourse 1 ueSelectsAnN3iwf.respected ++
    securityCourse 2 laterIkeMessagesAreProtected.respected ++
    securityCourse 3 ueStartsIkeAuth.respected ++
    securityCourse 4 firstIkeAuthHidesTheUe.respected ++
    securityCourse 5 certificateIsAskedFor.respected ++
    securityCourse 6 n3iwfOpensEapFiveG.respected ++
    securityCourse 7 n3iwfGivesItsCertificate.respected ++
    securityCourse 8 ueChecksTheN3iwf.respected ++
    securityCourse 9 wrongN3iwfEndsTheConnection.respected ++
    securityCourse 10 ueRegistersInsideEap.respected ++
    securityCourse 11 ueGivesItsSuciOverUntrustedAccess.respected ++
    securityCourse 12 registeredUeGivesItsGuti.respected ++
    securityCourse 13 gutiReplacesTheSuci.respected ++
    securityCourse 14 firstUplinkCountIsZero.respected ++
    securityCourse 15 existingUplinkCountMayBeUsed.respected ++
    securityCourse 16 n3iwfAsksNoIdentity.respected ++
    securityCourse 17 ueMayIgnoreAnIdentityRequest.respected ++
    securityCourse 18 noOtherIdentityIsAnswered.respected ++
    securityCourse 19 n3iwfForwardsTheRegistration.respected
  together := Or.inr (by decide +kernel)

def accessSubject4 : Subject where
  title := "5G security: untrusted non-3GPP access, step 7: what the AMF checks (33.501 7.2.1, and step 5 of 7B.2)"
  members := [⟨contextMayVerifyTheRequest.watch⟩, ⟨firstVerificationCountIsZero.watch⟩, ⟨existingVerificationCountMayBeUsed.watch⟩, ⟨verifiedUeIsAuthenticated.watch⟩, ⟨existingContextIsReused.watch⟩, ⟨authenticationMayBeSkippedThen.watch⟩, ⟨securityModeMayBeSkippedThen.watch⟩, ⟨newerContextIsActivated.watch⟩, ⟨otherwiseTheUeIsAuthenticated.watch⟩, ⟨amfAsksTheAusfForKeys.watch⟩, ⟨ausfMayStartTheAuthentication.watch⟩, ⟨authenticationPacketsTravelInNas.watch⟩]
  scenario := securityCourse 1 contextMayVerifyTheRequest.respected ++
    securityCourse 2 firstVerificationCountIsZero.respected ++
    securityCourse 3 existingVerificationCountMayBeUsed.respected ++
    securityCourse 4 verifiedUeIsAuthenticated.respected ++
    securityCourse 5 existingContextIsReused.respected ++
    securityCourse 6 authenticationMayBeSkippedThen.respected ++
    securityCourse 7 securityModeMayBeSkippedThen.respected ++
    securityCourse 8 newerContextIsActivated.respected ++
    securityCourse 9 otherwiseTheUeIsAuthenticated.respected ++
    securityCourse 10 amfAsksTheAusfForKeys.respected ++
    securityCourse 11 ausfMayStartTheAuthentication.respected ++
    securityCourse 12 authenticationPacketsTravelInNas.respected
  together := Or.inr (by decide +kernel)

def accessSubject5 : Subject where
  title := "5G security: untrusted non-3GPP access, the keys of this authentication (33.501 7.2.1, 7B.2)"
  members := [⟨ausfSendsTheAnchorKey.watch⟩, ⟨ausfIncludesTheEapSuccess.watch⟩, ⟨seafDerivesKamfForTheAccess.watch⟩, ⟨bothSidesDeriveTheirNasKeys.watch⟩]
  scenario := securityCourse 1 ausfSendsTheAnchorKey.respected ++
    securityCourse 2 ausfIncludesTheEapSuccess.respected ++
    securityCourse 3 seafDerivesKamfForTheAccess.respected ++
    securityCourse 4 bothSidesDeriveTheirNasKeys.respected
  together := Or.inr (by decide +kernel)

def accessSubject6 : Subject where
  title := "5G security: untrusted non-3GPP access, steps 8 to 11: the security mode command (33.501 7.2.1, and steps 6 to 8 of 7B.2)"
  members := [⟨amfActivatesNasSecurity.watch⟩, ⟨commandCarriesTheEapSuccess.watch⟩, ⟨accessNodePassesTheCommand.watch⟩, ⟨ueAnswersTheCommandInEap.watch⟩, ⟨accessNodePassesTheComplete.watch⟩]
  scenario := securityCourse 1 amfActivatesNasSecurity.respected ++
    securityCourse 2 commandCarriesTheEapSuccess.respected ++
    securityCourse 3 accessNodePassesTheCommand.respected ++
    securityCourse 4 ueAnswersTheCommandInEap.respected ++
    securityCourse 5 accessNodePassesTheComplete.respected
  together := Or.inr (by decide +kernel)

def accessSubject7 : Subject where
  title := "5G security: untrusted non-3GPP access, steps 12 to 17: the key of the access and the IPsec SA (33.501 7.1, 7.2.1, and steps 9 to 12 of 7B.2)"
  members := [⟨amfComputesTheAccessKey.watch⟩, ⟨n3iwfEndsEapFiveG.watch⟩, ⟨missingKeyFailsEapFiveG.watch⟩, ⟨missingKeyBringsNoSuccess.watch⟩, ⟨endedSessionHasNoPackets.watch⟩, ⟨ipsecSaUsesKn3iwf.watch⟩, ⟨establishedSaIsAnswered.watch⟩, ⟨missingSaIsNotAnswered.watch⟩, ⟨acceptGoesThroughTheSa.watch⟩, ⟨laterNasGoesThroughTheSa.watch⟩]
  scenario := securityCourse 1 amfComputesTheAccessKey.respected ++
    securityCourse 2 n3iwfEndsEapFiveG.respected ++
    securityCourse 3 missingKeyFailsEapFiveG.respected ++
    securityCourse 4 missingKeyBringsNoSuccess.respected ++
    securityCourse 5 endedSessionHasNoPackets.respected ++
    securityCourse 6 ipsecSaUsesKn3iwf.respected ++
    securityCourse 7 establishedSaIsAnswered.respected ++
    securityCourse 8 missingSaIsNotAnswered.respected ++
    securityCourse 9 acceptGoesThroughTheSa.respected ++
    securityCourse 10 laterNasGoesThroughTheSa.respected
  together := Or.inr (by decide +kernel)

def accessSubject8 : Subject where
  title := "5G security: trusted non-3GPP access, a node of access that does not suit the slices (33.501 7.2.1, 7A.2.1.1)"
  members := [⟨amfMayCheckTheAccessNode.watch⟩, ⟨suitedNodeGetsTheAccept.watch⟩, ⟨unsuitedNodeGetsNoAccept.watch⟩, ⟨unsuitedNodeBringsAReject.watch⟩, ⟨suitedNodeBringsNoReject.watch⟩, ⟨policyMayBeUpdatedBeforeTheReject.watch⟩, ⟨ueVerifiesTheReject.watch⟩, ⟨verifiedRejectBringsANewNode.watch⟩, ⟨falseRejectIsNotFollowed.watch⟩]
  scenario := securityCourse 1 amfMayCheckTheAccessNode.respected ++
    securityCourse 2 suitedNodeGetsTheAccept.respected ++
    securityCourse 3 unsuitedNodeGetsNoAccept.respected ++
    securityCourse 4 unsuitedNodeBringsAReject.respected ++
    securityCourse 5 suitedNodeBringsNoReject.respected ++
    securityCourse 6 policyMayBeUpdatedBeforeTheReject.respected ++
    securityCourse 7 ueVerifiesTheReject.respected ++
    securityCourse 8 verifiedRejectBringsANewNode.respected ++
    securityCourse 9 falseRejectIsNotFollowed.respected
  together := Or.inr (by decide +kernel)

def accessSubject9 : Subject where
  title := "5G security: trusted non-3GPP access, registration over trusted access: as far as the keys (33.501 7A.1, 7A.2.1.1)"
  members := [⟨ueSelectsATnan.watch⟩, ⟨layerTwoConnectionComesFirst.watch⟩, ⟨ueAuthenticatesWithTheTnan.watch⟩, ⟨ueNaiLeadsToATngf.watch⟩, ⟨eapGoesInLayerTwo.watch⟩, ⟨tnapAsksTheTngf.watch⟩, ⟨eapGoesInAaa.watch⟩, ⟨tngfTerminatesEapFiveG.watch⟩, ⟨trustedEapIsNotInIkev2.watch⟩, ⟨ueIdIsInTheAnParameters.watch⟩, ⟨tngfStoresTheUeId.watch⟩, ⟨ktngfIsCreated.watch⟩, ⟨tngfMakesKtnap.watch⟩, ⟨tngfTellsItsAddress.watch⟩, ⟨notifiedUeGetsTheSuccess.watch⟩, ⟨noSuccessBeforeTheNotification.watch⟩]
  scenario := securityCourse 1 ueSelectsATnan.respected ++
    securityCourse 2 layerTwoConnectionComesFirst.respected ++
    securityCourse 3 ueAuthenticatesWithTheTnan.respected ++
    securityCourse 4 ueNaiLeadsToATngf.respected ++
    securityCourse 5 eapGoesInLayerTwo.respected ++
    securityCourse 6 tnapAsksTheTngf.respected ++
    securityCourse 7 eapGoesInAaa.respected ++
    securityCourse 8 tngfTerminatesEapFiveG.respected ++
    securityCourse 9 trustedEapIsNotInIkev2.respected ++
    securityCourse 10 ueIdIsInTheAnParameters.respected ++
    securityCourse 11 tngfStoresTheUeId.respected ++
    securityCourse 12 ktngfIsCreated.respected ++
    securityCourse 13 tngfMakesKtnap.respected ++
    securityCourse 14 tngfTellsItsAddress.respected ++
    securityCourse 15 notifiedUeGetsTheSuccess.respected ++
    securityCourse 16 noSuccessBeforeTheNotification.respected
  together := Or.inr (by decide +kernel)

def accessSubject10 : Subject where
  title := "5G security: trusted non-3GPP access, registration over trusted access: the two layers of protection (33.501 7A.1, 7A.2.1.1)"
  members := [⟨ktnapSecuresLayerTwo.watch⟩, ⟨ktnapIsThePmk.watch⟩, ⟨layerTwoIsProtectedFromThen.watch⟩, ⟨ueOpensIkeWithTheTngf.watch⟩, ⟨ktipsecAuthenticatesBoth.watch⟩, ⟨nwtProtectsIntegrityOnly.watch⟩, ⟨nwtDoesNotEncrypt.watch⟩, ⟨mobikeMayBeNegotiated.watch⟩, ⟨separateSasMayBeUsed.watch⟩, ⟨sessionGetsItsChildSa.watch⟩, ⟨sessionMayHaveSeveralSas.watch⟩, ⟨sessionFollowsTheProcedure.watch⟩, ⟨userDataGoesInTheChildSa.watch⟩]
  scenario := securityCourse 1 ktnapSecuresLayerTwo.respected ++
    securityCourse 2 ktnapIsThePmk.respected ++
    securityCourse 3 layerTwoIsProtectedFromThen.respected ++
    securityCourse 4 ueOpensIkeWithTheTngf.respected ++
    securityCourse 5 ktipsecAuthenticatesBoth.respected ++
    securityCourse 6 nwtProtectsIntegrityOnly.respected ++
    securityCourse 7 nwtDoesNotEncrypt.respected ++
    securityCourse 8 mobikeMayBeNegotiated.respected ++
    securityCourse 9 separateSasMayBeUsed.respected ++
    securityCourse 10 sessionGetsItsChildSa.respected ++
    securityCourse 11 sessionMayHaveSeveralSas.respected ++
    securityCourse 12 sessionFollowsTheProcedure.respected ++
    securityCourse 13 userDataGoesInTheChildSa.respected
  together := Or.inr (by decide +kernel)

def accessSubject11 : Subject where
  title := "5G security: trusted non-3GPP access, keys under KTNGF (33.501 7A.2.3)"
  members := [⟨eachPurposeHasItsKey.watch⟩, ⟨purposesDoNotShareAKey.watch⟩]
  scenario := securityCourse 1 eachPurposeHasItsKey.respected ++
    securityCourse 2 purposesDoNotShareAKey.respected
  together := Or.inr (by decide +kernel)

def accessSubject12 : Subject where
  title := "5G security: trusted non-3GPP access, from one access point to another of the same TNGF or TWIF (33.501 7A.2.1.2, 7A.2.4.2)"
  members := [⟨ftIsAdvertised.watch⟩, ⟨ftIsNotAdvertisedWithoutSupport.watch⟩, ⟨mobikeIsIndicated.watch⟩, ⟨mobikeIsNotIndicatedWithoutSupport.watch⟩, ⟨mobikeIsAcknowledged.watch⟩, ⟨mobikeIsNotAcknowledgedWithoutSupport.watch⟩, ⟨networkDerivesKft.watch⟩, ⟨kftGoesToItsHolder.watch⟩, ⟨deviceDerivesKft.watch⟩, ⟨kftIsTheMasterPmk.watch⟩, ⟨deviceSwitchesByFt.watch⟩, ⟨newAccessPointGetsItsKey.watch⟩, ⟨ipsecMayBeRestored.watch⟩, ⟨ipsecIsNotRestoredWithoutMobike.watch⟩]
  scenario := securityCourse 1 ftIsAdvertised.respected ++
    securityCourse 2 ftIsNotAdvertisedWithoutSupport.respected ++
    securityCourse 3 mobikeIsIndicated.respected ++
    securityCourse 4 mobikeIsNotIndicatedWithoutSupport.respected ++
    securityCourse 5 mobikeIsAcknowledged.respected ++
    securityCourse 6 mobikeIsNotAcknowledgedWithoutSupport.respected ++
    securityCourse 7 networkDerivesKft.respected ++
    securityCourse 8 kftGoesToItsHolder.respected ++
    securityCourse 9 deviceDerivesKft.respected ++
    securityCourse 10 kftIsTheMasterPmk.respected ++
    securityCourse 11 deviceSwitchesByFt.respected ++
    securityCourse 12 newAccessPointGetsItsKey.respected ++
    securityCourse 13 ipsecMayBeRestored.respected ++
    securityCourse 14 ipsecIsNotRestoredWithoutMobike.respected
  together := Or.inr (by decide +kernel)

def accessSubject13 : Subject where
  title := "5G security: devices without NAS over trusted WLAN, general (33.501 7A.2.4.1, 7B.5, 7B.6)"
  members := [⟨oneAuthenticationServesBoth.watch⟩, ⟨noSecondRunForTheCore.watch⟩, ⟨credentialsAreStoredAsForAUe.watch⟩, ⟨twifSpeaksNas.watch⟩, ⟨privacyOfAUeApplies.watch⟩]
  scenario := securityCourse 1 oneAuthenticationServesBoth.respected ++
    securityCourse 2 noSecondRunForTheCore.respected ++
    securityCourse 3 credentialsAreStoredAsForAUe.respected ++
    securityCourse 4 twifSpeaksNas.respected ++
    securityCourse 5 privacyOfAUeApplies.respected
  together := Or.inr (by decide +kernel)

def accessSubject14 : Subject where
  title := "5G security: devices without NAS over trusted WLAN, identity and request (33.501 7A.2.4.1, steps 0 to 5)"
  members := [⟨deviceSelectsItsWlan.watch⟩, ⟨deviceStartsEapAkaPrime.watch⟩, ⟨deviceGivesItsNai.watch⟩, ⟨newDeviceGivesItsSuci.watch⟩, ⟨registeredDeviceGivesItsGuti.watch⟩, ⟨twapSelectsATwif.watch⟩, ⟨twifRegistersTheDevice.watch⟩, ⟨twifSendsItToAnAmf.watch⟩, ⟨gutiLeadsToTheServingAmf.watch⟩, ⟨deviceIsAlwaysAuthenticated.watch⟩]
  scenario := securityCourse 1 deviceSelectsItsWlan.respected ++
    securityCourse 2 deviceStartsEapAkaPrime.respected ++
    securityCourse 3 deviceGivesItsNai.respected ++
    securityCourse 4 newDeviceGivesItsSuci.respected ++
    securityCourse 5 registeredDeviceGivesItsGuti.respected ++
    securityCourse 6 twapSelectsATwif.respected ++
    securityCourse 7 twifRegistersTheDevice.respected ++
    securityCourse 8 twifSendsItToAnAmf.respected ++
    securityCourse 9 gutiLeadsToTheServingAmf.respected ++
    securityCourse 10 deviceIsAlwaysAuthenticated.respected
  together := Or.inr (by decide +kernel)

def accessSubject15 : Subject where
  title := "5G security: devices without NAS over trusted WLAN, authentication (33.501 7A.2.4.1, steps 5 to 8)"
  members := [⟨amfTellsTheAusfOfTheDevice.watch⟩, ⟨amfNamesTheDevice.watch⟩, ⟨ausfTellsTheUdmOfTheDevice.watch⟩, ⟨udmInvokesTheSidfForTheDevice.watch⟩, ⟨udmMayChooseTheMethodSo.watch⟩, ⟨deviceAndHomeRunEapAkaPrime.watch⟩, ⟨eapTravelsTwoWays.watch⟩]
  scenario := securityCourse 1 amfTellsTheAusfOfTheDevice.respected ++
    securityCourse 2 amfNamesTheDevice.respected ++
    securityCourse 3 ausfTellsTheUdmOfTheDevice.respected ++
    securityCourse 4 udmInvokesTheSidfForTheDevice.respected ++
    securityCourse 5 udmMayChooseTheMethodSo.respected ++
    securityCourse 6 deviceAndHomeRunEapAkaPrime.respected ++
    securityCourse 7 eapTravelsTwoWays.respected
  together := Or.inr (by decide +kernel)

def accessSubject16 : Subject where
  title := "5G security: devices without NAS over trusted WLAN, keys and end of the registration (33.501 7A.2.4.1, steps 9 to 13)"
  members := [⟨amfDerivesKtwif.watch⟩, ⟨nullSecurityTowardsTheTwif.watch⟩, ⟨twifKeepsTheEapSuccess.watch⟩, ⟨eapSuccessWaitsForKtwif.watch⟩, ⟨amfGivesKtwif.watch⟩, ⟨twifReleasesTheEapSuccess.watch⟩, ⟨twapPassesTheEapSuccess.watch⟩, ⟨deviceUsesKtnapAsPmk.watch⟩, ⟨userPlaneGoesThroughTheTwif.watch⟩]
  scenario := securityCourse 1 amfDerivesKtwif.respected ++
    securityCourse 2 nullSecurityTowardsTheTwif.respected ++
    securityCourse 3 twifKeepsTheEapSuccess.respected ++
    securityCourse 4 eapSuccessWaitsForKtwif.respected ++
    securityCourse 5 amfGivesKtwif.respected ++
    securityCourse 6 twifReleasesTheEapSuccess.respected ++
    securityCourse 7 twapPassesTheEapSuccess.respected ++
    securityCourse 8 deviceUsesKtnapAsPmk.respected ++
    securityCourse 9 userPlaneGoesThroughTheTwif.respected
  together := Or.inr (by decide +kernel)

def accessSubject17 : Subject where
  title := "5G security: wireline access, the 5G-RG (33.501 7B.1, 7B.2)"
  members := [⟨rgSupportsBothMethods.watch⟩, ⟨rgIsAuthenticatedAtHome.watch⟩, ⟨rgRegistersByItsProcedure.watch⟩, ⟨rgNasGoesInWcp.watch⟩, ⟨rgConnectsByWcpFirst.watch⟩, ⟨rgTellsItsCapabilities.watch⟩, ⟨rgWithoutContextGivesItsSuci.watch⟩, ⟨rgWithContextGivesItsGuti.watch⟩, ⟨rgGutiReplacesTheSuci.watch⟩, ⟨wagfForwardsTheRequest.watch⟩, ⟨wagfForwardsTheAccept.watch⟩, ⟨laterNasGoesOverWcp.watch⟩, ⟨rgCarriesNasForItsDevices.watch⟩]
  scenario := securityCourse 1 rgSupportsBothMethods.respected ++
    securityCourse 2 rgIsAuthenticatedAtHome.respected ++
    securityCourse 3 rgRegistersByItsProcedure.respected ++
    securityCourse 4 rgNasGoesInWcp.respected ++
    securityCourse 5 rgConnectsByWcpFirst.respected ++
    securityCourse 6 rgTellsItsCapabilities.respected ++
    securityCourse 7 rgWithoutContextGivesItsSuci.respected ++
    securityCourse 8 rgWithContextGivesItsGuti.respected ++
    securityCourse 9 rgGutiReplacesTheSuci.respected ++
    securityCourse 10 wagfForwardsTheRequest.respected ++
    securityCourse 11 wagfForwardsTheAccept.respected ++
    securityCourse 12 laterNasGoesOverWcp.respected ++
    securityCourse 13 rgCarriesNasForItsDevices.respected
  together := Or.inr (by decide +kernel)

def accessSubject18 : Subject where
  title := "5G security: wireline access, the FN-RG: request (33.501 7B.1, 7B.3)"
  members := [⟨wagfSpeaksNasForTheFnRg.watch⟩, ⟨fnRgConnectsToTheWagf.watch⟩, ⟨wagfMayAuthenticateTheFnRg.watch⟩, ⟨amfTrustRestsOnN2.watch⟩, ⟨noTrustWithoutIt.watch⟩, ⟨wagfRegistersTheFnRg.watch⟩, ⟨fnRgSuciUsesTheNullScheme.watch⟩, ⟨wagfTellsThatItAuthenticated.watch⟩, ⟨wagfTellsNoFalseAuthentication.watch⟩]
  scenario := securityCourse 1 wagfSpeaksNasForTheFnRg.respected ++
    securityCourse 2 fnRgConnectsToTheWagf.respected ++
    securityCourse 3 wagfMayAuthenticateTheFnRg.respected ++
    securityCourse 4 amfTrustRestsOnN2.respected ++
    securityCourse 5 noTrustWithoutIt.respected ++
    securityCourse 6 wagfRegistersTheFnRg.respected ++
    securityCourse 7 fnRgSuciUsesTheNullScheme.respected ++
    securityCourse 8 wagfTellsThatItAuthenticated.respected ++
    securityCourse 9 wagfTellsNoFalseAuthentication.respected
  together := Or.inr (by decide +kernel)

def accessSubject19 : Subject where
  title := "5G security: wireline access, the FN-RG: the home network (33.501 7B.3, steps 5 to 13)"
  members := [⟨amfPassesTheFnRgOn.watch⟩, ⟨ausfPassesTheFnRgOn.watch⟩, ⟨udmResolvesTheFnRg.watch⟩, ⟨udmWaivesTheAuthentication.watch⟩, ⟨udmWaivesNothingWithoutReason.watch⟩, ⟨ausfChecksTheWaiver.watch⟩, ⟨ausfDoesNotAuthenticateTheFnRg.watch⟩, ⟨amfUsesNullSecurityForTheFnRg.watch⟩, ⟨amfAcceptsTheFnRg.watch⟩, ⟨wagfKeepsTheGuti.watch⟩]
  scenario := securityCourse 1 amfPassesTheFnRgOn.respected ++
    securityCourse 2 ausfPassesTheFnRgOn.respected ++
    securityCourse 3 udmResolvesTheFnRg.respected ++
    securityCourse 4 udmWaivesTheAuthentication.respected ++
    securityCourse 5 udmWaivesNothingWithoutReason.respected ++
    securityCourse 6 ausfChecksTheWaiver.respected ++
    securityCourse 7 ausfDoesNotAuthenticateTheFnRg.respected ++
    securityCourse 8 amfUsesNullSecurityForTheFnRg.respected ++
    securityCourse 9 amfAcceptsTheFnRg.respected ++
    securityCourse 10 wagfKeepsTheGuti.respected
  together := Or.inr (by decide +kernel)

def accessSubject20 : Subject where
  title := "5G security: wireline access, a UE behind a residential gateway (33.501 7B.1, 7B.4)"
  members := [⟨ueBehindAGatewaySupportsAnAccess.watch⟩, ⟨ueBehindAGatewayMayUseIt.watch⟩, ⟨nswoMayBeUsedBehindAGateway.watch⟩, ⟨authenticationIsThatOfTheAccess.watch⟩]
  scenario := securityCourse 1 ueBehindAGatewaySupportsAnAccess.respected ++
    securityCourse 2 ueBehindAGatewayMayUseIt.respected ++
    securityCourse 3 nswoMayBeUsedBehindAGateway.respected ++
    securityCourse 4 authenticationIsThatOfTheAccess.respected
  together := Or.inr (by decide +kernel)

def accessSubject21 : Subject where
  title := "5G security: AUN3 devices behind a 5G-RG, general (33.501 7B.7.1 to 7B.7.3)"
  members := [⟨deviceIsRegisteredByTheRg.watch⟩, ⟨deviceIsAuthenticatedByEapAkaPrime.watch⟩, ⟨noOtherMethodForTheDevice.watch⟩]
  scenario := securityCourse 1 deviceIsRegisteredByTheRg.respected ++
    securityCourse 2 deviceIsAuthenticatedByEapAkaPrime.respected ++
    securityCourse 3 noOtherMethodForTheDevice.respected
  together := Or.inr (by decide +kernel)

def accessSubject22 : Subject where
  title := "5G security: AUN3 devices behind a 5G-RG, identity (33.501 7B.7.2, 7B.7.3, steps 1 to 8)"
  members := [⟨deviceConnectsAtLayerTwo.watch⟩, ⟨rgAsksForTheIdentity.watch⟩, ⟨auDeviceGivesItsNai.watch⟩, ⟨auDeviceGivesItsSuci.watch⟩, ⟨rgHidesTheSupiForm.watch⟩, ⟨rgRegistersTheDevice.watch⟩, ⟨amfAsksForTheDevice.watch⟩, ⟨ausfAsksForTheDevice.watch⟩, ⟨udmMakesTheVectorOfTheDevice.watch⟩, ⟨udmGivesTheVectorOfTheDevice.watch⟩, ⟨udmAsksForAnMsk.watch⟩, ⟨udmAsksForNoMskOtherwise.watch⟩]
  scenario := securityCourse 1 deviceConnectsAtLayerTwo.respected ++
    securityCourse 2 rgAsksForTheIdentity.respected ++
    securityCourse 3 auDeviceGivesItsNai.respected ++
    securityCourse 4 auDeviceGivesItsSuci.respected ++
    securityCourse 5 rgHidesTheSupiForm.respected ++
    securityCourse 6 rgRegistersTheDevice.respected ++
    securityCourse 7 amfAsksForTheDevice.respected ++
    securityCourse 8 ausfAsksForTheDevice.respected ++
    securityCourse 9 udmMakesTheVectorOfTheDevice.respected ++
    securityCourse 10 udmGivesTheVectorOfTheDevice.respected ++
    securityCourse 11 udmAsksForAnMsk.respected ++
    securityCourse 12 udmAsksForNoMskOtherwise.respected
  together := Or.inr (by decide +kernel)

def accessSubject23 : Subject where
  title := "5G security: AUN3 devices behind a 5G-RG, challenge and response (33.501 7B.7.2, 7B.7.3, steps 9 to 15)"
  members := [⟨ausfSendsTheDeviceChallenge.watch⟩, ⟨challengeIsPassedOn.watch⟩, ⟨deviceAnswersTheChallenge.watch⟩, ⟨responseIsPassedOn.watch⟩, ⟨ausfVerifiesTheDevice.watch⟩]
  scenario := securityCourse 1 ausfSendsTheDeviceChallenge.respected ++
    securityCourse 2 challengeIsPassedOn.respected ++
    securityCourse 3 deviceAnswersTheChallenge.respected ++
    securityCourse 4 responseIsPassedOn.respected ++
    securityCourse 5 ausfVerifiesTheDevice.respected
  together := Or.inr (by decide +kernel)

def accessSubject24 : Subject where
  title := "5G security: AUN3 devices behind a 5G-RG, keys and end (33.501 7B.7.2 steps 16 to 21, 7B.7.3 steps 16 to 22)"
  members := [⟨ausfMakesAnMsk.watch⟩, ⟨mskReplacesKausf.watch⟩, ⟨ausfMakesKausfForTheDevice.watch⟩, ⟨ausfEndsTheAuthentication.watch⟩, ⟨mskBringsNoKamf.watch⟩, ⟨anchorKeyGivesKamf.watch⟩, ⟨amfGivesTheRgItsKey.watch⟩, ⟨resultMayComeInTwoMessages.watch⟩, ⟨commandForTheDeviceIsNull.watch⟩, ⟨rgPassesTheEapSuccess.watch⟩, ⟨wlanKeysComeFromThePmk.watch⟩, ⟨ethernetHasNoHandshake.watch⟩]
  scenario := securityCourse 1 ausfMakesAnMsk.respected ++
    securityCourse 2 mskReplacesKausf.respected ++
    securityCourse 3 ausfMakesKausfForTheDevice.respected ++
    securityCourse 4 ausfEndsTheAuthentication.respected ++
    securityCourse 5 mskBringsNoKamf.respected ++
    securityCourse 6 anchorKeyGivesKamf.respected ++
    securityCourse 7 amfGivesTheRgItsKey.respected ++
    securityCourse 8 resultMayComeInTwoMessages.respected ++
    securityCourse 9 commandForTheDeviceIsNull.respected ++
    securityCourse 10 rgPassesTheEapSuccess.respected ++
    securityCourse 11 wlanKeysComeFromThePmk.respected ++
    securityCourse 12 ethernetHasNoHandshake.respected
  together := Or.inr (by decide +kernel)

def accessSubject25 : Subject where
  title := "5G security: IMS emergency sessions, authenticated emergency sessions (33.501 10.2.1.1, 10.2.1.2)"
  members := [⟨deregisteredUeRegistersNormally.watch⟩, ⟨noEmergencySessionBeforeTheRegistration.watch⟩, ⟨registrationAuthenticatesTheUe.watch⟩, ⟨asContextIsSetUpByTheAmf.watch⟩, ⟨authenticatedUeMayBeChecked.watch⟩, ⟨redirectionIsProtected.watch⟩, ⟨emergencyBearersHaveIntegrity.watch⟩, ⟨emergencyBearersMayBeCiphered.watch⟩, ⟨failedAuthenticationIsAnyFailure.watch⟩, ⟨brokenProtectionIsTreatedAsUsual.watch⟩]
  scenario := securityCourse 1 deregisteredUeRegistersNormally.respected ++
    securityCourse 2 noEmergencySessionBeforeTheRegistration.respected ++
    securityCourse 3 registrationAuthenticatesTheUe.respected ++
    securityCourse 4 asContextIsSetUpByTheAmf.respected ++
    securityCourse 5 authenticatedUeMayBeChecked.respected ++
    securityCourse 6 redirectionIsProtected.respected ++
    securityCourse 7 emergencyBearersHaveIntegrity.respected ++
    securityCourse 8 emergencyBearersMayBeCiphered.respected ++
    securityCourse 9 failedAuthenticationIsAnyFailure.respected ++
    securityCourse 10 brokenProtectionIsTreatedAsUsual.respected
  together := Or.inr (by decide +kernel)

def accessSubject26 : Subject where
  title := "5G security: IMS emergency sessions, a registered UE that asks for an emergency session (33.501 10.2.1.1, 10.2.1.3)"
  members := [⟨registeredUeKeepsItsContext.watch⟩, ⟨validRequestMayBeAccepted.watch⟩, ⟨invalidRequestIsNotAccepted.watch⟩, ⟨failedCheckWithoutPermission.watch⟩, ⟨failedCheckWithPermission.watch⟩, ⟨nullAlgorithmsMayFollow.watch⟩, ⟨currentContextMayStay.watch⟩, ⟨verifiedUeKeepsTheContext.watch⟩, ⟨refusalIsToldToTheAmf.watch⟩, ⟨successIsNoFailureMessage.watch⟩, ⟨nullCommandIsAccepted.watch⟩, ⟨noRejectDuringTheEmergency.watch⟩, ⟨contextStaysAfterTheFailure.watch⟩, ⟨emergencyBearerUsesTheContext.watch⟩]
  scenario := securityCourse 1 registeredUeKeepsItsContext.respected ++
    securityCourse 2 validRequestMayBeAccepted.respected ++
    securityCourse 3 invalidRequestIsNotAccepted.respected ++
    securityCourse 4 failedCheckWithoutPermission.respected ++
    securityCourse 5 failedCheckWithPermission.respected ++
    securityCourse 6 nullAlgorithmsMayFollow.respected ++
    securityCourse 7 currentContextMayStay.respected ++
    securityCourse 8 verifiedUeKeepsTheContext.respected ++
    securityCourse 9 refusalIsToldToTheAmf.respected ++
    securityCourse 10 successIsNoFailureMessage.respected ++
    securityCourse 11 nullCommandIsAccepted.respected ++
    securityCourse 12 noRejectDuringTheEmergency.respected ++
    securityCourse 13 contextStaysAfterTheFailure.respected ++
    securityCourse 14 emergencyBearerUsesTheContext.respected
  together := Or.inr (by decide +kernel)

def accessSubject27 : Subject where
  title := "5G security: IMS emergency sessions, sessions without authentication: who is let in (33.501 10.2.2.1, 10.2.2.2)"
  members := [⟨ueWithASupiIsLetIn.watch⟩, ⟨ueWithoutASupiNeedsThePolicy.watch⟩, ⟨ueWithoutASupiIsRejected.watch⟩, ⟨peiIdentifiesTheUe.watch⟩, ⟨limitedUeAsksByEmergencyRegistration.watch⟩, ⟨emergencyServiceIsConfigurable.watch⟩, ⟨emergencyUeMayBeAuthenticated.watch⟩, ⟨ueWaitsForTheCommand.watch⟩, ⟨failureEndsWithoutPermission.watch⟩, ⟨bearersAreRefusedWithoutPermission.watch⟩, ⟨bearersAreSupportedWithPermission.watch⟩]
  scenario := securityCourse 1 ueWithASupiIsLetIn.respected ++
    securityCourse 2 ueWithoutASupiNeedsThePolicy.respected ++
    securityCourse 3 ueWithoutASupiIsRejected.respected ++
    securityCourse 4 peiIdentifiesTheUe.respected ++
    securityCourse 5 limitedUeAsksByEmergencyRegistration.respected ++
    securityCourse 6 emergencyServiceIsConfigurable.respected ++
    securityCourse 7 emergencyUeMayBeAuthenticated.respected ++
    securityCourse 8 ueWaitsForTheCommand.respected ++
    securityCourse 9 failureEndsWithoutPermission.respected ++
    securityCourse 10 bearersAreRefusedWithoutPermission.respected ++
    securityCourse 11 bearersAreSupportedWithPermission.respected
  together := Or.inr (by decide +kernel)

def accessSubject28 : Subject where
  title := "5G security: IMS emergency sessions, sessions without authentication: the NULL algorithms (33.501 10.2.2.1, 10.2.2.2)"
  members := [⟨nullCommandComesRegardless.watch⟩, ⟨emergencyUeAcceptsNull.watch⟩, ⟨otherUeRefusesNull.watch⟩, ⟨acceptedNullVoidsTheAuthentication.watch⟩, ⟨voidKausfIsNotStored.watch⟩, ⟨nullMarksTheStoredContext.watch⟩, ⟨nullContextIsNotStored.watch⟩, ⟨wrappedCountKeepsTheConnection.watch⟩, ⟨emergencyUserPlaneIsNotProtected.watch⟩]
  scenario := securityCourse 1 nullCommandComesRegardless.respected ++
    securityCourse 2 emergencyUeAcceptsNull.respected ++
    securityCourse 3 otherUeRefusesNull.respected ++
    securityCourse 4 acceptedNullVoidsTheAuthentication.respected ++
    securityCourse 5 voidKausfIsNotStored.respected ++
    securityCourse 6 nullMarksTheStoredContext.respected ++
    securityCourse 7 nullContextIsNotStored.respected ++
    securityCourse 8 wrappedCountKeepsTheConnection.respected ++
    securityCourse 9 emergencyUserPlaneIsNotProtected.respected
  together := Or.inr (by decide +kernel)

def accessSubject29 : Subject where
  title := "5G security: IMS emergency sessions, sessions without authentication: keys and moves (33.501 10.2.2.1, 10.2.2.3)"
  members := [⟨onlyNullWithoutAContext.watch⟩, ⟨noOtherAlgorithmWithoutAContext.watch⟩, ⟨kamfIsMadeByEachSide.watch⟩, ⟨handoverWithoutSubscription.watch⟩, ⟨nullIntegrityAfterTheHandover.watch⟩, ⟨sessionStaysUnauthenticatedElsewhere.watch⟩, ⟨handoverKeysAreAsUsual.watch⟩, ⟨sourceForwardsNullCapabilities.watch⟩, ⟨targetSelectsNull.watch⟩, ⟨targetSelectsNothingElse.watch⟩, ⟨algorithmsStayWithoutASelection.watch⟩]
  scenario := securityCourse 1 onlyNullWithoutAContext.respected ++
    securityCourse 2 noOtherAlgorithmWithoutAContext.respected ++
    securityCourse 3 kamfIsMadeByEachSide.respected ++
    securityCourse 4 handoverWithoutSubscription.respected ++
    securityCourse 5 nullIntegrityAfterTheHandover.respected ++
    securityCourse 6 sessionStaysUnauthenticatedElsewhere.respected ++
    securityCourse 7 handoverKeysAreAsUsual.respected ++
    securityCourse 8 sourceForwardsNullCapabilities.respected ++
    securityCourse 9 targetSelectsNull.respected ++
    securityCourse 10 targetSelectsNothingElse.respected ++
    securityCourse 11 algorithmsStayWithoutASelection.respected
  together := Or.inr (by decide +kernel)

def accessSubject30 : Subject where
  title := "5G security: secondary authentication by a data network, roles and transport (33.501 11.1.1 to 11.1.3)"
  members := [⟨eapServesTheDataNetwork.watch⟩, ⟨smfIsTheAuthenticator.watch⟩, ⟨vsmfIsNoAuthenticatorWhenHomeRouted.watch⟩, ⟨vsmfCarriesTheMessages.watch⟩, ⟨dataNetworkDecides.watch⟩, ⟨secondaryEapGoesInSmNas.watch⟩, ⟨amfDeliversTheEapOfTheUe.watch⟩, ⟨smfReachesTheUeByTheAmf.watch⟩, ⟨dataNetworkIsReachedByTheUpf.watch⟩]
  scenario := securityCourse 1 eapServesTheDataNetwork.respected ++
    securityCourse 2 smfIsTheAuthenticator.respected ++
    securityCourse 3 vsmfIsNoAuthenticatorWhenHomeRouted.respected ++
    securityCourse 4 vsmfCarriesTheMessages.respected ++
    securityCourse 5 dataNetworkDecides.respected ++
    securityCourse 6 secondaryEapGoesInSmNas.respected ++
    securityCourse 7 amfDeliversTheEapOfTheUe.respected ++
    securityCourse 8 smfReachesTheUeByTheAmf.respected ++
    securityCourse 9 dataNetworkIsReachedByTheUpf.respected
  together := Or.inr (by decide +kernel)

def accessSubject31 : Subject where
  title := "5G security: secondary authentication by a data network, before the authentication (33.501 11.1.2, steps 7 and 8)"
  members := [⟨smfChecksTheSubscription.watch⟩, ⟨unallowedSessionIsRejected.watch⟩, ⟨unallowedSessionIsNotAuthenticated.watch⟩, ⟨earlierSuccessMayBeLookedUp.watch⟩, ⟨earlierSuccessMayBeEnough.watch⟩, ⟨requiredAuthenticationIsNotSkipped.watch⟩, ⟨smfTriggersTheAuthentication.watch⟩, ⟨upfIsSelectedForIt.watch⟩, ⟨dataNetworkIsToldTheUe.watch⟩]
  scenario := securityCourse 1 smfChecksTheSubscription.respected ++
    securityCourse 2 unallowedSessionIsRejected.respected ++
    securityCourse 3 unallowedSessionIsNotAuthenticated.respected ++
    securityCourse 4 earlierSuccessMayBeLookedUp.respected ++
    securityCourse 5 earlierSuccessMayBeEnough.respected ++
    securityCourse 6 requiredAuthenticationIsNotSkipped.respected ++
    securityCourse 7 smfTriggersTheAuthentication.respected ++
    securityCourse 8 upfIsSelectedForIt.respected ++
    securityCourse 9 dataNetworkIsToldTheUe.respected
  together := Or.inr (by decide +kernel)

def accessSubject32 : Subject where
  title := "5G security: secondary authentication by a data network, the exchange (33.501 11.1.2, steps 9 to 15)"
  members := [⟨smfMayAskForTheIdentity.watch⟩, ⟨ueMayGiveItsDnIdentity.watch⟩, ⟨dnIdentityIsANai.watch⟩, ⟨ueMayGiveItEarly.watch⟩, ⟨smfFormsTheResponse.watch⟩, ⟨identityGoesToTheUpf.watch⟩, ⟨upfPassesTheIdentity.watch⟩, ⟨ueAndServerExchangeEap.watch⟩, ⟨serverMayAuthorizeMore.watch⟩, ⟨serverTellsTheSuccess.watch⟩, ⟨serverTellsNoFalseSuccess.watch⟩, ⟨smfMayRememberTheSuccess.watch⟩, ⟨sessionGoesOnAfterTheSuccess.watch⟩, ⟨sessionStopsWithoutTheSuccess.watch⟩]
  scenario := securityCourse 1 smfMayAskForTheIdentity.respected ++
    securityCourse 2 ueMayGiveItsDnIdentity.respected ++
    securityCourse 3 dnIdentityIsANai.respected ++
    securityCourse 4 ueMayGiveItEarly.respected ++
    securityCourse 5 smfFormsTheResponse.respected ++
    securityCourse 6 identityGoesToTheUpf.respected ++
    securityCourse 7 upfPassesTheIdentity.respected ++
    securityCourse 8 ueAndServerExchangeEap.respected ++
    securityCourse 9 serverMayAuthorizeMore.respected ++
    securityCourse 10 serverTellsTheSuccess.respected ++
    securityCourse 11 serverTellsNoFalseSuccess.respected ++
    securityCourse 12 smfMayRememberTheSuccess.respected ++
    securityCourse 13 sessionGoesOnAfterTheSuccess.respected ++
    securityCourse 14 sessionStopsWithoutTheSuccess.respected
  together := Or.inr (by decide +kernel)

def accessSubject33 : Subject where
  title := "5G security: secondary authentication by a data network, the success on its way to the UE (33.501 11.1.2, steps 17 to 19)"
  members := [⟨hsmfGivesTheSuccess.watch⟩, ⟨vsmfGivesTheSuccess.watch⟩, ⟨amfGivesTheSuccess.watch⟩]
  scenario := securityCourse 1 hsmfGivesTheSuccess.respected ++
    securityCourse 2 vsmfGivesTheSuccess.respected ++
    securityCourse 3 amfGivesTheSuccess.respected
  together := Or.inr (by decide +kernel)

def accessSubject34 : Subject where
  title := "5G security: secondary authentication by a data network, authentication again, and revocation (33.501 11.1.3, 11.1.4)"
  members := [⟨bothMayStartAgain.watch⟩, ⟨serverAsksByTheUpf.watch⟩, ⟨upfPassesTheRequest.watch⟩, ⟨smfAsksForTheIdentityAgain.watch⟩, ⟨ueGivesItsFastIdentity.watch⟩, ⟨sameUpfCarriesTheIdentity.watch⟩, ⟨serverTellsTheResult.watch⟩, ⟨serverTellsNoWrongResult.watch⟩, ⟨ueIsToldTheNewSuccess.watch⟩, ⟨upfIsToldTheFailure.watch⟩, ⟨ueIsToldTheFailure.watch⟩, ⟨serverMayRevoke.watch⟩, ⟨sessionMayBeReleased.watch⟩]
  scenario := securityCourse 1 bothMayStartAgain.respected ++
    securityCourse 2 serverAsksByTheUpf.respected ++
    securityCourse 3 upfPassesTheRequest.respected ++
    securityCourse 4 smfAsksForTheIdentityAgain.respected ++
    securityCourse 5 ueGivesItsFastIdentity.respected ++
    securityCourse 6 sameUpfCarriesTheIdentity.respected ++
    securityCourse 7 serverTellsTheResult.respected ++
    securityCourse 8 serverTellsNoWrongResult.respected ++
    securityCourse 9 ueIsToldTheNewSuccess.respected ++
    securityCourse 10 upfIsToldTheFailure.respected ++
    securityCourse 11 ueIsToldTheFailure.respected ++
    securityCourse 12 serverMayRevoke.respected ++
    securityCourse 13 sessionMayBeReleased.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
