import FiveG.Nas.Mobility.Establishment
import FiveG.Nas.Story

/-! The subjects of the establishment and re-establishment of the N1 NAS signalling connection (24.501 5.3.1.1, 5.3.1.2). -/
namespace FiveG.Nas

def mmEstablishment0Scenario : List Event :=
  story 1000 "E0r0c0u" (know [isUe] ++ lack [connected .gpp, suspended] ++ on needsInitialMessage [asksRrc] ++ ends)
  ++ story 1100 "E0r1c0u" (know [isUe] ++ on rrcEstablished [considersEstablished .gpp, entersConnected .gpp] ++ ends)
  ++ story 1200 "E0r2c0u" (know [isUe] ++ lack [connected .non] ++ on asEstablishedNon3gpp [sendsInitialMessage, considersEstablished .non, entersConnected .non] ++ ends)
  ++ story 1300 "E0r3c0u" (know [isUe, supportsN1AndS1, cellToBothCores, isInitialRegistration] ++ on routesInitialMessage [givesCoreType] ++ ends)
  ++ story 1400 "E0r4c0u" (know [isUe, holds5gGuti, afterRegistrationRequested] ++ on routesInitialMessage [] [givesSTmsi, givesRegisteredGuami] ++ ends)
  ++ story 1500 "E0r4c1u" (know [isUe, holds4gGuti, afterRegistrationRequested] ++ on routesInitialMessage [] [givesSTmsi, givesRegisteredGuami] ++ ends)
  ++ story 1600 "E0r5c0u" (know [isUe, holds5gGuti, isServiceMessage] ++ lack [via3gpp, afterRegistrationRequested] ++ on routesInitialMessage [givesRegisteredGuami] ++ ends)
  ++ story 1700 "E0r5c1u" (know [isUe, holds4gGuti, isServiceMessage] ++ lack [via3gpp, afterRegistrationRequested] ++ on routesInitialMessage [givesRegisteredGuami] ++ ends)
  ++ story 1800 "E0r6c0u" (know [isUe, holds5gGuti, isServiceMessage] ++ lack [via3gpp] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 1900 "E0r6c2u" (know [isUe, holds5gGuti, viaUntrusted] ++ lack [via3gpp, isServiceMessage] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 2000 "E0r6c3u" (know [isUe, holds4gGuti, viaUntrusted] ++ lack [via3gpp, isServiceMessage] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 2100 "E0r7c0u" (know [isUe, holds5gGuti, viaUntrusted] ++ lack [isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)
  ++ story 2200 "E0r7c1u" (know [isUe, holds4gGuti, viaUntrusted] ++ lack [isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)

def mmEstablishment0Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, establishment, part 1"
  members := [⟨asksRrcForInitialMessage.watch⟩, ⟨connectedOnceRrcEstablished.watch⟩, ⟨connectedOnceNon3gppEstablished.watch⟩, ⟨givesCoreNetworkType.watch⟩, ⟨noTemporaryIdentityAfterRequestedRegistration.watch⟩, ⟨guamiForServiceOverNon3gpp.watch⟩, ⟨noTmsiOverNon3gpp.watch⟩, ⟨selectedGuamiOverUntrusted.watch⟩]
  scenario := mmEstablishment0Scenario
  together := Or.inr (by decide +kernel)

def mmEstablishment1Scenario : List Event :=
  story 1000 "E1r0c0u" (know [isUe, holds5gGuti, viaTrusted] ++ lack [isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [givesGuti] ++ ends)
  ++ story 1100 "E1r1c0u" (know [isUe, holds4gGuti, viaTrusted] ++ lack [holds5gGuti, isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [givesSuci] ++ ends)
  ++ story 1200 "E1r1c1u" (know [isUe, viaTrusted] ++ lack [holds5gGuti, holds4gGuti, via3gpp] ++ on routesInitialMessage [givesSuci] ++ ends)
  ++ story 1300 "E1r2c0u" (know [isUe, is5gRg, viaWireline, holds5gGuti] ++ lack [isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)
  ++ story 1400 "E1r3c0u" (know [isUe, is5gRg, viaWireline, holds4gGuti] ++ lack [holds5gGuti, isServiceMessage, afterRegistrationRequested, via3gpp] ++ on routesInitialMessage [] [givesAnyIdentity] ++ ends)
  ++ story 1500 "E1r4c0u" (know [isUe, holds5gGuti, noGutiOfPlmn, mobilityFromS1] ++ lack [afterRegistrationRequested] ++ on routesInitialMessage [givesMappedGuami] ++ ends)
  ++ story 1600 "E1r4c1u" (know [isUe, holds4gGuti, noGutiOfPlmn, mobilityFromS1] ++ lack [afterRegistrationRequested] ++ on routesInitialMessage [givesMappedGuami] ++ ends)
  ++ story 1700 "E1r4c2u" (know [isUe, holds4gGuti, noGutiOfPlmn, initialFromS1] ++ lack [afterRegistrationRequested] ++ on routesInitialMessage [givesMappedGuami] ++ ends)
  ++ story 1800 "E1r5c0u" (know [isUe, holds5gGuti, via3gpp, taInArea] ++ lack [afterRegistrationRequested, noGutiOfPlmn] ++ on routesInitialMessage [givesSTmsi] ++ ends)
  ++ story 1900 "E1r5c2u" (know [isUe, holds5gGuti, via3gpp, taInArea, noGutiOfPlmn] ++ lack [afterRegistrationRequested, mobilityFromS1, initialFromS1] ++ on routesInitialMessage [givesSTmsi] ++ ends)
  ++ story 2000 "E1r5c3u" (know [isUe, holds4gGuti, via3gpp, taInArea, noGutiOfPlmn] ++ lack [afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration] ++ on routesInitialMessage [givesSTmsi] ++ ends)
  ++ story 2100 "E1r6c0u" (know [isUe, holds5gGuti, via3gpp, taInArea] ++ lack [afterRegistrationRequested, noGutiOfPlmn] ++ on routesInitialMessage [] [givesRegisteredGuami] ++ ends)
  ++ story 2200 "E1r6c2u" (know [isUe, holds5gGuti, via3gpp, taInArea, noGutiOfPlmn] ++ lack [afterRegistrationRequested, mobilityFromS1, initialFromS1] ++ on routesInitialMessage [] [givesRegisteredGuami] ++ ends)
  ++ story 2300 "E1r6c3u" (know [isUe, holds4gGuti, via3gpp, taInArea, noGutiOfPlmn] ++ lack [afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration] ++ on routesInitialMessage [] [givesRegisteredGuami] ++ ends)
  ++ story 2400 "E1r7c0u" (know [isUe, holds5gGuti, via3gpp] ++ lack [taInArea, afterRegistrationRequested, noGutiOfPlmn] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)
  ++ story 2500 "E1r7c2u" (know [isUe, holds5gGuti, via3gpp, noGutiOfPlmn] ++ lack [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)
  ++ story 2600 "E1r7c3u" (know [isUe, holds4gGuti, via3gpp, noGutiOfPlmn] ++ lack [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration] ++ on routesInitialMessage [givesSelectedGuami] ++ ends)

def mmEstablishment1Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, establishment, part 2"
  members := [⟨gutiOverTrusted.watch⟩, ⟨suciOverTrusted.watch⟩, ⟨guamiOverWireline.watch⟩, ⟨noIdentityOverWireline.watch⟩, ⟨mappedGuami.watch⟩, ⟨tmsiInRegistrationArea.watch⟩, ⟨noGuamiInRegistrationArea.watch⟩, ⟨selectedGuamiOutsideArea.watch⟩]
  scenario := mmEstablishment1Scenario
  together := Or.inr (by decide +kernel)

def mmEstablishment2Scenario : List Event :=
  story 1000 "E2r0c0u" (know [isUe, holds5gGuti, via3gpp] ++ lack [taInArea, afterRegistrationRequested, noGutiOfPlmn] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 1100 "E2r0c2u" (know [isUe, holds5gGuti, via3gpp, noGutiOfPlmn] ++ lack [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 1200 "E2r0c3u" (know [isUe, holds4gGuti, via3gpp, noGutiOfPlmn] ++ lack [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration] ++ on routesInitialMessage [] [givesSTmsi] ++ ends)
  ++ story 1300 "E2r1c0u" (know [isUe, via3gpp, singleRegistration] ++ lack [holds5gGuti, holds4gGuti] ++ on routesInitialMessage [] [givesSTmsi, givesRegisteredGuami] ++ ends)
  ++ story 1400 "E2r1c1u" (know [isUe, via3gpp, dualRegistration] ++ lack [holds5gGuti] ++ on routesInitialMessage [] [givesSTmsi, givesRegisteredGuami] ++ ends)
  ++ story 1500 "E2r1c2u" (know [isUe, viaUntrusted] ++ lack [holds5gGuti, holds4gGuti, via3gpp] ++ on routesInitialMessage [] [givesSTmsi, givesRegisteredGuami] ++ ends)
  ++ story 1600 "E2r2c0u" (know [isUe, via3gpp, iabNode, isRegistrationOrService] ++ on routesInitialMessage [givesIabIndication] ++ ends)
  ++ story 1700 "E2r3c0u" (know [isUe] ++ lack [snpnMode] ++ on routesInitialMessage [givesPlmnId] ++ ends)
  ++ story 1800 "E2r3c1u" (know [isUe, snpnMode] ++ on routesInitialMessage [givesSnpnId] ++ ends)
  ++ story 1900 "E2r4c0u" (know [isUe, sharedNetwork] ++ on routesInitialMessage [choosesSharedIdentity] ++ ends)
  ++ story 2000 "E2r5c0u" (know [isUe] ++ on routesInitialMessage [givesNssaiAs4623] ++ ends)
  ++ story 2100 "E2r6c0u" (know [isUe, registeringForOnboarding] ++ on routesInitialMessage [givesOnboardingIndication] ++ ends)
  ++ story 2200 "E2r6c1u" (know [isUe, registeredForOnboarding] ++ on routesInitialMessage [givesOnboardingIndication] ++ ends)
  ++ story 2300 "E2r7c0u" (know [isUe, connected .gpp, inAllowedArea] ++ lack [rrcInactive, nasPending, uplinkDataPending, usedProseResources] ++ on fallbackIndication [entersIdle, updateWithActive] ++ ends)

def mmEstablishment2Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, establishment, part 3"
  members := [⟨noTmsiOutsideArea.watch⟩, ⟨noTemporaryIdentityWithoutGuti.watch⟩, ⟨indicatesIabNode.watch⟩, ⟨givesSelectedNetwork.watch⟩, ⟨choosesInSharedNetwork.watch⟩, ⟨mayGiveNssai.watch⟩, ⟨indicatesOnboarding.watch⟩, ⟨fallbackWithNothingPending.watch⟩]
  scenario := mmEstablishment2Scenario
  together := Or.inr (by decide +kernel)

def mmEstablishment3Scenario : List Event :=
  story 1000 "E3r0c0u" (know [isUe, connected .gpp, inAllowedArea, uplinkDataPending] ++ lack [rrcInactive, nasPending] ++ on fallbackIndication [entersIdle, serviceWithActive] ++ ends)
  ++ story 1100 "E3r0c1u" (know [isUe, connected .gpp, inAllowedArea, usedProseResources] ++ lack [rrcInactive, nasPending, uplinkDataPending] ++ on fallbackIndication [entersIdle, serviceWithActive] ++ ends)
  ++ story 1200 "E3r1c0u" (know [isUe, connected .gpp, inAllowedArea, pendingRegistrationServiceOrDeregistration] ++ lack [rrcInactive] ++ on fallbackIndication [entersIdle, proceedsPending] ++ ends)
  ++ story 1300 "E3r1c1u" (know [isUe, connected .gpp, inAllowedArea, pendingRegistrationServiceOrDeregistration, pendingWithoutRelease] ++ lack [rrcInactive] ++ on fallbackIndication [uplinkStatusWithPending] ++ ends)
  ++ story 1400 "E3r2c0u" (know [isUe, connected .gpp, inAllowedArea, pendingOtherProcedure] ++ lack [rrcInactive, pendingRegistrationServiceOrDeregistration] ++ on fallbackIndication [entersIdle, serviceWithActive, proceedsAfterService] ++ ends)
  ++ story 1500 "E3r3c0u" (know [isUe, connected .gpp, supportsLocationValidity, givenLocationValidity] ++ on fallbackIndication [] [indicatesOutsideNsAos] ++ ends)
  ++ story 1600 "E3r4c0u" (know [isUe, connected .gpp, nonAllowedHere] ++ lack [signallingPending, rrcInactive] ++ on fallbackIndication [entersIdle, initiatesUpdate] ++ ends)
  ++ story 1700 "E3r5c0u" (know [isUe, connected .gpp, nonAllowedHere] ++ lack [signallingPending, rrcInactive, emergencySessionActive, highPriority] ++ on fallbackIndication [] [includesUplinkInUpdate] ++ ends)
  ++ story 1800 "E3r6c0u" (know [isUe, connected .gpp, nonAllowedHere] ++ on fallbackIndication [handling535] ++ ends)

def mmEstablishment3Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, establishment, part 4"
  members := [⟨fallbackWithPendingData.watch⟩, ⟨fallbackWithPendingProcedure.watch⟩, ⟨fallbackWithOtherProcedure.watch⟩, ⟨fallbackOnlyInsideNsAos.watch⟩, ⟨fallbackInNonAllowedArea.watch⟩, ⟨fallbackInNonAllowedAreaWithoutUplinkStatus.watch⟩, ⟨fallbackAsServiceAreaSays.watch⟩]
  scenario := mmEstablishment3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
