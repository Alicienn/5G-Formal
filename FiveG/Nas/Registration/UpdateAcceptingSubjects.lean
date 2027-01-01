import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Story

/-! The subjects of: The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def updAccepting0Scenario : List Event :=
  story 1000 "updAc0r0c0" (know [isNetwork, forUpdate, t3513ForNon3gpp, allowedStatusCame] ++ on amfGetsUpdate [stopsT3513Now] ++ ends)
  ++ story 1100 "updAc0r0c1" (know [isNetwork, forUpdate, runsT3565] ++ on amfGetsUpdate [stopsT3565Now] ++ ends)
  ++ story 1200 "updAc0r1c0" (know [isNetwork, forUpdate] ++ lack [onlyPeriodic, gutiAlreadyRenewed] ++ on acceptsInitialArea [givesNewGuti] ++ ends)
  ++ story 1300 "updAc0r2c0" (know [isNetwork, forUpdate, onlyPeriodic] ++ lack [gutiAlreadyRenewed] ++ on acceptsInitialArea [givesNewGuti] ++ ends)
  ++ story 1400 "updAc0r3c0" (know [isNetwork, forUpdate] ++ lack [wholePlmnArea] ++ on acceptsInitialArea [givesNewTaiList] ++ ends)
  ++ story 1500 "updAc0r4c0" (know [isNetwork, forUpdate, servingSnpnChanged] ++ on acceptsInitialArea [givesServingNidUp] ++ ends)
  ++ story 1600 "updAc0r5c0" (know [isNetwork, forUpdate, micoWasEnabled] ++ lack [micoCame] ++ on givesTimersInAccept [disablesMicoHere] ++ ends)
  ++ story 1700 "updAc0r6c0" (know [isNetwork, forUpdate, liftsCiotCongestion] ++ on givesTimersInAccept [deletesBackOff] ++ ends)
  ++ story 1800 "updAc0r7c0" (know [isNetwork, forUpdate, liftsCiotCongestion] ++ on givesTimersInAccept [] [givesT3448Value] ++ ends)

def updAccepting0Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4), part 1"
  members := [⟨stopsPagingTimers.watch⟩, ⟨renewsGutiInMobility.watch⟩, ⟨shouldRenewGutiPeriodic.watch⟩, ⟨mayGiveNewTaiList.watch⟩, ⟨namesServingSnpn.watch⟩, ⟨disablesMicoWithoutAsk.watch⟩, ⟨liftsCongestionBackOff.watch⟩, ⟨noT3448WhenLifted.watch⟩]
  scenario := updAccepting0Scenario
  together := Or.inr (by decide +kernel)

def updAccepting1Scenario : List Event :=
  story 1000 "updAc1r0c0" (know [isNetwork, forUpdate, gapRunsWithRequest] ++ lack [gapException] ++ on givesTimersInAccept [ignoresGapRequest] ++ ends)
  ++ story 1100 "updAc1r1c0" (know [isNetwork, forUpdate, gapRunsWithRequest, gapException] ++ on givesTimersInAccept [] [ignoresGapRequest] ++ ends)
  ++ story 1200 "updAc1r2c0" (know [isNetwork, forUpdate, fromS1Idle, ngksiProtects, contextFound] ++ on amfGetsUpdate [checksWithCurrent] ++ ends)
  ++ story 1300 "updAc1r2c1" (know [isNetwork, forUpdate, fromS1Idle, ngksiProtects] ++ lack [contextFound] ++ on amfGetsUpdate [treatsAsCheckFailed] ++ ends)
  ++ story 1400 "updAc1r3c0" (know [isNetwork, forUpdate, fromS1Idle, ngksiProtects] ++ lack [registrationRequestHad "an additional GUTI"] ++ on amfGetsUpdate [treatsAsCheckFailed] ++ ends)
  ++ story 1500 "updAc1r4c0" (know [isNetwork, forUpdate, changeInConnected] ++ on amfGetsUpdate [checksWithKamfPrime] ++ ends)
  ++ story 1600 "updAc1r4c1" (know [isNetwork, forUpdate, changeInConnected] ++ lack [validNonCurrentKsi] ++ on amfGetsUpdate [removesNonCurrent, usesMappedContext] ++ ends)
  ++ story 1700 "updAc1r4c2" (know [isNetwork, forUpdate, changeInConnected, validNonCurrentKsi, choosesNative] ++ on amfGetsUpdate [startsSmcForNative] ++ ends)
  ++ story 1800 "updAc1r4c3" (know [isNetwork, forUpdate, changeInConnected, validNonCurrentKsi] ++ lack [choosesNative] ++ on amfGetsUpdate [usesMappedContext] ++ ends)
  ++ story 1900 "updAc1r5c0" (know [isNetwork, forUpdate, registrationRequestHad "SMS over NAS supported", smsfAddressKept, smsDeliverable, allowsSmsNas] ++ on settlesSmsHere [saysSmsAllowed] ++ ends)
  ++ story 2000 "updAc1r5c1" (know [isNetwork, forUpdate, registrationRequestHad "SMS over NAS supported", smsfAddressKept, smsfActivated, allowsSmsNas] ++ lack [smsDeliverable] ++ on settlesSmsHere [saysSmsAllowed, storesSmsValue] ++ ends)
  ++ story 2100 "updAc1r5c2" (know [isNetwork, forUpdate, registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated, allowsSmsNas] ++ lack [smsfAddressKept] ++ on settlesSmsHere [saysSmsAllowed, storesSmsfAddress, storesSmsValue] ++ ends)
  ++ story 2200 "updAc1r6c0" (know [isNetwork, forUpdate, registrationRequestHad "SMS over NAS supported"] ++ lack [smsfAddressKept, smsfSelected] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 2300 "updAc1r6c1" (know [isNetwork, forUpdate, registrationRequestHad "SMS over NAS supported"] ++ lack [smsDeliverable, smsfActivated] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 2400 "updAc1r6c2" (know [isNetwork, forUpdate] ++ lack [allowsSmsNas] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 2500 "updAc1r6c3" (know [isNetwork, forUpdate] ++ lack [registrationRequestHad "SMS over NAS supported"] ++ on settlesSmsHere [marksSmsUnavailable] ++ ends)
  ++ story 2600 "updAc1r7c0" (know [isNetwork, forUpdate, registrationRequestHad "UE radio capability update needed"] ++ on acceptsInitial [dropsRadioCapability] ++ ends)

def updAccepting1Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4), part 2"
  members := [⟨ignoresInGapInUpdate.watch⟩, ⟨heedsInGapInUpdate.watch⟩, ⟨checksAfterIdleChange.watch⟩, ⟨mayFailWithoutAdditional.watch⟩, ⟨checksAfterConnectedChange.watch⟩, ⟨smsInUpdate.watch⟩, ⟨smsRefusedInUpdate.watch⟩, ⟨dropsRadioCapabilityOnAsk.watch⟩]
  scenario := updAccepting1Scenario
  together := Or.inr (by decide +kernel)

def updAccepting2Scenario : List Event :=
  story 1000 "updAc2r0c0" (know [isNetwork, forUpdate, sessionSliceNotAsked] ++ lack [onboardingSessionUp] ++ on acceptsInitial [releasesUnaskedSessionsUp] ++ ends)
  ++ story 1100 "updAc2r1c0" (know [isNetwork, forUpdate, acceptHas "a new configured NSSAI", mappedRequiredUp] ++ on givesSlicesInAccept [givesMappedConfiguredUp] ++ ends)
  ++ story 1200 "updAc2r2c0" (know [isNetwork, forUpdate, onlyPeriodic] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [givesNewAllowed, givesAllowedAndPending] ++ ends)
  ++ story 1300 "updAc2r2c1" (know [isNetwork, forUpdate, nbN1] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [givesNewAllowed, givesAllowedAndPending] ++ ends)
  ++ story 1400 "updAc2r3c0" (know [isNetwork, forUpdate, onlyPeriodic, nssaaSaid, nssaaPendingHere] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [givesPendingNowUp] ++ ends)
  ++ story 1500 "updAc2r3c1" (know [isNetwork, forUpdate, nbN1, nssaaSaid, nssaaPendingHere] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [givesPendingNowUp] ++ ends)
  ++ story 1600 "updAc2r3c2" (know [isNetwork, forUpdate, onlyPeriodic, pendingWithoutAllowed] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [saysNssaaToComeUp] ++ ends)
  ++ story 1700 "updAc2r3c3" (know [isNetwork, forUpdate, nbN1, pendingWithoutAllowed] ++ lack [registeredForOnboarding] ++ on givesSlicesInAccept [saysNssaaToComeUp] ++ ends)
  ++ story 1800 "updAc2r4c0" (know [isNetwork, forUpdate, uplinkStatusCame, outsideAllowedArea] ++ lack [onlyEmergencyBlocked] ++ on acceptsInitial [saysCause28] ++ ends)
  ++ story 1900 "updAc2r4c1" (know [isNetwork, forUpdate, uplinkStatusCame] ++ lack [outsideAllowedArea] ++ on acceptsInitial [reestablishesViaSmf, givesReactivationResult, tellsLadnPresenceUp] ++ ends)
  ++ story 2000 "updAc2r4c2" (know [isNetwork, forUpdate, uplinkStatusCame, onlyEmergencyBlocked] ++ on acceptsInitial [reestablishesViaSmf, givesReactivationResult, tellsLadnPresenceUp] ++ ends)
  ++ story 2100 "updAc2r5c0" (know [isNetwork, forUpdate, sentForTriggerD] ++ lack [uplinkStatusCame] ++ on acceptsInitial [reestablishesViaSmf] ++ ends)
  ++ story 2200 "updAc2r6c0" (know [isNetwork, forUpdate, switchUnlisted] ++ on acceptsInitial [keepsSwitchedSessionsUp] ++ ends)
  ++ story 2300 "updAc2r7c0" (know [isNetwork, forUpdate, sessionStatusCame] ++ on acceptsInitial [releasesInactiveSessions] ++ ends)
  ++ story 2400 "updAc2r7c1" (know [isNetwork, forUpdate, needsStatusSync] ++ on acceptsInitial [givesSessionStatusNow] ++ ends)

def updAccepting2Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4), part 3"
  members := [⟨dropsUnaskedSessions.watch⟩, ⟨mapsConfiguredSlices.watch⟩, ⟨mayRenewAllowed.watch⟩, ⟨givesPendingInUpdate.watch⟩, ⟨reactivatesOnUplinkStatus.watch⟩, ⟨mayReactivateForD.watch⟩, ⟨sparesSwitchedSessions.watch⟩, ⟨syncsSessionStatus.watch⟩]
  scenario := updAccepting2Scenario
  together := Or.inr (by decide +kernel)

def updAccepting3Scenario : List Event :=
  story 1000 "updAc3r0c0" (know [isNetwork, forUpdate, allowedStatusCame, smfSignallingOnly] ++ on acceptsInitial [forwardsSignallingUp, givesReestablished] ++ ends)
  ++ story 1100 "updAc3r0c1" (know [isNetwork, forUpdate, allowedStatusCame, smfDataPending] ++ on acceptsInitial [tellsSmfReactivation, givesReestablished] ++ ends)
  ++ story 1200 "updAc3r0c2" (know [isNetwork, forUpdate, allowedStatusCame, smfBothPending] ++ on acceptsInitial [tellsSmfReactivation, discardsNon3gppMessage, givesReestablished] ++ ends)
  ++ story 1300 "updAc3r0c3" (know [isNetwork, forUpdate, allowedStatusCame] ++ on acceptsInitial [givesReestablished] ++ ends)
  ++ story 1400 "updAc3r1c0" (know [isNetwork, forUpdate, bearerStatusCame] ++ on acceptsInitial [handlesBearerStatusUp] ++ ends)
  ++ story 1500 "updAc3r1c1" (know [isNetwork, forUpdate, bearerStatusMade] ++ on acceptsInitial [givesBearerStatusUp] ++ ends)
  ++ story 1600 "updAc3r2c0" (know [isNetwork, forUpdate, cannotReactivate] ++ on acceptsInitial [saysNotReestablished] ++ ends)
  ++ story 1700 "updAc3r2c1" (know [isNetwork, forUpdate, cannotReactivate, smfSaysOutsideLadn] ++ on acceptsInitial [saysNotReestablished, givesCause43] ++ ends)
  ++ story 1800 "updAc3r2c2" (know [isNetwork, forUpdate, cannotReactivate, smfSaysPrioritized] ++ on acceptsInitial [saysNotReestablished, givesCause28] ++ ends)
  ++ story 1900 "updAc3r2c3" (know [isNetwork, forUpdate, cannotReactivate, smfSaysNoUpf] ++ on acceptsInitial [saysNotReestablished, givesCause92] ++ ends)
  ++ story 2000 "updAc3r2c4" (know [isNetwork, forUpdate, cannotReactivate, smfSaysNsac] ++ on acceptsInitial [saysNotReestablished, givesCause69] ++ ends)
  ++ story 2100 "updAc3r3c0" (know [isNetwork, forUpdate, cannotReactivate, outsideSliceArea] ++ on acceptsInitial [saysNotReestablished, givesCause69] ++ ends)
  ++ story 2200 "updAc3r3c1" (know [isNetwork, forUpdate, cannotReactivate] ++ lack [smfSaysOutsideLadn, smfSaysPrioritized, smfSaysNoUpf, smfSaysNsac, outsideSliceArea] ++ on acceptsInitial [saysNotReestablished, givesSomeCause] ++ ends)
  ++ story 2300 "updAc3r4c0" (know [isNetwork, forUpdate] ++ on givesLadnInAccept [mayGiveLadnUpdate] ++ ends)
  ++ story 2400 "updAc3r5c0" (know [isNetwork, forUpdate, pathSwitchAsked, askedToKeepOld, keepsOldResourcesUp, sessionInUplinkStatus] ++ on acceptsInitial [keepsOldResourcesNow] ++ ends)
  ++ story 2500 "updAc3r5c1" (know [isNetwork, forUpdate, pathSwitchAsked] ++ lack [askedToKeepOld] ++ on acceptsInitial [releasesOldResources] ++ ends)
  ++ story 2600 "updAc3r5c2" (know [isNetwork, forUpdate, pathSwitchAsked] ++ lack [keepsOldResourcesUp] ++ on acceptsInitial [releasesOldResources] ++ ends)
  ++ story 2700 "updAc3r5c3" (know [isNetwork, forUpdate, pathSwitchAsked] ++ lack [sessionInUplinkStatus] ++ on acceptsInitial [releasesOldResources] ++ ends)
  ++ story 2800 "updAc3r6c0" (know [isNetwork, forUpdate, identityUnknown] ++ on acceptsInitial [mayActAsInitial] ++ ends)
  ++ story 2900 "updAc3r7c0" (know [isNetwork, forUpdate, identityUnknown, emmRegisteredNoN26] ++ on acceptsInitial [actsAsInitialAccept] ++ ends)

def updAccepting3Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4), part 4"
  members := [⟨answersAllowedStatus.watch⟩, ⟨answersBearerStatus.watch⟩, ⟨explainsNoReactivation.watch⟩, ⟨mayExplainNoReactivation.watch⟩, ⟨mayGiveLadnInUpdate.watch⟩, ⟨holdsOldResources.watch⟩, ⟨mayAnswerUnknownUe.watch⟩, ⟨answersEmmRegistered.watch⟩]
  scenario := updAccepting3Scenario
  together := Or.inr (by decide +kernel)

def updAccepting4Scenario : List Event :=
  story 1000 "updAc4r0c0" (know [isNetwork, forUpdate, unavailableForUe] ++ lack [periodicType] ++ on givesAssistanceInAccept [takesUeUnavailability, decidesEndReport, releasesAfterUpdateUp] ++ ends)
  ++ story 1100 "updAc4r0c1" (know [isNetwork, forUpdate, unavailableForCoverage] ++ lack [periodicType] ++ on givesAssistanceInAccept [determinesUnavailability, decidesEndReport] ++ ends)
  ++ story 1200 "updAc4r1c0" (know [isNetwork, forUpdate, periodicType] ++ on givesAssistanceInAccept [] [givesUnavailabilityConfig] ++ ends)
  ++ story 1300 "updAc4r2c0" (know [isNetwork, forUpdate, restrictedButEmergency] ++ on acceptsInitial [acceptsForEmergency] ++ ends)
  ++ story 1400 "updAc4r3c0" (know [isNetwork, forUpdate, restrictedButEmergency] ++ on acceptsInitial [] [releasesEmergencyToo] ++ ends)
  ++ story 1500 "updAc4r4c0" (know [isNetwork, forUpdate, releasedNonEmergency] ++ on acceptsInitial [setsEmergencyRegistered] ++ ends)
  ++ story 1600 "updAc4r5c0" (know [isNetwork, forUpdate, newAmfOnboarding] ++ on initialCompletedAtAmf [mayTimeNewOnboarding] ++ ends)

def updAccepting4Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.4), part 5"
  members := [⟨unavailabilityInUpdate.watch⟩, ⟨noUnavailabilityInPeriodic.watch⟩, ⟨mayAcceptForEmergency.watch⟩, ⟨keepsEmergencyInAccept.watch⟩, ⟨marksEmergencyAfterRelease.watch⟩, ⟨mayTimeOnboardingAfterMove.watch⟩]
  scenario := updAccepting4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
