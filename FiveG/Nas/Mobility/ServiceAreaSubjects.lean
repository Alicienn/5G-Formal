import FiveG.Nas.Mobility.ServiceArea
import FiveG.Nas.Story

/-! The subjects of service area restrictions, and mobile initiated connection only mode (24.501 5.3.5, 5.3.6). -/
namespace FiveG.Nas

def mmServiceArea0Scenario : List Event :=
  story 1000 "A0r0c0u" (know [isUe, onNon3gppNotWireline] ++ on serviceAreaMoment [] [appliesServiceArea] ++ ends)
  ++ story 1100 "A0r0c0n" (know [isNetwork, onNon3gppNotWireline] ++ on serviceAreaMoment [] [appliesServiceArea] ++ ends)
  ++ story 1200 "A0r1c0n" (know [isNetwork, inAcceptOrCommand, highPriorityUe, supportsHpaep] ++ on fillsMessage [conveysHpase] ++ ends)
  ++ story 1300 "A0r2c0n" (know [isNetwork, inAcceptOrCommand] ++ on fillsMessage [] [putsBothAreas, putsTooManyTas, putsForeignTas] ++ ends)
  ++ story 1400 "A0r3c0u" (know [isUe, noServiceAreaList] ++ on getsRegistrationAccept [treatsAllAllowed, deletes allowedTas, deletes nonAllowedTas] ++ ends)
  ++ story 1500 "A0r4c0u" (know [isUe, allowedIndication] ++ lack [allTaisAllowed] ++ on getsServiceAreaList [deletes allowedTas, storesAllowedTasGiven, deletes nonAllowedTas] ++ ends)
  ++ story 1600 "A0r4c1u" (know [isUe, allowedIndication, allTaisAllowed] ++ on getsServiceAreaList [treatsAllAllowed, deletes allowedTas, deletes nonAllowedTas] ++ ends)
  ++ story 1700 "A0r5c0u" (know [isUe] ++ lack [allowedIndication] ++ on getsServiceAreaList [deletes nonAllowedTas, storesNonAllowedTasGiven, deletes allowedTas] ++ ends)
  ++ story 1800 "A0r6c0u" (know [isUe, registeredOk, hasAllowedList, taiInAllowed] ++ lack [highPriority] ++ on serviceAreaMoment [inNormal, mayStartAnyProcedure] ++ ends)
  ++ story 1900 "A0r6c2u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, taiInAllowed] ++ on serviceAreaMoment [inNormal, mayStartAnyProcedure] ++ ends)
  ++ story 2000 "A0r6c3u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, campedInRa] ++ lack [taiInNonAllowed] ++ on serviceAreaMoment [inNormal, mayStartAnyProcedure] ++ ends)
  ++ story 2100 "A0r7c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed] ++ on serviceAreaMoment [enters registeredNonAllowed] ++ ends)
  ++ story 2200 "A0r7c2u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa] ++ lack [taiInAllowed] ++ on serviceAreaMoment [enters registeredNonAllowed] ++ ends)
  ++ story 2300 "A0r7c3u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed] ++ on serviceAreaMoment [enters registeredNonAllowed] ++ ends)

def mmServiceArea0Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 1"
  members := [⟨serviceAreaNotOverNon3gpp.watch⟩, ⟨mayConveyHpase.watch⟩, ⟨oneKindOfArea.watch⟩, ⟨allAllowedWithoutList.watch⟩, ⟨storesAllowedArea.watch⟩, ⟨storesNonAllowedArea.watch⟩, ⟨normalServiceInsideArea.watch⟩, ⟨nonAllowedServiceOutsideArea.watch⟩]
  scenario := mmServiceArea0Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea1Scenario : List Event :=
  story 1000 "A1r0c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency] ++ on startsMobilityUpdate [] [includesUplinkInUpdate] ++ ends)
  ++ story 1100 "A1r0c6u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa] ++ lack [taiInAllowed, connected .gpp, rrcInactive, forEmergency] ++ on startsMobilityUpdate [] [includesUplinkInUpdate] ++ ends)
  ++ story 1200 "A1r0c11u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive] ++ lack [forEmergency] ++ on startsMobilityUpdate [] [includesUplinkInUpdate] ++ ends)
  ++ story 1300 "A1r1c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on startsMobilityUpdate [] [setsFollowOnPending] ++ ends)
  ++ story 1400 "A1r1c2u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa] ++ lack [taiInAllowed, connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on startsMobilityUpdate [] [setsFollowOnPending] ++ ends)
  ++ story 1500 "A1r1c3u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed] ++ lack [connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on startsMobilityUpdate [] [setsFollowOnPending] ++ ends)
  ++ story 1600 "A1r2c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on serviceToStart [] [startsServiceRequest] ++ ends)
  ++ story 1700 "A1r2c4u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on serviceToStart [] [asksResume] ++ ends)
  ++ story 1800 "A1r2c7u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed] ++ lack [connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose] ++ on serviceToStart [] [asksResume] ++ ends)
  ++ story 1900 "A1r3c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa, connected .gpp] ++ lack [highPriority, taiInAllowed, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose] ++ on serviceToStart [] [startsServiceRequest] ++ ends)
  ++ story 2000 "A1r3c6u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp] ++ lack [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose] ++ on serviceToStart [] [startsServiceRequest] ++ ends)
  ++ story 2100 "A1r3c11u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive] ++ lack [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose] ++ on serviceToStart [] [asksResume] ++ ends)
  ++ story 2200 "A1r4c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency] ++ on fillsServiceRequest [] [includesUplinkStatusIe] ++ ends)
  ++ story 2300 "A1r4c6u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp] ++ lack [taiInAllowed, forEmergency] ++ on fillsServiceRequest [] [includesUplinkStatusIe] ++ ends)
  ++ story 2400 "A1r4c11u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive] ++ lack [forEmergency, forHighPriorityPurpose] ++ on fillsServiceRequest [] [includesUplinkStatusIe] ++ ends)
  ++ story 2500 "A1r5c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa, forEmergency] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive] ++ on fillsServiceRequest [pendingOnlyEmergency] ++ ends)
  ++ story 2600 "A1r5c6u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, forEmergency] ++ lack [taiInAllowed, connected .gpp, rrcInactive] ++ on fillsServiceRequest [pendingOnlyEmergency] ++ ends)
  ++ story 2700 "A1r5c11u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive, forEmergency] ++ on fillsServiceRequest [pendingOnlyEmergency] ++ ends)
  ++ story 2800 "A1r6c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa, hasEmergencySession] ++ lack [highPriority, taiInAllowed, connected .gpp, rrcInactive, isNotification] ++ on answersNon3gppPaging [givesAllowedStatus, allowsChosenSessions] ++ ends)
  ++ story 2900 "A1r6c12u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp, isNotification, hasEmergencySession] ++ lack [taiInAllowed] ++ on answersNon3gppPaging [givesAllowedStatus, allowsChosenSessions] ++ ends)
  ++ story 3000 "A1r6c23u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive, isNotification] ++ lack [hasEmergencySession] ++ on answersNon3gppPaging [givesAllowedStatus, allowsNoSession] ++ ends)
  ++ story 3100 "A1r7c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa, connected .gpp] ++ lack [highPriority, taiInAllowed, forEmergency, dataOffChange] ++ on smToStart [] [startsSmProcedure] ++ ends)
  ++ story 3200 "A1r7c4u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp] ++ lack [taiInAllowed, forEmergency, dataOffChange] ++ on smToStart [] [startsSmProcedure] ++ ends)
  ++ story 3300 "A1r7c7u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive] ++ lack [forEmergency, dataOffChange] ++ on smToStart [] [startsSmProcedure] ++ ends)

def mmServiceArea1Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 2"
  members := [⟨noUplinkStatusInRestrictedUpdate.watch⟩, ⟨noFollowOnInRestrictedUpdate.watch⟩, ⟨noServiceWhenIdleRestricted.watch⟩, ⟨noServiceWhenConnectedRestricted.watch⟩, ⟨noUplinkStatusInRestrictedService.watch⟩, ⟨uplinkOnlyForEmergencySession.watch⟩, ⟨allowedStatusWhenRestricted.watch⟩, ⟨noSmWhenRestricted.watch⟩]
  scenario := mmServiceArea1Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea2Scenario : List Event :=
  story 1000 "A2r0c0u" (know [isUe, registeredOk, hasAllowedList, campedInRa, connected .gpp] ++ lack [highPriority, taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot] ++ on transportToStart [] [performsTransport] ++ ends)
  ++ story 1100 "A2r0c4u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp] ++ lack [taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot] ++ on transportToStart [] [performsTransport] ++ ends)
  ++ story 1200 "A2r0c7u" (know [isUe, registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive] ++ lack [carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot] ++ on transportToStart [] [performsTransport] ++ ends)
  ++ story 1300 "A2r1c0u" (know [isUe] ++ on switchOffOrUsim [deletes allowedTas, deletes nonAllowedTas] ++ ends)
  ++ story 1400 "A2r2c0u" (know [isUe, forbiddenByRegistrationReject, taWasAllowed] ++ on forbiddenTaAdded [removesTaFromAllowed] ++ ends)
  ++ story 1500 "A2r2c1u" (know [isUe, forbiddenByRegistrationReject, taWasNonAllowed] ++ on forbiddenTaAdded [removesTaFromNonAllowed] ++ ends)
  ++ story 1600 "A2r3c0u" (know [isUe, wirelineNode] ++ on getsRestrictionOverWireline [enforcesWirelineRestrictions, enters registeredNonAllowed] ++ ends)
  ++ story 1700 "A2r4c0u" (know [isUe, wirelineNode, wirelineNonAllowed] ++ lack [connectedOverWireline, forEmergency, forHighPriorityPurpose] ++ on startsMobilityUpdate [] [includesUplinkInUpdate] ++ ends)
  ++ story 1800 "A2r4c1u" (know [isUe, wirelineNode, wirelineNonAllowed, connectedOverWireline] ++ lack [forEmergency, forFallbackPurpose, forHighPriorityPurpose] ++ on startsMobilityUpdate [] [includesUplinkInUpdate] ++ ends)
  ++ story 1900 "A2r5c0u" (know [isUe, wirelineNode, wirelineNonAllowed] ++ lack [connectedOverWireline, forEmergency, forFallbackPurpose, forHighPriorityPurpose] ++ on serviceToStart [] [startsServiceRequest] ++ ends)
  ++ story 2000 "A2r5c1u" (know [isUe, wirelineNode, wirelineNonAllowed, connectedOverWireline] ++ lack [forEmergency, forHighPriorityPurpose] ++ on serviceToStart [] [startsServiceRequest] ++ ends)
  ++ story 2100 "A2r6c0u" (know [isUe, wirelineNode, wirelineNonAllowed, connectedOverWireline] ++ lack [forEmergency, forHighPriorityPurpose] ++ on smToStart [] [startsSmProcedure] ++ ends)
  ++ story 2200 "A2r7c0u" (know [isUe, is5gRg, enforcingWireline] ++ on rgStopsTrigger [] [enforcesWirelineRestrictions] ++ ends)

def mmServiceArea2Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 3"
  members := [⟨transportWhenRestricted.watch⟩, ⟨erasesAreaLists.watch⟩, ⟨forbiddenLeavesAreaLists.watch⟩, ⟨enforcesAfterCause28.watch⟩, ⟨wirelineNoUplinkStatus.watch⟩, ⟨wirelineNoService.watch⟩, ⟨wirelineNoSm.watch⟩, ⟨rgStopsEnforcing.watch⟩]
  scenario := mmServiceArea2Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea3Scenario : List Event :=
  story 1000 "A3r0c0u" (know [isUe, wagfForFnCrg, enforcingWireline] ++ on fnCrgOff [] [enforcesWirelineRestrictions] ++ ends)
  ++ story 1100 "A3r0c1u" (know [isUe, wagfForN5gcOfCrg, enforcingWireline] ++ on fnCrgOff [] [enforcesWirelineRestrictions] ++ ends)
  ++ story 1200 "A3r1c0u" (know [isUe] ++ lack [via3gpp] ++ on fillsRegistrationRequest [] [asksMicoMode] ++ ends)
  ++ story 1300 "A3r1c2u" (know [isUe, via3gpp, updateForEmergencyAttempting] ++ on fillsRegistrationRequest [] [asksMicoMode] ++ ends)
  ++ story 1400 "A3r1c3u" (know [isUe, via3gpp, mobilityUpdate, hasEmergencySession] ++ on fillsRegistrationRequest [] [asksMicoMode] ++ ends)
  ++ story 1500 "A3r2c0u" (know [isUe, micoAsked] ++ on fillsRegistrationRequest [asksActiveTime] ++ ends)
  ++ story 1600 "A3r2c1u" (know [isUe, micoAsked, activeTimeAsked] ++ on fillsRegistrationRequest [asksT3512Value] ++ ends)
  ++ story 1700 "A3r3c0u" (know [isUe] ++ lack [micoGivenLastTime] ++ on usesMico [] [usesMicoMode] ++ ends)
  ++ story 1800 "A3r4c0n" (know [isNetwork, acceptsMico, activeTimeAsked, acceptsActiveTime] ++ on fillsMessage [putsActiveTime] ++ ends)
  ++ story 1900 "A3r5c0n" (know [isNetwork, acceptsMico] ++ lack [activeTimeGiven] ++ on fillsMessage [putsAllPlmnArea] ++ ends)
  ++ story 2000 "A3r5c1n" (know [isNetwork, acceptsMico, strictlyPeriodicAsked] ++ on fillsMessage [putsStrictlyPeriodic] ++ ends)
  ++ story 2100 "A3r6c0n" (know [isNetwork, acceptsMico, activeTimeGiven] ++ on fillsMessage [] [putsAllPlmnArea] ++ ends)
  ++ story 2200 "A3r7c0n" (know [isNetwork, acceptsMico, t3512Asked] ++ on fillsMessage [weighsAskedT3512] ++ ends)

def mmServiceArea3Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 4"
  members := [⟨wagfStopsEnforcing.watch⟩, ⟨noMicoRequestWhenExcluded.watch⟩, ⟨mayAskActiveTime.watch⟩, ⟨micoOnlyWhenGiven.watch⟩, ⟨activeTimeWhenAccepted.watch⟩, ⟨mayGiveAllPlmnArea.watch⟩, ⟨shouldNotMixActiveTime.watch⟩, ⟨weighsRequestedT3512.watch⟩]
  scenario := mmServiceArea3Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea4Scenario : List Event :=
  story 1000 "A4r0c0n" (know [isNetwork, acceptsMico, activeTimeGiven] ++ on entersIdle [starts activeTimer, considersReachable] ++ ends)
  ++ story 1100 "A4r0c1n" (know [isNetwork, acceptsMico] ++ lack [strictlyPeriodicGiven] ++ on entersIdle [starts implicitTimer] ++ ends)
  ++ story 1200 "A4r1c0n" (know [isNetwork, runs activeTimer] ++ on (entersConnected .gpp) [stops activeTimer] ++ ends)
  ++ story 1300 "A4r2c0u" (know [isUe, micoOk, normalOrNonAllowed, noT3324Given, micoGivenLastTime] ++ lack [connected .gpp] ++ on usesMico [activatesMicoNoCell] ++ ends)
  ++ story 1400 "A4r3c0u" (know [isUe, micoOk, t3324Given] ++ on entersIdle [starts t3324] ++ ends)
  ++ story 1500 "A4r4c0u" (know [isUe, normalOrNonAllowed] ++ on (expires t3324) [activatesMicoNoCell] ++ ends)
  ++ story 1600 "A4r5c0u" (know [isUe, runs t3324] ++ on (entersConnected .gpp) [stops t3324] ++ ends)
  ++ story 1700 "A4r6c0u" (know [isUe] ++ on micoActivated [stopsOtherNasTimers, abortsTheirProcedures, resets registrationCounter, resets serviceCounter] ++ ends)
  ++ story 1800 "A4r7c0u" (know [isUe, runs t3512] ++ on micoActivated [] [stops t3512] ++ ends)
  ++ story 1900 "A4r7c5u" (know [isUe, runs t3526] ++ on micoActivated [] [stops t3526] ++ ends)
  ++ story 2000 "A4r7c10u" (know [isUe, runs t3247] ++ on micoActivated [] [stops t3247] ++ ends)

def mmServiceArea4Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 5"
  members := [⟨amfStartsActiveTimer.watch⟩, ⟨amfStopsActiveTimer.watch⟩, ⟨mayActivateMicoInIdle.watch⟩, ⟨startsT3324InIdle.watch⟩, ⟨mayActivateMicoAtT3324.watch⟩, ⟨stopsT3324WhenConnected.watch⟩, ⟨micoStopsTimers.watch⟩, ⟨micoKeepsListedTimers.watch⟩]
  scenario := mmServiceArea4Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea5Scenario : List Event :=
  story 1000 "A5r0c0u" (know [isUe, micoAsActive, joinedMbsMulticast] ++ on mbsActivationTime [deactivatesMico] ++ ends)
  ++ story 1100 "A5r0c1u" (know [isUe, micoAsActive, broadcastSession] ++ on mbsActivationTime [deactivatesMico] ++ ends)
  ++ story 1200 "A5r1c0u" (know [isUe] ++ on micoDeactivated [starts5gmmProcedure] ++ ends)
  ++ story 1300 "A5r2c0u" (know [isUe] ++ on emergencyEstablishedAfterMico [disablesMico, forgetsStrictlyPeriodic] ++ ends)
  ++ story 1400 "A5r2c0n" (know [isNetwork] ++ on emergencyEstablishedAfterMico [disablesMico, forgetsStrictlyPeriodic] ++ ends)
  ++ story 1500 "A5r3c0u" (know [isUe, runs t3512] ++ on emergencyEstablishedAfterMico [stops t3512] ++ ends)
  ++ story 1600 "A5r4c0n" (know [isNetwork, runs strictTimer] ++ on emergencyEstablishedAfterMico [stops strictTimer] ++ ends)
  ++ story 1700 "A5r5c0u" (know [isUe, micoDisabledForEmergency, micoNotYetAccepted] ++ on usesMico [] [enablesMico] ++ ends)
  ++ story 1800 "A5r5c0n" (know [isNetwork, micoDisabledForEmergency, micoNotYetAccepted] ++ on usesMico [] [enablesMico] ++ ends)
  ++ story 1900 "A5r6c0u" (know [isUe, afterEmergencyServices] ++ on fillsRegistrationRequest [] [asksMicoMode] ++ ends)
  ++ story 2000 "A5r7c0n" (know [isNetwork, acceptsMico, strictlyPeriodicGiven] ++ on completesRegistration [starts strictTimer] ++ ends)

def mmServiceArea5Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 6"
  members := [⟨mayLeaveMicoForMbs.watch⟩, ⟨mayActAfterMico.watch⟩, ⟨emergencyDisablesMico.watch⟩, ⟨emergencyStopsT3512.watch⟩, ⟨emergencyStopsStrictTimer.watch⟩, ⟨micoStaysOffUntilAccepted.watch⟩, ⟨shouldWaitAfterEmergency.watch⟩, ⟨strictTimerAfterRegistration.watch⟩]
  scenario := mmServiceArea5Scenario
  together := Or.inr (by decide +kernel)

def mmServiceArea6Scenario : List Event :=
  story 1000 "A6r0c0n" (know [isNetwork, acceptsMico, strictlyPeriodicGiven] ++ on connectionChanges [] [stops strictTimer, resets strictTimer] ++ ends)
  ++ story 1100 "A6r1c0n" (know [isNetwork, connectionOn] ++ on (expires strictTimer) [starts strictTimer] ++ ends)
  ++ story 1200 "A6r1c1n" (know [isNetwork] ++ lack [connectionOn] ++ on (expires strictTimer) [starts implicitTimer] ++ ends)
  ++ story 1300 "A6r2c0u" (know [isUe, singleRegistration] ++ on completesS1Procedure [disablesMico] ++ ends)
  ++ story 1400 "A6r3c0u" (know [isUe, singleRegistration, fromS1, mobilityUpdate] ++ on fillsRegistrationRequest [asksMicoAgain] ++ ends)
  ++ story 1500 "A6r4c0u" (know [isUe] ++ on micoMoment [deactivatesMico] ++ ends)

def mmServiceArea6Subject : Subject where
  title := "5GMM: service area restrictions and MICO mode, part 7"
  members := [⟨strictTimerKept.watch⟩, ⟨strictTimerExpiry.watch⟩, ⟨s1DisablesMico.watch⟩, ⟨mayRenegotiateMico.watch⟩, ⟨mayLeaveMico.watch⟩]
  scenario := mmServiceArea6Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
