import FiveG.Nas.Mobility.Assistance
import FiveG.Nas.Story

/-! The subjects of wUS assistance, PEIPS assistance, unavailability period and LP-WUS (24.501 5.3.24, 5.3.25, 5.3.26, 5.3.27). -/
namespace FiveG.Nas

def mmAssistance0Scenario : List Event :=
  story 1000 "W0r0c0u" (know [isUe, supportsWus] ++ on fillsRegistrationRequest [indicatesWusCapability] ++ ends)
  ++ story 1100 "W0r1c0u" (know [isUe, supportsWus] ++ lack [emergencyRegistrationCase] ++ on fillsRegistrationRequest [putsWusProbability] ++ ends)
  ++ story 1200 "W0r2c0u" (know [isUe, emergencyRegistrationCase] ++ on fillsRegistrationRequest [] [putsWusProbability] ++ ends)
  ++ story 1300 "W0r3c0u" (know [isUe] ++ lack [hasEmergencySession] ++ on fillsRegistrationRequest [mayNegotiateWus] ++ ends)
  ++ story 1400 "W0r3c0n" (know [isNetwork] ++ lack [hasEmergencySession] ++ on fillsRegistrationRequest [mayNegotiateWus] ++ ends)
  ++ story 1500 "W0r4c0u" (know [isUe, supportsWus, missedWusForEmergency] ++ on emergencyReleased3gpp [updateForWus] ++ ends)
  ++ story 1600 "W0r4c1u" (know [isUe, supportsPeips, missedPeipsForEmergency] ++ on emergencyReleased3gpp [updateForPeips] ++ ends)
  ++ story 1700 "W0r5c0n" (know [isNetwork, acceptsWus] ++ on fillsMessage [putsNegotiatedWus, storesNegotiatedWus] ++ ends)
  ++ story 1800 "W0r6c0u" (know [isUe] ++ lack [gotNegotiatedWus] ++ on wusMoment [] [usesWus] ++ ends)
  ++ story 1900 "W0r6c0n" (know [isNetwork] ++ lack [gotNegotiatedWus] ++ on wusMoment [] [usesWus] ++ ends)
  ++ story 2000 "W0r6c1u" (know [isUe, emergencySinceNegotiation] ++ on wusMoment [] [usesWus] ++ ends)
  ++ story 2100 "W0r6c1n" (know [isNetwork, emergencySinceNegotiation] ++ on wusMoment [] [usesWus] ++ ends)
  ++ story 2200 "W0r7c0u" (know [isUe] ++ lack [gotNegotiatedWus] ++ on wusMoment [deletes wusList] ++ ends)

def mmAssistance0Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 1"
  members := [⟨indicatesWusSupport.watch⟩, ⟨mayGiveWusProbability.watch⟩, ⟨noWusProbabilityInEmergency.watch⟩, ⟨mayNegotiateWusProbability.watch⟩, ⟨asksAssistanceAfterEmergency.watch⟩, ⟨givesNegotiatedWus.watch⟩, ⟨wusOnlyWhenNegotiated.watch⟩, ⟨dropsWusWithoutNegotiation.watch⟩]
  scenario := mmAssistance0Scenario
  together := Or.inr (by decide +kernel)

def mmAssistance1Scenario : List Event :=
  story 1000 "W1r0c0n" (know [isNetwork, refusesWus] ++ on fillsMessage [deletes negotiatedProbability] ++ ends)
  ++ story 1100 "W1r1c0u" (know [isUe, supportsPeips, inInitialOrMobility] ++ on fillsRegistrationRequest [indicatesPeips] ++ ends)
  ++ story 1200 "W1r2c0u" (know [isUe, supportsPeips, notEmergencyNow] ++ on fillsRegistrationRequest [putsPeipsProbability] ++ ends)
  ++ story 1300 "W1r3c0n" (know [isNetwork, networkAcceptsPeips] ++ on fillsMessage [putsPeipsInfo, storesPeips] ++ ends)
  ++ story 1400 "W1r4c0u" (know [isUe] ++ on getsPeips [passesPeipsDown] ++ ends)
  ++ story 1500 "W1r5c0u" (know [isUe] ++ lack [gotNegotiatedPeips] ++ on wusMoment [] [usesPeips] ++ ends)
  ++ story 1600 "W1r5c0n" (know [isNetwork] ++ lack [gotNegotiatedPeips] ++ on wusMoment [] [usesPeips] ++ ends)
  ++ story 1700 "W1r5c1u" (know [isUe, emergencySincePeips] ++ on wusMoment [] [usesPeips] ++ ends)
  ++ story 1800 "W1r5c1n" (know [isNetwork, emergencySincePeips] ++ on wusMoment [] [usesPeips] ++ ends)
  ++ story 1900 "W1r6c0u" (know [isUe] ++ lack [gotNegotiatedPeips] ++ on wusMoment [deletes peipsInfo] ++ ends)
  ++ story 2000 "W1r7c0n" (know [isNetwork, refusesPeips] ++ on fillsMessage [deletes peipsContext] ++ ends)

def mmAssistance1Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 2"
  members := [⟨networkDropsWus.watch⟩, ⟨indicatesPeipsSupport.watch⟩, ⟨mayGivePeipsProbability.watch⟩, ⟨givesPeips.watch⟩, ⟨passesPeipsToLowerLayers.watch⟩, ⟨peipsOnlyWhenNegotiated.watch⟩, ⟨dropsPeipsWithoutNegotiation.watch⟩, ⟨networkDropsPeips.watch⟩]
  scenario := mmAssistance1Scenario
  together := Or.inr (by decide +kernel)

def mmAssistance2Scenario : List Event :=
  story 1000 "W2r0c0n" (know [isNetwork, peipsGivenLast] ++ on assistanceMoment [updatesPeips] ++ ends)
  ++ story 1100 "W2r0c1n" (know [isNetwork, lpWuspsGivenLast] ++ on assistanceMoment [updatesLpWusps] ++ ends)
  ++ story 1200 "W2r1c0u" (know [isUe] ++ on unavailabilityAhead [storesContexts] ++ ends)
  ++ story 1300 "W2r2c0n" (know [isNetwork, satelliteRegistration] ++ on fillsMessage [givesUnavailabilityPeriod] ++ ends)
  ++ story 1400 "W2r3c0n" (know [isNetwork, unavailabilityGiven] ++ on unavailabilityMoment [considersUnreachable] ++ ends)
  ++ story 1500 "W2r3c1n" (know [isNetwork, unavailabilityGiven, noStartGiven] ++ on unavailabilityMoment [startAtReceipt] ++ ends)
  ++ story 1600 "W2r4c0n" (know [isNetwork, unavailabilityGiven] ++ on unavailabilityMoment [shouldTimeReachability] ++ ends)
  ++ story 1700 "W2r5c0n" (know [isNetwork, gaveUnavailabilityInRegistration] ++ on completesRegistration [releasesAfterUnavailability] ++ ends)
  ++ story 1800 "W2r6c0u" (know [isUe] ++ on coverageLossAhead [reportsOutOfCoverage] ++ ends)
  ++ story 1900 "W2r7c0u" (know [isUe, offsetStored] ++ on backInCoverage [startsOffsetTimer, enters attemptingUpdate] ++ ends)

def mmAssistance2Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 3"
  members := [⟨mayUpdatePeips.watch⟩, ⟨mayStoreContextsForUnavailability.watch⟩, ⟨mayGiveSatellitePeriod.watch⟩, ⟨unreachableDuringPeriod.watch⟩, ⟨shouldTimeForUnavailability.watch⟩, ⟨amfReleasesAfterUnavailability.watch⟩, ⟨reportsCoverageLoss.watch⟩, ⟨waitsBackInCoverage.watch⟩]
  scenario := mmAssistance2Scenario
  together := Or.inr (by decide +kernel)

def mmAssistance3Scenario : List Event :=
  story 1000 "W3r0c0u" (know [isUe, runs offsetTimer] ++ lack [offsetBreaker] ++ on nasSignallingToSend [] [initiatesNasSignalling2] ++ ends)
  ++ story 1100 "W3r1c0u" (know [isUe, runs offsetTimer, offsetBreaker] ++ on nasSignallingToSend [stops offsetTimer, initiatesNasSignalling2] ++ ends)
  ++ story 1200 "W3r2c0u" (know [isUe, euprAsked] ++ on (expires offsetTimer) [mobilityUpdateAs] ++ ends)
  ++ story 1300 "W3r3c0u" (know [isUe] ++ lack [euprNotNeeded] ++ on periodEnded [mobilityUpdateAs] ++ ends)
  ++ story 1400 "W3r3c1u" (know [isUe, euprNotNeeded] ++ on periodEnded [choosesRegisteredSubstate] ++ ends)
  ++ story 1500 "W3r4c0u" (know [isUe] ++ on unavailabilityActivated [stopsTimersForUnavailability, resets registrationCounter, resets serviceCounter] ++ ends)
  ++ story 1600 "W3r5c0u" (know [isUe] ++ lack [startGiven] ++ on unavailabilityRegistered [enters noCellAvailable] ++ ends)
  ++ story 1700 "W3r5c1u" (know [isUe, startGiven, periodActive] ++ on unavailabilityRegistered [enters noCellAvailable] ++ ends)
  ++ story 1800 "W3r6c0u" (know [isUe] ++ lack [startGiven] ++ on unavailabilityRegistered [deactivatesAsLayer] ++ ends)
  ++ story 1900 "W3r6c1u" (know [isUe, startGiven, periodActive] ++ on unavailabilityRegistered [deactivatesAsLayer] ++ ends)
  ++ story 2000 "W3r7c0u" (know [isUe] ++ on deregistersInUnavailability [localDeregistrationNoCell] ++ ends)

def mmAssistance3Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 4"
  members := [⟨noSignallingDuringOffset.watch⟩, ⟨offsetBrokenBy.watch⟩, ⟨offsetExpiry.watch⟩, ⟨endOfPeriodRegistration.watch⟩, ⟨unavailabilityStopsTimers.watch⟩, ⟨noCellAfterUnavailableRegistration.watch⟩, ⟨mayDeactivateAsInPeriod.watch⟩, ⟨mayDeregisterLocallyInPeriod.watch⟩]
  scenario := mmAssistance3Scenario
  together := Or.inr (by decide +kernel)

def mmAssistance4Scenario : List Event :=
  story 1000 "W4r0c0u" (know [isUe] ++ on unavailabilityDeregistered [enters deregisteredNoCell, deactivatesAsLayer] ++ ends)
  ++ story 1100 "W4r1c0u" (know [isUe] ++ on unavailabilityEnds [activatesAs, registersAs55122] ++ ends)
  ++ story 1200 "W4r2c0u" (know [isUe, supportsLpWusps, inInitialOrMobility] ++ on fillsRegistrationRequest [indicatesLpWusps] ++ ends)
  ++ story 1300 "W4r3c0n" (know [isNetwork, networkAcceptsLpWusps] ++ on fillsMessage [putsLpWusps, storesLpWusps] ++ ends)
  ++ story 1400 "W4r4c0u" (know [isUe] ++ on getsLpWusps [passesLpWuspsDown] ++ ends)
  ++ story 1500 "W4r5c0u" (know [isUe] ++ lack [gotNegotiatedLpWusps] ++ on wusMoment [] [usesLpWusps] ++ ends)
  ++ story 1600 "W4r6c0u" (know [isUe] ++ lack [gotNegotiatedLpWusps] ++ on wusMoment [deletes lpWuspsInfo] ++ ends)
  ++ story 1700 "W4r7c0n" (know [isNetwork, refusesLpWusps] ++ on fillsMessage [deletes lpWuspsContext] ++ ends)

def mmAssistance4Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 5"
  members := [⟨noCellAfterUnavailableDeregistration.watch⟩, ⟨registersAfterUnavailability.watch⟩, ⟨indicatesLpWuspsSupport.watch⟩, ⟨givesLpWusps.watch⟩, ⟨passesLpWuspsToLowerLayers.watch⟩, ⟨lpWuspsOnlyWhenNegotiated.watch⟩, ⟨dropsLpWuspsWithoutNegotiation.watch⟩, ⟨networkDropsLpWusps.watch⟩]
  scenario := mmAssistance4Scenario
  together := Or.inr (by decide +kernel)

def mmAssistance5Scenario : List Event :=
  story 1000 "W5r0c0u" (know [isUe] ++ on capabilityMoment [supportsPeipsCapability] ++ ends)
  ++ story 1100 "W5r0c0n" (know [isNetwork] ++ on capabilityMoment [supportsPeipsCapability] ++ ends)
  ++ story 1200 "W5r1c0u" (know [isUe] ++ on capabilityMoment [hasLpWus] ++ ends)
  ++ story 1300 "W5r1c0n" (know [isNetwork] ++ on capabilityMoment [hasLpWus] ++ ends)
  ++ story 1400 "W5r1c1u" (know [isUe, lpWusSupported] ++ on capabilityMoment [hasLpWusDisabling, supportsLpWuspsCapability] ++ ends)
  ++ story 1500 "W5r1c1n" (know [isNetwork, lpWusSupported] ++ on capabilityMoment [hasLpWusDisabling, supportsLpWuspsCapability] ++ ends)

def mmAssistance5Subject : Subject where
  title := "5GMM: paging assistance and unavailability period, part 6"
  members := [⟨maySupportPeips.watch⟩, ⟨maySupportLpWus.watch⟩]
  scenario := mmAssistance5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
