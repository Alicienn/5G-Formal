import FiveG.Nas.Registration.UpdateSessions
import FiveG.Nas.Story

/-! The subjects of: the PDU session statuses, the Uplink data status and the other elements of the REGISTRATION REQUEST of the update for particular cases (24.501 5.5.1.3.2) -/
namespace FiveG.Nas

def updSessions0Scenario : List Event :=
  story 1000 "updSe0r0c0" (know [isUe, forUpdate] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, nonAllowedArea] ++ on fillsInitialRest [givesUplinkStatus, marksPendingSessions] ++ ends)
  ++ story 1100 "updSe0r0c1" (know [isUe, forUpdate, nonAllowedArea, forEmergency] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksPendingSessions] ++ ends)
  ++ story 1200 "updSe0r0c2" (know [isUe, forUpdate, nonAllowedArea, highPriority] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksPendingSessions] ++ ends)
  ++ story 1300 "updSe0r0c3" (know [isUe, forUpdate, nonAllowedArea] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, inRegistrationArea, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksPendingSessions] ++ ends)
  ++ story 1400 "updSe0r1c0" (know [isUe, forUpdate, alwaysOnWithoutResources] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, nonAllowedArea] ++ on fillsInitialRest [givesUplinkStatus, marksAlwaysOnPending] ++ ends)
  ++ story 1500 "updSe0r1c1" (know [isUe, forUpdate, alwaysOnWithoutResources, nonAllowedArea, forEmergency] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksAlwaysOnPending] ++ ends)
  ++ story 1600 "updSe0r1c2" (know [isUe, forUpdate, alwaysOnWithoutResources, nonAllowedArea, highPriority] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksAlwaysOnPending] ++ ends)
  ++ story 1700 "updSe0r1c3" (know [isUe, forUpdate, alwaysOnWithoutResources, nonAllowedArea] ++ lack [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, inRegistrationArea, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [givesUplinkStatus, marksAlwaysOnPending] ++ ends)
  ++ story 1800 "updSe0r2c0" (know [isUe, forUpdate, outsideLadnArea, inRegistrationArea] ++ on fillsInitialRest [] [marksThisSession] ++ ends)
  ++ story 1900 "updSe0r2c1" (know [isUe, forUpdate, sessionSliceNotHere] ++ on fillsInitialRest [] [marksThisSession] ++ ends)
  ++ story 2000 "updSe0r2c2" (know [isUe, forUpdate, sessionOutsideNsAos] ++ on fillsInitialRest [] [marksThisSession] ++ ends)
  ++ story 2100 "updSe0r2c3" (know [isUe, forUpdate, sessionNotAlwaysOnIdle] ++ on fillsInitialRest [] [marksThisSession] ++ ends)
  ++ story 2200 "updSe0r3c0" (know [isUe, forUpdate, nonAllowedArea, inRegistrationArea] ++ lack [forEmergency, highPriority, fallbackNoSignalling, rrcFailureNoSignalling] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2300 "updSe0r3c1" (know [isUe, forUpdate, musimAsksRelease] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2400 "updSe0r3c2" (know [isUe, forUpdate, fallbackPending] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2500 "updSe0r3c3" (know [isUe, forUpdate, liftsPagingRestriction] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2600 "updSe0r3c4" (know [isUe, forUpdate, unavailabilityWithoutStart] ++ on fillsInitialRest [] [givesUplinkStatus, givesAllowedStatusIe] ++ ends)
  ++ story 2700 "updSe0r3c5" (know [isUe, forUpdate, musimAsksRelease, networkSupportsRelease] ++ on fillsInitialRest [] [givesAllowedStatusIe] ++ ends)
  ++ story 2800 "updSe0r4c0" (know [isUe, forUpdate, pagedForNon3gpp] ++ lack [unavailabilityWithoutStart, musimAsksRelease] ++ on fillsInitialRest [givesAllowedStatusIe] ++ ends)
  ++ story 2900 "updSe0r4c1" (know [isUe, forUpdate, withAllowedStatus, sessionsReturnable] ++ on fillsInitialRest [allowsReturnOver3gpp] ++ ends)
  ++ story 3000 "updSe0r4c2" (know [isUe, forUpdate, withAllowedStatus, nonAllowedArea] ++ on fillsInitialRest [handlesAsIn "5.3.5.2"] ++ ends)
  ++ story 3100 "updSe0r4c3" (know [isUe, forUpdate, withAllowedStatus, dataOffNotExempt] ++ on fillsInitialRest [marksNotTransferable] ++ ends)
  ++ story 3200 "updSe0r5c0" (know [isUe, forUpdate, withAllowedStatus] ++ lack [sessionsReturnable] ++ on fillsInitialRest [] [allowsSomeSession] ++ ends)

def updSessions0Subject : Subject where
  title := "Session statuses in the REGISTRATION REQUEST of the update, part 1"
  members := [⟨mayGiveUplinkStatus.watch⟩, ⟨marksAlwaysOn.watch⟩, ⟨uplinkStatusLeavesOut.watch⟩, ⟨noUplinkStatusHere.watch⟩, ⟨givesAllowedWhenPaged.watch⟩, ⟨allowsNoneOtherwise.watch⟩]
  scenario := updSessions0Scenario
  together := Or.inr (by decide +kernel)

def updSessions1Scenario : List Event :=
  story 1000 "updSe1r0c0" (know [isUe, forUpdate, fromIdleNow] ++ on fillsInitialRest [givesSessionStatus] ++ ends)
  ++ story 1100 "updSe1r0c1" (know [isUe, forUpdate, singleRegistration, afterS1Change] ++ on fillsInitialRest [givesMappedSessionStatus] ++ ends)
  ++ story 1200 "updSe1r0c2" (know [isUe, forUpdate, singleRegistration, fromS1Idle, toldN26] ++ on fillsInitialRest [includesTauRequest] ++ ends)
  ++ story 1300 "updSe1r1c0" (know [isUe, forUpdate, singleRegistration, fromS1Idle, toldNoN26] ++ on fillsInitialRest [includesTauRequest] ++ ends)
  ++ story 1400 "updSe1r1c1" (know [isUe, forUpdate, singleRegistration, afterS1Change, bearersDeactivatedLocally] ++ on fillsInitialRest [givesBearerStatus] ++ ends)
  ++ story 1500 "updSe1r2c0" (know [isUe, forUpdate, musimAsksRelease, networkSupportsRelease] ++ on fillsInitialRest [asksConnectionRelease, saysNoFollowOn] ++ ends)
  ++ story 1600 "updSe1r3c0" (know [isUe, forUpdate, musimAsksRelease, networkSupportsRelease, networkSupportsRestriction] ++ lack [liftsPagingRestriction] ++ on fillsInitialRest [asksConnectionRelease, saysNoFollowOn, givesPagingRestrictionIe] ++ ends)
  ++ story 1700 "updSe1r3c1" (know [isUe, forUpdate, liftsPagingRestriction, gmmIdle, networkSupportsRelease] ++ on fillsInitialRest [asksConnectionRelease] [givesPagingRestrictionIe] ++ ends)
  ++ story 1800 "updSe1r4c0" (know [isUe, forUpdate, liftsPagingRestriction] ++ on fillsInitialRest [] [givesPagingRestrictionIe] ++ ends)
  ++ story 1900 "updSe1r5c0" (know [isUe, forUpdate, fallbackNoSignalling] ++ lack [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2000 "updSe1r5c1" (know [isUe, forUpdate, fallbackNoSignalling, nonAllowedArea, fallbackEmergencyWasActive] ++ lack [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2100 "updSe1r5c2" (know [isUe, forUpdate, fallbackNoSignalling, nonAllowedArea, highPriority] ++ lack [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2200 "updSe1r5c3" (know [isUe, forUpdate, fallbackNoSignalling, joinedMbsInactive] ++ lack [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions, marksMbsSessions] ++ ends)
  ++ story 2300 "updSe1r5c4" (know [isUe, forUpdate, rrcFailureNoSignalling] ++ lack [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2400 "updSe1r5c5" (know [isUe, forUpdate, rrcFailureNoSignalling, nonAllowedArea, fallbackEmergencyWasActive] ++ lack [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2500 "updSe1r5c6" (know [isUe, forUpdate, rrcFailureNoSignalling, nonAllowedArea, highPriority] ++ lack [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions] ++ ends)
  ++ story 2600 "updSe1r5c7" (know [isUe, forUpdate, rrcFailureNoSignalling, joinedMbsInactive] ++ lack [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction] ++ on fillsInitialRest [givesUplinkStatus, marksFallbackSessions, marksMbsSessions] ++ ends)
  ++ story 2700 "updSe1r6c0" (know [isUe, forUpdate, fallbackNoSignalling, nonAllowedArea] ++ lack [fallbackEmergencyWasActive, highPriority] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2800 "updSe1r6c1" (know [isUe, forUpdate, rrcFailureNoSignalling, nonAllowedArea] ++ lack [fallbackEmergencyWasActive, highPriority] ++ on fillsInitialRest [] [givesUplinkStatus] ++ ends)
  ++ story 2900 "updSe1r7c0" (know [isUe, forUpdate, unavailabilityToGive, unavailabilitySupported] ++ on fillsInitialRest [givesUnavailabilityInfo] ++ ends)
  ++ story 3000 "updSe1r7c1" (know [isUe, forUpdate, unavailabilityWithoutStart] ++ on fillsInitialRest [saysNoFollowOn] ++ ends)
  ++ story 3100 "updSe1r7c2" (know [isUe, forUpdate, unavailabilityToGive, discontinuousCoverageGap, unavailabilitySupported] ++ on fillsInitialRest [givesUnavailabilityInfo, saysCoverageGap] ++ ends)

def updSessions1Subject : Subject where
  title := "Session statuses in the REGISTRATION REQUEST of the update, part 2"
  members := [⟨mayGiveSessionStatus.watch⟩, ⟨s1ChangeItems.watch⟩, ⟨releaseAskedInRequest.watch⟩, ⟨mayAskReleaseOrRestriction.watch⟩, ⟨noRestrictionToLift.watch⟩, ⟨fallbackUplinkStatus.watch⟩, ⟨noFallbackStatusHere.watch⟩, ⟨reportsUnavailability.watch⟩]
  scenario := updSessions1Scenario
  together := Or.inr (by decide +kernel)

def updSessions2Scenario : List Event :=
  story 1000 "updSe2r0c0" (know [isUe, forUpdate, pathSwitchNeeded] ++ on fillsInitialRest [sendsOverNewNon3gpp, marksSwitchedSessions] ++ ends)
  ++ story 1100 "updSe2r0c1" (know [isUe, forUpdate, pathSwitchNeeded, keepsOldNon3gpp] ++ on fillsInitialRest [givesPathSwitchInfo] ++ ends)
  ++ story 1200 "updSe2r1c0" (know [isUe] ++ on radioChangesConnected [releasesToIdle] ++ ends)
  ++ story 1300 "updSe2r2c0" (know [isUe, releasedForRadioChange] ++ on radioChangesConnected [startsUpdate, setsRcuBit] ++ ends)

def updSessions2Subject : Subject where
  title := "Session statuses in the REGISTRATION REQUEST of the update, part 3"
  members := [⟨switchesNon3gppPath.watch⟩, ⟨mayReleaseForRadioChange.watch⟩, ⟨updatesAfterRadioRelease.watch⟩]
  scenario := updSessions2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
