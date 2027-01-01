import FiveG.Nas.General.SliceSessions
import FiveG.Nas.Story

/-! The subjects of session management in network slices (24.501 4.6.3) -/
namespace FiveG.Nas

def genSliceSessions0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isUe, noAdequateSession] ++ on ueNeedsSession [asksSessionInSlice] ++ ends)
  ++ story 1100 "Sli0r1c0" (know [isUe, noAdequateSession] ++ on ueNeedsSession [sessionSliceFromAllowed] ++ ends)
  ++ story 1200 "Sli0r1c1" (know [isUe, noAdequateSession, sessionMappedKnown] ++ on ueNeedsSession [sessionWithMapped] ++ ends)
  ++ story 1300 "Sli0r1c2" (know [isUe] ++ on ueNeedsSession [choosesSessionByUrsp] ++ ends)
  ++ story 1400 "Sli0r2c0" (know [isUe, bothReplacementSupport] ++ on ueAsksReplacedSession [givesBothSlices] ++ ends)
  ++ story 1500 "Sli0r2c1" (know [isUe, vplmnMapping] ++ on ueAsksReplacedSession [givesBothSlices] ++ ends)
  ++ story 1600 "Sli0r2c2" (know [isUe, hplmnMapping] ++ on ueAsksReplacedSession [givesBothSlices] ++ ends)
  ++ story 1700 "Sli0r3c0" (know [isUe, backOffOnReplaced] ++ on ueAsksReplacedSession [] [stopsReplacedBackOff] ++ ends)
  ++ story 1800 "Sli0r4c0" (know [isNetwork, bothReplacementSupport] ++ on nwGetsReplacedSession [updatesForReplacement] ++ ends)
  ++ story 1900 "Sli0r5c0" (know [isNetwork, vplmnMapping] ++ on nwGetsReplacedSession [forwardsBothSlices] ++ ends)
  ++ story 2000 "Sli0r5c1" (know [isNetwork, hplmnMapping] ++ on nwGetsReplacedSession [forwardsBothSlices] ++ ends)
  ++ story 2100 "Sli0r6c0" (know [isNetwork] ++ on smfGetsBothSlices [proceedsWithAlt] ++ ends)
  ++ story 2200 "Sli0r6c1" (know [isNetwork, sessionAccepted] ++ on smfGetsBothSlices [acceptWithAlt] ++ ends)
  ++ story 2300 "Sli0r7c0" (know [isNetwork, smfRetains] ++ on smfGetsSliceChange [modifiesWithSlice] ++ ends)
  ++ story 2400 "Sli0r7c1" (know [isNetwork, smfReactivates, sscMode3] ++ on smfGetsSliceChange [modifiesForReactivation] ++ ends)
  ++ story 2500 "Sli0r7c2" (know [isNetwork, smfReactivates] ++ lack [sscMode3] ++ on smfGetsSliceChange [releasesForReactivation] ++ ends)

def genSliceSessions0Subject : Subject where
  title := "Session management in network slices, part 1"
  members := [⟨mayAskSessionInSlice.watch⟩, ⟨sessionSliceContents.watch⟩, ⟨givesBothSlicesForReplaced.watch⟩, ⟨keepsReplacedBackOff.watch⟩, ⟨replacesAtEstablishment.watch⟩, ⟨forwardsBoth.watch⟩, ⟨smfUsesAlt.watch⟩, ⟨smfAppliesSliceChange.watch⟩]
  scenario := genSliceSessions0Scenario
  together := Or.inr (by decide +kernel)

def genSliceSessions1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isUe] ++ on ueReestablishesAfterChange [givesSlicesOfChange] ++ ends)
  ++ story 1100 "Sli1r1c0" (know [isUe, backOffOnReplacedRuns] ++ on ueGetsReplacedBack [stopsReplacedBackOff] ++ ends)
  ++ story 1200 "Sli1r2c0" (know [isNetwork] ++ lack [emergencyOrPrioritySession, onboardingSession] ++ on smfAdmitsSession [performsSmNsac] ++ ends)
  ++ story 1300 "Sli1r2c1" (know [isNetwork, sliceSessionsFull] ++ lack [transferToGpp, emergencyOrPrioritySession, onboardingSession] ++ on smfAdmitsSession [rejectsByCongestion] ++ ends)
  ++ story 1400 "Sli1r2c2" (know [isNetwork, sliceSessionsFull, transferToGpp] ++ lack [emergencyOrPrioritySession, onboardingSession] ++ on smfAdmitsSession [rejectsUserPlane] ++ ends)
  ++ story 1500 "Sli1r3c0" (know [isNetwork, emergencyOrPrioritySession] ++ on smfAdmitsSession [skipsSmNsac] ++ ends)
  ++ story 1600 "Sli1r4c0" (know [isNetwork, onboardingSession] ++ on smfAdmitsSession [] [performsSmNsac] ++ ends)
  ++ story 1700 "Sli1r4c1" (know [isNetwork, onboardingSession] ++ on smfAdmitsSession [] [rejectsByCongestion] ++ ends)
  ++ story 1800 "Sli1r5c0" (know [isNetwork] ++ on nwAdmitsPdn [countsInEps] ++ ends)
  ++ story 1900 "Sli1r5c1" (know [isNetwork, maxUesOrSessions] ++ on nwAdmitsPdn [rejectsPdn26] ++ ends)
  ++ story 2000 "Sli1r6c0" (know [isNetwork] ++ on smfMeetsRateLimit [rejectsByCongestion] ++ ends)
  ++ story 2100 "Sli1r7c0" (know [isUe, timeSaysAvailable] ++ lack [timeSaysUnavailable] ++ on ueTimeValidityForSessions [establishesTimedSession] ++ ends)

def genSliceSessions1Subject : Subject where
  title := "Session management in network slices, part 2"
  members := [⟨reestablishesWithSlices.watch⟩, ⟨stopsBackOffWhenBack.watch⟩, ⟨smNsac.watch⟩, ⟨maySkipSmNsac.watch⟩, ⟨noSmNsacOnboarding.watch⟩, ⟨epsCounting.watch⟩, ⟨mayRejectForRate.watch⟩, ⟨mayEstablishWhenTimed.watch⟩]
  scenario := genSliceSessions1Scenario
  together := Or.inr (by decide +kernel)

def genSliceSessions2Scenario : List Event :=
  story 1000 "Sli2r0c0" (know [isUe, timeSaysUnavailable, ueConnectedOrInactive] ++ on ueTimeValidityForSessions [releasesTimedSessions] ++ ends)
  ++ story 1100 "Sli2r0c1" (know [isUe, timeSaysUnavailable] ++ lack [ueConnectedOrInactive] ++ on ueTimeValidityForSessions [releasesTimedLocally] ++ ends)
  ++ story 1200 "Sli2r1c0" (know [isNetwork] ++ on nwTimedSliceGone [asksSmfTimedRelease] ++ ends)
  ++ story 1300 "Sli2r2c0" (know [isUe, taiAllowsSlice] ++ on ueUsesPartialSlice [establishesTimedSession] ++ ends)
  ++ story 1400 "Sli2r2c1" (know [isUe, taiAllowsSlice, hasSessionOfSlice] ++ on ueUsesPartialSlice [asksSliceUserPlane] ++ ends)
  ++ story 1500 "Sli2r2c2" (know [isUe, taiAllowsSlice, hasSessionOfSlice] ++ on ueUsesPartialSlice [sendsSliceCiotData] ++ ends)
  ++ story 1600 "Sli2r3c0" (know [isUe, hasSessionOfSlice] ++ lack [taiAllowsSlice] ++ on ueUsesPartialSlice [keepsSmContexts] ++ ends)
  ++ story 1700 "Sli2r4c0" (know [isUe] ++ lack [taiAllowsSlice] ++ on ueUsesPartialSlice [] [establishesTimedSession] ++ ends)
  ++ story 1800 "Sli2r4c1" (know [isUe, hasSessionOfSlice] ++ lack [taiAllowsSlice] ++ on ueUsesPartialSlice [] [asksSliceUserPlane] ++ ends)
  ++ story 1900 "Sli2r4c2" (know [isUe, hasSessionOfSlice] ++ lack [taiAllowsSlice] ++ on ueUsesPartialSlice [] [sendsSliceCiotData] ++ ends)
  ++ story 2000 "Sli2r4c3" (know [isUe, hasSessionOfSlice] ++ lack [taiAllowsSlice] ++ on ueUsesPartialSlice [] [starts5gsmOther] ++ ends)
  ++ story 2100 "Sli2r5c0" (know [isNetwork, smfSeesTaiForbids] ++ on smfUsesPartialSlice [keepsSmContexts] ++ ends)
  ++ story 2200 "Sli2r5c1" (know [isNetwork, smfSeesTaiAllows, alwaysOnNoUserPlane] ++ lack [smfSeesTaiForbids] ++ on smfUsesPartialSlice [smfSetsUpUserPlane] ++ ends)
  ++ story 2300 "Sli2r6c0" (know [isNetwork, smfSeesTaiForbids] ++ on smfUsesPartialSlice [] [smfSendsCiotData] ++ ends)
  ++ story 2400 "Sli2r7c0" (know [isNetwork, smfSeesTaiAllows] ++ lack [smfSeesTaiForbids] ++ on smfUsesPartialSlice [smfSendsCiotData] ++ ends)
  ++ story 2500 "Sli2r7c1" (know [isNetwork, smfSeesTaiForbids] ++ on smfUsesPartialSlice [smfReleasesSession] ++ ends)
  ++ story 2600 "Sli2r7c2" (know [isNetwork] ++ lack [smfSeesTaiAllows, smfSeesTaiForbids] ++ on smfUsesPartialSlice [smfSetsUpUserPlane] ++ ends)
  ++ story 2700 "Sli2r7c3" (know [isNetwork] ++ lack [smfSeesTaiAllows, smfSeesTaiForbids] ++ on smfUsesPartialSlice [smfSendsCiotData] ++ ends)

def genSliceSessions2Subject : Subject where
  title := "Session management in network slices, part 3"
  members := [⟨releasesWhenTimedOut.watch⟩, ⟨amfReleasesTimed.watch⟩, ⟨mayUsePartialSlice.watch⟩, ⟨holdsPartialSlice.watch⟩, ⟨quietOutsidePartial.watch⟩, ⟨smfPartialSlice.watch⟩, ⟨smfQuietOutsidePartial.watch⟩, ⟨smfMayUsePartial.watch⟩]
  scenario := genSliceSessions2Scenario
  together := Or.inr (by decide +kernel)

def genSliceSessions3Scenario : List Event :=
  story 1000 "Sli3r0c0" (know [isUe] ++ on ueOutsideAosSessions [] [establishesTimedSession] ++ ends)
  ++ story 1100 "Sli3r0c1" (know [isUe, hasSessionOfSlice] ++ on ueOutsideAosSessions [] [asksSliceUserPlane] ++ ends)
  ++ story 1200 "Sli3r0c2" (know [isUe, hasSessionOfSlice] ++ on ueOutsideAosSessions [] [sendsSliceCiotData] ++ ends)
  ++ story 1300 "Sli3r0c3" (know [isUe, hasSessionOfSlice] ++ on ueOutsideAosSessions [] [starts5gsmOutsideAos] ++ ends)
  ++ story 1400 "Sli3r1c0" (know [isNetwork, smfSeesOutsideAos] ++ on smfAosSessions [] [smfSetsUpUserPlane] ++ ends)
  ++ story 1500 "Sli3r1c1" (know [isNetwork, smfSeesOutsideAos] ++ on smfAosSessions [] [smfSendsCiotData] ++ ends)
  ++ story 1600 "Sli3r2c0" (know [isNetwork, smfSeesInsideAos, alwaysOnNoUserPlane] ++ lack [smfSeesOutsideAos] ++ on smfAosSessions [smfSetsUpUserPlane] ++ ends)
  ++ story 1700 "Sli3r3c0" (know [isNetwork] ++ lack [smfSeesInsideAos, smfSeesOutsideAos] ++ on smfAosSessions [smfSetsUpUserPlane] ++ ends)
  ++ story 1800 "Sli3r3c1" (know [isNetwork] ++ lack [smfSeesInsideAos, smfSeesOutsideAos] ++ on smfAosSessions [smfSendsCiotData] ++ ends)

def genSliceSessions3Subject : Subject where
  title := "Session management in network slices, part 4"
  members := [⟨ueQuietOutsideAos.watch⟩, ⟨smfQuietOutsideAos.watch⟩, ⟨smfInsideAos.watch⟩, ⟨smfMayUseAos.watch⟩]
  scenario := genSliceSessions3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
