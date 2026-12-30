import FiveG.Nas.General.SlicingAmf
import FiveG.Nas.Story

/-! The subjects of how the AMF handles requested S-NSSAIs, NSSAA and network slice admission control (24.501 4.6.1, 4.6.2.1, 4.6.2.4, 4.6.2.5) -/
namespace FiveG.Nas

def genSlicingAmf0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isNetwork, requestPermitted] ++ on nwGetsRequested [givesAllowedAs461] ++ ends)
  ++ story 1100 "Sli0r1c0" (know [isNetwork, allowsSubscribed] ++ on nwGetsRequested [addsSubscribedToAllowed] ++ ends)
  ++ story 1200 "Sli0r2c0" (know [isNetwork, allRequestedRejected, noDefaultAllowed] ++ lack [forOnboarding, emergencyUe] ++ on nwGetsRequested [rejectsForNoSlices] ++ ends)
  ++ story 1300 "Sli0r3c0" (know [isNetwork, mappedRequired, requestedMappedMissing] ++ on nwGetsRequested [setsRequestedMappedLocally] ++ ends)
  ++ story 1400 "Sli0r4c0" (know [isNetwork, pendingSameAccess] ++ on nwGetsRequested [countsPendingAsRequested] ++ ends)
  ++ story 1500 "Sli0r5c0" (know [isNetwork, nbN1MobilityAccept] ++ lack [allowedChanged] ++ on nwSignalsSlices [] [givesAllowedNssai] ++ ends)
  ++ story 1600 "Sli0r6c0" (know [isNetwork, changesAllowed] ++ on nwChangesSlices [changesByRegistration] ++ ends)
  ++ story 1700 "Sli0r6c1" (know [isNetwork, changesAllowed] ++ on nwChangesSlices [changesByCommand] ++ ends)
  ++ story 1800 "Sli0r6c2" (know [isNetwork, changesConfiguredOrRejected] ++ on nwChangesSlices [changesByRegistration] ++ ends)
  ++ story 1900 "Sli0r6c3" (know [isNetwork, changesConfiguredOrRejected] ++ on nwChangesSlices [changesByCommand] ++ ends)
  ++ story 2000 "Sli0r6c4" (know [isNetwork, changesDefault] ++ on nwChangesSlices [changesByParameters] ++ ends)
  ++ story 2100 "Sli0r6c5" (know [isNetwork, changesPending] ++ on nwChangesSlices [changesByRegistration] ++ ends)
  ++ story 2200 "Sli0r6c6" (know [isNetwork, changesAllowed] ++ on nwChangesSlices [triggersRegistrationForAllowed] ++ ends)
  ++ story 2300 "Sli0r7c0" (know [isNetwork, subjectToNssaa, primaryDone] ++ on nwHandlesSlice [startsNssaa] ++ ends)

def genSlicingAmf0Subject : Subject where
  title := "How the AMF handles requested S-NSSAIs, NSSAA and network slice admission control, part 1"
  members := [⟨allowsPermittedRequest.watch⟩, ⟨mayAddSubscribed.watch⟩, ⟨mayRejectWithoutSlices.watch⟩, ⟨setsRequestedMapped.watch⟩, ⟨pendingCountsAsRequested.watch⟩, ⟨noAllowedForQuietNbN1.watch⟩, ⟨mayChangeSlicesOfUe.watch⟩, ⟨performsNssaa.watch⟩]
  scenario := genSlicingAmf0Scenario
  together := Or.inr (by decide +kernel)

def genSlicingAmf1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isNetwork] ++ lack [primaryDone] ++ on nwHandlesSlice [] [startsNssaa] ++ ends)
  ++ story 1100 "Sli1r1c0" (know [isNetwork, nssaaToDo] ++ on nwHandlesSlice [putsInPending] ++ ends)
  ++ story 1200 "Sli1r1c1" (know [isNetwork, nssaaWon] ++ on nwHandlesSlice [putsInAllowedOrPartial] ++ ends)
  ++ story 1300 "Sli1r1c2" (know [isNetwork, nssaaLost] ++ on nwHandlesSlice [putsInNssaaRejected] ++ ends)
  ++ story 1400 "Sli1r1c3" (know [isNetwork, allowedNoNssaa] ++ on nwHandlesSlice [putsInAllowedOfAccept] ++ ends)
  ++ story 1500 "Sli1r1c4" (know [isNetwork, allowedInSomeTasNoNssaa] ++ on nwHandlesSlice [putsInPartialOfAccept] ++ ends)
  ++ story 1600 "Sli1r2c0" (know [isNetwork, eacActive] ++ lack [forOnboarding, nsacWaived] ++ on nwHandlesSlice [nsacBefore] ++ ends)
  ++ story 1700 "Sli1r2c1" (know [isNetwork, eacInactive] ++ lack [forOnboarding, nsacWaived] ++ on nwHandlesSlice [nsacAfter] ++ ends)
  ++ story 1800 "Sli1r3c0" (know [isNetwork, emergencySlice] ++ on nwHandlesSlice [skipsNsac] ++ ends)
  ++ story 1900 "Sli1r3c1" (know [isNetwork, priorityUe] ++ on nwHandlesSlice [skipsNsac] ++ ends)
  ++ story 2000 "Sli1r4c0" (know [isNetwork, forOnboarding] ++ on nwHandlesSlice [] [nsacBefore] ++ ends)
  ++ story 2100 "Sli1r4c1" (know [isNetwork, forOnboarding] ++ on nwHandlesSlice [] [nsacAfter] ++ ends)
  ++ story 2200 "Sli1r5c0" (know [isNetwork] ++ on nwCompletesNssaa [updatesListsByCommand] ++ ends)
  ++ story 2300 "Sli1r6c0" (know [isNetwork, nssaaWon] ++ on nwCompletesNssaa [sendsAllowedOverItsAccess] ++ ends)
  ++ story 2400 "Sli1r7c0" (know [isNetwork, partialChanged] ++ on nwCompletesNssaa [] [sendsPartialOverNon3gpp] ++ ends)

def genSlicingAmf1Subject : Subject where
  title := "How the AMF handles requested S-NSSAIs, NSSAA and network slice admission control, part 2"
  members := [⟨noNssaaBeforePrimary.watch⟩, ⟨nssaaInLists.watch⟩, ⟨nsacWithEac.watch⟩, ⟨mayLeaveNsac.watch⟩, ⟨noNsacForOnboarding.watch⟩, ⟨updatesAfterNssaa.watch⟩, ⟨sendsNssaaResultWhere.watch⟩, ⟨noPartialOverNon3gppAfterNssaa.watch⟩]
  scenario := genSlicingAmf1Scenario
  together := Or.inr (by decide +kernel)

def genSlicingAmf2Scenario : List Event :=
  story 1000 "Sli2r0c0" (know [isNetwork, nssaaLost] ++ on nwCompletesNssaa [sendsRejectedOverEither] ++ ends)
  ++ story 1100 "Sli2r1c0" (know [isNetwork, byReauth, someNotAllLost] ++ on nwLosesSlices [updatesListsByCommand] ++ ends)
  ++ story 1200 "Sli2r1c1" (know [isNetwork, byReauth, someNotAllLost] ++ on nwLosesSlices [asksSmfSliceRelease] ++ ends)
  ++ story 1300 "Sli2r1c2" (know [isNetwork, byReauth, allLost, defaultUsable] ++ on nwLosesSlices [updatesWithDefaultsByCommand] ++ ends)
  ++ story 1400 "Sli2r1c3" (know [isNetwork, byReauth, allLost, defaultUsable] ++ on nwLosesSlices [asksSmfSliceRelease] ++ ends)
  ++ story 1500 "Sli2r1c4" (know [isNetwork, byReauth, allLost] ++ lack [defaultUsable, emergencyAtStake] ++ on nwLosesSlices [deregistersWithRejected] ++ ends)
  ++ story 1600 "Sli2r1c5" (know [isNetwork, byReauth, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [commandsRejected] ++ ends)
  ++ story 1700 "Sli2r1c6" (know [isNetwork, byReauth, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [asksSmfSliceRelease] ++ ends)
  ++ story 1800 "Sli2r1c7" (know [isNetwork, byNsac, someNotAllLost] ++ on nwLosesSlices [updatesListsByCommand] ++ ends)
  ++ story 1900 "Sli2r1c8" (know [isNetwork, byNsac, allLost, defaultUsable] ++ on nwLosesSlices [updatesWithDefaultsByCommand] ++ ends)
  ++ story 2000 "Sli2r1c9" (know [isNetwork, byNsac, allLost] ++ lack [defaultUsable, emergencyAtStake] ++ on nwLosesSlices [deregistersWithRejected] ++ ends)
  ++ story 2100 "Sli2r1c10" (know [isNetwork, byNsac, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [commandsRejected] ++ ends)
  ++ story 2200 "Sli2r1c11" (know [isNetwork, byNsac, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [commandsEmergencyRegistered] ++ ends)
  ++ story 2300 "Sli2r1c12" (know [isNetwork, byNsac, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [asksSmfSliceRelease] ++ ends)
  ++ story 2400 "Sli2r2c0" (know [isNetwork, allLost, emergencyAtStake] ++ lack [defaultUsable] ++ on nwLosesSlices [] [deregistersWithRejected] ++ ends)
  ++ story 2500 "Sli2r3c0" (know [isNetwork, deregistrationHeld] ++ on nwEmergencyReleased [deregistersAs5523] ++ ends)
  ++ story 2600 "Sli2r4c0" (know [isNetwork] ++ on nwRevokesSlice [givesAllowedWithoutRevoked] ++ ends)
  ++ story 2700 "Sli2r4c1" (know [isNetwork] ++ on nwRevokesSlice [givesNssaaRejectedWithRevoked] ++ ends)
  ++ story 2800 "Sli2r4c2" (know [isNetwork] ++ on nwRevokesSlice [asksSmfReleaseOnAccess] ++ ends)
  ++ story 2900 "Sli2r5c0" (know [isNetwork, allowedOnBoth] ++ on nwStartsReauth [choosesReauthAccess] ++ ends)
  ++ story 3000 "Sli2r6c0" (know [isNetwork] ++ on nwGets5gsmDuringReauth [withholds5gsm] ++ ends)
  ++ story 3100 "Sli2r7c0" (know [isNetwork, maxForSome] ++ on nwNsacInRegistration [acceptsWithRejected] ++ ends)
  ++ story 3200 "Sli2r7c1" (know [isNetwork, maxForAll, defaultUsable] ++ on nwNsacInRegistration [acceptsWithDefaults] ++ ends)
  ++ story 3300 "Sli2r7c2" (know [isNetwork, maxForAll] ++ lack [defaultUsable] ++ on nwNsacInRegistration [rejectsWithRejected] ++ ends)

def genSlicingAmf2Subject : Subject where
  title := "How the AMF handles requested S-NSSAIs, NSSAA and network slice admission control, part 3"
  members := [⟨mayRejectOverEither.watch⟩, ⟨handlesLostSlices.watch⟩, ⟨noDeregistrationWithEmergency.watch⟩, ⟨deregistersAfterEmergency.watch⟩, ⟨revokesSlice.watch⟩, ⟨choosesAccessForReauth.watch⟩, ⟨mayWithhold5gsm.watch⟩, ⟨nsacResultInRegistration.watch⟩]
  scenario := genSlicingAmf2Scenario
  together := Or.inr (by decide +kernel)

def genSlicingAmf3Scenario : List Event :=
  story 1000 "Sli3r0c0" (know [isNetwork, eacInactive] ++ on nwSliceSignalling [processesAsAllowed] ++ ends)
  ++ story 1100 "Sli3r1c0" (know [isNetwork] ++ on nwMaxReached [rejectsForMaxUes] ++ ends)

def genSlicingAmf3Subject : Subject where
  title := "How the AMF handles requested S-NSSAIs, NSSAA and network slice admission control, part 4"
  members := [⟨processesWhileWaiting.watch⟩, ⟨rejectsWhenMaxReached.watch⟩]
  scenario := genSlicingAmf3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
