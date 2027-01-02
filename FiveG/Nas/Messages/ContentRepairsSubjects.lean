import FiveG.Nas.Messages.ContentRepairs
import FiveG.Nas.Story
import FiveG.Nas.ConfigurationPairs

/-! The subjects of: More demands on the contents of messages (24.501 8.2) -/
namespace FiveG.Nas

def contentRepairs0Scenario : List Event :=
  story 1000 "contentRepairs0r0c0" (know [isUe] ++ lack [composesMobilityUpdate] ++ on composesRequestForPaths [] [putsPathSwitching] ++ ends)
  ++ story 1100 "contentRepairs0r0c1" (know [isUe] ++ lack [wantsOldNon3gppKept] ++ on composesRequestForPaths [] [putsPathSwitching] ++ ends)
  ++ story 1200 "contentRepairs0r1c0" (know [isNetwork, mustTellNon3gppNumbers] ++ lack [(over .non)] ++ on composesAcceptForNumbers [putsNon3gppPolicies] ++ ends)
  ++ story 1300 "contentRepairs0r2c0" (know [isUe] ++ on putsSorInComplete [sorSaysReceived] ++ ends)
  ++ story 1400 "contentRepairs0r3c0" (know [isUe, sessionActiveNowhere] ++ on ueTellsSessionStatus [] [marksSessionActive] ++ ends)
  ++ story 1500 "contentRepairs0r4c0" (know [isNetwork, sessionActiveNowhere] ++ on networkTellsSessionStatus [] [marksSessionActive] ++ ends)
  ++ story 1600 "contentRepairs0r5c0" (know [isUe] ++ lack [needsNonCleartext] ++ on composesServiceRequest [] [putsNasContainer] ++ ends)
  ++ story 1700 "contentRepairs0r5c1" (know [isUe] ++ lack [requestIsInitial] ++ on composesServiceRequest [] [putsNasContainer] ++ ends)
  ++ story 1800 "contentRepairs0r6c0" (know [isUe] ++ lack [asksToRestrictPaging] ++ on asksReleaseOrRejects [] [givesPagingRestrictionIe] ++ ends)

def contentRepairs0Subject : Subject where
  title := "More demands on the contents of messages (24.501 8.2), part 1"
  members := [⟨pathSwitchingOnlyThen.watch⟩, ⟨non3gppPoliciesWhenNeeded.watch⟩, ⟨sorInCompleteAcknowledges.watch⟩, ⟨ueMarksNoInactiveSession.watch⟩, ⟨networkMarksNoInactiveSession.watch⟩, ⟨containerOnlyForNonCleartext.watch⟩, ⟨restrictionOnlyWhenAsked.watch⟩]
  scenario := contentRepairs0Scenario
  together := Or.inr (by decide +kernel)

def contentRepairs1Scenario : List Event :=
  story 1000 "contentRepairs1r0c0" (know [isNetwork] ++ lack [someResourcesNotBack] ++ on composesReactivationCause [] [putsReactivationCause] ++ ends)
  ++ story 1100 "contentRepairs1r1c0" (know [isNetwork] ++ lack [sliceWasAllowed, sliceWasPending, sliceWasPartlyAllowed] ++ on rejectsSliceByCommand [] [putsInRejected] ++ ends)
  ++ story 1200 "contentRepairs1r2c0" (know [isNetwork] ++ lack [sliceWasAllowed, sliceWasPending, sliceWasPartlyAllowed] ++ on rejectsSliceByCommand [] [putsInExtendedRejected] ++ ends)
  ++ story 1300 "contentRepairs1r3c0" (know [isUe] ++ lack [containerIsLocation] ++ on composesControlPlaneRequest [] [putsAdditionalInformation] ++ ends)

def contentRepairs1Subject : Subject where
  title := "More demands on the contents of messages (24.501 8.2), part 2"
  members := [⟨noCauseWhenAllRestored.watch⟩, ⟨rejectsOnlyWhatWasSent.watch⟩, ⟨extendedRejectsOnlyWhatWasSent.watch⟩, ⟨additionalOnlyForLocation.watch⟩]
  scenario := contentRepairs1Scenario
  together := Or.inr (by decide +kernel)

theorem rejectsOnlyWhatWasSent_or_extendedRejectsOnlyWhatWasSent : Apart rejectsOnlyWhatWasSent extendedRejectsOnlyWhatWasSent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
