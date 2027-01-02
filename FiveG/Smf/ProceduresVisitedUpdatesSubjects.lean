import FiveG.Smf.ProceduresVisitedUpdates

/-! The subjects of the rules of `FiveG/Smf/ProceduresVisitedUpdates.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresVisitedUpdatesSubject1 : Subject where
  title := "5G SMF procedures: request to update a PDU session at its V-SMF or I-SMF"
  members := [⟨visitedUpdateHasItsOccasion.watch⟩, ⟨visitedUpdateGoesToItsSession.watch⟩, ⟨visitedUpdateSaysWhatItIsFor.watch⟩, ⟨visitedUpdateHasItsChanges.watch⟩,
    ⟨earlyUpdateNamesItsSession.watch⟩, ⟨visitedUpdateMayContainMore.watch⟩, ⟨storedConnectionIsReplaced.watch⟩, ⟨changedOffloadingReachesEachInstance.watch⟩]
  scenario := courseOfAmfDeed 1 visitedUpdateHasItsOccasion.respected ++
    courseOfAmfMessage 2 visitedUpdateGoesToItsSession.respected ++
    courseOfAmfMessage 3 visitedUpdateSaysWhatItIsFor.respected ++
    courseOfAmfDeed 4 visitedUpdateHasItsChanges.respected ++
    courseOfAmfMessage 5 earlyUpdateNamesItsSession.respected ++
    courseOfAmfMessage 6 visitedUpdateMayContainMore.respected ++
    courseOfAmfDeed 7 storedConnectionIsReplaced.respected ++
    courseOfAmfDeed 8 changedOffloadingReachesEachInstance.respected
  together := Or.inr (by decide +kernel)

def proceduresVisitedUpdatesSubject2 : Subject where
  title := "5G SMF procedures: answer to the update of a PDU session at its V-SMF or I-SMF"
  members := [⟨visitedUpdateHasItsCode.watch⟩, ⟨visitedUpdateIsDescribed.watch⟩, ⟨visitedUpdateFailureHasAListedCode.watch⟩, ⟨visitedUpdateFailureIsExplained.watch⟩,
    ⟨refusedVisitedUpdatePassesTheUeOn.watch⟩]
  scenario := courseOfAmfMessage 1 visitedUpdateHasItsCode.respected ++
    courseOfAmfMessage 2 visitedUpdateIsDescribed.respected ++
    courseOfAmfMessage 3 visitedUpdateFailureHasAListedCode.respected ++
    courseOfAmfMessage 4 visitedUpdateFailureIsExplained.respected ++
    courseOfAmfMessage 5 refusedVisitedUpdatePassesTheUeOn.respected
  together := Or.inr (by decide +kernel)

def proceduresVisitedUpdatesSubject3 : Subject where
  title := "5G SMF procedures: modification of a PDU session at its V-SMF or I-SMF"
  members := [⟨networkModificationMayChangeTheSession.watch⟩, ⟨modificationOptionsNeedTheirCase.watch⟩, ⟨alternativesMayGoToTheVisitedSide.watch⟩, ⟨breakoutInformationIsWhole.watch⟩,
    ⟨visitedSideFollowsTheModification.watch⟩, ⟨unsentPrioritiesShouldBeReported.watch⟩, ⟨flowsMayBeAcceptedInPart.watch⟩, ⟨answerListsTheFlows.watch⟩,
    ⟨answerMayDetailTheFlows.watch⟩, ⟨modificationMayBeTriedAgain.watch⟩, ⟨keptSessionAndLocationAreAskedFor.watch⟩, ⟨keptSessionAndLocationHaveTheirActs.watch⟩]
  scenario := courseOfAmfMessage 1 networkModificationMayChangeTheSession.respected ++
    courseOfAmfMessage 2 modificationOptionsNeedTheirCase.respected ++
    courseOfAmfDeed 3 alternativesMayGoToTheVisitedSide.respected ++
    courseOfAmfDeed 4 breakoutInformationIsWhole.respected ++
    courseOfAmfDeed 5 visitedSideFollowsTheModification.respected ++
    courseOfAmfMessage 6 unsentPrioritiesShouldBeReported.respected ++
    courseOfAmfDeed 7 flowsMayBeAcceptedInPart.respected ++
    courseOfAmfMessage 8 answerListsTheFlows.respected ++
    courseOfAmfMessage 9 answerMayDetailTheFlows.respected ++
    courseOfAmfDeed 10 modificationMayBeTriedAgain.respected ++
    courseOfAmfMessage 11 keptSessionAndLocationAreAskedFor.respected ++
    courseOfAmfDeed 12 keptSessionAndLocationHaveTheirActs.respected
  together := Or.inr (by decide +kernel)

def proceduresVisitedUpdatesSubject4 : Subject where
  title := "5G SMF procedures: release or EPS bearer identities at the V-SMF or I-SMF"
  members := [⟨handedOverSessionHasItsCause.watch⟩, ⟨handedOverSessionIsReleasedQuietly.watch⟩, ⟨visitedSideReleasesItsResources.watch⟩, ⟨visitedSideKeepsItsContext.watch⟩,
    ⟨identitiesMayBeAskedFor.watch⟩, ⟨identitiesComeFromTheAmf.watch⟩, ⟨assignedIdentitiesAreListed.watch⟩]
  scenario := courseOfAmfMessage 1 handedOverSessionHasItsCause.respected ++
    courseOfAmfDeed 2 handedOverSessionIsReleasedQuietly.respected ++
    courseOfAmfDeed 3 visitedSideReleasesItsResources.respected ++
    courseOfAmfDeed 4 visitedSideKeepsItsContext.respected ++
    courseOfAmfMessage 5 identitiesMayBeAskedFor.respected ++
    courseOfAmfDeed 6 identitiesComeFromTheAmf.respected ++
    courseOfAmfMessage 7 assignedIdentitiesAreListed.respected
  together := Or.inr (by decide +kernel)

def proceduresVisitedUpdatesSubject5 : Subject where
  title := "5G SMF procedures: N4 information for a local anchor of an I-SMF"
  members := [⟨localAnchorHasItsN4Information.watch⟩, ⟨localRulesTravelInN4.watch⟩, ⟨removedAnchorMayBeLeftOut.watch⟩, ⟨removedAnchorIsNotLeftOutOtherwise.watch⟩,
    ⟨continuityMayBeSupported.watch⟩, ⟨policyUpdateMayChangeTheRules.watch⟩, ⟨n4InformationIsAnswered.watch⟩]
  scenario := courseOfAmfMessage 1 localAnchorHasItsN4Information.respected ++
    courseOfAmfDeed 2 localRulesTravelInN4.respected ++
    courseOfAmfDeed 3 removedAnchorMayBeLeftOut.respected ++
    courseOfAmfDeed 4 removedAnchorIsNotLeftOutOtherwise.respected ++
    courseOfAmfMessage 5 continuityMayBeSupported.respected ++
    courseOfAmfMessage 6 policyUpdateMayChangeTheRules.respected ++
    courseOfAmfMessage 7 n4InformationIsAnswered.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
