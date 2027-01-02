import FiveG.Smf.ProceduresAnchorUpdates

/-! The subjects of the rules of `FiveG/Smf/ProceduresAnchorUpdates.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresAnchorUpdatesSubject1 : Subject where
  title := "5G SMF procedures: request to update a PDU session at its anchor"
  members := [⟨anchorUpdateHasItsOccasion.watch⟩, ⟨anchorUpdateGoesToItsSession.watch⟩, ⟨anchorUpdateSaysWhatItIsFor.watch⟩, ⟨anchorUpdateHasItsChanges.watch⟩,
    ⟨endOfPreparationHasItsPlace.watch⟩, ⟨anchorUpdateMayContainMore.watch⟩, ⟨pendingChangesShouldWait.watch⟩, ⟨pendingChangesMayTravelAlong.watch⟩]
  scenario := courseOfAmfDeed 1 anchorUpdateHasItsOccasion.respected ++
    courseOfAmfMessage 2 anchorUpdateGoesToItsSession.respected ++
    courseOfAmfMessage 3 anchorUpdateSaysWhatItIsFor.respected ++
    courseOfAmfDeed 4 anchorUpdateHasItsChanges.respected ++
    courseOfAmfMessage 5 endOfPreparationHasItsPlace.respected ++
    courseOfAmfMessage 6 anchorUpdateMayContainMore.respected ++
    courseOfAmfDeed 7 pendingChangesShouldWait.respected ++
    courseOfAmfDeed 8 pendingChangesMayTravelAlong.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject2 : Subject where
  title := "5G SMF procedures: answer to the update of a PDU session at its anchor"
  members := [⟨updatedAnchorHasItsCode.watch⟩, ⟨updatedAnchorIsDescribed.watch⟩, ⟨changedConnectionIsInTheAnswer.watch⟩, ⟨newConnectionReplacesTheOld.watch⟩,
    ⟨updatedAnchorMayTellMore.watch⟩, ⟨anchorUpdateFailureHasAListedCode.watch⟩, ⟨anchorUpdateFailureIsExplained.watch⟩, ⟨refusedAnchorUpdateAnswersTheUe.watch⟩,
    ⟨needlessIndicationIsIgnored.watch⟩]
  scenario := courseOfAmfMessage 1 updatedAnchorHasItsCode.respected ++
    courseOfAmfMessage 2 updatedAnchorIsDescribed.respected ++
    courseOfAmfMessage 3 changedConnectionIsInTheAnswer.respected ++
    courseOfAmfDeed 4 newConnectionReplacesTheOld.respected ++
    courseOfAmfMessage 5 updatedAnchorMayTellMore.respected ++
    courseOfAmfMessage 6 anchorUpdateFailureHasAListedCode.respected ++
    courseOfAmfMessage 7 anchorUpdateFailureIsExplained.respected ++
    courseOfAmfMessage 8 refusedAnchorUpdateAnswersTheUe.respected ++
    courseOfAmfDeed 9 needlessIndicationIsIgnored.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject3 : Subject where
  title := "5G SMF procedures: modification or release of a PDU session at its anchor (1)"
  members := [⟨ueModificationReachesTheAnchor.watch⟩, ⟨visitedNetworkReportsToTheAnchor.watch⟩, ⟨qosNotificationHasItsCause.watch⟩, ⟨currentProfileMayBeReported.watch⟩,
    ⟨vplmnQosNeedsTheFeature.watch⟩, ⟨anchorMayCheckTheAdmission.watch⟩, ⟨reactivationReleaseHasItsCause.watch⟩, ⟨ranReleaseMayEndTheSession.watch⟩,
    ⟨keptSessionSendsNothingToTheUe.watch⟩, ⟨releaseCommandIsInTheAnswer.watch⟩]
  scenario := courseOfAmfMessage 1 ueModificationReachesTheAnchor.respected ++
    courseOfAmfMessage 2 visitedNetworkReportsToTheAnchor.respected ++
    courseOfAmfMessage 3 qosNotificationHasItsCause.respected ++
    courseOfAmfMessage 4 currentProfileMayBeReported.respected ++
    courseOfAmfMessage 5 vplmnQosNeedsTheFeature.respected ++
    courseOfAmfDeed 6 anchorMayCheckTheAdmission.respected ++
    courseOfAmfMessage 7 reactivationReleaseHasItsCause.respected ++
    courseOfAmfMessage 8 ranReleaseMayEndTheSession.respected ++
    courseOfAmfMessage 9 keptSessionSendsNothingToTheUe.respected ++
    courseOfAmfDeed 10 releaseCommandIsInTheAnswer.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject4 : Subject where
  title := "5G SMF procedures: modification or release of a PDU session at its anchor (2)"
  members := [⟨ranReleaseLeavesAChoice.watch⟩, ⟨revokedIdentitiesAreNamed.watch⟩, ⟨revokedIdentitiesAreFreed.watch⟩]
  scenario := courseOfAmfDeed 1 ranReleaseLeavesAChoice.respected ++
    courseOfAmfMessage 2 revokedIdentitiesAreNamed.respected ++
    courseOfAmfDeed 3 revokedIdentitiesAreFreed.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject5 : Subject where
  title := "5G SMF procedures: update of the anchor in a handover (1)"
  members := [⟨handoverEndsThePreparation.watch⟩, ⟨handoverGivesItsTunnel.watch⟩, ⟨failedFlowsAreToldToTheAnchor.watch⟩, ⟨missedSecurityIsNotified.watch⟩,
    ⟨anchorFollowsTheHandover.watch⟩, ⟨unkeptSessionShouldBeReleased.watch⟩, ⟨connectionOutlivesAFailedHandover.watch⟩, ⟨accessHandoverNamesItsTarget.watch⟩,
    ⟨targetAccessHasItsFlows.watch⟩, ⟨targetAccessMayHaveItsSecurity.watch⟩]
  scenario := courseOfAmfMessage 1 handoverEndsThePreparation.respected ++
    courseOfAmfMessage 2 handoverGivesItsTunnel.respected ++
    courseOfAmfMessage 3 failedFlowsAreToldToTheAnchor.respected ++
    courseOfAmfMessage 4 missedSecurityIsNotified.respected ++
    courseOfAmfDeed 5 anchorFollowsTheHandover.respected ++
    courseOfAmfDeed 6 unkeptSessionShouldBeReleased.respected ++
    courseOfAmfDeed 7 connectionOutlivesAFailedHandover.respected ++
    courseOfAmfMessage 8 accessHandoverNamesItsTarget.respected ++
    courseOfAmfMessage 9 targetAccessHasItsFlows.respected ++
    courseOfAmfMessage 10 targetAccessMayHaveItsSecurity.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject6 : Subject where
  title := "5G SMF procedures: update of the anchor in a handover (2)"
  members := [⟨targetAccessReplacesTheSource.watch⟩, ⟨identitiesMayBeAskedForFirst.watch⟩, ⟨xnSecurityReachesTheAnchor.watch⟩, ⟨anchorComparesTheSecurity.watch⟩]
  scenario := courseOfAmfDeed 1 targetAccessReplacesTheSource.respected ++
    courseOfAmfDeed 2 identitiesMayBeAskedForFirst.respected ++
    courseOfAmfMessage 3 xnSecurityReachesTheAnchor.respected ++
    courseOfAmfDeed 4 anchorComparesTheSecurity.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorUpdatesSubject7 : Subject where
  title := "5G SMF procedures: update of the anchor by a new I-SMF or V-SMF"
  members := [⟨newPartPresentsItself.watch⟩, ⟨newPartMayNameItsInstance.watch⟩, ⟨anchorTurnsToTheNewPart.watch⟩, ⟨anchorTellsItsFeatures.watch⟩]
  scenario := courseOfAmfMessage 1 newPartPresentsItself.respected ++
    courseOfAmfMessage 2 newPartMayNameItsInstance.respected ++
    courseOfAmfDeed 3 anchorTurnsToTheNewPart.respected ++
    courseOfAmfMessage 4 anchorTellsItsFeatures.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
