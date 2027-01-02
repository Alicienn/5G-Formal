import FiveG.Smf.ProceduresOtherUpdates

/-! The subjects of the rules of `FiveG/Smf/ProceduresOtherUpdates.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresOtherUpdatesSubject1 : Subject where
  title := "5G SMF procedures: the requests of these procedures"
  members := [⟨otherUpdatesGoToTheirContext.watch⟩, ⟨otherUpdatesHaveTheirCode.watch⟩, ⟨otherUpdateFailureHasAListedCode.watch⟩, ⟨otherUpdateFailureIsExplained.watch⟩,
    ⟨whatCannotBeDoneIsAnError.watch⟩]
  scenario := courseOfAmfMessage 1 otherUpdatesGoToTheirContext.respected ++
    courseOfAmfMessage 2 otherUpdatesHaveTheirCode.respected ++
    courseOfAmfMessage 3 otherUpdateFailureHasAListedCode.respected ++
    courseOfAmfMessage 4 otherUpdateFailureIsExplained.respected ++
    courseOfAmfDeed 5 whatCannotBeDoneIsAnError.respected
  together := Or.inr (by decide +kernel)

def proceduresOtherUpdatesSubject2 : Subject where
  title := "5G SMF procedures: releases that the AMF asks for"
  members := [⟨releaseIsAskedForWithItsCause.watch⟩, ⟨duplicatedSessionIsReleased.watch⟩, ⟨initialRequestWaitsForTheRelease.watch⟩, ⟨duplicatedSessionShouldLeaveTheRan.watch⟩,
    ⟨unavailableSliceEndsItsSessions.watch⟩, ⟨replacedSliceMayEndASession.watch⟩, ⟨ranReleaseMayBeSkipped.watch⟩, ⟨failedPartMayEndTheSession.watch⟩,
    ⟨otherPartIsAskedOnlyAfterAFailure.watch⟩]
  scenario := courseOfAmfMessage 1 releaseIsAskedForWithItsCause.respected ++
    courseOfAmfDeed 2 duplicatedSessionIsReleased.respected ++
    courseOfAmfDeed 3 initialRequestWaitsForTheRelease.respected ++
    courseOfAmfDeed 4 duplicatedSessionShouldLeaveTheRan.respected ++
    courseOfAmfDeed 5 unavailableSliceEndsItsSessions.respected ++
    courseOfAmfDeed 6 replacedSliceMayEndASession.respected ++
    courseOfAmfMessage 7 ranReleaseMayBeSkipped.respected ++
    courseOfAmfDeed 8 failedPartMayEndTheSession.respected ++
    courseOfAmfDeed 9 otherPartIsAskedOnlyAfterAFailure.respected
  together := Or.inr (by decide +kernel)

def proceduresOtherUpdatesSubject3 : Subject where
  title := "5G SMF procedures: tunnels for forwarding"
  members := [⟨forwardingTunnelsAreAskedFor.watch⟩, ⟨bufferedDataGoToEps.watch⟩, ⟨forwardingTunnelsAreGiven.watch⟩, ⟨forwardingFollowsTheHandover.watch⟩,
    ⟨forwardingIsCarriedOut.watch⟩, ⟨bufferedDataGoToEpsInIdleMode.watch⟩]
  scenario := courseOfAmfMessage 1 forwardingTunnelsAreAskedFor.respected ++
    courseOfAmfMessage 2 bufferedDataGoToEps.respected ++
    courseOfAmfMessage 3 forwardingTunnelsAreGiven.respected ++
    courseOfAmfDeed 4 forwardingFollowsTheHandover.respected ++
    courseOfAmfDeed 5 forwardingIsCarriedOut.respected ++
    courseOfAmfDeed 6 bufferedDataGoToEpsInIdleMode.respected
  together := Or.inr (by decide +kernel)

def proceduresOtherUpdatesSubject4 : Subject where
  title := "5G SMF procedures: suspension and resumption of the user plane connection"
  members := [⟨suspensionIsAskedFor.watch⟩, ⟨suspensionHasItsOccasion.watch⟩, ⟨suspensionNeedsItsFeature.watch⟩, ⟨suspensionIsConfirmed.watch⟩,
    ⟨suspensionKeepsTheTunnel.watch⟩, ⟨resumptionIsAskedFor.watch⟩, ⟨resumptionHasItsOccasion.watch⟩, ⟨resumptionIsConfirmed.watch⟩,
    ⟨refusedResumptionTellsTheState.watch⟩, ⟨resumptionIsCarriedOut.watch⟩]
  scenario := courseOfAmfMessage 1 suspensionIsAskedFor.respected ++
    courseOfAmfDeed 2 suspensionHasItsOccasion.respected ++
    courseOfAmfDeed 3 suspensionNeedsItsFeature.respected ++
    courseOfAmfMessage 4 suspensionIsConfirmed.respected ++
    courseOfAmfDeed 5 suspensionKeepsTheTunnel.respected ++
    courseOfAmfMessage 6 resumptionIsAskedFor.respected ++
    courseOfAmfDeed 7 resumptionHasItsOccasion.respected ++
    courseOfAmfMessage 8 resumptionIsConfirmed.respected ++
    courseOfAmfMessage 9 refusedResumptionTellsTheState.respected ++
    courseOfAmfDeed 10 resumptionIsCarriedOut.respected
  together := Or.inr (by decide +kernel)

def proceduresOtherUpdatesSubject5 : Subject where
  title := "5G SMF procedures: other things that the AMF tells"
  members := [⟨otherNewsHaveTheirContent.watch⟩, ⟨otherNewsAreUsed.watch⟩, ⟨resynchronizationNeedsAPendingOne.watch⟩]
  scenario := courseOfAmfMessage 1 otherNewsHaveTheirContent.respected ++
    courseOfAmfDeed 2 otherNewsAreUsed.respected ++
    courseOfAmfDeed 3 resynchronizationNeedsAPendingOne.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
