import FiveG.SmPolicy.Update

/-! The subjects of `FiveG/SmPolicy/Update.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def updateUpdateRequestsSubject : Subject where
  title := "5G session policies: update: update requests"
  members := [⟨updateServesItsProcedures.watch⟩, ⟨updateIsAPostOnThePolicy.watch⟩, ⟨metTriggerStartsAnUpdate.watch⟩, ⟨updateNamesEveryMetTrigger.watch⟩, ⟨updateBringsWhatChanged.watch⟩,
    ⟨returnToTheInitialSliceHasOnlyItsTrigger.watch⟩, ⟨updateMayBringMore.watch⟩]
  scenario := courseOfPolicyDeed 1 updateServesItsProcedures.respected ++ courseOfPolicyMessage 2 updateIsAPostOnThePolicy.respected ++ courseOfPolicyDeed 3 metTriggerStartsAnUpdate.respected ++
    courseOfPolicyValue 4 updateNamesEveryMetTrigger.respected ++ courseOfPolicyValue 5 updateBringsWhatChanged.respected ++
    courseOfPolicyValue 6 returnToTheInitialSliceHasOnlyItsTrigger.respected ++ courseOfPolicyValue 7 updateMayBringMore.respected
  together := Or.inr (by decide +kernel)

def updateAnswersToAnUpdateSubject : Subject where
  title := "5G session policies: update: answers to an update"
  members := [⟨successfulUpdateBringsThePolicies.watch⟩, ⟨pcfMayUseTheUpdate.watch⟩, ⟨errorsOfLaterRequestsAreAnswered.watch⟩, ⟨laterRequestsAreRedirected.watch⟩, ⟨updateMayBeRefused.watch⟩,
    ⟨refusedUpdateSaysWhy.watch⟩, ⟨unacceptedFiltersAreRefused.watch⟩, ⟨modificationIsRejectedAfterAnError.watch⟩, ⟨refusalBringsNoPccRules.watch⟩]
  scenario := courseOfPolicyMessage 1 successfulUpdateBringsThePolicies.respected ++ courseOfPolicyDeed 2 pcfMayUseTheUpdate.respected ++
    courseOfPolicyDeed 3 errorsOfLaterRequestsAreAnswered.respected ++ courseOfPolicyMessage 4 laterRequestsAreRedirected.respected ++ courseOfPolicyMessage 5 updateMayBeRefused.respected ++
    courseOfPolicyMessage 6 refusedUpdateSaysWhy.respected ++ courseOfPolicyMessage 7 unacceptedFiltersAreRefused.respected ++
    courseOfPolicyDeed 8 modificationIsRejectedAfterAnError.respected ++ courseOfPolicyMessage 9 refusalBringsNoPccRules.respected
  together := Or.inr (by decide +kernel)

def updateRevalidationInAnUpdateSubject : Subject where
  title := "5G session policies: update: revalidation in an update"
  members := [⟨revalidationComesInTime.watch⟩, ⟨revalidationHasItsTrigger.watch⟩, ⟨answerMayAskForRevalidation.watch⟩, ⟨revalidationTimerIsStarted.watch⟩, ⟨disabledRevalidationHasNoTimer.watch⟩,
    ⟨answerMayDisableRevalidation.watch⟩]
  scenario := courseOfPolicyDeed 1 revalidationComesInTime.respected ++ courseOfPolicyValue 2 revalidationHasItsTrigger.respected ++ courseOfPolicyValue 3 answerMayAskForRevalidation.respected ++
    courseOfPolicyDeed 4 revalidationTimerIsStarted.respected ++ courseOfPolicyDeed 5 disabledRevalidationHasNoTimer.respected ++ courseOfPolicyDeed 6 answerMayDisableRevalidation.respected
  together := Or.inr (by decide +kernel)

def updateChangesOfAmbrAndQosSubject : Subject where
  title := "5G session policies: update: changes of AMBR and QoS"
  members := [⟨changesOfAmbrAndQosAreNotified.watch⟩, ⟨changesOfAmbrAndQosHaveTheirAttributes.watch⟩, ⟨dnAaaAmbrComesFirst.watch⟩, ⟨changedAmbrAndQosAreAuthorized.watch⟩]
  scenario := courseOfPolicyDeed 1 changesOfAmbrAndQosAreNotified.respected ++ courseOfPolicyValue 2 changesOfAmbrAndQosHaveTheirAttributes.respected ++
    courseOfPolicyDeed 3 dnAaaAmbrComesFirst.respected ++ courseOfPolicyDeed 4 changedAmbrAndQosAreAuthorized.respected
  together := Or.inr (by decide +kernel)

def updateDetectedApplicationsSubject : Subject where
  title := "5G session policies: update: detected applications"
  members := [⟨upfReportsApplications.watch⟩, ⟨startAndStopAreReported.watch⟩, ⟨mutedStartIsNotReported.watch⟩, ⟨detectionReportHasItsContent.watch⟩, ⟨startMayComeWithItsFlows.watch⟩,
    ⟨pcfMayDecideOnApplications.watch⟩]
  scenario := courseOfPolicyDeed 1 upfReportsApplications.respected ++ courseOfPolicyDeed 2 startAndStopAreReported.respected ++ courseOfPolicyDeed 3 mutedStartIsNotReported.respected ++
    courseOfPolicyValue 4 detectionReportHasItsContent.respected ++ courseOfPolicyValue 5 startMayComeWithItsFlows.respected ++ courseOfPolicyDeed 6 pcfMayDecideOnApplications.respected
  together := Or.inr (by decide +kernel)

def updateQosFlowsThatEndSubject : Subject where
  title := "5G session policies: update: qoS flows that end"
  members := [⟨lostQosFlowIsReported.watch⟩, ⟨lostQosFlowHasItsReport.watch⟩, ⟨availableAccessInformationIsGiven.watch⟩, ⟨releaseCausesArePassedOn.watch⟩]
  scenario := courseOfPolicyDeed 1 lostQosFlowIsReported.respected ++ courseOfPolicyValue 2 lostQosFlowHasItsReport.respected ++ courseOfPolicyValue 3 availableAccessInformationIsGiven.respected ++
    courseOfPolicyValue 4 releaseCausesArePassedOn.respected
  together := Or.inr (by decide +kernel)

def update3gppPsDataOffInAnUpdateSubject : Subject where
  title := "5G session policies: update: 3GPP PS Data Off in an update"
  members := [⟨dataOffIsReportedToThePcf.watch⟩, ⟨dataOffHasItsStatus.watch⟩, ⟨changedDataOffHasItsTrigger.watch⟩, ⟨pcfDeterminesWhetherDataOffIsActive.watch⟩, ⟨dataOffIsActiveOnlyThen.watch⟩,
    ⟨onlyExemptServicesStay.watch⟩, ⟨uplinkMayFollowTheDownlink.watch⟩]
  scenario := courseOfPolicyDeed 1 dataOffIsReportedToThePcf.respected ++ courseOfPolicyValue 2 dataOffHasItsStatus.respected ++ courseOfPolicyValue 3 changedDataOffHasItsTrigger.respected ++
    courseOfPolicyDeed 4 pcfDeterminesWhetherDataOffIsActive.respected ++ courseOfPolicyDeed 5 dataOffIsActiveOnlyThen.respected ++ courseOfPolicyDeed 6 onlyExemptServicesStay.respected ++
    courseOfPolicyDeed 7 uplinkMayFollowTheDownlink.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
