import FiveG.NrRrc.AssistSubjects
import FiveG.NrRrc.UeInfoFields
import FiveG.NrRrc.UeInfoHandover
import FiveG.NrRrc.UeInfoPsCell
import FiveG.NrRrc.ReconfPairs

/-! The rules on the UE information procedure (38.331 5.7.10) in subjects, each with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act)

/-- Networks with AS security activated that ask a UE for information. -/
def ueInfoNetworkScenario : List Event := assistNetworks
  [ueInfoPlay (ueInfoRequests.respected.retag []),
   ueInfoPlay (ueInfoRequestBearer.respected.retag []),
   ueInfoPlay (ueInfoAsksSecured.respected.retag [])]
def ueInfoNetworkSubject : Subject where
  title := "UEInformationRequest: when and how the network asks"
  members := [⟨ueInfoRequests.watch⟩, ⟨ueInfoRequestBearer.watch⟩, ⟨ueInfoAsksSecured.watch⟩]
  scenario := ueInfoNetworkScenario
  together := Or.inr (by decide +kernel)

/-- UEs that are each asked for one kind of report and give it, with one that is asked for nothing that it has, and the bearer and the discarding that follow. -/
def ueInfoAnswerScenario : List Event := siCourse
  [ueInfoPlay (ueInfoReplies.respected.retag []),
   ueInfoPlay (ueInfoOnlyAsked.respected.retag []),
   ueInfoPlay (ueInfoIdleResults.respected.retag []),
   (let x : RrcDeed [] := ueInfoIdleResults.respected.retag []; siPlain x.cause (x.known ++ [resumeIdleDuration]) [resumeForgetsDuration, x.deed] [] x.values),
   ueInfoPlay (ueInfoReselection.respected.retag []),
   ueInfoPlay (ueInfoLogs.respected.retag []),
   ueInfoPlay (ueInfoMoreLogs.respected.retag []),
   ueInfoPlay (ueInfoCsiLogs.respected.retag []),
   ueInfoPlay (ueInfoRaReports.respected.retag []),
   ueInfoPlay (ueInfoRaListShort.respected.retag []),
   ueInfoPlay (ueInfoRlfReport.respected.retag []),
   ueInfoPlay (ueInfoCefReports.respected.retag []),
   ueInfoPlay (ueInfoCellHistory.respected.retag []),
   ueInfoPlay (ueInfoPsCellHistory.respected.retag []),
   ueInfoPlay (ueInfoHoReport.respected.retag []),
   ueInfoPlay (ueInfoPsCellReport.respected.retag []),
   ueInfoPlay (ueInfoCoarseLocation.respected.retag []),
   ueInfoPlay (ueInfoFlightPath.respected.retag []),
   (let x : RrcDeed [] := ueInfoCsiLogs.respected.retag []; siPlain x.cause x.known [x.deed, ueInfoVia "SRB6"]),
   (let x : RrcDeed [] := ueInfoHoReport.respected.retag []; siPlain x.cause x.known [x.deed] ++ uponCause ueInfoDelivered [discarding "VarSuccessHO-Report"] [])]
def ueInfoAnswerSubject : Subject where
  title := "UEInformationResponse: what the UE reports when it is asked, and what it forgets then"
  members := [⟨ueInfoReplies.watch⟩, ⟨ueInfoOnlyAsked.watch⟩, ⟨ueInfoIdleResults.watch⟩, ⟨ueInfoRemovesDuration.watch⟩, ⟨ueInfoReselection.watch⟩, ⟨ueInfoLogs.watch⟩, ⟨ueInfoMoreLogs.watch⟩, ⟨ueInfoCsiLogs.watch⟩, ⟨ueInfoRaReports.watch⟩, ⟨ueInfoRaListShort.watch⟩, ⟨ueInfoRlfReport.watch⟩, ⟨ueInfoCefReports.watch⟩, ⟨ueInfoCellHistory.watch⟩, ⟨ueInfoPsCellHistory.watch⟩, ⟨ueInfoHoReport.watch⟩, ⟨ueInfoPsCellReport.watch⟩, ⟨ueInfoCoarseLocation.watch⟩, ⟨ueInfoFlightPath.watch⟩, ⟨ueInfoTakesBearer.watch⟩, ⟨ueInfoDiscardsReported.watch⟩]
  scenario := ueInfoAnswerScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each tell of one failure or of one logged entry, and one that tells everything. -/
def ueInfoFieldsScenario : List Event := siCourse
  [ueInfoPlay (ueInfoFailureCause.respected.retag []),
   ueInfoPlay (ueInfoFailureAccess.respected.retag []),
   ueInfoPlay (ueInfoFailureCells.respected.retag []),
   ueInfoPlay (ueInfoFailureLastType.respected.retag []),
   ueInfoPlay (ueInfoFailureTimes.respected.retag []),
   ueInfoPlay (ueInfoFailureBitmaps.respected.retag []),
   ueInfoPlay (ueInfoFailureCandidates.respected.retag []),
   ueInfoPlay (ueInfoFailureFlags.respected.retag []),
   ueInfoPlay (ueInfoFailureOtherCells.respected.retag []),
   ueInfoPlay (ueInfoFailureMeasures.respected.retag []),
   ueInfoPlay (ueInfoLogEntries.respected.retag []),
   ueInfoPlay (ueInfoGoodBeams.respected.retag []),
   ueInfoPlay (ueInfoTimeGap.respected.retag [])]
def ueInfoFieldsSubject : Subject where
  title := "UEInformationResponse: the report of a failure and the logged entries, field by field"
  members := [⟨ueInfoFailureCause.watch⟩, ⟨ueInfoFailureAccess.watch⟩, ⟨ueInfoFailureCells.watch⟩, ⟨ueInfoFailureLastType.watch⟩, ⟨ueInfoFailureTimes.watch⟩, ⟨ueInfoFailureBitmaps.watch⟩, ⟨ueInfoFailureCandidates.watch⟩, ⟨ueInfoFailureFlags.watch⟩, ⟨ueInfoFailureOtherCells.watch⟩, ⟨ueInfoFailureMeasures.watch⟩, ⟨ueInfoLogEntries.watch⟩, ⟨ueInfoGoodBeams.watch⟩, ⟨ueInfoTimeGap.watch⟩]
  scenario := ueInfoFieldsScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each end a random access procedure, and write down what there is to say of it. -/
def ueInfoEntryScenario : List Event := siCourse
  [ueInfoPlay (ueInfoClearsForeign.respected.retag []),
   ueInfoPlay (ueInfoAppendsIfRoom.respected.retag []),
   ueInfoPlay (ueInfoEntryNetwork.respected.retag []),
   ueInfoPlay (ueInfoEntryCells.respected.retag []),
   ueInfoPlay (ueInfoEntrySdt.respected.retag []),
   ueInfoPlay (ueInfoEntryPurpose.respected.retag []),
   ueInfoPlay (ueInfoMayForget.respected.retag [])]
def ueInfoEntrySubject : Subject where
  title := "VarRA-Report: when an entry is added and what it says"
  members := [⟨ueInfoClearsForeign.watch⟩, ⟨ueInfoAppendsIfRoom.watch⟩, ⟨ueInfoEntryNetwork.watch⟩, ⟨ueInfoEntryCells.watch⟩, ⟨ueInfoEntrySdt.watch⟩, ⟨ueInfoEntryPurpose.watch⟩, ⟨ueInfoMayForget.watch⟩]
  scenario := ueInfoEntryScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each describe one random access procedure. -/
def ueInfoCommonScenario : List Event := siCourse
  [ueInfoPlay (ueInfoCommonPlace.respected.retag []),
   ueInfoPlay (ueInfoCommonResources.respected.retag []),
   ueInfoPlay (ueInfoCommonSpacing.respected.retag []),
   ueInfoPlay (ueInfoCommonTwoStep.respected.retag []),
   ueInfoPlay (ueInfoCommonSi.respected.retag []),
   ueInfoPlay (ueInfoCommonFeatures.respected.retag []),
   ueInfoPlay (ueInfoCommonPartition.respected.retag []),
   ueInfoPlay (ueInfoCommonRuns.respected.retag []),
   ueInfoPlay (ueInfoCommonAttempts.respected.retag []),
   ueInfoPlay (ueInfoWhichThreshold.respected.retag []),
   ueInfoPlay (ueInfoCommonExtensions.respected.retag []),
   ueInfoPlay (ueInfoCommonLbt.respected.retag [])]
def ueInfoCommonSubject : Subject where
  title := "ra-InformationCommon: the resources, the beams and the attempts of a random access procedure"
  members := [⟨ueInfoCommonPlace.watch⟩, ⟨ueInfoCommonResources.watch⟩, ⟨ueInfoCommonSpacing.watch⟩, ⟨ueInfoCommonTwoStep.watch⟩, ⟨ueInfoCommonSi.watch⟩, ⟨ueInfoCommonFeatures.watch⟩, ⟨ueInfoCommonPartition.watch⟩, ⟨ueInfoCommonRuns.watch⟩, ⟨ueInfoCommonAttempts.watch⟩, ⟨ueInfoWhichThreshold.watch⟩, ⟨ueInfoCommonExtensions.watch⟩, ⟨ueInfoCommonLbt.watch⟩]
  scenario := ueInfoCommonScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each change cell with T310 close to its end, and report it. -/
def ueInfoSuccessScenario : List Event := siCourse
  [ueInfoPlay (ueInfoClearsFirst.respected.retag []),
   ueInfoPlay (ueInfoSuccessNetworks.respected.retag []),
   ueInfoPlay (ueInfoSuccessCauses.respected.retag []),
   ueInfoPlay (ueInfoSuccessMeasures.respected.retag []),
   ueInfoPlay (ueInfoSuccessNeighbours.respected.retag []),
   ueInfoPlay (ueInfoSuccessCandidates.respected.retag []),
   ueInfoPlay (ueInfoSuccessPairs.respected.retag []),
   ueInfoPlay (ueInfoSuccessSince.respected.retag []),
   ueInfoPlay (ueInfoSuccessLocation.respected.retag []),
   ueInfoPlay (ueInfoSuccessReleases.respected.retag [])]
def ueInfoSuccessSubject : Subject where
  title := "Reports of a successful handover and of a successful PSCell change or addition: what they share"
  members := [⟨ueInfoClearsFirst.watch⟩, ⟨ueInfoSuccessNetworks.watch⟩, ⟨ueInfoSuccessCauses.watch⟩, ⟨ueInfoSuccessMeasures.watch⟩, ⟨ueInfoSuccessNeighbours.watch⟩, ⟨ueInfoSuccessCandidates.watch⟩, ⟨ueInfoSuccessPairs.watch⟩, ⟨ueInfoSuccessSince.watch⟩, ⟨ueInfoSuccessLocation.watch⟩, ⟨ueInfoSuccessReleases.watch⟩]
  scenario := ueInfoSuccessScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each succeed in a handover with T310 close to its end, and report it. -/
def ueInfoHandoverScenario : List Event := siCourse
  [ueInfoPlay (ueInfoHoTriggers.respected.retag []),
   ueInfoPlay (ueInfoHoCells.respected.retag []),
   ueInfoPlay (ueInfoHoPsCells.respected.retag []),
   ueInfoPlay (ueInfoHoEutra.respected.retag []),
   ueInfoPlay (ueInfoHoDapsFailure.respected.retag []),
   ueInfoPlay (ueInfoHoRssi.respected.retag []),
   ueInfoPlay (ueInfoHoL1.respected.retag []),
   ueInfoPlay (ueInfoHoRachLess.respected.retag []),
   ueInfoPlay (ueInfoHoChoOnly.respected.retag [])]
def ueInfoHandoverSubject : Subject where
  title := "Report of a successful handover: its triggers and its own content"
  members := [⟨ueInfoHoTriggers.watch⟩, ⟨ueInfoHoCells.watch⟩, ⟨ueInfoHoPsCells.watch⟩, ⟨ueInfoHoEutra.watch⟩, ⟨ueInfoHoDapsFailure.watch⟩, ⟨ueInfoHoRssi.watch⟩, ⟨ueInfoHoL1.watch⟩, ⟨ueInfoHoRachLess.watch⟩, ⟨ueInfoHoChoOnly.watch⟩]
  scenario := ueInfoHandoverScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each succeed in changing or adding a PSCell with T310 close to its end, and report it. -/
def ueInfoPsCellScenario : List Event := siCourse
  [ueInfoPlay (ueInfoPsTriggers.respected.retag []),
   ueInfoPlay (ueInfoPsCells.respected.retag []),
   ueInfoPlay (ueInfoPsInitiator.respected.retag [])]
def ueInfoPsCellSubject : Subject where
  title := "Report of a successful PSCell change or addition: its triggers and its own content"
  members := [⟨ueInfoPsTriggers.watch⟩, ⟨ueInfoPsCells.watch⟩, ⟨ueInfoPsInitiator.watch⟩]
  scenario := ueInfoPsCellScenario
  together := Or.inr (by decide +kernel)

/-- One removal follows RRCResume, the other UEInformationRequest. -/
theorem resumeRemovesDuration_apart_ueInfoRemovesDuration : Apart resumeRemovesDuration ueInfoRemovesDuration :=
  ⟨fun x h k => absurd (reconfOneName x _ _ (reconfResumeGot x h) k) (by decide)⟩

end FiveG.NrRrc
