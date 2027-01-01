import FiveG.NrRrc.ResumeComplete

/-! The rules of 5.3.13 that a UE respects together, each subject with a scenario. In a scenario each UE meets one or two situations; where a rule reads a table, the turn goes through the whole table. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-- A UE with sidelink data stays in RRC_INACTIVE because SIB12 has a pool; a relay UE resumes for its remote UE; a third has the conditions for SDT checked for a request of upper layers; a fourth resumes for multicast; a fifth is asked by upper layers, without then with system information. -/
def resumeOccasionsScenario : List Event := siCourse
  [siPlain (meetsInRrc "sidelink data") [inRrc inactiveState, setupEssentialSi, setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool] [] [initiates resumeProcedure setupForSlCommunication],
   siPlain (meetsInRrc setupFromRemoteOnRlc) [inRrc inactiveState, setupEssentialSi, relayUe] [resumeStart], siPlay resumeChecksSdt [rejectUpperResume] resumeTellsCases,
   siPlain (meetsInRrc "a measurement") [inRrc inactiveState, setupEssentialSi, siMulticastInactive, resumeWeakSignal] [initiates resumeProcedure "mt-Access"] [initiates resumeProcedure "mps-PriorityAccess"],
   siPlain (askedByUpper resumeRequest) [inRrc inactiveState] [] [resumeStart] ++ siPlain (askedByUpper resumeRequest) [setupEssentialSi] [resumeStart]]
def resumeOccasionsSubject : Subject where
  title := "When a resumption starts"
  members := [⟨resumeSidelinkOnly.watch⟩, ⟨resumeForRelays.watch⟩, ⟨resumeTellsSdtCase.watch⟩, ⟨resumeForMulticast.watch⟩, ⟨resumeOnRequest.watch⟩, ⟨resumeNotWithoutSi.watch⟩]
  scenario := resumeOccasionsScenario
  together := Or.inr (by decide +kernel)

def resumeWantedFacts : List Act := [inRrc inactiveState, setupEssentialSi, rejectUpperResume, setupCategoryGiven, setupNsagGiven, givenByUpper resumeCause "mo-Data", timerRuns t345, configuredWith "overheatingAssistanceConfig"]
/-- Upper layers ask a UE for the resumption, which goes up to the request. -/
def resumeStepsScenario : List Event := siCourse
  [siPlay (askedByUpper resumeRequest) resumeWantedFacts (resumeAccessCases ++ [(setupNsagApplied, siAlways), (rejectPendingRna, fun _ => false)] ++ resumeDropCases ++ resumeSetupCases ++ resumePrepares ++ resumeRequestCases) resumeExampleValues
     [resumeStart, resumeCalculatesMac resumeMacInput resumeStoredKey resumeStoredAlgorithm (2 ^ 32 - 1) 31 1] [{ name := rrcResumeRequest, fields := [(sib1ResumeIdentity, "s"), ("resumeMAC-I", "beef"), (resumeCause, "mo-Data")] }]]
def resumeStepsSubject : Subject where
  title := "Initiation of a resumption, up to the request"
  members := [⟨resumeChecksAccess.watch⟩, ⟨resumeAppliesNsag.watch⟩, ⟨resumeDropsAssistance.watch⟩, ⟨resumeSetsUp.watch⟩, ⟨resumeSubmits.watch⟩, ⟨resumePreparesRequest.watch⟩]
  scenario := resumeStepsScenario
  together := Or.inr (by decide +kernel)

/-- A UE sends the request, whose first transmission starts T319a for SDT; another finds its RNA update barred. -/
def resumeRequestScenario : List Event := siCourse
  [siPlain (askedByUpper resumeRequest) (sdtOngoing :: resumeWantedFacts) ([resumeStart, resumeCalculatesMac resumeMacInput resumeStoredKey resumeStoredAlgorithm (2 ^ 32 - 1) 31 1] ++ resumeAfterKeys ++ [resumeExample "mo-Data"]) [rejectPendingRna] resumeExampleValues ++
     uponCause resumeFirstSent [starts t319a],
   siPlain (expires t380) [inRrc inactiveState, setupEssentialSi, rejectRnaUpdate] [resumeStart, resumeIsBarred, rejectPendingRna] [starts t319, idleRnaFalse, submission rrcResumeRequest]]
def resumeRequestSubject : Subject where
  title := "The request to resume, and a barred attempt"
  members := [⟨resumeCauseSet.watch⟩, ⟨resumeIdentitySet.watch⟩, ⟨resumeMacSet.watch⟩, ⟨resumeMacCalculation.watch⟩, ⟨resumeSubmitsLast.watch⟩, ⟨resumeStartsT319a.watch⟩, ⟨resumeTimersOnlyThen.watch⟩, ⟨resumeKeepsPendingRna.watch⟩, ⟨resumeEndsWhenBarred.watch⟩]
  scenario := resumeRequestScenario
  together := Or.inr (by decide +kernel)

/-- UEs wait for the answer, one of them with a RedCap initial BWP without CD-SSB; T319 expires for a relay UE, which then tells its remote UEs; SDT fails for another; two days later a third drops its reports. -/
def resumeFailureScenario : List Event := siCourse
  [siPlain (meetsInRrc "measurement occasion") [inRrc inactiveState, timerRuns t319, setupReselectionDue] [setupKeepsReselecting, resumeReselects],
   siPlain (meetsInRrc "measurement occasion") [inRrc inactiveState, timerRuns t319, setupRedCapWithoutCdSsb] [setupKeepsReselecting],
   siPlay (expires t319) [inRrc inactiveState, timerRuns t319, relayUe, establishmentMultipleCef, establishmentReportHeld, establishmentReportOurs, establishmentRoomInList] (resumeExpiryCases ++ [(actsAs "5.8.9.10", siAlways)]),
   siPlain resumeRlcFails [inRrc inactiveState, sdtOngoing] [sdtOver, resumeToIdle], siPlain (meetsInRrc "time passing") [resumeTwoDaysOn] [establishmentDiscardsReports]]
def resumeFailureSubject : Subject where
  title := "Waiting for the answer, and failure of a resumption"
  members := [⟨resumeKeepsMeasuring.watch⟩, ⟨resumeReselectsWhenDue.watch⟩, ⟨resumeRedCapMayReselect.watch⟩, ⟨resumeExpires.watch⟩, ⟨resumeRelayTells.watch⟩, ⟨resumeFailsToIdle.watch⟩, ⟨resumeMayDiscardOld.watch⟩]
  scenario := resumeFailureScenario
  together := Or.inr (by decide +kernel)

/-- RRCResume reaches a UE whose T319 and T302 run, with an SCG, measurement gaps to report and an application layer configuration to keep. -/
def resumeReceptionScenario : List Event :=
  let m : RrcMessage := { name := rrcResume, fields := [("mrdc-SecondaryCellGroup", "nr-SCG"), ("needForGapsConfigNR", setupValue), ("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] }
  siCourse [siPlay (receivesRrc m) [inRrc inactiveState, timerRuns t319, timerRuns t302, appLayerWithIdle, resumeSuspended "all suspended DRBs"] (resumeContextCases ++ resumeFieldCases ++ resumeConnectCases ++ [(resumeReportsIdleLogs, siAlways)])]
def resumeReceptionSubject : Subject where
  title := "Reception of RRCResume"
  members := [⟨resumeLeavesInactive.watch⟩, ⟨resumeAppliesFields.watch⟩, ⟨resumeEntersConnected.watch⟩, ⟨resumeReportsAppLayer.watch⟩]
  scenario := resumeReceptionScenario
  together := Or.inr (by decide +kernel)

/-- UEs in RRC_INACTIVE change cell, during the resumption or while they transmit SRS; one is rejected; T380 expires for one; one camps on an acceptable cell; one cannot comply with RRCResume. -/
def resumeOtherEndsScenario : List Event := siCourse
  [siPlay establishmentReselection [inRrc inactiveState, timerRuns t319] resumeNewCellCases, siPlay establishmentReselection [inRrc inactiveState, setupEssentialSi, resumePreList, resumeSrsGoing] resumeNewCellCases,
   siPlain (askedByUpper resumeRequest) [inRrc inactiveState] [submitsNamed rrcResumeRequest] ++ siTurn (receivesRrc { name := rrcReject }) [] resumeAnswerCases,
   siPlain (expires t380) [inRrc inactiveState, setupEssentialSi] [resumeRnaStart], siPlain resumeCampsLimited [inRrc inactiveState] [goesToIdle causeOther], siPlain (receivesRrc { name := rrcResume }) [inRrc inactiveState, resumeUnable] [resumeToIdle]]
def resumeOtherEndsSubject : Subject where
  title := "New cells, other answers, RNA updates and ends of RRC_INACTIVE"
  members := [⟨resumeOnNewCell.watch⟩, ⟨resumeOtherAnswers.watch⟩, ⟨resumeForRna.watch⟩, ⟨resumeLeavesForOther.watch⟩, ⟨resumeCannotComply.watch⟩]
  scenario := resumeOtherEndsScenario
  together := Or.inr (by decide +kernel)

/-! ## RRCResumeComplete -/

/-- An RRCResume that asks for much, what the UE then knows, and the answer that says it all. -/
def resumeFullAsked : List (String × String) :=
  [("idleModeMeasurementReq", "true"), ("reselectionMeasurementReq", "true"), ("needForGapsConfigNR", setupValue), ("needForInterruptionConfigNR", "enabled"), ("assisted-SSB-MTC-MG-Config", setupValue), ("mrdc-SecondaryCellGroup", "nr-SCG"), ("reportUplinkTxDirectCurrent", "true")]
def resumeFullFacts : List Act :=
  [inRrc inactiveState, resumeNasGiven, resumePlmnGiven, resumeUplinkCell "0", resumeNrIdleResults, resumeIdleDuration, setupSigLogType, timerRuns t330, setupRlfHere, setupRplmnInRlf, setupSpeedPars, setupFlightPath, resumeServes "0", resumePredicts "1" "4", resumeLocationKnown]
def resumeFullValues : List (String × String) :=
  [("measReportIdleNR of VarMeasIdleReport", "r1"), ("NR measurement results of cell re-selection", "r2"), (setupMobilityBefore, "normal"), ("intraFreq-needForGap of 0", "no-gap"), ("intraFreq-needForInterruption of 0", "no-interruption"), ("applicabilityStatus of 1 4", "applicable"), (resumeClosest, "2")]
def resumeFullFields : List (String × String) :=
  [("dedicatedNAS-Message", present), ("selectedPLMN-Identity", "plmn-IdentityInfoList"), ("uplinkTxDirectCurrentList", "0"), ("measResultIdleNR", "r1"), ("measResultReselectionNR", "r2"), ("nr-SCG-Response", rrcReconfigurationComplete), ("sigLogMeasConfigAvailable", "true"),
   ("rlf-InfoAvailable", present), ("mobilityState", "normal"), ("flightPathInfoAvailable", "true"), ("NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap"), ("needForInterruptionInfoNR", present),
   ("intraFreq-needForInterruption", "0"), ("intraFreq-needForInterruption of 0", "no-interruption"), ("applicabilityReportList", "1"), ("applicabilityInfoReportList of 1", "4"), ("applicabilityStatus of 1 4", "applicable"), ("assisted-SSB-MTC-MG-Report", "2")]
/-- The UE answers this RRCResume, removes measIdleValidityDuration, and discards VarMeasIdleReport once the answer is delivered. -/
def resumeCompleteScenario : List Event := siCourse
  [siPlain (receivesRrc { name := rrcResume, fields := resumeFullAsked }) resumeFullFacts [resumeForgetsDuration, submitsRrc { name := rrcResumeComplete, fields := resumeFullFields }] [resumeForgetsIdleReport] resumeFullValues ++ uponCause resumeDelivered [resumeForgetsIdleReport]]
def resumeCompleteSubject : Subject where
  title := "RRCResumeComplete: network, measurements and the secondary cell group"
  members := [⟨resumeCompleteNas.watch⟩, ⟨resumeCompleteTxDc.watch⟩, ⟨resumeCompleteIdleResults.watch⟩, ⟨resumeRemovesDuration.watch⟩, ⟨resumeDropsIdleReport.watch⟩, ⟨resumeCompleteReselection.watch⟩, ⟨resumeCompleteMeasAvailable.watch⟩, ⟨resumeCompleteScg.watch⟩]
  scenario := resumeCompleteScenario
  together := Or.inr (by decide +kernel)
def resumeCompleteReportsSubject : Subject where
  title := "RRCResumeComplete: reports, gaps, predictions and locations"
  members := [⟨resumeCompleteLogs.watch⟩, ⟨resumeCompleteReports.watch⟩, ⟨resumeCompleteStatus.watch⟩, ⟨resumeCompleteGaps.watch⟩, ⟨resumeCompleteInterruption.watch⟩, ⟨resumeCompleteApplicability.watch⟩, ⟨resumeCompleteLocations.watch⟩]
  scenario := resumeCompleteScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
