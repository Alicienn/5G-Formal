import FiveG.NrRrc.ReestMessages
import FiveG.NrRrc.Story

/-! The rules of the RRC connection re-establishment (38.331 5.3.7) that a UE respects together, each subject with its scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (story expires starts stops)

/-- A UE ready for the procedure initiates it on a radio link failure of the MCG, but not on an integrity failure found on RRCReestablishment itself. A UE with AS security but without a DRB goes to RRC_IDLE instead. -/
def reestInitiationScenario : List Event :=
  story 1 "UE1" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp] ++ uponCause (meetsInRrc reestRlfMcg) [reestInitiation] ++
    knowing [reestOnReestMessage] ++ uponCause (toldByLower integrityFailure (reestOnSrb 1)) [] [reestInitiation] ++ settling) ++
  story 30 "UE2" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up] ++ uponCause (meetsInRrc reestRlfMcg) [goesToIdle causeFailure] [reestInitiation] ++ settling)

def reestInitiationSubject : Subject where
  title := "Whether the UE initiates the re-establishment"
  members := [⟨reestInitiatesOnTrigger.watch⟩, ⟨reestOnlyOnTriggers.watch⟩, ⟨reestNotUnready.watch⟩, ⟨reestIdleInstead.watch⟩]
  scenario := reestInitiationScenario
  together := Or.inr (by decide +kernel)

/-- An NCR-MT with a DAPS bearer, without attemptCondReconfig or attemptLTM-Switch, initiates the procedure: it stops T310 and T342, releases delayBudgetReportingConfig and the source of the DAPS bearer, and selects a cell. -/
def reestUponInitiationScenario : List Event :=
  story 1 "UE" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp, ncrMt, timerRuns t310, timerRuns t342, configuredWith "delayBudgetReportingConfig", configuredWith "DAPS bearer"] ++
    uponCause (meetsInRrc reestRlfMcg) ([reestInitiation, stops t310, starts t311, macReset, reestSuspendAll, ltmRelease, releasing "delayBudgetReportingConfig", stops t342, discardsCsiLogs, ceaseForwarding] ++
      reestDapsDeeds ++ [cellSelection]) ++ settling)

def reestUponInitiationSubject : Subject where
  title := "What the UE releases when it initiates the re-establishment"
  members := [⟨reestInitiationTimersRule.watch⟩, ⟨reestReleasesConfigurations.watch⟩, ⟨reestSuspendsAtInitiation.watch⟩, ⟨reestReleasesOnInitiation.watch⟩, ⟨reestDapsSource.watch⟩]
  scenario := reestUponInitiationScenario
  together := Or.inr (by decide +kernel)

/-- Four UEs initiate the procedure: a Remote UE that releases its PC5-RRC connection and selects a relay, a Remote UE that keeps its relay, a UE capable of being Remote UE that selects a cell, and a UE that can only select a cell. -/
def reestSearchScenario : List Event :=
  story 1 "UE1" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp, remoteUe, reestReleasesPc5] ++ uponCause (meetsInRrc reestSidelinkRlf) [reestInitiation, pc5Release, relaySelection] [cellSelection] ++ settling) ++
  story 20 "UE2" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp, remoteUe] ++ uponCause (meetsInRrc reestSidelinkRlf) [reestInitiation, reestRelaySuitable, actsAs "5.3.7.3a"] ++ settling) ++
  story 40 "UE3" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp, remoteCapable] ++ uponCause (meetsInRrc reestRlfMcg) [reestInitiation, cellSelection] [relaySelection] ++ settling) ++
  story 60 "UE4" (aUe ++ knowing [inConnected, asSecurityOn, srb2Up, drbUp] ++ uponCause (meetsInRrc reestRlfMcg) [reestInitiation, cellSelection] ++ settling)

def reestSearchSubject : Subject where
  title := "Where the UE looks for a cell or a relay"
  members := [⟨reestRemoteReleasing.watch⟩, ⟨reestRemoteKeeping.watch⟩, ⟨reestCapableSelects.watch⟩, ⟨reestOthersSelectCell.watch⟩]
  scenario := reestSearchScenario
  together := Or.inr (by decide +kernel)

/-- Five UEs select something while T311 runs: a candidate of conditional reconfiguration, an LTM candidate, a cell that is both, a plain cell, and a relay that a Remote UE finds while it also searches for a cell. -/
def reestSelectionScenario : List Event :=
  story 1 "UE1" (aUe ++ knowing [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", reestChoCandidate] ++
    uponCause (meetsInRrc reestSuitableCell) [reestEssentialSi, stops t311, reestApplyCondReconfig, actsAs "5.3.5.3"] ++ settling) ++
  story 20 "UE2" (aUe ++ knowing [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptLTM-Switch", reestLtmCandidate, reestLtmSameServing, supporting "RLF-Report for MCG LTM cell switch"] ++
    uponCause (meetsInRrc reestSuitableCell) [reestEssentialSi, stops t311, reestLtmRecoveryCellId, actsAs "5.3.5.18.6"] ++ settling) ++
  story 40 "UE3" (aUe ++ knowing [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", configuredWith "attemptLTM-Switch", reestChoCandidate, reestLtmCandidate, reestLtmNoIds] ++
    uponCause (meetsInRrc reestSuitableCell) [reestEssentialSi, stops t311, actsAs "5.3.5.18.6"] [actsAs "5.3.5.3"] ++ settling) ++
  story 60 "UE4" (aUe ++ knowing [timerRuns t311] ++
    uponCause (meetsInRrc reestSuitableCell) [reestEssentialSi, stops t311, ltmRelease, starts t301, defaultL1, defaultMacCellGroup, ccchConfiguration, timeAlignmentCommon, actsAs "5.3.7.4"] ++ settling) ++
  story 80 "UE5" (aUe ++ knowing [remoteUe, timerRuns t311, reestCellSelecting] ++
    uponCause (meetsInRrc reestSuitableRelay) [reestEssentialSi, stops t311, reestStopsCellSelection, starts t301, srapIfNone, slRlc0Specified, srb0SdapPdcp, actsAs "5.3.7.4"] ++ settling)

def reestSelectionSubject : Subject where
  title := "What the UE does with the cell or relay it selects"
  members := [⟨reestSelectionSteps.watch⟩, ⟨reestChoRecovery.watch⟩, ⟨reestLtmRecovery.watch⟩, ⟨reestEitherRecovery.watch⟩, ⟨reestCellRequestSteps.watch⟩, ⟨reestRelayRequestSteps.watch⟩]
  scenario := reestSelectionScenario
  together := Or.inr (by decide +kernel)

/-- After a radio link failure, the UE prepares and submits RRCReestablishmentRequest from a suitable cell. -/
def reestRequestScenario : List Event :=
  story 1 "UE" (aUe ++ knowing [timerRuns t311, reestDueTo reestRlf] ++
    uponCause (meetsInRrc reestSuitableCell) [actsAs "5.3.7.4", reestCellIdInReport, reestablishing "PDCP for SRB1", reestablishing "RLC for SRB1", applying "default configuration of 9.2.1 for SRB1",
      tellsLower "suspend integrity protection and ciphering for SRB1", resuming "SRB1",
      submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", present), ("physCellId", present), ("shortMAC-I", present), (reestablishmentCause, "otherFailure")] }] ++ settling)

def reestRequestSubject : Subject where
  title := "RRCReestablishmentRequest"
  members := [⟨reestRequestCellId.watch⟩, ⟨reestRequestSteps.watch⟩, ⟨reestSubmitsRequest.watch⟩, ⟨reestRequestContent.watch⟩]
  scenario := reestRequestScenario
  together := Or.inr (by decide +kernel)

/-- Two UEs send their request and get RRCReestablishment. For the first, the check passes: it completes, tells it has an application layer configuration to report, and sends again its MBS interest. For the second, it fails. -/
def reestAnswerScenario : List Event :=
  story 1 "UE1" (aUe ++ uponCause (meetsInRrc reestSuitableCell) [submitsRrc { name := rrcReestablishmentRequest }] ++
    knowing [checkPasses, sibHas "SIB1" "nonServingCellMII", reestMbsLately, reestAppLayerUnsent] ++
    uponCause (receivesRrc { name := rrcReestablishment }) (reestFirstOnMessage ++ [tellsLower "resume integrity protection for SRB1 at once", tellsLower "resume ciphering for SRB1 at once",
      submitsRrc { name := rrcReestablishmentComplete, fields := [("measConfigReportAppLayerAvailable", present)] }, actsAs "5.9.4"]) ++ settling) ++
  story 40 "UE2" (aUe ++ uponCause (meetsInRrc reestSuitableCell) [submitsRrc { name := rrcReestablishmentRequest }] ++
    uponCause (receivesRrc { name := rrcReestablishment }) (reestFirstOnMessage ++ [goesToIdle causeFailure]) ++ settling)

def reestAnswerSubject : Subject where
  title := "RRCReestablishment and RRCReestablishmentComplete"
  members := [⟨reestMessageFirstSteps.watch⟩, ⟨reestCheckPassedSteps.watch⟩, ⟨reestSubmitsComplete.watch⟩, ⟨reestNoCompleteOnFailedCheck.watch⟩, ⟨reestCompleteFields.watch⟩, ⟨reestMbsInterestAgain.watch⟩]
  scenario := reestAnswerScenario
  together := Or.inr (by decide +kernel)

/-- A UE finds no cell before T311 expires after a radio link failure; another gets RRCSetup in answer to its request. -/
def reestEndScenario : List Event :=
  story 1 "UE1" (aUe ++ knowing [reestDueTo reestRlf] ++ uponCause (expires t311) [reestNoSuitableCell, goesToIdle causeFailure] ++ settling) ++
  story 20 "UE2" (aUe ++ uponCause (meetsInRrc reestSuitableCell) [submitsRrc { name := rrcReestablishmentRequest }] ++ uponCause (receivesRrc { name := rrcSetup }) [actsAs "5.3.3.4"] ++ settling)

def reestEndSubject : Subject where
  title := "How the re-establishment ends otherwise"
  members := [⟨reestEndsInIdle.watch⟩, ⟨reestT311NoCell.watch⟩, ⟨reestFallbackToSetup.watch⟩]
  scenario := reestEndScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
