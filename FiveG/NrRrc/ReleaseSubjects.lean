import FiveG.NrRrc.Idle
import FiveG.NrRrc.Story

/-! Rules of 5.3.8 and 5.3.11 that a UE and its network respect together, each subject with a scenario.
The 60 ms of an RRCRelease count here, so the scenarios give each part its time, in microseconds. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act Saying say starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-- Events of one node, numbered from `first`, all at this time. -/
def releaseRun (first time : Nat) (node : String) (l : List (Saying × Act)) : List Event :=
  l.zipIdx.map fun ((s, a), i) => say s (first + i) time node a

/-- The network releases with suspension a UE with SRB2 and a DRB, and redirects it. A first UE without AS security gets an RRCRelease, waits, and acts when lower layers acknowledge its receipt, before 60 ms. -/
def releaseDelayScenario : List Event :=
  releaseRun 1 0 "NW" (aNetwork ++ knowing [inConnected, srb2Up, drbUp] ++
    uponCause (receivesRrc { name := ueAssistanceInformation }) [submitsRrc (releaseMsg [(suspendConfig, present), (redirectedCarrierInfo, "nr")])] ++ settling) ++
  releaseRun 20 0 "UE" (aUe ++ knowing [inConnected, timerRuns t316, timerRuns t350]) ++
  releaseRun 30 1000 "UE" (uponCause (receivesRrc (releaseMsg [(waitTime, "10"), (cellReselectionPriorities, present)])) [] [stops t350]) ++
  releaseRun 40 20000 "UE" (uponCause (toldByLower releaseAcknowledged) [stops t350, stops t316, releaseClearsRlfReport, releaseIgnoresFields, goesToIdle causeOther]
    [releaseSetsElapsedT316, releaseStoresPriorities] ++ settling)

def releaseDelaySubject : Subject where
  title := "RRCRelease: the network, the delay, and the steps before suspendConfig without AS security"
  members := [⟨releaseSuspendNeedsBearers.watch⟩, ⟨releaseMayRedirect.watch⟩, ⟨releaseWaits.watch⟩, ⟨releaseInTime.watch⟩, ⟨releaseMayActOnAck.watch⟩, ⟨releaseStopsTimers.watch⟩,
    ⟨releaseT316Report.watch⟩, ⟨releaseT316NotOther.watch⟩, ⟨releaseIgnoresWithoutSecurity.watch⟩, ⟨releaseNothingElseWithoutSecurity.watch⟩]
  scenario := releaseDelayScenario
  together := Or.inr (by decide +kernel)

/-- A UE with AS security is redirected to E-UTRA with its own priorities, T320, a deprioritisation request and idle measurements; later T320 expires. A second UE gets a bare RRCRelease. -/
def releaseIdleFieldsScenario : List Event :=
  releaseRun 1 0 "UE" (aUe ++ knowing [inConnected, asSecurityOn, timerRuns t331, releaseDeprioritisationSupport]) ++
  releaseRun 10 1000 "UE" (uponCause (receivesRrc (releaseMsg [(redirectedCarrierInfo, "eutra"), (cnTypeField, "epc"), (cellReselectionPriorities, present), (t320Field, "min5"),
    (deprioritisationReq, present), (measIdleConfig, setupValue), ("validityAreaList", present)])) []) ++
  releaseRun 20 61000 "UE" (uponCause (meetsInRrc releaseDelayOver) [releaseCnTypeToUpper, releaseStoresPriorities, starts t320, starts t325, releaseStoresDeprioritisation,
    stops t331, actsAs "5.7.8.3", releaseStoresIdleDuration, starts t331, storing "validityAreaList in VarMeasIdleConfig", goesToIdle causeOther]
    [releaseAppliesBroadcastPriorities, releaseForEpsFallback]) ++
  releaseRun 40 400000 "UE" settling ++
  releaseRun 50 0 "UE2" (aUe ++ knowing [inConnected, asSecurityOn]) ++
  releaseRun 60 1000 "UE2" (uponCause (receivesRrc (releaseMsg [])) []) ++
  releaseRun 70 61000 "UE2" (uponCause (meetsInRrc releaseDelayOver) [releaseAppliesBroadcastPriorities, goesToIdle causeOther] [starts t325, starts t331] ++ settling)

def releaseIdleFieldsSubject : Subject where
  title := "RRCRelease to RRC_IDLE with AS security: redirection, priorities, deprioritisation, idle measurements"
  members := [⟨releaseGoesIdle.watch⟩, ⟨releaseRedirectToEutra.watch⟩, ⟨releasePriorities.watch⟩, ⟨releasePrioritiesNotOther.watch⟩, ⟨releaseDeprioritisation.watch⟩,
    ⟨releaseNoDeprioritisation.watch⟩, ⟨releaseStopsT331.watch⟩, ⟨releaseIdleMeasurementSetup.watch⟩, ⟨releaseRedirectNotOther.watch⟩, ⟨releaseIdleMeasurementNotOther.watch⟩]
  scenario := releaseIdleFieldsScenario
  together := Or.inr (by decide +kernel)

/-- A UE with AS security is suspended, with SDT, SRS for positioning in RRC_INACTIVE, t380 and resumeIndication, not in answer to a resume request. -/
def releaseSuspendScenario : List Event :=
  releaseRun 1 0 "UE" (aUe ++ knowing [inConnected, asSecurityOn]) ++
  releaseRun 10 1000 "UE" (uponCause (receivesRrc (releaseMsg [(suspendConfig, present), ("sdt-Config", present), (releaseSrsInactive, present), (t380Field, "rf8"), (resumeIndication, present)])) []) ++
  releaseRun 20 61000 "UE" (uponCause (meetsInRrc releaseDelayOver) [releaseMacReset, releaseAppliesSuspendConfig, considering "each DRB of sdt-DRB-List" "configured for SDT", releaseAppliesSrs,
    tellsMac "start inactivePosSRS-TimeAlignmentTimer", releaseRlcSrb1, releaseStoresContext, releaseStoresContainers, suspending "all SRBs and DRBs, but SRB0 and broadcast MRBs",
    starts t380, releaseSuspensionToUpper, entersRrc inactiveState, cellSelection, releaseAsPaged] [releaseSlRlcSrb1, releaseKeepsKeys, goesToIdle causeOther,
    tellsMac "start cg-SDT-TimeAlignmentTimer", actsAs "5.7.20", actsAs "5.10.3", starts t302, relaySelection] ++ settling)

def releaseSuspendSubject : Subject where
  title := "RRCRelease with suspendConfig: configuration, SRB1, context, bearers and last steps"
  members := [⟨releaseSuspendFirst.watch⟩, ⟨releaseSdtConfig.watch⟩, ⟨releaseSrsPositioning.watch⟩, ⟨releaseSrb1.watch⟩, ⟨releaseContext.watch⟩,
    ⟨releaseSuspendsBearers.watch⟩, ⟨releaseSuspendLast.watch⟩]
  scenario := releaseSuspendScenario
  together := Or.inr (by decide +kernel)

def releaseSuspendLimitsSubject : Subject where
  title := "RRCRelease with suspendConfig: what the UE leaves out"
  members := [⟨releaseSdtNotOther.watch⟩, ⟨releaseSrsNotOther.watch⟩, ⟨releaseSrb1NotOther.watch⟩, ⟨releaseContextNotOther.watch⟩, ⟨releaseSuspendLastNotOther.watch⟩,
    ⟨releaseNotIdleWhenSuspended.watch⟩, ⟨releaseNoWaitTime.watch⟩, ⟨releaseNoRelaySelection.watch⟩]
  scenario := releaseSuspendScenario
  together := Or.inr (by decide +kernel)

/-- An NCR-MT with periodic forwarding resources, an SL indirect path and a RAN visible application layer configuration is suspended with waitTime while T390 and T430 run. A second NCR-MT goes to RRC_IDLE on the expiry of T346g while T302 runs. -/
def releaseSharedScenario : List Event :=
  releaseRun 1 0 "UE" (aUe ++ knowing [inConnected, asSecurityOn, ncrMt, releaseFwdConfig, releasePeriodicFwd, slIndirectPath, appLayerWithIdle, (timerRuns t390).of [3], timerRuns t430]) ++
  releaseRun 20 1000 "UE" (uponCause (receivesRrc (releaseMsg [(suspendConfig, present), (waitTime, "16")])) []) ++
  releaseRun 30 61000 "UE" (uponCause (meetsInRrc releaseDelayOver) [ltmRelease, releaseRemovesCondReconfig, removesSecurityCellSet, removesCondTriggerMeasurements, releaseFwdPeriodic,
    ranVisibleForward, ranVisibleDiscard, ranVisibleProcedure, releasesSlIndirectIds, pc5ReleaseOfIndirectPath, starts t302, barringExceptZeroAndTwo, stops t390, alleviationActions,
    stops t430, entersRrc inactiveState, discardsCsiLogs] [ceaseForwarding] ++ settling) ++
  releaseRun 60 0 "UE2" (aUe ++ knowing [inConnected, ncrMt, timerRuns t302]) ++
  releaseRun 70 100000 "UE2" (uponCause (expires t346g) [goesToIdle causeOther, macReset, ceaseForwarding, stops t302, alleviationActions] ++ settling)

def releaseSharedSubject : Subject where
  title := "Steps that the suspension and the actions upon going to RRC_IDLE share"
  members := [⟨releaseCommonSteps.watch⟩, ⟨releaseForwarding.watch⟩, ⟨releaseForwardingNotOther.watch⟩, ⟨releaseRanVisible.watch⟩, ⟨releaseIndirectPaths.watch⟩,
    ⟨releaseWaitTime.watch⟩, ⟨releaseStopsT390.watch⟩, ⟨idleAlleviatesT302.watch⟩, ⟨releaseMayStopT430.watch⟩, ⟨releaseT346gIdle.watch⟩]
  scenario := releaseSharedScenario
  together := Or.inr (by decide +kernel)

/-- A UE in RRC_INACTIVE, paged by the core network, goes to RRC_IDLE with its timers, SDT, priorities and application layer configuration. A UE in RRC_CONNECTED goes to RRC_IDLE when DataInactivityTimer expires. -/
def releaseIdleScenario : List Event :=
  releaseRun 1 0 "UE" (aUe ++ knowing [inRrc inactiveState, timerRuns t302, timerRuns t320, timerRuns t325, timerRuns t380, sdtOngoing, releaseDedicatedPriorities,
    hasValue "pendingRNA-Update" "true", appLayerWithoutIdle, hasInfoIn "UE Inactive AS context"]) ++
  releaseRun 20 1000 "UE" (uponCause (receivesRrc { name := paging }) [goesToIdle causeOther, macReset, idleRnaFalse, stops t302, alleviationActions, idleDropsPriorities, stops t320,
    sdtOver, stops t380, discarding "UE Inactive AS context", idleToUpper causeOther, appLayerRelease, entersRrc idleState, cellSelection] [stops t325] ++ settling) ++
  releaseRun 50 0 "UE2" (aUe ++ knowing [inConnected]) ++
  releaseRun 60 1000 "UE2" (uponCause (toldByLower dataInactivityExpiry) [goesToIdle causeFailure, macReset, idleToUpper causeFailure] ++ settling)

def releaseIdleSubject : Subject where
  title := "UE actions upon going to RRC_IDLE"
  members := [⟨idleStopsTimers.watch⟩, ⟨idleKeepsTimers.watch⟩, ⟨idleStopsT302.watch⟩, ⟨idleStopsT320.watch⟩, ⟨idleFirstSteps.watch⟩, ⟨idleLeavesInactive.watch⟩,
    ⟨idleClears.watch⟩, ⟨idleTellsUpper.watch⟩, ⟨idleAppLayer.watch⟩, ⟨releaseInactivityIdle.watch⟩]
  scenario := releaseIdleScenario
  together := Or.inr (by decide +kernel)

/-- A UE is suspended and selects a cell; a UE capable of L2 U2N Remote UE goes to RRC_IDLE on the expiry of T346g, keeps its priorities and selects a relay, then T320 expires and, in RRC_IDLE, DataInactivityTimer too; a UE that selects an E-UTRA cell for EPS fallback for IMS voice does not enter RRC_IDLE. -/
def releaseEntryScenario : List Event :=
  releaseRun 1 0 "UE" (aUe ++ knowing [inConnected, asSecurityOn]) ++
  releaseRun 10 1000 "UE" (uponCause (receivesRrc (releaseMsg [(suspendConfig, present)])) []) ++
  releaseRun 20 61000 "UE" (uponCause (meetsInRrc releaseDelayOver) [entersRrc inactiveState, cellSelection] ++ settling) ++
  releaseRun 30 0 "UE2" (aUe ++ knowing [inConnected, remoteCapable]) ++
  releaseRun 40 1000 "UE2" (knowing [releaseDedicatedPriorities] ++ uponCause (expires t346g) [goesToIdle causeOther, entersRrc idleState, relaySelection] [idleDropsPriorities]) ++
  releaseRun 46 300000 "UE2" (uponCause (expires t320) [releaseDropsPriorities, releaseAppliesBroadcastPriorities] ++
    uponCause (toldByLower dataInactivityExpiry) [] [goesToIdle causeFailure] ++ settling) ++
  releaseRun 60 0 "UE3" (aUe ++ knowing [inConnected]) ++
  releaseRun 70 1000 "UE3" (uponCause idleEpsFallbackCell [goesToIdle causeOther] [entersRrc idleState, cellSelection] ++ settling)

def releaseEntrySubject : Subject where
  title := "Entering RRC_INACTIVE or RRC_IDLE, selecting a cell or a relay, and the priorities afterwards"
  members := [⟨releaseEntersInactive.watch⟩, ⟨idleEntersIdle.watch⟩, ⟨releaseSelectsCell.watch⟩, ⟨releaseMaySelect.watch⟩, ⟨idleStaysWhenExcepted.watch⟩,
    ⟨idleKeepsPriorities.watch⟩, ⟨releaseT320Expiry.watch⟩, ⟨releaseInactivityOnlyConnected.watch⟩]
  scenario := releaseEntryScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
