import FiveG.UserPlane.N4Procedures

/-! The rules of `N4Procedures.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ProceduresCourse1 : List Event := [
  n4Says 1 "upf" .reportsTrafficStart [.detectionRequested, .trafficStarts] true,
  n4Says 2 "upf" .reportsTrafficStop [.detectionRequested, .trafficStops] true,
  n4Says 3 "upf" .reportsFirstDownlinkOfFlow [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers] true,
  n4Says 4 "upf" .reportsTheDscp [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession] true,
  n4Says 5 "upf" .reportsInactivity [.inactivityTimerGiven, .noTransferDuringTimer] true,
  n4Says 6 "upf" .givesTscInformation [.tscInformationAvailable] true,
  n4Says 7 "upf" .reportsDiscardedDownlink [.discardDetectionRequested, .firstDiscardAfterBuffering] true,
  n4Says 8 "upf" .reportsBufferedDownlink [.bufferedDetectionRequested, .firstBuffered] true,
  n4Says 9 "upf" .reportsN6Parameters [.n6MeasurementRequested] true,
  n4Says 10 "upf" .reportsTrafficStart [.eventNotRequested] false,
  n4Says 11 "upf" .reportsTrafficStop [.eventNotRequested] false,
  n4Says 12 "upf" .reportsDiscardedDownlink [.eventNotRequested] false,
  n4Says 13 "upf" .reportsBufferedDownlink [.eventNotRequested] false,
  n4Says 14 "upf" .reportsN6Parameters [.eventNotRequested] false,
  n4Says 15 "upf" .reportsInactivity [.noInactivityTimer] false,
  n4Says 16 "smf" .exchangesFeatures [.associationProcedure] true,
  n4Says 17 "smf" .supportsUpfInitiatedSetup [] true,
  n4Says 18 "smf" .initiatesSetupFromUpf [.beforeFirstSession] true,
  n4Says 19 "smf" .omitsTimeDomain [.asksClockDrift] true,
  n4Says 20 "smf" .asksN6DelayInSetup [] true,
  n4Says 21 "smf" .givesN6DelayInUpdate [] true,
  n4Says 22 "smf" .initiatesUpdate [.featuresOrResourcesChange] true,
  n4Says 23 "smf" .initiatesRelease [.endingAssociation] true,
  n4Says 24 "smf" .reportsN6DelayByNodeReport [] true,
  n4Says 25 "smf" .asksClockDriftBySetup [] true,
  n4Says 26 "smf" .updatesClockDrift [] true,
  n4Says 27 "smf" .reportsDriftByNodeReport [.driftDetected] true,
  n4Says 28 "smf" .managesSeveralSets [.pfdRequestDue] true,
  n4Says 29 "smf" .associatesWithoutFteidAllocation [.upfWithoutFteidAllocation] false,
  n4Says 30 "smf" .givesPfdsForNewRule [.pccRuleForNewAppId] true,
  n4Says 31 "smf" .pausesCharging [.pauseTriggerMet] true,
  n4Says 32 "smf" .stopsChargingCollection [.pausing, .usageReportingConfigured] true,
  n4Says 33 "smf" .stopsChargingOnStartPause [.startPauseReceived] true,
  n4Says 34 "smf" .stopsChargingCollection [.startPauseReceived, .usageReportingConfigured] true,
  n4Says 35 "smf" .resumesCharging [.stopPauseReceived] true,
  n4Says 36 "smf" .triggersDataNotification [.downlinkPacketsArrive] true,
  n4Says 37 "smf" .unpausesCharging [.chargingPaused, .updateOrReachability] true,
  n4Says 38 "smf" .limitsDownlinkRate [.pausing] true,
  n4Says 39 "smf" .enablesPauseForVsmf [.homeRouted] true,
  n4Says 40 "smf" .turnsToTheTrigger [.n4ProcedureDone] true,
  n4Says 41 "smf" .appliesSessionReport [.sessionReportReceived] true,
  n4Says 42 "smf" .passesQosReports [.qosReportReceived] true,
  n4Says 43 "smf" .passesPfdUpdate [.pfdUpdateReceived, .activeRuleInUpf] true,
  n4Says 44 "smf" .removesPfds [.cachingTimerExpired, .noActiveRule] true,
  n4Says 45 "upf" .updatesN4Context [.modificationRequestReceived] true,
  n4Says 46 "upf" .removesN4Context [.releaseRequestReceived] true,
  n4Says 47 "upf" .startsSessionProcedure [.bothSides] false
]

def n4ProceduresSubject1 : Subject where
  title := "23.502: N4 procedures"
  members := [⟨sessionEventsAreReportedWhenAsked.watch⟩, ⟨sessionEventsNeedARequest.watch⟩, ⟨associationOptions.watch⟩, ⟨associationShouldNeedFteids.watch⟩, ⟨pfdsFollowNewPccRules.watch⟩, ⟨chargingIsPausedAndResumed.watch⟩, ⟨pauseOptions.watch⟩, ⟨smfActsOnTheN4Session.watch⟩, ⟨expiredPfdsAreRemoved.watch⟩, ⟨modificationUpdatesTheContext.watch⟩, ⟨releaseRemovesTheContext.watch⟩, ⟨smfStartsTheSessionProcedures.watch⟩]
  scenario := n4ProceduresCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
