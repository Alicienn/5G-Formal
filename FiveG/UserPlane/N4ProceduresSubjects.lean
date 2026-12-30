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
  n4Says 25 "smf" .associatesWithoutFteidAllocation [.upfWithoutFteidAllocation] false,
  n4Says 26 "smf" .answersSetup [.setupRequestReceived] true,
  n4Says 27 "smf" .reportsDriftForAllDomains [.driftAskedWithoutDomain] true,
  n4Says 28 "smf" .modifiesByUpdate [.modifyingAssociation] true,
  n4Says 29 "smf" .terminatesByRelease [.endingAssociation] true,
  n4Says 30 "smf" .reportsByNodeReport [.informationOfNoSession] true,
  n4Says 31 "smf" .givesPfdsForNewRule [.pccRuleForNewAppId] true,
  n4Says 32 "smf" .pausesCharging [.pauseTriggerMet] true,
  n4Says 33 "smf" .stopsChargingCollection [.pausing, .usageReportingConfigured] true,
  n4Says 34 "smf" .stopsChargingOnStartPause [.startPauseReceived] true,
  n4Says 35 "smf" .stopsChargingCollection [.startPauseReceived, .usageReportingConfigured] true,
  n4Says 36 "smf" .resumesCharging [.stopPauseReceived] true,
  n4Says 37 "smf" .triggersDataNotification [.downlinkPacketsArrive] true,
  n4Says 38 "smf" .unpausesCharging [.chargingPaused, .updateOrReachability] true,
  n4Says 39 "smf" .limitsDownlinkRate [.pausing] true,
  n4Says 40 "smf" .enablesPauseForVsmf [.homeRouted] true,
  n4Says 41 "smf" .establishesN4Session [.sessionNeeded] true,
  n4Says 42 "smf" .modifiesN4Session [.sessionParametersChange] true,
  n4Says 43 "smf" .releasesN4Session [.contextToRemove] true,
  n4Says 44 "smf" .turnsToTheTrigger [.n4ProcedureDone] true,
  n4Says 45 "smf" .acknowledgesSessionReport [.sessionReportReceived] true,
  n4Says 46 "smf" .passesQosReports [.qosReportReceived] true,
  n4Says 47 "smf" .setsAssociationUp [.firstSessionOnUpf] true,
  n4Says 48 "smf" .acknowledgesNodeReport [.nodeReportReceived] true,
  n4Says 49 "smf" .removesPfds [.cachingTimerExpired, .noActiveRule] true,
  n4Says 50 "smf" .passesPfdUpdate [.pfdUpdateReceived, .activeRuleInUpf] true,
  n4Says 51 "upf" .answersSessionRequest [.sessionRequestReceived] true,
  n4Says 52 "upf" .updatesN4Context [.modificationRequestReceived] true,
  n4Says 53 "upf" .removesN4Context [.releaseRequestReceived] true,
  n4Says 54 "upf" .appliesPfds [.pfdRequestReceived] true
]

def n4ProceduresSubject1 : Subject where
  title := "23.502: N4 procedures"
  members := [⟨sessionEventsAreReportedWhenAsked.watch⟩, ⟨sessionEventsNeedARequest.watch⟩, ⟨associationOptions.watch⟩, ⟨associationShouldNeedFteids.watch⟩, ⟨associationProceduresAreUsed.watch⟩, ⟨pfdsFollowNewPccRules.watch⟩, ⟨chargingIsPausedAndResumed.watch⟩, ⟨pauseOptions.watch⟩, ⟨smfRunsTheN4Procedures.watch⟩, ⟨upfFollowsTheN4Requests.watch⟩]
  scenario := n4ProceduresCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
