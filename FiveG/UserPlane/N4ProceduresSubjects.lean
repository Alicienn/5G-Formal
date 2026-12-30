import FiveG.UserPlane.N4Procedures

/-! The rules of `N4Procedures.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def n4ProceduresCourse1 : List Event := [
  n4Says 1 "smf" .givesDnnAndSnssai [.establishingN4Session, .upfSupportsExposure] true,
  n4Says 2 "upf" .reportsTrafficStart [.detectionRequested, .trafficStarts] true,
  n4Says 3 "upf" .reportsTrafficStop [.detectionRequested, .trafficStops] true,
  n4Says 4 "upf" .reportsFirstDownlinkOfFlow [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers] true,
  n4Says 5 "upf" .reportsTheDscp [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession] true,
  n4Says 6 "upf" .reportsInactivity [.inactivityTimerGiven, .noTransferDuringTimer] true,
  n4Says 7 "upf" .givesTscInformation [.tscInformationAvailable] true,
  n4Says 8 "upf" .reportsDiscardedDownlink [.discardDetectionRequested, .firstDiscardAfterBuffering] true,
  n4Says 9 "upf" .reportsBufferedDownlink [.bufferedDetectionRequested, .firstBuffered] true,
  n4Says 10 "upf" .reportsN6Parameters [.n6MeasurementRequested] true,
  n4Says 11 "upf" .reportsTrafficStart [.eventNotRequested] false,
  n4Says 12 "upf" .reportsTrafficStop [.eventNotRequested] false,
  n4Says 13 "upf" .reportsDiscardedDownlink [.eventNotRequested] false,
  n4Says 14 "upf" .reportsBufferedDownlink [.eventNotRequested] false,
  n4Says 15 "upf" .reportsN6Parameters [.eventNotRequested] false,
  n4Says 16 "upf" .reportsInactivity [.noInactivityTimer] false,
  n4Says 17 "smf" .exchangesFeatures [.associationProcedure] true,
  n4Says 18 "smf" .supportsUpfInitiatedSetup [] true,
  n4Says 19 "smf" .initiatesSetupFromUpf [.beforeFirstSession] true,
  n4Says 20 "smf" .omitsTimeDomain [.asksClockDrift] true,
  n4Says 21 "smf" .asksN6DelayInSetup [] true,
  n4Says 22 "smf" .givesN6DelayInUpdate [] true,
  n4Says 23 "smf" .initiatesUpdate [.featuresOrResourcesChange] true,
  n4Says 24 "smf" .initiatesRelease [.endingAssociation] true,
  n4Says 25 "smf" .reportsN6DelayByNodeReport [] true,
  n4Says 26 "smf" .associatesWithoutFteidAllocation [.upfWithoutFteidAllocation] false,
  n4Says 27 "smf" .answersSetup [.setupRequestReceived] true,
  n4Says 28 "smf" .reportsDriftForAllDomains [.driftAskedWithoutDomain] true,
  n4Says 29 "smf" .modifiesByUpdate [.modifyingAssociation] true,
  n4Says 30 "smf" .terminatesByRelease [.endingAssociation] true,
  n4Says 31 "smf" .reportsByNodeReport [.informationOfNoSession] true,
  n4Says 32 "smf" .givesPfdsForNewRule [.pccRuleForNewAppId] true,
  n4Says 33 "smf" .pausesCharging [.pauseTriggerMet] true,
  n4Says 34 "smf" .stopsChargingCollection [.pausing, .usageReportingConfigured] true,
  n4Says 35 "smf" .stopsChargingOnStartPause [.startPauseReceived] true,
  n4Says 36 "smf" .resumesCharging [.stopPauseReceived] true,
  n4Says 37 "smf" .triggersDataNotification [.downlinkPacketsArrive] true,
  n4Says 38 "smf" .unpausesCharging [.chargingPaused, .updateOrReachability] true,
  n4Says 39 "smf" .limitsDownlinkRate [.pausing] true,
  n4Says 40 "smf" .enablesPauseForVsmf [.homeRouted] true
]

def n4ProceduresSubject1 : Subject where
  title := "23.502: N4 procedures"
  members := [⟨establishmentShouldNameTheSlice.watch⟩, ⟨sessionEventsAreReportedWhenAsked.watch⟩, ⟨sessionEventsNeedARequest.watch⟩, ⟨associationOptions.watch⟩, ⟨associationShouldNeedFteids.watch⟩, ⟨associationProceduresAreUsed.watch⟩, ⟨pfdsFollowNewPccRules.watch⟩, ⟨chargingIsPausedAndResumed.watch⟩, ⟨pauseOptions.watch⟩]
  scenario := n4ProceduresCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
