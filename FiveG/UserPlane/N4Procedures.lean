import FiveG.UserPlane.N4Events

/-! The rules of the procedures between the SMF and the UPF, 23.502 4.4: N4 session establishment, session level reports, association setup, update, release and report, PFD management and the pause of charging. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionEventsAreReportedWhenAsked.table : List (Line N4Deed N4Case) := [(.reportsTrafficStart, [.detectionRequested, .trafficStarts], []), (.reportsTrafficStop, [.detectionRequested, .trafficStops], []), (.reportsFirstDownlinkOfFlow, [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers], []), (.reportsTheDscp, [.firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession], []), (.reportsInactivity, [.inactivityTimerGiven, .noTransferDuringTimer], []), (.givesTscInformation, [.tscInformationAvailable], []), (.reportsDiscardedDownlink, [.discardDetectionRequested, .firstDiscardAfterBuffering], []), (.reportsBufferedDownlink, [.bufferedDetectionRequested, .firstBuffered], []), (.reportsN6Parameters, [.n6MeasurementRequested], [])]
/-- The UPF reports to the SMF, as the SMF asked: the start and the stop of traffic of a PDR with its rule ID; the first downlink packet of a QoS flow without a downlink tunnel while it buffers, with the flow and, for an IP session, the DSCP; the inactivity of the session for the period of the Inactivity Timer given; the TSC management information available; the first downlink packet of a PDR discarded after buffering, or buffered, with the rule ID; the N6 traffic parameters of a QoS flow. -/
abbrev sessionEventsAreReportedWhenAsked : Rule (Conduct N4Deed N4Case [.reportsTrafficStart, .reportsTrafficStop, .reportsFirstDownlinkOfFlow, .reportsTheDscp, .reportsInactivity, .givesTscInformation, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters]) where
  sources := [⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionEventsAreReportedWhenAsked.table = true
  demands x := x.done = true
  respected := ⟨.reportsTrafficStart, [.detectionRequested, .trafficStarts], true⟩
  broken := ⟨.reportsTrafficStart, [.detectionRequested, .trafficStarts], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionEventsAreReportedWhenAsked.watch : Watch sessionEventsAreReportedWhenAsked where read := n4Conducts [.reportsTrafficStart, .reportsTrafficStop, .reportsFirstDownlinkOfFlow, .reportsTheDscp, .reportsInactivity, .givesTscInformation, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def sessionEventsNeedARequest.table : List (Line N4Deed N4Case) := [(.reportsTrafficStart, [.eventNotRequested], [.detectionRequested]), (.reportsTrafficStop, [.eventNotRequested], [.detectionRequested]), (.reportsDiscardedDownlink, [.eventNotRequested], [.discardDetectionRequested]), (.reportsBufferedDownlink, [.eventNotRequested], [.bufferedDetectionRequested]), (.reportsN6Parameters, [.eventNotRequested], [.n6MeasurementRequested]), (.reportsInactivity, [.noInactivityTimer], [.inactivityTimerGiven])]
/-- The UPF does not report the start or stop of traffic, discarded or buffered downlink traffic, nor N6 traffic parameters, when the SMF did not ask for it, nor inactivity without an Inactivity Timer. -/
abbrev sessionEventsNeedARequest : Rule (Conduct N4Deed N4Case [.reportsTrafficStart, .reportsTrafficStop, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters, .reportsInactivity]) where
  sources := [⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called sessionEventsNeedARequest.table = true
  demands x := x.done = false
  respected := ⟨.reportsTrafficStart, [.eventNotRequested], false⟩
  broken := ⟨.reportsTrafficStart, [.eventNotRequested], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionEventsNeedARequest.watch : Watch sessionEventsNeedARequest where read := n4Conducts [.reportsTrafficStart, .reportsTrafficStop, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters, .reportsInactivity]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def associationOptions.table : List (Line N4Deed N4Case) := [(.exchangesFeatures, [.associationProcedure], []), (.supportsUpfInitiatedSetup, [], []), (.initiatesSetupFromUpf, [.beforeFirstSession], []), (.omitsTimeDomain, [.asksClockDrift], []), (.asksN6DelayInSetup, [], []), (.givesN6DelayInUpdate, [], []), (.initiatesUpdate, [.featuresOrResourcesChange], []), (.initiatesRelease, [.endingAssociation], []), (.reportsN6DelayByNodeReport, [], []), (.asksClockDriftBySetup, [], []), (.updatesClockDrift, [], []), (.reportsDriftByNodeReport, [.driftDetected], []), (.managesSeveralSets, [.pfdRequestDue], [])]
/-- The SMF and the UPF may tell each other what they support in the association procedures and may support associations set up by the UPF, the UPF then starting the setup before its first N4 session; the SMF may leave out the Time domain number when it asks for the clock drift report, and may ask for N6 delay measurements in the setup and provide their assistance information in an update; it may ask for the clock drift in the setup and change this in an update; either node may start an update when the features or resources of the UP function change, and either may start the release; the UPF may report N6 delay measurements and the clock drift with the N4 Report procedure; one PFD management request may be about several Application Identifiers. -/
abbrev associationOptions : Rule (Conduct N4Deed N4Case [.exchangesFeatures, .supportsUpfInitiatedSetup, .initiatesSetupFromUpf, .omitsTimeDomain, .asksN6DelayInSetup, .givesN6DelayInUpdate, .initiatesUpdate, .initiatesRelease, .reportsN6DelayByNodeReport, .asksClockDriftBySetup, .updatesClockDrift, .reportsDriftByNodeReport, .managesSeveralSets]) where
  sources := [⟨"23.502", "4.4.3.1"⟩, ⟨"23.502", "4.4.3.2"⟩, ⟨"23.502", "4.4.3.3"⟩, ⟨"23.502", "4.4.3.4"⟩, ⟨"23.502", "4.4.3.5"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called associationOptions.table = true
  demands x := x.done = true
  respected := ⟨.exchangesFeatures, [.associationProcedure], true⟩
  broken := ⟨.exchangesFeatures, [.associationProcedure], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationOptions.watch : Watch associationOptions where read := n4Conducts [.exchangesFeatures, .supportsUpfInitiatedSetup, .initiatesSetupFromUpf, .omitsTimeDomain, .asksN6DelayInSetup, .givesN6DelayInUpdate, .initiatesUpdate, .initiatesRelease, .reportsN6DelayByNodeReport, .asksClockDriftBySetup, .updatesClockDrift, .reportsDriftByNodeReport, .managesSeveralSets]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def associationShouldNeedFteids.table : List (Line N4Deed N4Case) := [(.associatesWithoutFteidAllocation, [.upfWithoutFteidAllocation], [])]
/-- The SMF sets up no N4 association with a UPF that cannot allocate F-TEIDs. -/
abbrev associationShouldNeedFteids : Rule (Conduct N4Deed N4Case [.associatesWithoutFteidAllocation]) where
  sources := [⟨"23.502", "4.4.3.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.called associationShouldNeedFteids.table = true
  demands x := x.done = false
  respected := ⟨.associatesWithoutFteidAllocation, [.upfWithoutFteidAllocation], false⟩
  broken := ⟨.associatesWithoutFteidAllocation, [.upfWithoutFteidAllocation], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationShouldNeedFteids.watch : Watch associationShouldNeedFteids where read := n4Conducts [.associatesWithoutFteidAllocation]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdsFollowNewPccRules.table : List (Line N4Deed N4Case) := [(.givesPfdsForNewRule, [.pccRuleForNewAppId], [])]
/-- When a PCC rule comes for an Application Identifier whose PFDs the UPF lacks, the SMF gives them, retrieving them from the NEF (PFDF) if it has none cached. -/
abbrev pfdsFollowNewPccRules : Rule (Conduct N4Deed N4Case [.givesPfdsForNewRule]) where
  sources := [⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pfdsFollowNewPccRules.table = true
  demands x := x.done = true
  respected := ⟨.givesPfdsForNewRule, [.pccRuleForNewAppId], true⟩
  broken := ⟨.givesPfdsForNewRule, [.pccRuleForNewAppId], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsFollowNewPccRules.watch : Watch pfdsFollowNewPccRules where read := n4Conducts [.givesPfdsForNewRule]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def chargingIsPausedAndResumed.table : List (Line N4Deed N4Case) := [(.pausesCharging, [.pauseTriggerMet], []), (.stopsChargingCollection, [.pausing, .usageReportingConfigured], []), (.stopsChargingOnStartPause, [.startPauseReceived], []), (.stopsChargingCollection, [.startPauseReceived, .usageReportingConfigured], []), (.resumesCharging, [.stopPauseReceived], []), (.triggersDataNotification, [.downlinkPacketsArrive], []), (.unpausesCharging, [.chargingPaused, .updateOrReachability], [])]
/-- When the trigger is met under operator policies, the SMF pauses the charging, changing the URRs in the UPFs with Usage Reporting so that collection for charging stops. The H-SMF stops charging and usage monitoring on a Start Pause of Charging indication, has its UPF stop the collection too, and resumes on a Stop one. Downlink packets at the UPF without an N3 tunnel lead to Data Notifications in any case, and an SMF that paused takes the charging as unpaused on an UpdateSMContext request or a reachability notification. -/
abbrev chargingIsPausedAndResumed : Rule (Conduct N4Deed N4Case [.pausesCharging, .stopsChargingCollection, .stopsChargingOnStartPause, .resumesCharging, .triggersDataNotification, .unpausesCharging]) where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .must
  actors := ["SMF", "H-SMF", "V-SMF", "UPF", "V-UPF"]
  applies x := x.called chargingIsPausedAndResumed.table = true
  demands x := x.done = true
  respected := ⟨.pausesCharging, [.pauseTriggerMet], true⟩
  broken := ⟨.pausesCharging, [.pauseTriggerMet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIsPausedAndResumed.watch : Watch chargingIsPausedAndResumed where read := n4Conducts [.pausesCharging, .stopsChargingCollection, .stopsChargingOnStartPause, .resumesCharging, .triggersDataNotification, .unpausesCharging]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pauseOptions.table : List (Line N4Deed N4Case) := [(.limitsDownlinkRate, [.pausing], []), (.enablesPauseForVsmf, [.homeRouted], [])]
/-- While pausing, the SMF may ask the UPF to limit the downlink rate; in home routed roaming the H-SMF may tell the V-SMF that the pause is enabled for the PDU session. -/
abbrev pauseOptions : Rule (Conduct N4Deed N4Case [.limitsDownlinkRate, .enablesPauseForVsmf]) where
  sources := [⟨"23.502", "4.4.4"⟩]
  strength := .may
  actors := ["SMF", "H-SMF"]
  applies x := x.called pauseOptions.table = true
  demands x := x.done = true
  respected := ⟨.limitsDownlinkRate, [.pausing], true⟩
  broken := ⟨.limitsDownlinkRate, [.pausing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseOptions.watch : Watch pauseOptions where read := n4Conducts [.limitsDownlinkRate, .enablesPauseForVsmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfActsOnTheN4Session.table : List (Line N4Deed N4Case) := [(.turnsToTheTrigger, [.n4ProcedureDone], []), (.appliesSessionReport, [.sessionReportReceived], []), (.passesQosReports, [.qosReportReceived], []), (.passesPfdUpdate, [.pfdUpdateReceived, .activeRuleInUpf], [])]
/-- After an N4 session procedure, the SMF turns to the function that triggered it. It applies a session report to its PDU session, passes the QoS monitoring reports to their target, and passes on the updates of the PFDs of an Application Identifier while the UPF has an active PCC rule for it. -/
abbrev smfActsOnTheN4Session : Rule (Conduct N4Deed N4Case [.turnsToTheTrigger, .appliesSessionReport, .passesQosReports, .passesPfdUpdate]) where
  sources := [⟨"23.502", "4.4.1.2"⟩, ⟨"23.502", "4.4.1.3"⟩, ⟨"23.502", "4.4.1.4"⟩, ⟨"23.502", "4.4.2.2"⟩, ⟨"23.502", "4.4.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfActsOnTheN4Session.table = true
  demands x := x.done = true
  respected := ⟨.turnsToTheTrigger, [.n4ProcedureDone], true⟩
  broken := ⟨.turnsToTheTrigger, [.n4ProcedureDone], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfActsOnTheN4Session.watch : Watch smfActsOnTheN4Session where read := n4Conducts [.turnsToTheTrigger, .appliesSessionReport, .passesQosReports, .passesPfdUpdate]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def expiredPfdsAreRemoved.table : List (Line N4Deed N4Case) := [(.removesPfds, [.cachingTimerExpired, .noActiveRule], [])]
/-- When the caching timer of the PFDs of an application identifier expires and no active PCC rule refers to it, the SMF tells the UPF to remove them. -/
abbrev expiredPfdsAreRemoved : Rule (Conduct N4Deed N4Case [.removesPfds]) where
  sources := [⟨"23.502", "4.4.3.5"⟩, ⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called expiredPfdsAreRemoved.table = true
  demands x := x.done = true
  respected := ⟨.removesPfds, [.cachingTimerExpired, .noActiveRule], true⟩
  broken := ⟨.removesPfds, [.cachingTimerExpired, .noActiveRule], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredPfdsAreRemoved.watch : Watch expiredPfdsAreRemoved where read := n4Conducts [.removesPfds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def modificationUpdatesTheContext.table : List (Line N4Deed N4Case) := [(.updatesN4Context, [.modificationRequestReceived], [])]
/-- On an N4 session modification request, the UPF updates the parameters of the N4 session context as it says. -/
abbrev modificationUpdatesTheContext : Rule (Conduct N4Deed N4Case [.updatesN4Context]) where
  sources := [⟨"23.502", "4.4.1.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called modificationUpdatesTheContext.table = true
  demands x := x.done = true
  respected := ⟨.updatesN4Context, [.modificationRequestReceived], true⟩
  broken := ⟨.updatesN4Context, [.modificationRequestReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationUpdatesTheContext.watch : Watch modificationUpdatesTheContext where read := n4Conducts [.updatesN4Context]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def releaseRemovesTheContext.table : List (Line N4Deed N4Case) := [(.removesN4Context, [.releaseRequestReceived], [])]
/-- On an N4 session release request, the UPF removes the whole N4 session context, with all its control parameters. -/
abbrev releaseRemovesTheContext : Rule (Conduct N4Deed N4Case [.removesN4Context]) where
  sources := [⟨"23.502", "4.4.1.4"⟩, ⟨"23.501", "5.8.5.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called releaseRemovesTheContext.table = true
  demands x := x.done = true
  respected := ⟨.removesN4Context, [.releaseRequestReceived], true⟩
  broken := ⟨.removesN4Context, [.releaseRequestReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRemovesTheContext.watch : Watch releaseRemovesTheContext where read := n4Conducts [.removesN4Context]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfStartsTheSessionProcedures.table : List (Line N4Deed N4Case) := [(.startsSessionProcedure, [.bothSides], [])]
/-- The SMF starts all the N4 session management procedures, the UPF none. -/
abbrev smfStartsTheSessionProcedures : Rule (Conduct N4Deed N4Case [.startsSessionProcedure]) where
  sources := [⟨"23.502", "4.4.1.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called smfStartsTheSessionProcedures.table = true
  demands x := x.done = false
  respected := ⟨.startsSessionProcedure, [.bothSides], false⟩
  broken := ⟨.startsSessionProcedure, [.bothSides], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfStartsTheSessionProcedures.watch : Watch smfStartsTheSessionProcedures where read := n4Conducts [.startsSessionProcedure]

end FiveG.UserPlane
