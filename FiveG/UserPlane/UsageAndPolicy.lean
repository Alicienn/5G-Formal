import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.6 to 5.8.2.8 and 5.8.2.22: usage reporting, QoS policing, PCC rules, PFDs and the handling of payload headers. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfHandlesUsageReporting.table : List (Line PlaneDeed PlaneCase) := [(.supportsChfAndPcf, [], []), (.givesUrrs, [.pccOrQuotaTrigger], []), (.asksMonitoringReports, [.usageMonitoring], []), (.makesUrrPerMonitoringKey, [.monitoringKeyInActiveRule], []), (.asksChargingReports, [.chargingNeeded], []), (.makesUrrPerChargingKey, [.chargingKeyInActiveRule], []), (.givesReportingTriggers, [.urrGiven], []), (.basesThresholds, [.settingThreshold], []), (.asksReportWithDefaultThreshold, [.nonBlockingAwaitingQuota], [])]
/-- The SMF supports interfaces to the CHF and the PCF; it gives the UPF Usage Reporting Rules when PCC rules, preconfiguration or the quota of the CHF call for them, asks for reports by Monitoring Keys for usage monitoring and by Charging keys for charging, makes a URR for each key of the active PCC rules, gives the triggers, bases the thresholds on the allowance or local configuration, and with non-blocking handling asks for a report with a default threshold while it waits for the quota. -/
abbrev smfHandlesUsageReporting : Rule (Conduct PlaneDeed PlaneCase [.supportsChfAndPcf, .givesUrrs, .asksMonitoringReports, .makesUrrPerMonitoringKey, .asksChargingReports, .makesUrrPerChargingKey, .givesReportingTriggers, .basesThresholds, .asksReportWithDefaultThreshold]) where
  sources := [⟨"23.501", "5.8.2.6.1"⟩, ⟨"23.501", "5.8.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfHandlesUsageReporting.table = true
  demands x := x.done = true
  respected := ⟨.supportsChfAndPcf, [], true⟩
  broken := ⟨.supportsChfAndPcf, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHandlesUsageReporting.watch : Watch smfHandlesUsageReporting where read := planeConducts [.supportsChfAndPcf, .givesUrrs, .asksMonitoringReports, .makesUrrPerMonitoringKey, .asksChargingReports, .makesUrrPerChargingKey, .givesReportingTriggers, .basesThresholds, .asksReportWithDefaultThreshold]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfAsksOnlyUsage.table : List (Line PlaneDeed PlaneCase) := [(.asksUpfBeyondUsage, [.forChargingOrPolicy], [])]
/-- The QoS flow, PDU session and subscriber information stays in the SMF: it asks the UPF for no information but usage. -/
abbrev smfAsksOnlyUsage : Rule (Conduct PlaneDeed PlaneCase [.asksUpfBeyondUsage]) where
  sources := [⟨"23.501", "5.8.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfAsksOnlyUsage.table = true
  demands x := x.done = false
  respected := ⟨.asksUpfBeyondUsage, [.forChargingOrPolicy], false⟩
  broken := ⟨.asksUpfBeyondUsage, [.forChargingOrPolicy], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksOnlyUsage.watch : Watch smfAsksOnlyUsage where read := planeConducts [.asksUpfBeyondUsage]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def triggersAreSupported.table : List (Line PlaneDeed PlaneCase) := [(.supportsBothTriggerLevels, [.urrGiven], [])]
/-- The reporting triggers are supported for the PDU session and for each rule, as the SMF decides. -/
abbrev triggersAreSupported : Rule (Conduct PlaneDeed PlaneCase [.supportsBothTriggerLevels]) where
  sources := [⟨"23.501", "5.8.2.6.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called triggersAreSupported.table = true
  demands x := x.done = true
  respected := ⟨.supportsBothTriggerLevels, [.urrGiven], true⟩
  broken := ⟨.supportsBothTriggerLevels, [.urrGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersAreSupported.watch : Watch triggersAreSupported where read := planeConducts [.supportsBothTriggerLevels]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def urrsMayBeShared.table : List (Line PlaneDeed PlaneCase) := [(.linksSeveralUrrs, [.urrGiven], []), (.givesVolumeTimeOrEvent, [.urrGiven], []), (.usesOneUrrForBoth, [.sameMeasurementFits], [])]
/-- Several URRs, for monitoring or for charging, may be associated with one PDR, one URR may serve both purposes when all that it says applies to both, and a trigger may be a volume, a time or an event. -/
abbrev urrsMayBeShared : Rule (Conduct PlaneDeed PlaneCase [.linksSeveralUrrs, .givesVolumeTimeOrEvent, .usesOneUrrForBoth]) where
  sources := [⟨"23.501", "5.8.2.6.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called urrsMayBeShared.table = true
  demands x := x.done = true
  respected := ⟨.linksSeveralUrrs, [.urrGiven], true⟩
  broken := ⟨.linksSeveralUrrs, [.urrGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrsMayBeShared.watch : Watch urrsMayBeShared where read := planeConducts [.linksSeveralUrrs, .givesVolumeTimeOrEvent, .usesOneUrrForBoth]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def usageIsReportedAndCombined.table : List (Line PlaneDeed PlaneCase) := [(.supportsTrigger, [.periodicTrigger], []), (.supportsTrigger, [.thresholdTrigger], []), (.supportsTrigger, [.onDemandTrigger], []), (.keepsAggregationLevels, [.settingReportingKeys], []), (.combinesForMonitoring, [.monitoringReported], []), (.combinesForCharging, [.chargingReported], [])]
/-- The UPF can report usage to the SMF on periodic, threshold and on-demand triggers. The SMF keeps the PDU session and traffic flow levels without the UPF knowing them, and combines what is reported with the information it holds, for N7 by the Monitoring key, for the charging interfaces by the Charging key and Sponsor Identity. -/
abbrev usageIsReportedAndCombined : Rule (Conduct PlaneDeed PlaneCase [.supportsTrigger, .keepsAggregationLevels, .combinesForMonitoring, .combinesForCharging]) where
  sources := [⟨"23.501", "5.8.2.6.3"⟩]
  strength := .must
  actors := ["UPF", "SMF"]
  applies x := x.called usageIsReportedAndCombined.table = true
  demands x := x.done = true
  respected := ⟨.supportsTrigger, [.periodicTrigger], true⟩
  broken := ⟨.supportsTrigger, [.periodicTrigger], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsReportedAndCombined.watch : Watch usageIsReportedAndCombined where read := planeConducts [.supportsTrigger, .keepsAggregationLevels, .combinesForMonitoring, .combinesForCharging]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def usageIsCollectedAndReported.table : List (Line PlaneDeed PlaneCase) := [(.collectsAndReportsUsage, [.urrGiven], [])]
/-- The UPF collects the usage information, or measurement information, and reports it to the SMF as its Usage Reporting Rules say. -/
abbrev usageIsCollectedAndReported : Rule (Conduct PlaneDeed PlaneCase [.collectsAndReportsUsage]) where
  sources := [⟨"23.501", "5.8.2.6.3"⟩, ⟨"23.502", "4.4.2.2"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called usageIsCollectedAndReported.table = true
  demands x := x.done = true
  respected := ⟨.collectsAndReportsUsage, [.urrGiven], true⟩
  broken := ⟨.collectsAndReportsUsage, [.urrGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsCollectedAndReported.watch : Watch usageIsCollectedAndReported where read := planeConducts [.collectsAndReportsUsage]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def l4sMarkingIsIndicated.table : List (Line PlaneDeed PlaneCase) := [(.sendsL4sIndicator, [.l4sActivated], [])]
/-- With ECN marking for L4S by the PSA UPF activated, the SMF sends the indicator to the PSA UPF. -/
abbrev l4sMarkingIsIndicated : Rule (Conduct PlaneDeed PlaneCase [.sendsL4sIndicator]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called l4sMarkingIsIndicated.table = true
  demands x := x.done = true
  respected := ⟨.sendsL4sIndicator, [.l4sActivated], true⟩
  broken := ⟨.sendsL4sIndicator, [.l4sActivated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l4sMarkingIsIndicated.watch : Watch l4sMarkingIsIndicated where read := planeConducts [.sendsL4sIndicator]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def policingOptions.table : List (Line PlaneDeed PlaneCase) := [(.weighsPduSetImportance, [.pduSetHandling, .configuredForImportance], []), (.asksToCopyMarking, [.intermediateSmfInserted, .markingIndicationReceived], []), (.givesAveragingWindow, [.windowNotConfigured], []), (.givesAveragingWindow, [.windowDiffersFromDefault], []), (.activatesL4sMarking, [.threeGppAccess], [])]
/-- With PDU Set based Handling and a network configured for it, the SMF may weigh the PDU Set Importance in the marking; with the Transport Level Marking Indication, the I-SMF may have the I-UPF copy the marking of N9 to N3; the SMF may give the Averaging window when the UPF has none or another default; on 3GPP access it may activate L4S marking. -/
abbrev policingOptions : Rule (Conduct PlaneDeed PlaneCase [.weighsPduSetImportance, .asksToCopyMarking, .givesAveragingWindow, .activatesL4sMarking]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .may
  actors := ["SMF", "I-SMF"]
  applies x := x.called policingOptions.table = true
  demands x := x.done = true
  respected := ⟨.weighsPduSetImportance, [.pduSetHandling, .configuredForImportance], true⟩
  broken := ⟨.weighsPduSetImportance, [.pduSetHandling, .configuredForImportance], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policingOptions.watch : Watch policingOptions where read := planeConducts [.weighsPduSetImportance, .asksToCopyMarking, .givesAveragingWindow, .activatesL4sMarking]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def policingOptionsAreBounded.table : List (Line PlaneDeed PlaneCase) := [(.weighsPduSetImportance, [.noPduSetHandling], []), (.weighsPduSetImportance, [.notConfiguredForImportance], []), (.asksToCopyMarking, [.intermediateSmfInserted, .noMarkingIndication], []), (.givesAveragingWindow, [.windowSameAsDefault], [.windowNotConfigured]), (.activatesL4sMarking, [.nonThreeGppAccess], [.threeGppAccess]), (.sendsL4sIndicator, [.nonThreeGppAccess], [])]
/-- The SMF does not weigh the PDU Set Importance without PDU Set based Handling or a network configured for it; the I-SMF does not ask to copy the marking without the indication; the SMF does not give an Averaging window equal to the default of the UPF; L4S marking and its indicator are not used on non-3GPP access. -/
abbrev policingOptionsAreBounded : Rule (Conduct PlaneDeed PlaneCase [.weighsPduSetImportance, .asksToCopyMarking, .givesAveragingWindow, .activatesL4sMarking, .sendsL4sIndicator]) where
  sources := [⟨"23.501", "5.8.2.7"⟩, ⟨"23.501", "5.8.5.4"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called policingOptionsAreBounded.table = true
  demands x := x.done = false
  respected := ⟨.weighsPduSetImportance, [.noPduSetHandling], false⟩
  broken := ⟨.weighsPduSetImportance, [.noPduSetHandling], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policingOptionsAreBounded.watch : Watch policingOptionsAreBounded where read := planeConducts [.weighsPduSetImportance, .asksToCopyMarking, .givesAveragingWindow, .activatesL4sMarking, .sendsL4sIndicator]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pccRulesReachTheUpf.table : List (Line PlaneDeed PlaneCase) := [(.decidesWhatToGive, [.predefinedRuleChanges], []), (.activatesHandlingPolicies, [.predefinedRuleChanges, .handlingPoliciesInUpf], []), (.keepsPccToPdrMapping, [.pccRuleReceived], [])]
/-- For a predefined PCC rule activated or deactivated, the SMF decides what to give from where things are configured and enforced, and activates through rule IDs the handling policies of the UPF. It keeps the mapping of each PCC rule to its PDRs. -/
abbrev pccRulesReachTheUpf : Rule (Conduct PlaneDeed PlaneCase [.decidesWhatToGive, .activatesHandlingPolicies, .keepsPccToPdrMapping]) where
  sources := [⟨"23.501", "5.8.2.8.1"⟩, ⟨"23.501", "5.8.2.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pccRulesReachTheUpf.table = true
  demands x := x.done = true
  respected := ⟨.decidesWhatToGive, [.predefinedRuleChanges], true⟩
  broken := ⟨.decidesWhatToGive, [.predefinedRuleChanges], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pccRulesReachTheUpf.watch : Watch pccRulesReachTheUpf where read := planeConducts [.decidesWhatToGive, .activatesHandlingPolicies, .keepsPccToPdrMapping]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def redirectionMayBeAnywhere.table : List (Line PlaneDeed PlaneCase) := [(.enforcesRedirection, [.redirectInSmf], []), (.enforcesRedirection, [.redirectInUpf], [])]
/-- The redirection of uplink traffic may be enforced in the SMF or in the UPF. -/
abbrev redirectionMayBeAnywhere : Rule (Conduct PlaneDeed PlaneCase [.enforcesRedirection]) where
  sources := [⟨"23.501", "5.8.2.8.3"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called redirectionMayBeAnywhere.table = true
  demands x := x.done = true
  respected := ⟨.enforcesRedirection, [.redirectInSmf], true⟩
  broken := ⟨.enforcesRedirection, [.redirectInSmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayBeAnywhere.watch : Watch redirectionMayBeAnywhere where read := planeConducts [.enforcesRedirection]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def redirectionIsArranged.table : List (Line PlaneDeed PlaneCase) := [(.decidesWhatToGive, [.redirectInformation], []), (.forwardsTrafficToSmf, [.redirectInformation, .redirectInSmf], [])]
/-- With redirect information, the SMF decides what to give the UPF; with redirection in the SMF, it has the traffic forwarded to itself. -/
abbrev redirectionIsArranged : Rule (Conduct PlaneDeed PlaneCase [.decidesWhatToGive, .forwardsTrafficToSmf]) where
  sources := [⟨"23.501", "5.8.2.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called redirectionIsArranged.table = true
  demands x := x.done = true
  respected := ⟨.decidesWhatToGive, [.redirectInformation], true⟩
  broken := ⟨.decidesWhatToGive, [.redirectInformation], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsArranged.watch : Watch redirectionIsArranged where read := planeConducts [.decidesWhatToGive, .forwardsTrafficToSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdsAreDistributed.table : List (Line PlaneDeed PlaneCase) := [(.givesPfdsToSmf, [.smfPullsPfds], []), (.givesPfdsToSmf, [.pushManagement], []), (.givesPfdsToUpf, [.activePdrWithAppId], []), (.givesPfdsToUpf, [.pdrForNewAppId], []), (.givesUpdatedPfds, [.pfdUpdateFromNef, .activePdrWithAppId], []), (.overwritesStoredPfds, [.pfdsReceived], [])]
/-- The NEF (PFDF) gives PFDs to the SMF when pulled or pushed. The SMF gives the UPF the PFDs of its active PDRs, those of a PDR given for an identifier whose PFDs the UPF lacks, and an update when PDRs are still active. The UPF keeps only the last PFDs received for an identifier. -/
abbrev pfdsAreDistributed : Rule (Conduct PlaneDeed PlaneCase [.givesPfdsToSmf, .givesPfdsToUpf, .givesUpdatedPfds, .overwritesStoredPfds]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["NEF", "PFDF", "SMF", "UPF"]
  applies x := x.called pfdsAreDistributed.table = true
  demands x := x.done = true
  respected := ⟨.givesPfdsToSmf, [.smfPullsPfds], true⟩
  broken := ⟨.givesPfdsToSmf, [.smfPullsPfds], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsAreDistributed.watch : Watch pfdsAreDistributed where read := planeConducts [.givesPfdsToSmf, .givesPfdsToUpf, .givesUpdatedPfds, .overwritesStoredPfds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdAnalyticsMayBeUsed.table : List (Line PlaneDeed PlaneCase) := [(.usesPfdAnalytics, [], []), (.changesPfdsByAnalytics, [.analyticsReceived], [])]
/-- The NEF (PFDF) may get PFD determination analytics from the NWDAF, and may then create, update or delete PFDs. -/
abbrev pfdAnalyticsMayBeUsed : Rule (Conduct PlaneDeed PlaneCase [.usesPfdAnalytics, .changesPfdsByAnalytics]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .may
  actors := ["NEF", "PFDF"]
  applies x := x.called pfdAnalyticsMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.usesPfdAnalytics, [], true⟩
  broken := ⟨.usesPfdAnalytics, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdAnalyticsMayBeUsed.watch : Watch pfdAnalyticsMayBeUsed where read := planeConducts [.usesPfdAnalytics, .changesPfdsByAnalytics]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def localPfdsAreNotRetrieved.table : List (Line PlaneDeed PlaneCase) := [(.retrievesPfds, [.pfdsByLocalOam], [])]
/-- PFDs managed by local O&M are not retrieved from the NEF (PFDF). -/
abbrev localPfdsAreNotRetrieved : Rule (Conduct PlaneDeed PlaneCase [.retrievesPfds]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called localPfdsAreNotRetrieved.table = true
  demands x := x.done = false
  respected := ⟨.retrievesPfds, [.pfdsByLocalOam], false⟩
  broken := ⟨.retrievesPfds, [.pfdsByLocalOam], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localPfdsAreNotRetrieved.watch : Watch localPfdsAreNotRetrieved where read := planeConducts [.retrievesPfds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfMayNotifyHeaderEvents.table : List (Line PlaneDeed PlaneCase) := [(.notifiesHeaderEvents, [.headerReportingGiven], [])]
/-- With Header Handling Reporting information in the rule, the UPF may notify the SMF, the NEF or the AF of header handling events. -/
abbrev upfMayNotifyHeaderEvents : Rule (Conduct PlaneDeed PlaneCase [.notifiesHeaderEvents]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .may
  actors := ["UPF"]
  applies x := x.called upfMayNotifyHeaderEvents.table = true
  demands x := x.done = true
  respected := ⟨.notifiesHeaderEvents, [.headerReportingGiven], true⟩
  broken := ⟨.notifiesHeaderEvents, [.headerReportingGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayNotifyHeaderEvents.watch : Watch upfMayNotifyHeaderEvents where read := planeConducts [.notifiesHeaderEvents]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def headerEventsNeedReporting.table : List (Line PlaneDeed PlaneCase) := [(.notifiesHeaderEvents, [.noHeaderReporting], [.headerReportingGiven])]
/-- Without Header Handling Reporting information, the UPF sends no header handling notifications. -/
abbrev headerEventsNeedReporting : Rule (Conduct PlaneDeed PlaneCase [.notifiesHeaderEvents]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called headerEventsNeedReporting.table = true
  demands x := x.done = false
  respected := ⟨.notifiesHeaderEvents, [.noHeaderReporting], false⟩
  broken := ⟨.notifiesHeaderEvents, [.noHeaderReporting], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerEventsNeedReporting.watch : Watch headerEventsNeedReporting where read := planeConducts [.notifiesHeaderEvents]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def urrIsKeptWithItsKey.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.keyRecord, [.monitoringKeyInActiveRule], [], [.copies .urrId .urrOfKey, .copies .key .keyOfRule]), (.keyRecord, [.chargingKeyInActiveRule], [], [.copies .urrId .urrOfKey, .copies .key .keyOfRule, .copies .sponsor .sponsorOfRule])]
/-- The SMF keeps which Usage Reporting Rule it made for each Monitoring key, and for each Charging key with the Sponsor Identity if there is one. -/
abbrev urrIsKeptWithItsKey : Rule (Writing PlaneMessage PlaneItem PlaneCase [.keyRecord]) where
  sources := [⟨"23.501", "5.8.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called urrIsKeptWithItsKey.table = true
  demands x := x.sent = true ∧ x.fits urrIsKeptWithItsKey.table = true
  respected := ⟨.keyRecord, [.monitoringKeyInActiveRule], [(.urrOfKey, [91]), (.keyOfRule, [95])], [(.urrId, [91]), (.key, [95])], true⟩
  broken := ⟨.keyRecord, [.monitoringKeyInActiveRule], [(.urrOfKey, [91]), (.keyOfRule, [95])], [(.urrId, [92]), (.key, [95])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrIsKeptWithItsKey.watch : Watch urrIsKeptWithItsKey where read := planeWritings [.keyRecord]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def urrHasItsPdrs.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.usageRule, [.usageMonitoring], [], [.covers .accountedPdrs .pdrsToAccount]), (.usageRule, [.chargingNeeded], [], [.covers .accountedPdrs .pdrsToAccount])]
/-- A Usage Reporting Rule for usage monitoring or charging is associated with all the PDRs whose traffic is to be accounted under it. -/
abbrev urrHasItsPdrs : Rule (Writing PlaneMessage PlaneItem PlaneCase [.usageRule]) where
  sources := [⟨"23.501", "5.8.2.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called urrHasItsPdrs.table = true ∧ x.sent = true
  demands x := x.fits urrHasItsPdrs.table = true
  respected := ⟨.usageRule, [.usageMonitoring], [(.pdrsToAccount, [103, 1103])], [(.accountedPdrs, [103, 1103])], true⟩
  broken := ⟨.usageRule, [.usageMonitoring], [(.pdrsToAccount, [103, 1103])], [(.accountedPdrs, [103, 1104])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrHasItsPdrs.watch : Watch urrHasItsPdrs where read := planeWritings [.usageRule]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def markingHasItsBasis.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.markingBasis, [.qosFlowSetUp], [], [.copies .fiveQi .fiveQiOfFlow, .copies .priorityLevel .signalledPriority])]
/-- The SMF determines the transport level marking value of each QoS flow from its 5QI and, if signalled, its Priority Level; it may add the ARP priority level. -/
abbrev markingHasItsBasis : Rule (Writing PlaneMessage PlaneItem PlaneCase [.markingBasis]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called markingHasItsBasis.table = true
  demands x := x.sent = true ∧ x.fits markingHasItsBasis.table = true
  respected := ⟨.markingBasis, [.qosFlowSetUp], [(.fiveQiOfFlow, [107]), (.signalledPriority, [111])], [(.fiveQi, [107]), (.priorityLevel, [111])], true⟩
  broken := ⟨.markingBasis, [.qosFlowSetUp], [(.fiveQiOfFlow, [107]), (.signalledPriority, [111])], [(.fiveQi, [108]), (.priorityLevel, [111])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingHasItsBasis.watch : Watch markingHasItsBasis where read := planeWritings [.markingBasis]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def flowRulesHaveTheirRates.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.flowRules, [.qosFlowSetUp], [.importanceWeighed], [.copies .marking .determinedMarking]), (.flowRules, [.qosFlowSetUp, .importanceWeighed], [], [.has .importanceMarkings]), (.flowRules, [.pduSessionSetUp], [], [.copies .sessionAmbr .sessionAmbrOfSession]), (.flowRules, [.gbrFlow], [], [.copies .gfbr .gfbrOfFlow, .copies .mfbr .mfbrOfFlow])]
/-- The SMF gives the UPF the marking value determined for each QoS flow, or the list of values by PDU Set Importance when it took this into account; the Session-AMBR of the PDU session; and the GFBR and MFBR of each GBR QoS flow. -/
abbrev flowRulesHaveTheirRates : Rule (Writing PlaneMessage PlaneItem PlaneCase [.flowRules]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called flowRulesHaveTheirRates.table = true
  demands x := x.sent = true ∧ x.fits flowRulesHaveTheirRates.table = true
  respected := ⟨.flowRules, [.qosFlowSetUp], [(.determinedMarking, [115])], [(.marking, [115])], true⟩
  broken := ⟨.flowRules, [.qosFlowSetUp], [(.determinedMarking, [115])], [(.marking, [116])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowRulesHaveTheirRates.watch : Watch flowRulesHaveTheirRates where read := planeWritings [.flowRules]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def importanceGivesTheMarking.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.outgoingPacket, [.importanceListGiven, .pduWithImportance], [], [.copies .marking .listedMarking])]
/-- With a list of marking values by PDU Set Importance, the UPF marks a PDU that has an importance with the value listed for it. -/
abbrev importanceGivesTheMarking : Rule (Writing PlaneMessage PlaneItem PlaneCase [.outgoingPacket]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called importanceGivesTheMarking.table = true ∧ x.sent = true
  demands x := x.fits importanceGivesTheMarking.table = true
  respected := ⟨.outgoingPacket, [.importanceListGiven, .pduWithImportance], [(.listedMarking, [115])], [(.marking, [115])], true⟩
  broken := ⟨.outgoingPacket, [.importanceListGiven, .pduWithImportance], [(.listedMarking, [115])], [(.marking, [116])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def importanceGivesTheMarking.watch : Watch importanceGivesTheMarking where read := planeWritings [.outgoingPacket]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def identifiersAreConfigured.table : List (Line PlaneDeed PlaneCase) := [(.hasTheAppId, [.appFiltersInUpf], []), (.hasTheSteeringIds, [.steeringPolicyUsed], [])]
/-- When the UPF has the application detection filters, the application identifier is configured in both the SMF and the UPF; the SMF also has the identifiers of the traffic steering policies. -/
abbrev identifiersAreConfigured : Rule (Conduct PlaneDeed PlaneCase [.hasTheAppId, .hasTheSteeringIds]) where
  sources := [⟨"23.501", "5.8.2.8.1"⟩]
  strength := .must
  actors := ["SMF", "UPF", "operator"]
  applies x := x.called identifiersAreConfigured.table = true
  demands x := x.done = true
  respected := ⟨.hasTheAppId, [.appFiltersInUpf], true⟩
  broken := ⟨.hasTheAppId, [.appFiltersInUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiersAreConfigured.watch : Watch identifiersAreConfigured where read := planeConducts [.hasTheAppId, .hasTheSteeringIds]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def steeringPolicyStaysInTheUpf.table : List (Line PlaneDeed PlaneCase) := [(.hasTheSteeringPolicy, [.steeringPolicyUsed], [])]
/-- The traffic steering policy information is not configured in the SMF, only in the UPF. -/
abbrev steeringPolicyStaysInTheUpf : Rule (Conduct PlaneDeed PlaneCase [.hasTheSteeringPolicy]) where
  sources := [⟨"23.501", "5.8.2.8.1"⟩]
  strength := .must
  actors := ["SMF", "operator"]
  applies x := x.called steeringPolicyStaysInTheUpf.table = true
  demands x := x.done = false
  respected := ⟨.hasTheSteeringPolicy, [.steeringPolicyUsed], false⟩
  broken := ⟨.hasTheSteeringPolicy, [.steeringPolicyUsed], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringPolicyStaysInTheUpf.watch : Watch steeringPolicyStaysInTheUpf where read := planeConducts [.hasTheSteeringPolicy]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def ruleContentsReachTheUpf.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.predefinedRuleParts, [.predefinedRuleChanges, .appFiltersInUpf], [], [.copies .appId .appIdOfRule]), (.predefinedRuleParts, [.predefinedRuleChanges, .ruleHasSteeringIds], [], [.copies .steeringIds .steeringIdsOfRule]), (.predefinedRuleParts, [.predefinedRuleChanges, .ruleHasSdfFilters], [], [.copies .sdfFilters .sdfFiltersOfRule]), (.dynamicRuleParts, [.dynamicRuleWithAppOrHandling, .appFiltersInSmf], [], [.copies .sdfFilters .filterInSmf, .copies .handling .handlingOfRule]), (.dynamicRuleParts, [.dynamicRuleWithAppOrHandling, .appFiltersInUpf], [.appFiltersInSmf], [.copies .appId .appIdOfRule, .copies .handling .handlingOfRule])]
/-- For a predefined PCC rule, the UPF gets the application identifier of the rule if it has the filters for it, its traffic steering policy identifiers and its service data flow filters. For a dynamic one, it gets the parameters for traffic handling, with the detection filter when the SMF has it, else with the application identifier. -/
abbrev ruleContentsReachTheUpf : Rule (Writing PlaneMessage PlaneItem PlaneCase [.predefinedRuleParts, .dynamicRuleParts]) where
  sources := [⟨"23.501", "5.8.2.8.1"⟩, ⟨"23.501", "5.8.2.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called ruleContentsReachTheUpf.table = true
  demands x := x.sent = true ∧ x.fits ruleContentsReachTheUpf.table = true
  respected := ⟨.predefinedRuleParts, [.predefinedRuleChanges, .appFiltersInUpf], [(.appIdOfRule, [135])], [(.appId, [135])], true⟩
  broken := ⟨.predefinedRuleParts, [.predefinedRuleChanges, .appFiltersInUpf], [(.appIdOfRule, [135])], [(.appId, [136])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleContentsReachTheUpf.watch : Watch ruleContentsReachTheUpf where read := planeWritings [.predefinedRuleParts, .dynamicRuleParts]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def redirectDestinationIsGiven.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.redirectionRule, [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf], [], [.copies .redirectDestination .knownDestination])]
/-- With redirection in the UPF and a destination that comes from the dynamic PCC rule or the configuration of the SMF, the SMF gives the UPF this destination. -/
abbrev redirectDestinationIsGiven : Rule (Writing PlaneMessage PlaneItem PlaneCase [.redirectionRule]) where
  sources := [⟨"23.501", "5.8.2.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called redirectDestinationIsGiven.table = true
  demands x := x.sent = true ∧ x.fits redirectDestinationIsGiven.table = true
  respected := ⟨.redirectionRule, [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf], [(.knownDestination, [153])], [(.redirectDestination, [153])], true⟩
  broken := ⟨.redirectionRule, [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf], [(.knownDestination, [153])], [(.redirectDestination, [154])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectDestinationIsGiven.watch : Watch redirectDestinationIsGiven where read := planeWritings [.redirectionRule]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdsAreCachedAndRetrieved.table : List (Line PlaneDeed PlaneCase) := [(.cachesPfdsWithTimer, [.pfdsRetrieved], []), (.retrievesPfds, [.pdrForNewAppId, .noPfdsCached], [.pfdsByLocalOam])]
/-- The SMF caches the PFDs that it retrieves and runs a caching timer for them; when a PDR needs PFDs that the UPF lacks and it has none cached, it retrieves them from the NEF (PFDF). -/
abbrev pfdsAreCachedAndRetrieved : Rule (Conduct PlaneDeed PlaneCase [.cachesPfdsWithTimer, .retrievesPfds]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pfdsAreCachedAndRetrieved.table = true
  demands x := x.done = true
  respected := ⟨.cachesPfdsWithTimer, [.pfdsRetrieved], true⟩
  broken := ⟨.cachesPfdsWithTimer, [.pfdsRetrieved], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsAreCachedAndRetrieved.watch : Watch pfdsAreCachedAndRetrieved where read := planeConducts [.cachesPfdsWithTimer, .retrievesPfds]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def nefPfdsComeFirst.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.pfdSet, [.pfdsToProvide, .nefPfdsExist], [.pfdsByLocalOam, .nefPfdsRemoved], [.copies .appId .appIdOfRule, .copies .pfds .nefPfds]), (.pfdSet, [.pfdsToProvide, .nefPfdsRemoved], [.nefPfdsExist], [.copies .appId .appIdOfRule, .copies .pfds .preconfiguredPfds]), (.pfdSet, [.pfdsToProvide, .pfdsByLocalOam], [.nefPfdsExist], [.copies .appId .appIdOfRule, .copies .pfds .preconfiguredPfds])]
/-- The PFDs that the UPF gets for an application identifier are those retrieved from the NEF (PFDF) while there are some; when all of them are removed, or when local O&M manages the PFDs, they are the pre-configured ones. -/
abbrev nefPfdsComeFirst : Rule (Writing PlaneMessage PlaneItem PlaneCase [.pfdSet]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called nefPfdsComeFirst.table = true ∧ x.sent = true
  demands x := x.fits nefPfdsComeFirst.table = true
  respected := ⟨.pfdSet, [.pfdsToProvide, .nefPfdsExist], [(.appIdOfRule, [135]), (.nefPfds, [157])], [(.appId, [135]), (.pfds, [157])], true⟩
  broken := ⟨.pfdSet, [.pfdsToProvide, .nefPfdsExist], [(.appIdOfRule, [135]), (.nefPfds, [157])], [(.appId, [136]), (.pfds, [157])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefPfdsComeFirst.watch : Watch nefPfdsComeFirst where read := planeWritings [.pfdSet]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def headerControlGoesByDirection.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.uplinkFarOfRule, [.headerControlInRule], [], [.copies .headerControl .uplinkHeaderControl]), (.downlinkFarOfRule, [.headerControlInRule], [], [.copies .headerControl .downlinkHeaderControl])]
/-- The Header Handling Control information of a PCC rule goes to the UPF: its uplink part in the FAR of the UL PDR of the rule, its downlink part in that of the DL PDR. -/
abbrev headerControlGoesByDirection : Rule (Writing PlaneMessage PlaneItem PlaneCase [.uplinkFarOfRule, .downlinkFarOfRule]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called headerControlGoesByDirection.table = true
  demands x := x.sent = true ∧ x.fits headerControlGoesByDirection.table = true
  respected := ⟨.uplinkFarOfRule, [.headerControlInRule], [(.uplinkHeaderControl, [163])], [(.headerControl, [163])], true⟩
  broken := ⟨.uplinkFarOfRule, [.headerControlInRule], [(.uplinkHeaderControl, [163])], [(.headerControl, [164])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerControlGoesByDirection.watch : Watch headerControlGoesByDirection where read := planeWritings [.uplinkFarOfRule, .downlinkFarOfRule]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def smfFillsTheHeaderRule.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.headerRule, [.headerValueRefersToSmf], [], [.copies .headerValue .sessionInformation]), (.headerRule, [.wantsHeaderNotifications], [], [.covers .endpoints .smfAddress, .has .endpointCorrelation])]
/-- The SMF writes in a Header Value the information of the PDU session to which it refers, and, when it wants the notifications, adds its own target address with a correlation ID to the endpoints. -/
abbrev smfFillsTheHeaderRule : Rule (Writing PlaneMessage PlaneItem PlaneCase [.headerRule]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfFillsTheHeaderRule.table = true ∧ x.sent = true
  demands x := x.fits smfFillsTheHeaderRule.table = true
  respected := ⟨.headerRule, [.headerValueRefersToSmf], [(.sessionInformation, [169])], [(.headerValue, [169])], true⟩
  broken := ⟨.headerRule, [.headerValueRefersToSmf], [(.sessionInformation, [169])], [(.headerValue, [170])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFillsTheHeaderRule.watch : Watch smfFillsTheHeaderRule where read := planeWritings [.headerRule]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfMayTurnHeaderReportingOn.table : List (Line PlaneDeed PlaneCase) := [(.turnsReportingOn, [.wantsHeaderNotifications], [])]
/-- An SMF that wants the notifications may set the Header Handling Reporting of the actions that interest it to yes. -/
abbrev smfMayTurnHeaderReportingOn : Rule (Conduct PlaneDeed PlaneCase [.turnsReportingOn]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called smfMayTurnHeaderReportingOn.table = true
  demands x := x.done = true
  respected := ⟨.turnsReportingOn, [.wantsHeaderNotifications], true⟩
  broken := ⟨.turnsReportingOn, [.wantsHeaderNotifications], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayTurnHeaderReportingOn.watch : Watch smfMayTurnHeaderReportingOn where read := planeConducts [.turnsReportingOn]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def headerActionsAreReported.table : List (Line PlaneDeed PlaneCase) := [(.reportsExecutedActions, [.headerReportingGiven, .actionExecuted], []), (.followsTheSuggestion, [.suggestionReceived], [])]
/-- The UPF reports the header handling actions that it executed when this was requested, and follows the Reporting suggestion information that it received for them. -/
abbrev headerActionsAreReported : Rule (Conduct PlaneDeed PlaneCase [.reportsExecutedActions, .followsTheSuggestion]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called headerActionsAreReported.table = true
  demands x := x.done = true
  respected := ⟨.reportsExecutedActions, [.headerReportingGiven, .actionExecuted], true⟩
  broken := ⟨.reportsExecutedActions, [.headerReportingGiven, .actionExecuted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerActionsAreReported.watch : Watch headerActionsAreReported where read := planeConducts [.reportsExecutedActions, .followsTheSuggestion]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneTimeReportComesOnce.table : List (Line PlaneDeed PlaneCase) := [(.reportsRepeatedAction, [.oneTimeReport, .occurrenceReported], [])]
/-- With One-time-report, no later occurrence of the action is reported for the packet flow. -/
abbrev oneTimeReportComesOnce : Rule (Conduct PlaneDeed PlaneCase [.reportsRepeatedAction]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called oneTimeReportComesOnce.table = true
  demands x := x.done = false
  respected := ⟨.reportsRepeatedAction, [.oneTimeReport, .occurrenceReported], false⟩
  broken := ⟨.reportsRepeatedAction, [.oneTimeReport, .occurrenceReported], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTimeReportComesOnce.watch : Watch oneTimeReportComesOnce where read := planeConducts [.reportsRepeatedAction]

end FiveG.UserPlane
