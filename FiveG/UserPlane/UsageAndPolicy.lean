import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.6 to 5.8.2.8 and 5.8.2.22: usage reporting, QoS policing, PCC rules, PFDs and the handling of payload headers. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfHandlesUsageReporting.table : List (Line PlaneDeed PlaneCase) := [(.supportsChfAndPcf, [], []), (.givesUrrs, [.pccOrQuotaTrigger], []), (.asksMonitoringReports, [.usageMonitoring], []), (.makesUrrPerMonitoringKey, [.monitoringKeyInActiveRule], []), (.asksChargingReports, [.chargingNeeded], []), (.makesUrrPerChargingKey, [.chargingKeyInActiveRule], []), (.givesReportingTriggers, [.urrGiven], []), (.basesThresholds, [.settingThreshold], []), (.asksReportWithDefaultThreshold, [.nonBlockingAwaitingQuota], [])]
/-- The SMF supports interfaces to the CHF and the PCF; it gives the UPF Usage Reporting Rules when PCC rules, preconfiguration or the quota of the CHF call for them, asks for reports by Monitoring Keys for usage monitoring and by Charging keys for charging, makes a URR for each key of the active PCC rules and keeps the mapping, gives the triggers, bases the thresholds on the allowance or local configuration, and with non-blocking handling asks for a report with a default threshold while it waits for the quota. -/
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
def urrsMayBeShared.table : List (Line PlaneDeed PlaneCase) := [(.linksSeveralUrrs, [.urrGiven], []), (.givesVolumeTimeOrEvent, [.urrGiven], [])]
/-- Several URRs, for monitoring or for charging, may be associated with one PDR, and a trigger may be a volume, a time or an event. -/
abbrev urrsMayBeShared : Rule (Conduct PlaneDeed PlaneCase [.linksSeveralUrrs, .givesVolumeTimeOrEvent]) where
  sources := [⟨"23.501", "5.8.2.6.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called urrsMayBeShared.table = true
  demands x := x.done = true
  respected := ⟨.linksSeveralUrrs, [.urrGiven], true⟩
  broken := ⟨.linksSeveralUrrs, [.urrGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrsMayBeShared.watch : Watch urrsMayBeShared where read := planeConducts [.linksSeveralUrrs, .givesVolumeTimeOrEvent]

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
def smfGivesFlowPolicing.table : List (Line PlaneDeed PlaneCase) := [(.givesTransportMarking, [.qosFlowSetUp], []), (.givesSessionAmbr, [.pduSessionSetUp], []), (.givesGfbrAndMfbr, [.gbrFlow], []), (.sendsL4sIndicator, [.l4sActivated], []), (.marksByImportanceList, [.importanceListGiven, .pduWithImportance], [])]
/-- For each QoS flow the SMF gives the UPF the transport level marking value it determined, the Session-AMBR of the session, and the GFBR and MFBR of each GBR flow; with L4S activated it sends the indicator. A UPF with a list of values by PDU Set Importance marks a PDU by the value of its importance. -/
abbrev smfGivesFlowPolicing : Rule (Conduct PlaneDeed PlaneCase [.givesTransportMarking, .givesSessionAmbr, .givesGfbrAndMfbr, .sendsL4sIndicator, .marksByImportanceList]) where
  sources := [⟨"23.501", "5.8.2.7"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called smfGivesFlowPolicing.table = true
  demands x := x.done = true
  respected := ⟨.givesTransportMarking, [.qosFlowSetUp], true⟩
  broken := ⟨.givesTransportMarking, [.qosFlowSetUp], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfGivesFlowPolicing.watch : Watch smfGivesFlowPolicing where read := planeConducts [.givesTransportMarking, .givesSessionAmbr, .givesGfbrAndMfbr, .sendsL4sIndicator, .marksByImportanceList]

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
def pccRulesReachTheUpf.table : List (Line PlaneDeed PlaneCase) := [(.decidesWhatToGive, [.predefinedRuleChanges], []), (.givesApplicationId, [.predefinedRuleChanges, .appFiltersInUpf], []), (.givesSteeringPolicyIds, [.predefinedRuleChanges, .ruleHasSteeringIds], []), (.givesSdfFilters, [.predefinedRuleChanges, .ruleHasSdfFilters], []), (.activatesHandlingPolicies, [.predefinedRuleChanges, .handlingPoliciesInUpf], []), (.givesFilterAndParameters, [.dynamicRuleWithAppOrHandling, .appFiltersInSmf], []), (.givesAppIdAndParameters, [.dynamicRuleWithAppOrHandling, .appFiltersInUpf], [.appFiltersInSmf]), (.keepsPccToPdrMapping, [.pccRuleReceived], [])]
/-- For a predefined PCC rule activated or deactivated, the SMF decides what to give from where things are configured: the application identifier when the UPF has its filters, the steering policy identifiers and the service data flow filters that the rule has, and it activates through rule IDs the handling policies of the UPF. For a dynamic rule with an application identifier or handling parameters, it gives the filter with the parameters when the SMF has the filter, else the identifier with the parameters. It keeps the mapping of each PCC rule to its PDRs. -/
abbrev pccRulesReachTheUpf : Rule (Conduct PlaneDeed PlaneCase [.decidesWhatToGive, .givesApplicationId, .givesSteeringPolicyIds, .givesSdfFilters, .activatesHandlingPolicies, .givesFilterAndParameters, .givesAppIdAndParameters, .keepsPccToPdrMapping]) where
  sources := [⟨"23.501", "5.8.2.8.1"⟩, ⟨"23.501", "5.8.2.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called pccRulesReachTheUpf.table = true
  demands x := x.done = true
  respected := ⟨.decidesWhatToGive, [.predefinedRuleChanges], true⟩
  broken := ⟨.decidesWhatToGive, [.predefinedRuleChanges], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pccRulesReachTheUpf.watch : Watch pccRulesReachTheUpf where read := planeConducts [.decidesWhatToGive, .givesApplicationId, .givesSteeringPolicyIds, .givesSdfFilters, .activatesHandlingPolicies, .givesFilterAndParameters, .givesAppIdAndParameters, .keepsPccToPdrMapping]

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
def redirectionIsArranged.table : List (Line PlaneDeed PlaneCase) := [(.decidesWhatToGive, [.redirectInformation], []), (.givesRedirectDestination, [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf], []), (.forwardsTrafficToSmf, [.redirectInformation, .redirectInSmf], [])]
/-- With redirect information, the SMF decides what to give the UPF; with redirection in the UPF and a destination from the rule or the SMF, it gives the destination; with redirection in the SMF, it has the traffic forwarded to itself. -/
abbrev redirectionIsArranged : Rule (Conduct PlaneDeed PlaneCase [.decidesWhatToGive, .givesRedirectDestination, .forwardsTrafficToSmf]) where
  sources := [⟨"23.501", "5.8.2.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called redirectionIsArranged.table = true
  demands x := x.done = true
  respected := ⟨.decidesWhatToGive, [.redirectInformation], true⟩
  broken := ⟨.decidesWhatToGive, [.redirectInformation], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsArranged.watch : Watch redirectionIsArranged where read := planeConducts [.decidesWhatToGive, .givesRedirectDestination, .forwardsTrafficToSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def pfdsAreDistributed.table : List (Line PlaneDeed PlaneCase) := [(.givesPfdsToSmf, [.smfPullsPfds], []), (.givesPfdsToSmf, [.pushManagement], []), (.givesPfdsToUpf, [.activePdrWithAppId], []), (.givesPfdsToUpf, [.pdrForNewAppId], []), (.givesUpdatedPfds, [.pfdUpdateFromNef, .activePdrWithAppId], []), (.givesNefOrPreconfiguredPfds, [.pfdsToProvide], []), (.overwritesStoredPfds, [.pfdsReceived], [])]
/-- The NEF (PFDF) gives PFDs to the SMF when pulled or pushed. The SMF gives the UPF the PFDs of its active PDRs, those of a PDR given for an identifier whose PFDs the UPF lacks, and an update when PDRs are still active, either retrieved or preconfigured. The UPF keeps only the last PFDs received for an identifier. -/
abbrev pfdsAreDistributed : Rule (Conduct PlaneDeed PlaneCase [.givesPfdsToSmf, .givesPfdsToUpf, .givesUpdatedPfds, .givesNefOrPreconfiguredPfds, .overwritesStoredPfds]) where
  sources := [⟨"23.501", "5.8.2.8.4"⟩]
  strength := .must
  actors := ["NEF", "PFDF", "SMF", "UPF"]
  applies x := x.called pfdsAreDistributed.table = true
  demands x := x.done = true
  respected := ⟨.givesPfdsToSmf, [.smfPullsPfds], true⟩
  broken := ⟨.givesPfdsToSmf, [.smfPullsPfds], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfdsAreDistributed.watch : Watch pfdsAreDistributed where read := planeConducts [.givesPfdsToSmf, .givesPfdsToUpf, .givesUpdatedPfds, .givesNefOrPreconfiguredPfds, .overwritesStoredPfds]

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
def smfShapesHeaderHandling.table : List (Line PlaneDeed PlaneCase) := [(.fillsHeaderValue, [.headerValueRefersToSmf], []), (.addsItselfAsEndpoint, [.wantsHeaderNotifications], [])]
/-- The SMF puts in a Header Value the session information to which it refers, and, when it wants header handling notifications, adds its target address and a correlation ID to the endpoints. -/
abbrev smfShapesHeaderHandling : Rule (Conduct PlaneDeed PlaneCase [.fillsHeaderValue, .addsItselfAsEndpoint]) where
  sources := [⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called smfShapesHeaderHandling.table = true
  demands x := x.done = true
  respected := ⟨.fillsHeaderValue, [.headerValueRefersToSmf], true⟩
  broken := ⟨.fillsHeaderValue, [.headerValueRefersToSmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShapesHeaderHandling.watch : Watch smfShapesHeaderHandling where read := planeConducts [.fillsHeaderValue, .addsItselfAsEndpoint]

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

end FiveG.UserPlane
