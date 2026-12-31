import FiveG.UserPlane.UsageAndPolicy

/-! The rules of `UsageAndPolicy.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def usageAndPolicyCourse1 : List Event := [
  planeSays 1 "smf" .supportsChfAndPcf [] true,
  planeSays 2 "smf" .givesUrrs [.pccOrQuotaTrigger] true,
  planeSays 3 "smf" .asksMonitoringReports [.usageMonitoring] true,
  planeSays 4 "smf" .makesUrrPerMonitoringKey [.monitoringKeyInActiveRule] true,
  planeSays 5 "smf" .asksChargingReports [.chargingNeeded] true,
  planeSays 6 "smf" .makesUrrPerChargingKey [.chargingKeyInActiveRule] true,
  planeSays 7 "smf" .givesReportingTriggers [.urrGiven] true,
  planeSays 8 "smf" .basesThresholds [.settingThreshold] true,
  planeSays 9 "smf" .asksReportWithDefaultThreshold [.nonBlockingAwaitingQuota] true,
  planeSays 10 "smf" .asksUpfBeyondUsage [.forChargingOrPolicy] false,
  planeSays 11 "smf" .supportsBothTriggerLevels [.urrGiven] true,
  planeSays 12 "smf" .linksSeveralUrrs [.urrGiven] true,
  planeSays 13 "smf" .givesVolumeTimeOrEvent [.urrGiven] true,
  planeSays 14 "smf" .usesOneUrrForBoth [.sameMeasurementFits] true,
  planeSays 15 "upf" .supportsTrigger [.periodicTrigger] true,
  planeSays 16 "upf" .supportsTrigger [.thresholdTrigger] true,
  planeSays 17 "upf" .supportsTrigger [.onDemandTrigger] true,
  planeSays 18 "upf" .keepsAggregationLevels [.settingReportingKeys] true,
  planeSays 19 "upf" .combinesForMonitoring [.monitoringReported] true,
  planeSays 20 "upf" .combinesForCharging [.chargingReported] true,
  planeSays 21 "upf" .collectsAndReportsUsage [.urrGiven] true,
  planeSays 22 "smf" .sendsL4sIndicator [.l4sActivated] true,
  planeSays 23 "smf" .weighsPduSetImportance [.pduSetHandling, .configuredForImportance] true,
  planeSays 24 "smf" .asksToCopyMarking [.intermediateSmfInserted, .markingIndicationReceived] true,
  planeSays 25 "smf" .givesAveragingWindow [.windowNotConfigured] true,
  planeSays 26 "smf" .givesAveragingWindow [.windowDiffersFromDefault] true,
  planeSays 27 "smf" .activatesL4sMarking [.threeGppAccess] true,
  planeSays 28 "smf" .weighsPduSetImportance [.noPduSetHandling] false,
  planeSays 29 "smf" .weighsPduSetImportance [.notConfiguredForImportance] false,
  planeSays 30 "smf" .asksToCopyMarking [.intermediateSmfInserted, .noMarkingIndication] false,
  planeSays 31 "smf" .givesAveragingWindow [.windowSameAsDefault] false,
  planeSays 32 "smf" .activatesL4sMarking [.nonThreeGppAccess] false,
  planeSays 33 "smf" .sendsL4sIndicator [.nonThreeGppAccess] false,
  planeSays 34 "smf" .decidesWhatToGive [.predefinedRuleChanges] true,
  planeSays 35 "smf" .activatesHandlingPolicies [.predefinedRuleChanges, .handlingPoliciesInUpf] true,
  planeSays 36 "smf" .keepsPccToPdrMapping [.pccRuleReceived] true,
  planeSays 37 "smf" .enforcesRedirection [.redirectInSmf] true,
  planeSays 38 "smf" .enforcesRedirection [.redirectInUpf] true,
  planeSays 39 "smf" .decidesWhatToGive [.redirectInformation] true,
  planeSays 40 "smf" .forwardsTrafficToSmf [.redirectInformation, .redirectInSmf] true
]

def usageAndPolicySubject1 : Subject where
  title := "23.501: usage, policing and PCC rules"
  members := [⟨smfHandlesUsageReporting.watch⟩, ⟨smfAsksOnlyUsage.watch⟩, ⟨triggersAreSupported.watch⟩, ⟨urrsMayBeShared.watch⟩, ⟨usageIsReportedAndCombined.watch⟩, ⟨usageIsCollectedAndReported.watch⟩, ⟨l4sMarkingIsIndicated.watch⟩, ⟨policingOptions.watch⟩, ⟨policingOptionsAreBounded.watch⟩, ⟨pccRulesReachTheUpf.watch⟩, ⟨redirectionMayBeAnywhere.watch⟩, ⟨redirectionIsArranged.watch⟩]
  scenario := usageAndPolicyCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def usageAndPolicyCourse2 : List Event := [
  planeSays 1 "nef" .givesPfdsToSmf [.smfPullsPfds] true,
  planeSays 2 "nef" .givesPfdsToSmf [.pushManagement] true,
  planeSays 3 "nef" .givesPfdsToUpf [.activePdrWithAppId] true,
  planeSays 4 "nef" .givesPfdsToUpf [.pdrForNewAppId] true,
  planeSays 5 "nef" .givesUpdatedPfds [.pfdUpdateFromNef, .activePdrWithAppId] true,
  planeSays 6 "nef" .overwritesStoredPfds [.pfdsReceived] true,
  planeSays 7 "nef" .usesPfdAnalytics [] true,
  planeSays 8 "nef" .changesPfdsByAnalytics [.analyticsReceived] true,
  planeSays 9 "smf" .retrievesPfds [.pfdsByLocalOam] false,
  planeSays 10 "upf" .notifiesHeaderEvents [.headerReportingGiven] true,
  planeSays 11 "upf" .notifiesHeaderEvents [.noHeaderReporting] false,
  planeWrites 12 "smf" .keyRecord [.monitoringKeyInActiveRule] [(.urrOfKey, [91]), (.keyOfRule, [95])] [(.urrId, [91]), (.key, [95])] true,
  planeWrites 13 "smf" .keyRecord [.chargingKeyInActiveRule] [(.urrOfKey, [91]), (.keyOfRule, [95]), (.sponsorOfRule, [99])] [(.urrId, [91]), (.key, [95]), (.sponsor, [99])] true,
  planeWrites 14 "smf" .usageRule [.usageMonitoring] [(.pdrsToAccount, [103, 1103])] [(.accountedPdrs, [103, 1103])] true,
  planeWrites 15 "smf" .usageRule [.chargingNeeded] [(.pdrsToAccount, [103, 1103])] [(.accountedPdrs, [103, 1103])] true,
  planeWrites 16 "smf" .markingBasis [.qosFlowSetUp] [(.fiveQiOfFlow, [107]), (.signalledPriority, [111])] [(.fiveQi, [107]), (.priorityLevel, [111])] true,
  planeWrites 17 "smf" .flowRules [.qosFlowSetUp] [(.determinedMarking, [115])] [(.marking, [115])] true,
  planeWrites 18 "smf" .flowRules [.qosFlowSetUp, .importanceWeighed] [] [(.importanceMarkings, [119])] true,
  planeWrites 19 "smf" .flowRules [.pduSessionSetUp] [(.sessionAmbrOfSession, [123])] [(.sessionAmbr, [123])] true,
  planeWrites 20 "smf" .flowRules [.gbrFlow] [(.gfbrOfFlow, [127]), (.mfbrOfFlow, [131])] [(.gfbr, [127]), (.mfbr, [131])] true,
  planeWrites 21 "upf" .outgoingPacket [.importanceListGiven, .pduWithImportance] [(.listedMarking, [115])] [(.marking, [115])] true,
  planeSays 22 "smf" .hasTheAppId [.appFiltersInUpf] true,
  planeSays 23 "smf" .hasTheSteeringIds [.steeringPolicyUsed] true,
  planeSays 24 "smf" .hasTheSteeringPolicy [.steeringPolicyUsed] false
]

def usageAndPolicySubject2 : Subject where
  title := "23.501: usage, policing and PCC rules (2)"
  members := [⟨pfdsAreDistributed.watch⟩, ⟨pfdAnalyticsMayBeUsed.watch⟩, ⟨localPfdsAreNotRetrieved.watch⟩, ⟨upfMayNotifyHeaderEvents.watch⟩, ⟨headerEventsNeedReporting.watch⟩, ⟨urrIsKeptWithItsKey.watch⟩, ⟨urrHasItsPdrs.watch⟩, ⟨markingHasItsBasis.watch⟩, ⟨flowRulesHaveTheirRates.watch⟩, ⟨importanceGivesTheMarking.watch⟩, ⟨identifiersAreConfigured.watch⟩, ⟨steeringPolicyStaysInTheUpf.watch⟩]
  scenario := usageAndPolicyCourse2
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def usageAndPolicyCourse3 : List Event := [
  planeWrites 1 "smf" .predefinedRuleParts [.predefinedRuleChanges, .appFiltersInUpf] [(.appIdOfRule, [135])] [(.appId, [135])] true,
  planeWrites 2 "smf" .predefinedRuleParts [.predefinedRuleChanges, .ruleHasSteeringIds] [(.steeringIdsOfRule, [139])] [(.steeringIds, [139])] true,
  planeWrites 3 "smf" .predefinedRuleParts [.predefinedRuleChanges, .ruleHasSdfFilters] [(.sdfFiltersOfRule, [143])] [(.sdfFilters, [143])] true,
  planeWrites 4 "smf" .dynamicRuleParts [.dynamicRuleWithAppOrHandling, .appFiltersInSmf] [(.filterInSmf, [143]), (.handlingOfRule, [149])] [(.sdfFilters, [143]), (.handling, [149])] true,
  planeWrites 5 "smf" .dynamicRuleParts [.dynamicRuleWithAppOrHandling, .appFiltersInUpf] [(.appIdOfRule, [135]), (.handlingOfRule, [149])] [(.appId, [135]), (.handling, [149])] true,
  planeWrites 6 "smf" .redirectionRule [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf] [(.knownDestination, [153])] [(.redirectDestination, [153])] true,
  planeSays 7 "smf" .cachesPfdsWithTimer [.pfdsRetrieved] true,
  planeSays 8 "smf" .retrievesPfds [.pdrForNewAppId, .noPfdsCached] true,
  planeWrites 9 "smf" .pfdSet [.pfdsToProvide, .nefPfdsExist] [(.appIdOfRule, [135]), (.nefPfds, [157])] [(.appId, [135]), (.pfds, [157])] true,
  planeWrites 10 "smf" .pfdSet [.pfdsToProvide, .nefPfdsRemoved] [(.appIdOfRule, [135]), (.preconfiguredPfds, [157])] [(.appId, [135]), (.pfds, [157])] true,
  planeWrites 11 "smf" .pfdSet [.pfdsToProvide, .pfdsByLocalOam] [(.appIdOfRule, [135]), (.preconfiguredPfds, [157])] [(.appId, [135]), (.pfds, [157])] true,
  planeWrites 12 "smf" .uplinkFarOfRule [.headerControlInRule] [(.uplinkHeaderControl, [163])] [(.headerControl, [163])] true,
  planeWrites 13 "smf" .downlinkFarOfRule [.headerControlInRule] [(.downlinkHeaderControl, [163])] [(.headerControl, [163])] true,
  planeWrites 14 "smf" .headerRule [.headerValueRefersToSmf] [(.sessionInformation, [169])] [(.headerValue, [169])] true,
  planeWrites 15 "smf" .headerRule [.wantsHeaderNotifications] [(.smfAddress, [173, 1173])] [(.endpoints, [173, 1173]), (.endpointCorrelation, [177])] true,
  planeSays 16 "smf" .turnsReportingOn [.wantsHeaderNotifications] true,
  planeSays 17 "upf" .reportsExecutedActions [.headerReportingGiven, .actionExecuted] true,
  planeSays 18 "upf" .followsTheSuggestion [.suggestionReceived] true,
  planeSays 19 "upf" .reportsRepeatedAction [.oneTimeReport, .occurrenceReported] false
]

def usageAndPolicySubject3 : Subject where
  title := "23.501: usage, policing and PCC rules (3)"
  members := [⟨ruleContentsReachTheUpf.watch⟩, ⟨redirectDestinationIsGiven.watch⟩, ⟨pfdsAreCachedAndRetrieved.watch⟩, ⟨nefPfdsComeFirst.watch⟩, ⟨headerControlGoesByDirection.watch⟩, ⟨smfFillsTheHeaderRule.watch⟩, ⟨smfMayTurnHeaderReportingOn.watch⟩, ⟨headerActionsAreReported.watch⟩, ⟨oneTimeReportComesOnce.watch⟩]
  scenario := usageAndPolicyCourse3
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
