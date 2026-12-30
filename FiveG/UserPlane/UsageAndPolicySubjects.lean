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
  planeSays 14 "upf" .supportsTrigger [.periodicTrigger] true,
  planeSays 15 "upf" .supportsTrigger [.thresholdTrigger] true,
  planeSays 16 "upf" .supportsTrigger [.onDemandTrigger] true,
  planeSays 17 "upf" .keepsAggregationLevels [.settingReportingKeys] true,
  planeSays 18 "upf" .combinesForMonitoring [.monitoringReported] true,
  planeSays 19 "upf" .combinesForCharging [.chargingReported] true,
  planeSays 20 "upf" .collectsAndReportsUsage [.urrGiven] true,
  planeSays 21 "smf" .givesTransportMarking [.qosFlowSetUp] true,
  planeSays 22 "smf" .givesSessionAmbr [.pduSessionSetUp] true,
  planeSays 23 "smf" .givesGfbrAndMfbr [.gbrFlow] true,
  planeSays 24 "smf" .sendsL4sIndicator [.l4sActivated] true,
  planeSays 25 "smf" .marksByImportanceList [.importanceListGiven, .pduWithImportance] true,
  planeSays 26 "smf" .weighsPduSetImportance [.pduSetHandling, .configuredForImportance] true,
  planeSays 27 "smf" .asksToCopyMarking [.intermediateSmfInserted, .markingIndicationReceived] true,
  planeSays 28 "smf" .givesAveragingWindow [.windowNotConfigured] true,
  planeSays 29 "smf" .givesAveragingWindow [.windowDiffersFromDefault] true,
  planeSays 30 "smf" .activatesL4sMarking [.threeGppAccess] true,
  planeSays 31 "smf" .weighsPduSetImportance [.noPduSetHandling] false,
  planeSays 32 "smf" .weighsPduSetImportance [.notConfiguredForImportance] false,
  planeSays 33 "smf" .asksToCopyMarking [.intermediateSmfInserted, .noMarkingIndication] false,
  planeSays 34 "smf" .givesAveragingWindow [.windowSameAsDefault] false,
  planeSays 35 "smf" .activatesL4sMarking [.nonThreeGppAccess] false,
  planeSays 36 "smf" .sendsL4sIndicator [.nonThreeGppAccess] false,
  planeSays 37 "smf" .decidesWhatToGive [.predefinedRuleChanges] true,
  planeSays 38 "smf" .givesApplicationId [.predefinedRuleChanges, .appFiltersInUpf] true,
  planeSays 39 "smf" .givesSteeringPolicyIds [.predefinedRuleChanges, .ruleHasSteeringIds] true,
  planeSays 40 "smf" .givesSdfFilters [.predefinedRuleChanges, .ruleHasSdfFilters] true,
  planeSays 41 "smf" .activatesHandlingPolicies [.predefinedRuleChanges, .handlingPoliciesInUpf] true,
  planeSays 42 "smf" .givesFilterAndParameters [.dynamicRuleWithAppOrHandling, .appFiltersInSmf] true,
  planeSays 43 "smf" .givesAppIdAndParameters [.dynamicRuleWithAppOrHandling, .appFiltersInUpf] true,
  planeSays 44 "smf" .keepsPccToPdrMapping [.pccRuleReceived] true,
  planeSays 45 "smf" .enforcesRedirection [.redirectInSmf] true,
  planeSays 46 "smf" .enforcesRedirection [.redirectInUpf] true,
  planeSays 47 "smf" .decidesWhatToGive [.redirectInformation] true,
  planeSays 48 "smf" .givesRedirectDestination [.redirectInformation, .redirectInUpf, .destinationFromRuleOrSmf] true,
  planeSays 49 "smf" .forwardsTrafficToSmf [.redirectInformation, .redirectInSmf] true
]

def usageAndPolicySubject1 : Subject where
  title := "23.501: usage, policing and PCC rules"
  members := [⟨smfHandlesUsageReporting.watch⟩, ⟨smfAsksOnlyUsage.watch⟩, ⟨triggersAreSupported.watch⟩, ⟨urrsMayBeShared.watch⟩, ⟨usageIsReportedAndCombined.watch⟩, ⟨usageIsCollectedAndReported.watch⟩, ⟨smfGivesFlowPolicing.watch⟩, ⟨policingOptions.watch⟩, ⟨policingOptionsAreBounded.watch⟩, ⟨pccRulesReachTheUpf.watch⟩, ⟨redirectionMayBeAnywhere.watch⟩, ⟨redirectionIsArranged.watch⟩]
  scenario := usageAndPolicyCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def usageAndPolicyCourse2 : List Event := [
  planeSays 1 "nef" .givesPfdsToSmf [.smfPullsPfds] true,
  planeSays 2 "nef" .givesPfdsToSmf [.pushManagement] true,
  planeSays 3 "nef" .givesPfdsToUpf [.activePdrWithAppId] true,
  planeSays 4 "nef" .givesPfdsToUpf [.pdrForNewAppId] true,
  planeSays 5 "nef" .givesUpdatedPfds [.pfdUpdateFromNef, .activePdrWithAppId] true,
  planeSays 6 "nef" .givesNefOrPreconfiguredPfds [.pfdsToProvide] true,
  planeSays 7 "nef" .overwritesStoredPfds [.pfdsReceived] true,
  planeSays 8 "nef" .usesPfdAnalytics [] true,
  planeSays 9 "nef" .changesPfdsByAnalytics [.analyticsReceived] true,
  planeSays 10 "smf" .retrievesPfds [.pfdsByLocalOam] false,
  planeSays 11 "smf" .fillsHeaderValue [.headerValueRefersToSmf] true,
  planeSays 12 "smf" .addsItselfAsEndpoint [.wantsHeaderNotifications] true,
  planeSays 13 "upf" .notifiesHeaderEvents [.headerReportingGiven] true,
  planeSays 14 "upf" .notifiesHeaderEvents [.noHeaderReporting] false
]

def usageAndPolicySubject2 : Subject where
  title := "23.501: usage, policing and PCC rules (2)"
  members := [⟨pfdsAreDistributed.watch⟩, ⟨pfdAnalyticsMayBeUsed.watch⟩, ⟨localPfdsAreNotRetrieved.watch⟩, ⟨smfShapesHeaderHandling.watch⟩, ⟨upfMayNotifyHeaderEvents.watch⟩, ⟨headerEventsNeedReporting.watch⟩]
  scenario := usageAndPolicyCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
