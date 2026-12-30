import FiveG.NrRrc.EstablishmentFailure
import FiveG.NrRrc.Story

/-! Rules of 5.3.3 that a UE respects together, each subject with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act story starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-- What a UE in RRC_IDLE does when upper layers ask for a connection, with their Access Category, and its access is allowed. -/
def establishmentStart (request : RrcMessage) : List (FiveG.Nas.Saying × Act) :=
  uponCause (askedByUpper establishmentRequest) ([initiates setupProcedure, actsAs "5.3.14"] ++ setupDirectSteps ++ [starts t300, submitsRrc request])

/-- A UE that upper layers know in the tracking area of the cell asks for a connection and gets RRCSetup. -/
def establishmentSuccessScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper "5G-S-TMSI", givenByUpper establishmentCause "mo-Data"] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, ng5GSTmsiPart1), (establishmentCause, "mo-Data")] } ++
    uponCause (receivesRrc { name := rrcSetup }) [actsAs "5.3.5.5" "masterCellGroup", actsAs "5.3.5.6" "radioBearerConfig", setupDiscardsPriorities, stops t300, stops t301, stops t319,
      entersRrc connectedState, setupStopsCellReselection, currentCellIsPCell, actsAs "5.3.5.16" "sl-L2RemoteUE-Config", actsAs "5.3.5.14" "sl-ConfigDedicatedNR",
      submitsRrc { name := rrcSetupComplete, fields := [(ng5GSTmsiValue, ng5GSTmsiPart2), ("selectedPLMN-Identity", "plmn-IdentityInfoList"), ("dedicatedNAS-Message", present)] }] ++ settling)

def establishmentSuccessSubject : Subject where
  title := "RRC connection establishment that succeeds"
  members := [⟨setupOnRequest.watch⟩, ⟨setupChecksAccess.watch⟩, ⟨setupInitialSteps.watch⟩, ⟨setupRequestIdentity.watch⟩,
    ⟨setupRequestCause.watch⟩, ⟨setupOnEverySetup.watch⟩, ⟨setupEntersConnected.watch⟩, ⟨setupCompleteTmsi.watch⟩, ⟨setupCompleteNetwork.watch⟩, ⟨setupCompleteNodeFields.watch⟩,
    ⟨setupCompleteAvailability.watch⟩, ⟨setupCompleteMobilityState.watch⟩, ⟨setupCompleteLogs.watch⟩, ⟨setupCompleteReports.watch⟩, ⟨setupCompleteFlightAndMusim.watch⟩]
  scenario := establishmentSuccessScenario
  together := Or.inr (by decide +kernel)

/-- Three UEs that fail: T300 expires for the first, on another cell than the one of its last report; the second re-selects a cell while T300 runs; upper layers abort for the third. -/
def establishmentFailureScenario : List Event :=
  story 10 "UE-A" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper establishmentCause "mo-Signalling"] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Signalling")], numbers := [(randomValue, 4242)] } ++
    uponCause (expires t300) ([macResetAndRlcReestablishment, establishmentCountReset] ++ establishmentReportSteps.take 3 ++
      [setsValue establishmentNetworkId establishmentPlmnId, informsUpper "failure to establish the RRC connection"]) ++ settling) ++
  story 40 "UE-B" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper establishmentCause "mo-Data"] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 7)] } ++
    uponCause establishmentReselection [goesToIdle causeFailure] ++ settling) ++
  story 70 "UE-C" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper establishmentCause "mo-Data"] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 99)] } ++
    uponCause (askedByUpper establishmentAbort) [stops t300, macResetAndRlcReestablishment] ++ settling)

def establishmentFailureSubject : Subject where
  title := "RRC connection establishment that fails"
  members := [⟨setupInitialSteps.watch⟩, ⟨establishmentDropsOnNewCell.watch⟩, ⟨establishmentLowerLayersReset.watch⟩, ⟨establishmentResetsCount.watch⟩,
    ⟨establishmentStoresFailure.watch⟩, ⟨establishmentStoresNetwork.watch⟩, ⟨establishmentAbortSteps.watch⟩]
  scenario := establishmentFailureScenario
  together := Or.inr (by decide +kernel)

/-- Three UEs that must not start or go on: one in RRC_CONNECTED that upper layers ask for a connection, one whose access is barred, one whose sidelink frequency has a normal pool in SIB12. -/
def establishmentRefusalScenario : List Event :=
  story 10 "UE-D" (aUe ++ knowing [inConnected, setupEssentialSi] ++ uponCause (askedByUpper establishmentRequest) [] [initiates setupProcedure] ++ settling) ++
  story 20 "UE-E" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven] ++
    uponCause (askedByUpper establishmentRequest) [initiates setupProcedure, actsAs "5.3.14", considering "the access attempt" "barred"] [slRlc0Specified, starts t300] ++ settling) ++
  story 30 "UE-F" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool] ++
    uponCause (meetsInRrc "sidelink data") [] [initiates setupProcedure setupForSlCommunication, initiates setupProcedure setupForSlDiscovery, initiates setupProcedure setupForV2x] ++ settling)

def establishmentRefusalSubject : Subject where
  title := "RRC connection establishment that must not start or go on"
  members := [⟨setupOnlyIdleWithSi.watch⟩, ⟨setupEndsWhenBarred.watch⟩, ⟨setupOneBranch.watch⟩, ⟨setupSlCommunicationOnly.watch⟩, ⟨setupSlDiscoveryOnly.watch⟩, ⟨setupV2xOnly.watch⟩]
  scenario := establishmentRefusalScenario
  together := Or.inr (by decide +kernel)

/-- A UE with NSAG information and TA reporting starts, measures while it waits, and is rejected; an (e)RedCap UE without CD-SSB measures, then re-selects;
an L2 U2N Relay UE connects for its remote UE; a gNB that cannot find the context of a UE answers its re-establishment with RRCSetup. -/
def establishmentDetailsScenario : List Event :=
  story 10 "UE-G" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, setupNsagGiven, setupTaReporting, givenByUpper establishmentCause "mo-Data"] ++
    uponCause (askedByUpper establishmentRequest) ([initiates setupProcedure, actsAs "5.3.14", setupNsagApplied, tellsLower "TA report initiation"] ++ setupDirectSteps ++
      [starts t300, submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 31)] }]) ++
    uponCause (meetsInRrc "measurement occasion") [setupKeepsReselecting] ++
    uponCause (receivesRrc { name := rrcReject }) [actsAs "5.3.15"] ++ settling) ++
  story 40 "UE-H" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupRedCapWithoutCdSsb, givenByUpper establishmentCause "mo-Signalling"] ++
    uponCause (askedByUpper establishmentRequest) [initiates setupProcedure, starts t300,
      submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Signalling")], numbers := [(randomValue, 5)] }] ++
    uponCause (meetsInRrc "measurement occasion") [setupKeepsReselecting] ++ knowing [setupReselectionDue] ++
    uponCause (meetsInRrc "measurement occasion") [setupReselects] ++ settling) ++
  story 70 "UE-I" (aUe ++ knowing [inRrc idleState, relayUe] ++ uponCause (meetsInRrc setupFromRemoteOnRlc) [initiates setupProcedure] ++ settling) ++
  story 90 "gNB" (aNetwork ++ knowing [networkSees "unable to retrieve or verify the UE context"] ++
    uponCause (receivesRrc { name := rrcReestablishmentRequest }) [submitsRrc { name := rrcSetup }] ++ settling)

def establishmentDetailsSubject : Subject where
  title := "RRC connection establishment: NSAG, TA report, waiting for the answer, relays, reject and fallback by the network"
  members := [⟨setupAppliesNsag.watch⟩, ⟨setupTaReport.watch⟩, ⟨setupKeepsMeasuring.watch⟩, ⟨setupRedCapMayReselect.watch⟩, ⟨setupReselectsWhenDue.watch⟩,
    ⟨setupForRelays.watch⟩, ⟨setupAsFallback.watch⟩, ⟨establishmentRejected.watch⟩]
  scenario := establishmentDetailsScenario
  together := Or.inr (by decide +kernel)

/-- Two UEs whose T300 expires: the first appends its report to the list and takes the temporary offset, the second clears a list of another network;
a third ends barring by a cell selection; a fourth drops its reports two days after the failure. -/
def establishmentReportsScenario : List Event :=
  story 10 "UE-J" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper establishmentCause "mo-Data", establishmentMultipleCef, establishmentReportHeld,
      establishmentReportOurs, establishmentRoomInList, establishmentOffsetCase, FiveG.Nas.fact "with numberOfConnFail below 8"] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 12)] } ++
    uponCause (expires t300) [establishmentAppends, establishmentUsesOffset, carriesOut "increment of numberOfConnFail by one"] ++ settling) ++
  story 40 "UE-K" (aUe ++ knowing [inRrc idleState, setupEssentialSi, setupCategoryGiven, givenByUpper establishmentCause "mo-Data", establishmentMultipleCef, establishmentListHeld,
      establishmentListForeign] ++
    establishmentStart { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 13)] } ++
    uponCause (expires t300) [establishmentClearsList] ++ settling) ++
  story 70 "UE-L" (aUe ++ knowing [inRrc idleState, timerRuns t390] ++ uponCause establishmentSelection [stops t390, alleviationActions] ++ settling) ++
  story 90 "UE-M" (aUe ++ knowing [inRrc idleState, establishmentTwoDaysOn] ++ uponCause (meetsInRrc "time passing") [establishmentDiscardsReports] ++ settling)

def establishmentReportsSubject : Subject where
  title := "RRC connection establishment: the failure reports kept after T300, the temporary offset, and barring ended by a new cell"
  members := [⟨establishmentAppendsReport.watch⟩, ⟨establishmentClearsForeignList.watch⟩, ⟨establishmentStoresAvailable.watch⟩, ⟨establishmentTemporaryOffset.watch⟩,
    ⟨establishmentMayDiscardOld.watch⟩, ⟨establishmentAlleviatesOnNewCell.watch⟩]
  scenario := establishmentReportsScenario
  together := Or.inr (by decide +kernel)

/-- An NCR-MT in RRC_INACTIVE asks to resume and gets RRCSetup: it falls back, stops its timers, ends its application layer measurements outside their PLMNs,
fills its radio link failure report, and segments its capabilities. -/
def establishmentFallbackScenario : List Event :=
  story 10 "UE-N" (aUe ++ knowing [inRrc inactiveState, ncrMt, timerRuns t380, timerRuns t390, appLayerWithIdle, setupRplmnOutOfAppList, setupRlfHere, setupRplmnInRlf, setupFirstSince,
      setupSegmentationSupport] ++
    uponCause (meetsInRrc "resumption") [submitsRrc { name := rrcResumeRequest }] ++
    uponCause (receivesRrc { name := rrcSetup }) [ceaseForwarding, discarding "stored UE Inactive AS context and suspendConfig", discarding "current AS security context",
      releasing "radio resources of all established RBs but SRB0 and broadcast MRBs, with their RLC entities, PDCP entities and SDAP",
      releasing "RRC configuration but the default L1 values, the default MAC Cell Group configuration, the CCCH configuration and broadcast MRBs",
      informsUpper "fallback of the RRC connection", stops t380, stops t390, appLayerForward, appLayerReleaseWithVariables, appLayerDiscardReports, appLayerNotReporting,
      setupReconnectCell, setsValue setupTimeUntil setupSinceLast, submitsRrc { name := rrcSetupComplete, fields := ("ul-RRC-Segmentation", present) :: setupCompleteBase }] ++ settling)

def establishmentFallbackSubject : Subject where
  title := "RRCSetup in answer to a resumption: the fallback, the timers, the application layer measurements, the failure report and segmentation"
  members := [⟨setupFallbackSteps.watch⟩, ⟨setupStopsRunningTimers.watch⟩, ⟨setupAppLayerOutsidePlmn.watch⟩, ⟨setupReconnectCellId.watch⟩, ⟨setupTimeUntilReconnection.watch⟩,
    ⟨setupMaySegment.watch⟩]
  scenario := establishmentFallbackScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
