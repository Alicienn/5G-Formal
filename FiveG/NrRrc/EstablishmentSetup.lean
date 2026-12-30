import FiveG.NrRrc.Establishment

/-! What a UE does on RRCSetup, and what its RRCSetupComplete says (38.331 5.3.3.4). The fields that RRCReestablishmentComplete sets under the same conditions are stated here for both messages (5.3.7.5). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops)
open FiveG.NrIdle (inRrc entersRrc)

/-! ## Words of this clause -/

/-- To write a situation shortly: the same, when the message received answers a message of this name. -/
def setupAnswering {l : List Act} (r : RrcDeed l) (name : String) : RrcDeed l := { r with answered := { name := name } }

/-- The UE goes over a table of cases: a deed, and the facts of which one makes it due; an empty list makes it due always. -/
def setupDue {l : List Act} (x : RrcDeed l) (cases : List (Act × List Act)) : Bool := cases.any fun (d, fs) => x.deed == d && (fs.isEmpty || fs.any x.is)

def setupReestablishOrResume : List String := [rrcReestablishmentRequest, rrcResumeRequest, rrcResumeRequest1]
def setupResumeOrSetup : List String := [rrcResumeRequest, rrcResumeRequest1, rrcSetupRequest]

/-- What a UE that asked to re-establish or to resume does on RRCSetup, each step with the facts that make it due. -/
def setupFallbackCases : List (Act × List Act) :=
  [(ceaseForwarding, [ncrMt]),
   (tellsMac "stop cg-SDT-TimeAlignmentTimer if it runs", [configuredWith "sdt-MAC-PHY-CG-Config"]),
   (tellsMac "start the timeAlignmentTimer of the PTAG of tag-Id if it does not run", [configuredWith "sdt-MAC-PHY-CG-Config"]),
   (tellsMac "stop inactivePosSRS-TimeAlignmentTimer if it runs", [configuredWith "srs-PosRRC-Inactive", configuredWith "srs-PosTx-Hopping"]),
   (tellsMac "stop inactivePosSRS-ValidityAreaTAT if it runs", [configuredWith "srs-PosRRC-InactiveValidityAreaPreConfigList", configuredWith "srs-PosRRC-InactiveValidityAreaNonPreConfig"]),
   (macReset, [configuredWith "reception of MBS multicast in RRC_INACTIVE"]),
   (discarding "stored UE Inactive AS context and suspendConfig", []),
   (discarding "current AS security context", []),
   (releasing "radio resources of all established RBs but SRB0 and broadcast MRBs, with their RLC entities, PDCP entities and SDAP", []),
   (releasing "RRC configuration but the default L1 values, the default MAC Cell Group configuration, the CCCH configuration and broadcast MRBs", []),
   (informsUpper "fallback of the RRC connection", []),
   (appLayerForward, [appLayerWithoutIdle]), (appLayerRelease, [appLayerWithoutIdle]), (appLayerDiscardReports, [appLayerWithoutIdle]), (appLayerNotReporting, [appLayerWithoutIdle]),
   (stops t380, [timerRuns t380])]

/-- What the UE does on any RRCSetup. -/
def setupDiscardsPriorities := discarding "cell reselection priority information of cellReselectionPriorities or inherited from another RAT"
def setupAlwaysSteps : List Act :=
  [actsAs "5.3.5.5" "masterCellGroup", actsAs "5.3.5.6" "radioBearerConfig", setupDiscardsPriorities, stops t300, stops t301, stops t319, currentCellIsPCell,
   actsAs "5.3.5.16" "sl-L2RemoteUE-Config", actsAs "5.3.5.14" "sl-ConfigDedicatedNR", submission rrcSetupComplete]

/-- The timers that stop on RRCSetup only when they run, with what follows. -/
def setupTimerCases : List (Act × List Act) :=
  [(stops t319a, [timerRuns t319a]), (sdtOver, [timerRuns t319a]), (stops t390, [timerRuns t390]), (stops t302, [timerRuns t302]), (alleviationActions, [timerRuns t390, timerRuns t302]), (stops t320, [timerRuns t320])]

/-- What the UE does on an RRCSetup that answers RRCResumeRequest, RRCResumeRequest1 or RRCSetupRequest. -/
def setupStopsRelayReselection := carriesOut "stop of the relay (re)selection procedure"
def setupStopsCellReselection := carriesOut "stop of the cell re-selection procedure"
def setupConnectCases : List (Act × List Act) :=
  [(stops t331, [timerRuns t331]), (actsAs "5.7.8.3", [timerRuns t331]), (entersRrc connectedState, []), (setupStopsCellReselection, []), (setupStopsRelayReselection, [remoteUe, intermediateRelay])]

/-- The facts that RRCSetup reads in VarRLF-Report, and in the VarRLF-Report of 36.331. -/
def setupRlfHere := hasInfoIn "VarRLF-Report" "radio link failure or handover failure information"
def setupRplmnInRlf := fact "with the RPLMN in plmn-IdentityList of VarRLF-Report"
def setupSnpnInRlf := fact "with the registered SNPN in snpn-IdentityList of VarRLF-Report"
def setupFirstSince := fact "at its first RRCSetup since declaring the failure, reconnectCellId of VarRLF-Report not set after a failed re-establishment"
def setupChoRecovery := fact "supporting RLF-Report for conditional handover, with choCellId of VarRLF-Report set"
def setupLtmRecovery := fact "supporting RLF-Report for MCG LTM cell switch, with ltm-RecoveryCellId of VarRLF-Report set"
def setupLteRlfHere := hasInfoIn "VarRLF-Report of 36.331" "radio link failure or handover failure information"
def setupRplmnInLteRlf := fact "with the RPLMN in plmn-IdentityList of VarRLF-Report of 36.331"
def setupLteFirstSince := fact "at its first RRCSetup since declaring the failure, reconnectCellId of VarRLF-Report of 36.331 not set after a failed re-establishment"
def setupInterRatMro := supporting "RLF report for inter-RAT MRO NR of 36.306"
def setupTimeUntil := "timeUntilReconnection of VarRLF-Report"
def setupSinceFirst := "time since the radio link failure or first reconfiguration with sync failure in failedPCellId"
def setupSinceLast := "time since the last radio link failure or reconfiguration with sync failure"
def setupReconnectCell := setsValue "nrReconnectCellId of reconnectCellId in VarRLF-Report" "global cell identity and tracking area code of the PCell"
def setupLteTimeUntil := setsValue "timeUntilReconnection of VarRLF-Report of 36.331" "time since the last radio link failure or handover failure in LTE"
def setupLteReconnectCell := setsValue "nrReconnectCellId of reconnectCellId in VarRLF-Report of 36.331" "global cell identity and tracking area code of the PCell"
def setupRlfCase {l : List Act} (x : RrcDeed l) : Bool := x.is setupRlfHere && (x.is setupRplmnInRlf || x.is setupSnpnInRlf) && x.is setupFirstSince
def setupLteRlfCase {l : List Act} (x : RrcDeed l) : Bool := x.is setupInterRatMro && x.is setupLteRlfHere && x.is setupRplmnInLteRlf && x.is setupLteFirstSince

/-- The RPLMN is not in plmn-IdentityList of VarAppLayerPLMN-ListConfig. -/
def setupRplmnOutOfAppList := fact "with the RPLMN outside plmn-IdentityList of VarAppLayerPLMN-ListConfig"
def setupAppLayerSteps : List Act := [appLayerForward, appLayerReleaseWithVariables, appLayerDiscardReports, appLayerNotReporting]

/-! ## Steps on RRCSetup -/

/-- On an RRCSetup that answers RRCReestablishmentRequest, RRCResumeRequest or RRCResumeRequest1, the UE drops what it had: an NCR-MT tells NCR-Fwd to cease forwarding; with SDT configured grant resources, MAC stops cg-SDT-TimeAlignmentTimer and starts the timeAlignmentTimer of the PTAG of tag-Id; with positioning SRS for RRC_INACTIVE, MAC stops its timers; with multicast in RRC_INACTIVE, MAC is reset;
the stored UE Inactive AS context and suspendConfig, and the current AS security context with its keys, are discarded; the RBs but SRB0 and broadcast MRBs, and the RRC configuration but the defaults and broadcast MRBs, are released; upper layers learn of the fallback; each application layer measurement configuration without appLayerIdleInactiveConfig ends; T380 stops if it runs. -/
abbrev setupFallbackSteps : Rule (RrcDeed (setupFallbackCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ x.answers setupReestablishOrResume ∧ setupDue x setupFallbackCases
  demands x := x.done = true
  respected := setupAnswering (gets { name := rrcSetup } ceaseForwarding [ncrMt]) rrcResumeRequest
  broken := setupAnswering (gets { name := rrcSetup } (stops t380) [timerRuns t380] (done := false)) rrcReestablishmentRequest
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupFallbackSteps.watch : Watch setupFallbackSteps where read := rrcDeeds (setupFallbackCases.map (·.1))

/-- On any RRCSetup, the UE performs the cell group configuration with masterCellGroup and the radio bearer configuration with radioBearerConfig, discards the stored cell reselection priorities, stops T300, T301 and T319, takes the current cell as PCell, performs the L2 U2N Remote UE configuration and the sidelink dedicated configuration with what the message gives, and submits RRCSetupComplete. -/
abbrev setupOnEverySetup : Rule (RrcDeed setupAlwaysSteps) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ (x.deed ∈ setupAlwaysSteps ∨ x.submits rrcSetupComplete)
  demands x := x.done = true
  respected := gets { name := rrcSetup } (stops t300)
  broken := gets { name := rrcSetup } (submitsNamed rrcSetupComplete) [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupOnEverySetup.watch : Watch setupOnEverySetup where read := rrcDeeds setupAlwaysSteps

/-- On RRCSetup, a running T319a stops and SDT is no longer ongoing; a running T390 stops for all Access Categories, and a running T302 stops, each followed by the barring alleviation of 5.3.14.4; a running T320 stops. -/
abbrev setupStopsRunningTimers : Rule (RrcDeed (setupTimerCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ setupDue x setupTimerCases
  demands x := x.done = true
  respected := gets { name := rrcSetup } (stops t390) [timerRuns t390]
  broken := gets { name := rrcSetup } alleviationActions [timerRuns t302] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupStopsRunningTimers.watch : Watch setupStopsRunningTimers where read := rrcDeeds (setupTimerCases.map (·.1))

/-- On an RRCSetup that answers RRCResumeRequest, RRCResumeRequest1 or RRCSetupRequest, a running T331 stops with the actions of 5.7.8.3; the UE enters RRC_CONNECTED and stops cell re-selection, and an L2 U2N Remote UE or L2 Intermediate U2N Relay UE stops relay (re)selection if it is going on. -/
abbrev setupEntersConnected : Rule (RrcDeed (setupConnectCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ x.answers setupResumeOrSetup ∧ setupDue x setupConnectCases
  demands x := x.done = true
  respected := setupAnswering (gets { name := rrcSetup } (entersRrc connectedState)) rrcSetupRequest
  broken := setupAnswering (gets { name := rrcSetup } (entersRrc connectedState) [] (done := false)) rrcSetupRequest
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupEntersConnected.watch : Watch setupEntersConnected where read := rrcDeeds (setupConnectCases.map (·.1))

/-- On the first RRCSetup since a failure whose information is in VarRLF-Report for the RPLMN or the registered SNPN, when reconnectCellId was not set after a failed re-establishment, the UE sets timeUntilReconnection: from the failure in failedPCellId when it supports the report of a conditional handover with choCellId set, or of an MCG LTM cell switch with ltm-RecoveryCellId set; from the last failure otherwise. -/
abbrev setupTimeUntilReconnection : Rule (RrcDeed [setsValue setupTimeUntil setupSinceFirst, setsValue setupTimeUntil setupSinceLast]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ setupRlfCase x ∧ x.deed.name = setupTimeUntil
  demands x := x.done = true ∧ x.deed.value = if x.is setupChoRecovery || x.is setupLtmRecovery then setupSinceFirst else setupSinceLast
  respected := gets { name := rrcSetup } (setsValue setupTimeUntil setupSinceLast) [setupRlfHere, setupRplmnInRlf, setupFirstSince]
  broken := gets { name := rrcSetup } (setsValue setupTimeUntil setupSinceLast) [setupRlfHere, setupRplmnInRlf, setupFirstSince, setupChoRecovery]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupTimeUntilReconnection.watch : Watch setupTimeUntilReconnection where read := rrcDeeds [setsValue setupTimeUntil setupSinceFirst, setsValue setupTimeUntil setupSinceLast]

/-- In the same case, it sets nrReconnectCellId of VarRLF-Report to the global cell identity and the tracking area code of the PCell. A UE that supports the inter-RAT RLF report for MRO NR, with such a failure of LTE in the VarRLF-Report of 36.331 for the RPLMN, sets there the time since the last failure in LTE and nrReconnectCellId the same way. -/
abbrev setupReconnectCellId : Rule (RrcDeed [setupReconnectCell, setupLteTimeUntil, setupLteReconnectCell]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ ((setupRlfCase x ∧ x.deed = setupReconnectCell) ∨ (setupLteRlfCase x ∧ x.deed ∈ [setupLteTimeUntil, setupLteReconnectCell]))
  demands x := x.done = true
  respected := gets { name := rrcSetup } setupReconnectCell [setupRlfHere, setupSnpnInRlf, setupFirstSince]
  broken := gets { name := rrcSetup } setupLteTimeUntil [setupInterRatMro, setupLteRlfHere, setupRplmnInLteRlf, setupLteFirstSince] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupReconnectCellId.watch : Watch setupReconnectCellId where read := rrcDeeds [setupReconnectCell, setupLteTimeUntil, setupLteReconnectCell]

/-- On RRCSetup or RRCReestablishment, for each application layer measurement configuration with appLayerIdleInactiveConfig, when the RPLMN is not in VarAppLayerPLMN-ListConfig, the UE forwards its measConfigAppLayerId and tells upper layers of its release, releases it with its fields in the two variables, discards its reports not fully submitted, and no longer takes itself as configured to send them. -/
abbrev setupAppLayerOutsidePlmn : Rule (RrcDeed setupAppLayerSteps) where
  sources := [⟨"38.331", "5.3.3.4"⟩, ⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne [rrcSetup, rrcReestablishment] ∧ x.is appLayerWithIdle ∧ x.is setupRplmnOutOfAppList ∧ x.deed ∈ setupAppLayerSteps
  demands x := x.done = true
  respected := gets { name := rrcReestablishment } appLayerReleaseWithVariables [appLayerWithIdle, setupRplmnOutOfAppList]
  broken := gets { name := rrcSetup } appLayerForward [appLayerWithIdle, setupRplmnOutOfAppList] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupAppLayerOutsidePlmn.watch : Watch setupAppLayerOutsidePlmn where read := rrcDeeds setupAppLayerSteps

/-! ## The RRCSetupComplete -/

/-- The UE submits RRCSetupComplete because of RRCSetup. -/
def setupCompleteSent {l : List Act} (x : RrcDeed l) : Bool := x.got rrcSetup && x.submits rrcSetupComplete && x.done
/-- The two fields that every RRCSetupComplete has in the examples: the selected PLMN from plmn-IdentityInfoList and the NAS message. -/
def setupCompleteBase : List (String × String) := [("selectedPLMN-Identity", "plmn-IdentityInfoList"), ("dedicatedNAS-Message", present)]

def setupNpnSelected := fact "with an SNPN selected by upper layers, or a PLMN that it may or must access through a cell broadcasting a CAG ID"
def setupAmfGiven := givenByUpper "Registered AMF"
def setupAmfElsewhere := fact "with a Registered AMF of another PLMN than the one upper layers selected"

/-- With a 5G-S-TMSI from upper layers, ng-5G-S-TMSI-Value is ng-5G-S-TMSI-Part2 when RRCSetup answers RRCSetupRequest, and the whole ng-5G-S-TMSI otherwise. -/
abbrev setupCompleteTmsi : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupCompleteSent x ∧ x.is (givenByUpper "5G-S-TMSI")
  demands x := x.sent.get ng5GSTmsiValue = some (if x.answers [rrcSetupRequest] then ng5GSTmsiPart2 else ng5GSTmsi)
  respected := setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := (ng5GSTmsiValue, ng5GSTmsiPart2) :: setupCompleteBase }) [givenByUpper "5G-S-TMSI"]) rrcSetupRequest
  broken := setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [(ng5GSTmsiValue, ng5GSTmsiPart2)] }) [givenByUpper "5G-S-TMSI"]) rrcResumeRequest
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteTmsi.watch : Watch setupCompleteTmsi where read := rrcDeeds [submission rrcSetupComplete]

/-- The registeredAMF part of the message, when upper layers gave a Registered AMF: there with amf-Identifier, with plmnIdentity when the PLMN of that AMF is not the selected one, and with guami-Type. -/
def setupAmfRight (known : List Act) (m : RrcMessage) : Bool :=
  !known.contains setupAmfGiven || (m.has "registeredAMF" && m.has "amf-Identifier" && m.has "guami-Type" && (!known.contains setupAmfElsewhere || m.has "plmnIdentity"))

/-- In RRCSetupComplete, selectedPLMN-Identity comes from npn-IdentityInfoList when upper layers selected an SNPN, or a PLMN to be accessed through a cell broadcasting a CAG ID, and from plmn-IdentityInfoList otherwise; registeredAMF, with its plmnIdentity when that PLMN differs from the selected one, and guami-Type are there when upper layers gave a Registered AMF. -/
abbrev setupCompleteNetwork : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupCompleteSent x
  demands x := x.sent.get "selectedPLMN-Identity" = some (if x.is setupNpnSelected then "npn-IdentityInfoList" else "plmn-IdentityInfoList") ∧ setupAmfRight x.known x.sent
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := setupCompleteBase })
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("selectedPLMN-Identity", "plmn-IdentityInfoList")] }) [setupNpnSelected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteNetwork.watch : Watch setupCompleteNetwork where read := rrcDeeds [submission rrcSetupComplete]

/-- When RRCSetupComplete must have a field of what upper layers give and of the kind of node that connects. -/
def setupNodeFieldDue (known : List Act) (f : String) : Bool :=
  if f == "s-NSSAI-List" then known.contains (givenByUpper "one or more S-NSSAI")
  else if f == "onboardingRequest" then known.contains (givenByUpper "onboarding request indication")
  else if f == "dedicatedNAS-Message" then true
  else if f == "iab-NodeIndication" then known.contains (fact "connecting as an IAB-node that is not a mobile IAB-node")
  else if f == "mobileIAB-NodeIndication" then known.contains (fact "connecting as a mobile IAB-node")
  else if f == "ncr-NodeIndication" then known.contains (fact "connecting as an NCR-node")
  else false
def setupNodeFields : List String := ["s-NSSAI-List", "onboardingRequest", "dedicatedNAS-Message", "iab-NodeIndication", "mobileIAB-NodeIndication", "ncr-NodeIndication"]

/-- RRCSetupComplete has s-NSSAI-List when upper layers give S-NSSAIs, onboardingRequest when they give the onboarding request indication, always dedicatedNAS-Message with what they give, iab-NodeIndication when the UE connects as an IAB-node that is not mobile, mobileIAB-NodeIndication when it connects as a mobile IAB-node, ncr-NodeIndication when it connects as an NCR-node. -/
abbrev setupCompleteNodeFields : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupCompleteSent x
  demands x := setupNodeFields.all fun f => !setupNodeFieldDue x.known f || x.sent.has f
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := setupCompleteBase })
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("dedicatedNAS-Message", present)] }) [fact "connecting as an NCR-node"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteNodeFields.watch : Watch setupCompleteNodeFields where read := rrcDeeds [submission rrcSetupComplete]

/-- Facts that the availability fields of RRCSetupComplete read. -/
def setupCefInfo := hasInfoIn "VarConnEstFailReport or VarConnEstFailReportList" "connection establishment or resume failure information"
def setupCefRplmn := fact "with the RPLMN equal to plmn-Identity of VarConnEstFailReport or of an entry of VarConnEstFailReportList"
def setupCefSnpn := fact "with the registered SNPN equal to snpn-Identity of VarConnEstFailReport or of an entry of VarConnEstFailReportList"

/-- Whether RRCSetupComplete must have an availability field of idle, reselection, failure, mobility and application layer information, or the segmentation field. -/
def setupAvailabilityDue (known : List Act) (f : String) : Bool :=
  let k (a : Act) := known.contains a
  if f == "idleMeasAvailable" then (k (sibHas "SIB1" "idleModeMeasurementsNR") && k (hasInfoIn "VarMeasIdleReport" "NR idle/inactive measurements of cells other than the PCell"))
    || (k (sibHas "SIB1" "idleModeMeasurementsEUTRA") && k (hasInfoIn "VarMeasIdleReport" "E-UTRA idle/inactive measurements"))
  else if f == "reselectionMeasAvailable" then k (sibHas "SIB1" "reselectionMeasurementsNR") &&
    (if k (hasInfoIn "VarMeasReselectionConfig" "measReselectionCarrierListNR") then k (hasInfoIn "NR reselection measurements" "for a frequency of measReselectionCarrierListNR")
     else k (hasInfoIn "NR reselection measurements"))
  else if f == "connEstFailInfoAvailable" then k setupCefInfo && (k setupCefRplmn || k setupCefSnpn)
  else if f == "mobilityHistoryAvail" then k (supporting "storage of mobility history information") && k (hasInfoIn "VarMobilityHistoryReport")
  else if f == "measConfigReportAppLayerAvailable" then k appLayerWithIdle
  else if f == "ul-RRC-MaxCapaSegments" then k (supporting "uplink RRC segmentation of UECapabilityInformation as rrc-MaxCapaSegAllowed indicates")
  else false
def setupAvailabilityFields : List String :=
  ["idleMeasAvailable", "reselectionMeasAvailable", "connEstFailInfoAvailable", "mobilityHistoryAvail", "measConfigReportAppLayerAvailable", "ul-RRC-MaxCapaSegments"]

/-- RRCSetupComplete has idleMeasAvailable when SIB1 asks for NR idle measurements and the UE has some of cells other than the PCell, or SIB1 asks for E-UTRA ones and it has some; reselectionMeasAvailable when SIB1 has reselectionMeasurementsNR and the UE has NR reselection measurements, for a frequency of measReselectionCarrierListNR when that list is in VarMeasReselectionConfig;
connEstFailInfoAvailable when it has failure information of establishment or resume for the RPLMN or the registered SNPN; mobilityHistoryAvail when it supports and has mobility history; measConfigReportAppLayerAvailable when it stores an application layer measurement configuration with appLayerIdleInactiveConfig; ul-RRC-MaxCapaSegments when it supports the segmentation that rrc-MaxCapaSegAllowed allows. -/
abbrev setupCompleteAvailability : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupCompleteSent x
  demands x := setupAvailabilityFields.all fun f => !setupAvailabilityDue x.known f || x.sent.has f
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := ("connEstFailInfoAvailable", present) :: setupCompleteBase }) [setupCefInfo, setupCefSnpn]
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete }) [setupCefInfo, setupCefSnpn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteAvailability.watch : Watch setupCompleteAvailability where read := rrcDeeds [submission rrcSetupComplete]

def setupSegmentationSupport := supporting "uplink RRC segmentation of UECapabilityInformation as rrc-SegAllowed indicates"

/-- A UE that supports the segmentation of UECapabilityInformation that rrc-SegAllowed allows may put ul-RRC-Segmentation in RRCSetupComplete. -/
abbrev setupMaySegment : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := setupCompleteSent x ∧ x.is setupSegmentationSupport
  demands x := x.sent.has "ul-RRC-Segmentation"
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := ("ul-RRC-Segmentation", present) :: setupCompleteBase }) [setupSegmentationSupport]
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete }) [setupSegmentationSupport]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupMaySegment.watch : Watch setupMaySegment where read := rrcDeeds [submission rrcSetupComplete]

def setupSpeedPars := sibHas "SIB2" "speedStateReselectionPars"
/-- The mobility state of 38.304 that the UE had just before it entered RRC_CONNECTED, as a stored value. -/
def setupMobilityBefore := "mobility state just before RRC_CONNECTED"

/-- When RRCSetup answers RRCResumeRequest, RRCResumeRequest1 or RRCSetupRequest and SIB2 has speedStateReselectionPars, RRCSetupComplete has mobilityState, set to the mobility state of 38.304 just before RRC_CONNECTED. -/
abbrev setupCompleteMobilityState : Rule (RrcDeed [submission rrcSetupComplete]) where
  sources := [⟨"38.331", "5.3.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupCompleteSent x
  demands x := !(x.answers setupResumeOrSetup && x.is setupSpeedPars) || x.sent.get "mobilityState" == x.value setupMobilityBefore
  respected := { (setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := ("mobilityState", "normal") :: setupCompleteBase }) [setupSpeedPars]) rrcSetupRequest : RrcDeed [submission rrcSetupComplete]) with
    values := [(setupMobilityBefore, "normal")] }
  broken := { (setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete }) [setupSpeedPars]) rrcSetupRequest : RrcDeed [submission rrcSetupComplete]) with values := [(setupMobilityBefore, "normal")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteMobilityState.watch : Watch setupCompleteMobilityState where read := rrcDeeds [submission rrcSetupComplete]

/-! ## Fields that RRCSetupComplete and RRCReestablishmentComplete share -/

/-- The UE submits RRCSetupComplete because of RRCSetup, or RRCReestablishmentComplete because of RRCReestablishment. -/
def setupEitherComplete {l : List Act} (x : RrcDeed l) : Bool := ((x.got rrcSetup && x.submits rrcSetupComplete) || (x.got rrcReestablishment && x.submits rrcReestablishmentComplete)) && x.done
def setupEitherCompletion : List Act := [submission rrcSetupComplete, submission rrcReestablishmentComplete]

def setupNrLogs := hasInfoIn "VarLogMeasReport" "logged measurements for NR"
def setupLogsForNetwork := fact "with the RPLMN in plmn-IdentityList, or the registered SNPN in snpn-ConfigID-List, of VarLogMeasReport"
def setupSigLogType := hasInfoIn "VarLogMeasReport" "sigLoggedMeasType"
def setupLteSigLogType := fact "supporting override protection of signalling based logged MDT from LTE to NR, with sigLoggedMeasType in VarLogMeasReport of 36.331"
def setupLteLogs := hasInfoIn "VarLogMeasReport of 36.331" "logged measurements"

/-- The value that sigLogMeasConfigAvailable must have, or `none` when the text asks for no value: true while T330 runs, false when it does not and the UE has logged measurements of NR or LTE, when a sigLoggedMeasType is stored for NR, or for LTE by a UE with the inter-RAT override protection. -/
def setupSigLogValue {l : List Act} (x : RrcDeed l) : Option String :=
  if !(x.is setupSigLogType || x.is setupLteSigLogType) then none else if x.runs t330 then some "true" else if x.is setupNrLogs || x.is setupLteLogs then some "false" else none
/-- Whether the logged measurement fields must be there. -/
def setupLogFieldDue (known : List Act) (f : String) : Bool :=
  let base := known.contains setupNrLogs && known.contains setupLogsForNetwork
  if f == "logMeasAvailable" then base
  else if f == "logMeasAvailableBT" then base && known.contains (fact "with Bluetooth results in its logged measurements for NR")
  else if f == "logMeasAvailableWLAN" then base && known.contains (fact "with WLAN results in its logged measurements for NR")
  else false

/-- Both messages have logMeasAvailable when the UE has logged measurements for NR and VarLogMeasReport lists the RPLMN or the registered SNPN, with logMeasAvailableBT and logMeasAvailableWLAN when these include Bluetooth or WLAN results; and sigLogMeasConfigAvailable, when a sigLoggedMeasType is stored for NR, or for LTE by a UE with the inter-RAT override protection: true while T330 runs, false otherwise when it has logged measurements of NR or LTE. -/
abbrev setupCompleteLogs : Rule (RrcDeed setupEitherCompletion) where
  sources := [⟨"38.331", "5.3.3.4"⟩, ⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupEitherComplete x
  demands x := ["logMeasAvailable", "logMeasAvailableBT", "logMeasAvailableWLAN"].all (fun f => !setupLogFieldDue x.known f || x.sent.has f) ∧ (setupSigLogValue x).all fun v => x.sent.get "sigLogMeasConfigAvailable" == some v
  respected := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete, fields := [("sigLogMeasConfigAvailable", "true")] }) [setupSigLogType, timerRuns t330]
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("sigLogMeasConfigAvailable", "false")] }) [setupSigLogType, timerRuns t330]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteLogs.watch : Watch setupCompleteLogs where read := rrcDeeds setupEitherCompletion

/-- Whether the failure and success report fields must be there. -/
def setupReportFieldDue (known : List Act) (f : String) : Bool :=
  let k (a : Act) := known.contains a
  if f == "rlf-InfoAvailable" then (k setupRlfHere && (k setupRplmnInRlf || k setupSnpnInRlf)) || (k setupLteRlfHere && k (supporting "cross-RAT RLF reporting") && k setupRplmnInLteRlf)
  else if f == "successHO-InfoAvailable" then k (hasInfoIn "VarSuccessHO-Report") && (k (fact "with the RPLMN in plmn-IdentityList of VarSuccessHO-Report") || k (fact "with the registered SNPN in snpn-IdentityList of VarSuccessHO-Report"))
  else if f == "successPSCell-InfoAvailable" then k (hasInfoIn "VarSuccessPSCell-Report") &&
    (k (fact "with the RPLMN in plmn-IdentityList of VarSuccessPSCell-Report") || k (fact "with the registered SNPN in snpn-IdentityList of VarSuccessPSCell-Report"))
  else false

/-- Both messages have rlf-InfoAvailable when VarRLF-Report has failure information and lists the RPLMN or the registered SNPN, or when the VarRLF-Report of 36.331 has such information for the RPLMN and the UE can report RLF across RATs; successHO-InfoAvailable and successPSCell-InfoAvailable when VarSuccessHO-Report, or VarSuccessPSCell-Report, has information and lists the RPLMN or the registered SNPN. -/
abbrev setupCompleteReports : Rule (RrcDeed setupEitherCompletion) where
  sources := [⟨"38.331", "5.3.3.4"⟩, ⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupEitherComplete x
  demands x := ["rlf-InfoAvailable", "successHO-InfoAvailable", "successPSCell-InfoAvailable"].all fun f => !setupReportFieldDue x.known f || x.sent.has f
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("rlf-InfoAvailable", present)] }) [setupRlfHere, setupRplmnInRlf]
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete }) [setupRlfHere, setupRplmnInRlf]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteReports.watch : Watch setupCompleteReports where read := rrcDeeds setupEitherCompletion

def setupFlightPath := fact "with flight path information available"
def setupMusimRestriction := fact "supporting musim-CapRestrictionInd, having determined a temporary capability restriction"

/-- Both messages have flightPathInfoAvailable when the UE has flight path information, and musim-CapRestrictionInd when SIB1 has musim-CapRestrictionAllowed and the UE, which supports it, has determined a temporary capability restriction. -/
abbrev setupCompleteFlightAndMusim : Rule (RrcDeed setupEitherCompletion) where
  sources := [⟨"38.331", "5.3.3.4"⟩, ⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupEitherComplete x
  demands x := (x.isNot setupFlightPath || x.sent.has "flightPathInfoAvailable") ∧ (!(x.is (sibHas "SIB1" "musim-CapRestrictionAllowed") && x.is setupMusimRestriction) || x.sent.has "musim-CapRestrictionInd")
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("flightPathInfoAvailable", present)] }) [setupFlightPath]
  broken := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete }) [sibHas "SIB1" "musim-CapRestrictionAllowed", setupMusimRestriction]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupCompleteFlightAndMusim.watch : Watch setupCompleteFlightAndMusim where read := rrcDeeds setupEitherCompletion

/-! ## Pairs -/

/-- One RRCSetupComplete that says all that the rules on it ask. -/
def setupFullComplete : RrcDeed [submission rrcSetupComplete] :=
  setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [(ng5GSTmsiValue, ng5GSTmsiPart2), ("selectedPLMN-Identity", "plmn-IdentityInfoList"), ("dedicatedNAS-Message", present)] })
      [givenByUpper "5G-S-TMSI"]) rrcSetupRequest
def setupCompleteTmsi_with_setupCompleteNetwork : Agree setupCompleteTmsi setupCompleteNetwork := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteTmsi_with_setupCompleteNodeFields : Agree setupCompleteTmsi setupCompleteNodeFields := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteTmsi_with_setupCompleteAvailability : Agree setupCompleteTmsi setupCompleteAvailability := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteTmsi_with_setupCompleteMobilityState : Agree setupCompleteTmsi setupCompleteMobilityState := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteNetwork_with_setupCompleteNodeFields : Agree setupCompleteNetwork setupCompleteNodeFields := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteNetwork_with_setupCompleteAvailability : Agree setupCompleteNetwork setupCompleteAvailability := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteNetwork_with_setupCompleteMobilityState : Agree setupCompleteNetwork setupCompleteMobilityState := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteNodeFields_with_setupCompleteAvailability : Agree setupCompleteNodeFields setupCompleteAvailability := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteNodeFields_with_setupCompleteMobilityState : Agree setupCompleteNodeFields setupCompleteMobilityState := ⟨setupFullComplete, by decide +kernel⟩
def setupCompleteAvailability_with_setupCompleteMobilityState : Agree setupCompleteAvailability setupCompleteMobilityState := ⟨setupFullComplete, by decide +kernel⟩
/-- A UE with the segmentation support that uses its permission. -/
def setupSegmentingComplete : RrcDeed [submission rrcSetupComplete] :=
  setupAnswering (gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [(ng5GSTmsiValue, ng5GSTmsiPart2), ("selectedPLMN-Identity", "plmn-IdentityInfoList"), ("dedicatedNAS-Message", present), ("ul-RRC-Segmentation", present)] })
      [givenByUpper "5G-S-TMSI", setupSegmentationSupport]) rrcSetupRequest
def setupMaySegment_with_setupCompleteTmsi : Agree setupMaySegment setupCompleteTmsi := ⟨setupSegmentingComplete, by decide +kernel⟩
def setupMaySegment_with_setupCompleteNetwork : Agree setupMaySegment setupCompleteNetwork := ⟨setupSegmentingComplete, by decide +kernel⟩
def setupMaySegment_with_setupCompleteNodeFields : Agree setupMaySegment setupCompleteNodeFields := ⟨setupSegmentingComplete, by decide +kernel⟩
def setupMaySegment_with_setupCompleteAvailability : Agree setupMaySegment setupCompleteAvailability := ⟨setupSegmentingComplete, by decide +kernel⟩
def setupMaySegment_with_setupCompleteMobilityState : Agree setupMaySegment setupCompleteMobilityState := ⟨setupSegmentingComplete, by decide +kernel⟩
/-- One completion that the three shared rules accept. -/
def setupPlainCompletion : RrcDeed setupEitherCompletion := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete })
def setupCompleteLogs_with_setupCompleteReports : Agree setupCompleteLogs setupCompleteReports := ⟨setupPlainCompletion, by decide +kernel⟩
def setupCompleteLogs_with_setupCompleteFlightAndMusim : Agree setupCompleteLogs setupCompleteFlightAndMusim := ⟨setupPlainCompletion, by decide +kernel⟩
def setupCompleteReports_with_setupCompleteFlightAndMusim : Agree setupCompleteReports setupCompleteFlightAndMusim := ⟨setupPlainCompletion, by decide +kernel⟩

end FiveG.NrRrc
