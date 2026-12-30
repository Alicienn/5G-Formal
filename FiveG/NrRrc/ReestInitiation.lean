import FiveG.NrRrc.Reading
import FiveG.NrRrc.UpperRelease

/-! The RRC connection re-establishment (38.331 5.3.7): when the UE initiates it, or goes to RRC_IDLE instead (5.3.7.1, 5.3.7.2), and what it does upon initiation (5.3.7.2).
The words of the whole procedure are here; the actions after the selection of a cell or relay, and the messages, are in `ReestSelection.lean` and `ReestMessages.lean`.

How to write it: the trigger is the cause (`meetsInRrc` with one of the names below, a lower layer indication of integrity failure naming the SRB, the expiry of T316, a NotificationMessageSidelink, the PC5 release from upper layers), with the facts that the trigger needs.
The UE then writes `does reestInitiation` and the steps of 5.3.7.2 in the same turn. What made the UE initiate the procedure is said, for the later turns, with the fact `reestDueTo`. -/
namespace FiveG.NrRrc
open FiveG.NrRlc (Octets)
open FiveG.Nas (Act fact expires starts stops letters)

/-! ## Words of the procedure -/

/-- Deed: the UE initiates the RRC connection re-establishment procedure. -/
def reestInitiation := initiates "RRC connection re-establishment"

/-- Causes: what the UE meets that may start the procedure, as other clauses detect it. -/
def reestRlfMcg := "radio link failure of the MCG"
def reestSyncFailureMcg := "reconfiguration with sync failure of the MCG"
def reestMobilityFailure := "mobility from NR failure"
def reestReconfigFailure := "RRC reconfiguration failure"
def reestRlfScg := "radio link failure of the SCG"
def reestSyncFailureScg := "reconfiguration with sync failure of the SCG"
def reestScgChangeFailure := "SCG change failure of 36.331"
def reestScgConfigFailure := "SCG configuration failure"
def reestSidelinkRlf := "sidelink radio link failure detected by the L2 U2N Remote UE"
def reestPc5Released := "PC5 unicast link release indicated by upper layers"
def reestN3cFailure := "failure of the N3C indirect path of all relay UEs"

/-- Facts that a trigger needs. -/
def reestT316 := configuredWith "t316"
def reestScgSuspended := fact "with SCG transmission suspended"
def reestPscellChanging := fact "in a PSCell change or a PSCell addition"
def reestScgDeactivated := fact "with the SCG deactivated"
def reestMcgSuspended := fact "with MCG transmission suspended, the direct path when MP is configured"
def reestIndirectSuspended := fact "with transmission of the indirect path suspended"
def reestIndirectChanging := fact "in an MP indirect path addition or change"

/-- Fact: the procedure under way was initiated because of this: `reestRlf` (radio link failure, 5.3.10.3), `reestSync` (reconfiguration with sync failure, 5.3.5.8.3), `reestLtmSync` (reconfiguration with sync failure of the MCG for an LTM cell switch that lower layers or its execution conditions triggered, 5.3.5.18.6), `reestMobilityFailure` (mobility from NR failure, 5.4.3.5), `reestReconfig` (reconfiguration failure, 5.3.5.8.2). Nothing of these: another trigger. -/
def reestDueTo (why : String) : Act := { verb := "re-establishes the RRC connection because of", name := why }
def reestRlf := "radio link failure"
def reestSync := "reconfiguration with sync failure"
def reestLtmSync := "reconfiguration with sync failure for an LTM cell switch"
def reestReconfig := "reconfiguration failure"

/-- The lower layer indication of an integrity check failure names the SRB in its value. -/
def reestOnSrb (n : Nat) : String := "SRB" ++ toString n
/-- Fact, said before the cause: the integrity check failure was detected on the RRCReestablishment message. -/
def reestOnReestMessage := fact "seeing the integrity check failure detected on the RRCReestablishment message"

/-- Causes of the selection that ends the search while T311 runs, and of what ends the procedure. -/
def reestSuitableCell := "selection of a suitable NR cell"
def reestSuitableRelay := "selection of a suitable L2 U2N Relay UE"
def reestInterRatCell := "selection of an inter-RAT cell"
def reestCellUnsuitable := "selected cell no longer suitable by the cell selection criteria"
def reestRelayUnsuitable := "selected L2 U2N Relay UE no longer suitable"

/-- To write a situation shortly: the same, after these deeds of the turn, the last first. -/
def reestLater {l : List Act} (earlier : List Act) (x : RrcDeed l) : RrcDeed l := { x with earlier := earlier }

/-! ## When the procedure is initiated -/

/-- One of the triggers of 5.3.7.2 holds: the cause, with the facts that it needs. -/
def reestTriggered {l : List Act} (x : RrcDeed l) : Bool :=
  let mp := x.is mpConfigured; let mcg := x.is reestMcgSuspended
  (x.after (meetsInRrc reestRlfMcg) && (x.isNot reestT316 || x.is reestScgSuspended || x.is reestPscellChanging || x.is reestScgDeactivated || (mp && (x.is reestIndirectSuspended || x.is reestIndirectChanging)))) ||
  x.after (meetsInRrc reestSyncFailureMcg) || x.after (meetsInRrc reestMobilityFailure) || x.after (meetsInRrc reestReconfigFailure) ||
  (x.cause.verb == (toldByLower "").verb && x.cause.name == integrityFailure && (((x.cause.value == reestOnSrb 1 || x.cause.value == reestOnSrb 2) && x.isNot reestOnReestMessage) || (x.cause.value == reestOnSrb 3 && mcg))) ||
  (mcg && (x.after (meetsInRrc reestRlfScg) || x.after (meetsInRrc reestSyncFailureScg) || x.after (meetsInRrc reestScgChangeFailure) || x.after (meetsInRrc reestScgConfigFailure))) ||
  x.after (expires t316) ||
  (x.after (meetsInRrc reestSidelinkRlf) && x.is remoteUe && ((x.is inConnected && !mp) || (mp && mcg))) ||
  (x.got notificationMessageSidelink && x.message.has "indicationType" && ((x.is inConnected && ((x.is remoteUe && !mp) || x.is intermediateRelay)) || (mp && mcg))) ||
  (x.after (meetsInRrc reestPc5Released) && x.is remoteUe && ((x.is inConnected && !mp && !x.runs t301) || (mp && mcg))) ||
  (mp && mcg && x.after (meetsInRrc reestN3cFailure))

/-- AS security is activated, and SRB2 is set up with at least one DRB or multicast MRB; for an IAB-MT or an NCR-MT, SRB2 is enough. -/
def reestBearersReady {l : List Act} (x : RrcDeed l) : Bool := x.is srb2Up && (x.is drbUp || x.is iabMt || x.is ncrMt)
def reestReady {l : List Act} (x : RrcDeed l) : Bool := x.is asSecurityOn && reestBearersReady x

/-- When a trigger of 5.3.7.2 holds for a UE with AS security activated and with SRB2 and a DRB or multicast MRB set up (SRB2 alone for IAB and NCR), the UE initiates the re-establishment. The triggers: a radio link failure of the MCG without t316 configured, or while SCG transmission is suspended, a PSCell change or addition is ongoing, or the SCG is deactivated, or, with MP configured, while transmission of the indirect path is suspended or an indirect path addition or change is ongoing;
a reconfiguration with sync failure of the MCG; a mobility from NR failure; an integrity check failure that lower layers indicate on SRB1 or SRB2; a reconfiguration failure; while MCG transmission is suspended, a radio link failure, a reconfiguration with sync failure, a change failure or a configuration failure of the SCG, or an integrity check failure on SRB3; the expiry of T316;
for an L2 U2N Remote UE in RRC_CONNECTED without MP, a sidelink radio link failure, a NotificationMessageSidelink with indicationType (so too for an L2 Intermediate U2N Relay UE in RRC_CONNECTED), or a release of the PC5 unicast link to its relay indicated by upper layers while T301 does not run;
with MP configured and the direct path suspended, a sidelink radio link failure of the indirect path, a NotificationMessageSidelink with indicationType, a PC5 unicast link release from upper layers, or the failure of the N3C indirect path of all relay UEs. -/
abbrev reestInitiatesOnTrigger : Rule (RrcDeed [reestInitiation]) where
  sources := [⟨"38.331", "5.3.7.1"⟩, ⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestTriggered x = true ∧ reestReady x = true ∧ x.deed = reestInitiation
  demands x := x.done = true
  respected := upon (meetsInRrc reestRlfMcg) reestInitiation [asSecurityOn, srb2Up, drbUp]
  broken := upon (meetsInRrc reestRlfMcg) reestInitiation [asSecurityOn, srb2Up, drbUp] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestInitiatesOnTrigger.watch : Watch reestInitiatesOnTrigger where read := rrcDeeds [reestInitiation]

/-- The UE initiates the re-establishment on these triggers and on nothing else: an integrity check failure detected on the RRCReestablishment message itself, for instance, is none. -/
abbrev reestOnlyOnTriggers : Rule (RrcDeed [reestInitiation]) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestTriggered x = false ∧ x.deed = reestInitiation
  demands x := x.done = false
  respected := upon (toldByLower integrityFailure (reestOnSrb 1)) reestInitiation [reestOnReestMessage, asSecurityOn, srb2Up, drbUp] (done := false)
  broken := upon (toldByLower integrityFailure (reestOnSrb 1)) reestInitiation [reestOnReestMessage, asSecurityOn, srb2Up, drbUp]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestOnlyOnTriggers.watch : Watch reestOnlyOnTriggers where read := rrcDeeds [reestInitiation]

/-- The UE does not initiate the re-establishment when AS security is not activated, nor when SRB2 with a DRB or multicast MRB (SRB2 for IAB and NCR) is not set up. -/
abbrev reestNotUnready : Rule (RrcDeed [reestInitiation]) where
  sources := [⟨"38.331", "5.3.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestReady x = false ∧ x.deed = reestInitiation
  demands x := x.done = false
  respected := upon (meetsInRrc reestRlfMcg) reestInitiation [srb2Up, drbUp] (done := false)
  broken := upon (meetsInRrc reestRlfMcg) reestInitiation [srb2Up, drbUp]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestNotUnready.watch : Watch reestNotUnready where read := rrcDeeds [reestInitiation]

/-- The release cause with which a UE that may not re-establish goes to RRC_IDLE: 'other' without AS security, 'RRC connection failure' with AS security but without the bearers. -/
def reestIdleCause {l : List Act} (x : RrcDeed l) : Act := if x.is asSecurityOn then goesToIdle causeFailure else goesToIdle causeOther

/-- When a trigger holds but the UE may not re-establish, it goes to RRC_IDLE at once: with the release cause 'other' if AS security is not activated, with 'RRC connection failure' if it is but SRB2 with a DRB or multicast MRB (SRB2 for IAB and NCR) is not set up; and not with the other cause. -/
abbrev reestIdleInstead : Rule (RrcDeed [goesToIdle causeOther, goesToIdle causeFailure]) where
  sources := [⟨"38.331", "5.3.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestTriggered x = true ∧ reestReady x = false ∧ x.deed ∈ [goesToIdle causeOther, goesToIdle causeFailure]
  demands x := x.done = (x.deed == reestIdleCause x)
  respected := upon (meetsInRrc reestRlfMcg) (goesToIdle causeFailure) [asSecurityOn, srb2Up]
  broken := upon (meetsInRrc reestRlfMcg) (goesToIdle causeOther) [asSecurityOn, srb2Up]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestIdleInstead.watch : Watch reestIdleInstead where read := rrcDeeds [goesToIdle causeOther, goesToIdle causeFailure]

/-! ## Upon initiation -/

/-- The timers that the initiation stops if they run, and T311, which it starts. -/
def reestInitiationTimers : List Act := [stops t310, stops t312, stops t304, starts t311, stops t316, stops t421]

/-- Upon initiation, the UE stops T310, T312, T304, T316 and T421 if they run, and starts T311. -/
abbrev reestInitiationTimersRule : Rule (RrcDeed reestInitiationTimers) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ (x.deed = starts t311 ∨ (x.deed ∈ [stops t310, stops t312, stops t304, stops t316, stops t421] ∧ x.runs x.deed.name = true))
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (starts t311))
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (stops t310) [timerRuns t310] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestInitiationTimersRule.watch : Watch reestInitiationTimersRule where read := rrcDeeds reestInitiationTimers

/-! ### The configurations released, with their timers

The same list is released on initiation by a UE with neither attemptCondReconfig nor attemptLTM-Switch, and, by a UE with one of them, once it has selected a cell that it does not use for conditional reconfiguration or LTM (5.3.7.3). -/

/-- Each configuration that is released if it is configured, with the timer stopped if it runs; `true` when the timer is the one of the MCG. -/
def reestReleaseList : List (String × Option String × Bool) :=
  [("delayBudgetReportingConfig", some t342, false), ("overheatingAssistanceConfig", some t345, false), ("idc-AssistanceConfig", none, false), ("btNameList", none, false),
   ("wlanNameList", none, false), ("sensorNameList", none, false), ("drx-PreferenceConfig for the MCG", some "T346a", true), ("maxBW-PreferenceConfig for the MCG", some "T346b", true),
   ("maxCC-PreferenceConfig for the MCG", some "T346c", true), ("maxMIMO-LayerPreferenceConfig for the MCG", some "T346d", true), ("minSchedulingOffsetPreferenceConfig for the MCG", some "T346e", true),
   ("rlm-RelaxationReportingConfig for the MCG", some "T346j", true), ("bfd-RelaxationReportingConfig for the MCG", some "T346k", true), ("releasePreferenceConfig", some "T346f", false),
   ("onDemandSIB-Request", some t350, false), ("referenceTimePreferenceReporting", none, false), ("sl-AssistanceConfigNR", none, false), ("obtainCommonLocation", none, false),
   ("musim-GapAssistanceConfig", some "T346h", false), ("musim-GapPriorityAssistanceConfig", none, false), ("musim-LeaveAssistanceConfig", none, false),
   ("musim-CapabilityRestrictionConfig", some "T346n", false), ("ul-GapFR2-PreferenceConfig", none, false), ("scg-DeactivationPreferenceConfig", some "T346i", false),
   ("propDelayDiffReportConfig", none, false), ("rrm-MeasRelaxationReportingConfig", none, false), ("maxBW-PreferenceConfigFR2-2", none, false), ("maxMIMO-LayerPreferenceConfigFR2-2", none, false),
   ("minSchedulingOffsetPreferenceConfigExt", none, false), ("multiRx-PreferenceReportingConfigFR2", some "T346m", false), ("aerial-FlightPathAvailabilityConfig", none, false),
   ("ul-TrafficInfoReportingConfig", some "T346l", false), ("gapOccasionCancelRatioReportConfig", some "T346o", false), ("lpwus-OffsetPreferenceConfig for the MCG", some "T346p", true),
   ("loggedDataCollectionAssistanceConfig", none, false), ("applicabilityReportConfig", none, false), ("dataCollectionPreferenceConfig", none, false), ("assisted-SSB-MTC-MG-Config", none, false),
   ("fbs-PreferenceReportingConfig", some "T346q", false)]

/-- The stop of a timer, of the MCG when it is one of the MCG. Without `.of`, a stop of T346l stops all its instances. -/
def reestTimerStop (timer : String) (mcg : Bool) : Act := if mcg then (stops timer).of (letters "MCG") else stops timer

/-- The deeds of the release: reset of MAC, release of spCellConfig and of the MCG SCells, MR-DC release of 5.3.5.10, the list above, the discard of the CSI logs. -/
def reestReleaseDeeds : List Act :=
  [macReset, releasing "spCellConfig", releasing "MCG SCells", actsAs "5.3.5.10", discardsCsiLogs] ++ reestReleaseList.map (releasing ·.1) ++ reestReleaseList.filterMap fun (_, t, _) => t.map stops

/-- The deed is due: always for the reset of MAC and the discard of the CSI logs; a release if the configuration is there; MR-DC release if MR-DC is configured; the stop of a timer if it runs. -/
def reestReleaseDue {l : List Act} (x : RrcDeed l) : Bool :=
  x.deed == macReset || x.deed == discardsCsiLogs || (x.deed == releasing "spCellConfig" && x.is (configuredWith "spCellConfig")) ||
  (x.deed == releasing "MCG SCells" && x.is (configuredWith "MCG SCells")) || (x.deed == actsAs "5.3.5.10" && x.is (configuredWith "MR-DC")) ||
  reestReleaseList.any fun (c, t, m) => (x.deed == releasing c && x.is (configuredWith c)) || t.any fun t => x.deed == reestTimerStop t m && x.runs t

/-- The UE is configured with attemptCondReconfig or attemptLTM-Switch. -/
def reestAttempts {l : List Act} (x : RrcDeed l) : Bool := x.is (configuredWith "attemptCondReconfig") || x.is (configuredWith "attemptLTM-Switch")

/-! ### The selection while T311 runs -/

/-- The cause is the selection of a suitable NR cell while T311 runs. -/
def reestCellChosen {l : List Act} (x : RrcDeed l) : Bool := x.after (meetsInRrc reestSuitableCell) && x.runs t311
/-- An L2 U2N Remote UE selects a suitable relay while T311 runs, or goes on with the relay it keeps, as 5.3.7.2 sends it to 5.3.7.3a. -/
def reestRelayChosen {l : List Act} (x : RrcDeed l) : Bool := (x.after (meetsInRrc reestSuitableRelay) && x.runs t311 && x.is remoteUe) || x.didEarlier (actsAs "5.3.7.3a")

def reestDue {l : List Act} (x : RrcDeed l) (why : String) : Bool := x.is (reestDueTo why)
/-- Facts about the selected cell, for conditional reconfiguration and LTM. -/
def reestT1Leaving := fact "selecting a cell configured with CondEventT1 whose leaving condition is fulfilled"
def reestChoCandidate := fact "selecting a candidate cell with reconfigurationWithSync in the masterCellGroup of the MCG VarConditionalReconfig and without condExecutionCondPSCell"
def reestLtmCandidate := fact "selecting an LTM candidate cell of the ltm-Config of the MCG"
def reestLtmNoIds := fact "selecting a cell without ltm-NoSecurityChangeID while no ltm-ServingCellNoSecurityChangeID is stored"
def reestLtmSameServing := fact "selecting a cell whose ltm-NoSecurityChangeID equals the stored ltm-ServingCellNoSecurityChangeID"
def reestLtmSameFailed := fact "selecting a cell whose ltm-NoSecurityChangeID equals that of the failed LTM candidate configuration"

/-- The selected cell is used for conditional reconfiguration: selection after a radio link failure or a reconfiguration with sync failure of the MCG, not for an LTM cell switch, or after a mobility from NR failure; attemptCondReconfig configured; the cell has no CondEventT1, or its leaving condition is not fulfilled; it is a candidate of the MCG VarConditionalReconfig with reconfigurationWithSync and no condExecutionCondPSCell. -/
def reestChoCase {l : List Act} (x : RrcDeed l) : Bool :=
  x.runs t311 && x.after (meetsInRrc reestSuitableCell) && (reestDue x reestRlf || reestDue x reestSync || reestDue x reestMobilityFailure) && x.is (configuredWith "attemptCondReconfig") && x.isNot reestT1Leaving && x.is reestChoCandidate
/-- The selected cell is used for LTM: selection after a radio link failure of the MCG or a reconfiguration with sync failure for an LTM cell switch; attemptLTM-Switch configured; an LTM candidate of the MCG; and the cell has no ltm-NoSecurityChangeID while none is stored, or its ltm-NoSecurityChangeID equals the stored serving one after a radio link failure, or the one of the failed candidate after the LTM failure. -/
def reestLtmCase {l : List Act} (x : RrcDeed l) : Bool :=
  x.runs t311 && x.after (meetsInRrc reestSuitableCell) && (reestDue x reestRlf || reestDue x reestLtmSync) && x.is (configuredWith "attemptLTM-Switch") && x.is reestLtmCandidate &&
  (x.is reestLtmNoIds || (reestDue x reestRlf && x.is reestLtmSameServing) || (reestDue x reestLtmSync && x.is reestLtmSameFailed))
/-- The selected cell is used neither way: the UE sends RRCReestablishmentRequest. -/
def reestElseBranch {l : List Act} (x : RrcDeed l) : Bool := reestCellChosen x && !reestChoCase x && !reestLtmCase x

/-- The UE releases each of these configurations that it has, with spCellConfig, the MCG SCells and, with MR-DC, the MR-DC release of 5.3.5.10; it stops the timer of each if it runs, the MCG one where it is of the MCG and all instances of T346l; it resets MAC and discards the logged entries of VarCSI-LogMeasReport.
It does so upon initiation when it has neither attemptCondReconfig nor attemptLTM-Switch, and, when it has one of them, after selecting a suitable NR cell while T311 runs that it uses neither for conditional reconfiguration nor for LTM. -/
abbrev reestReleasesConfigurations : Rule (RrcDeed reestReleaseDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩, ⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.didEarlier reestInitiation = true ∧ reestAttempts x = false) ∨ (reestElseBranch x = true ∧ reestAttempts x = true)) ∧ reestReleaseDue x = true
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (releasing "btNameList") [configuredWith "btNameList"])
  broken := upon (meetsInRrc reestSuitableCell) (reestTimerStop "T346a" true) [timerRuns t311, timerRuns "T346a", configuredWith "attemptCondReconfig"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestReleasesConfigurations.watch : Watch reestReleasesConfigurations where read := rrcDeeds reestReleaseDeeds

def reestSuspendAll := suspending "all RBs, the BH RLC channels of an IAB-MT and the Uu Relay RLC channels of an L2 U2N Relay UE in single hop or L2 Last U2N Relay UE, except SRB0 and broadcast MRBs"

/-- Upon initiation without attemptCondReconfig and without attemptLTM-Switch, the UE also suspends all RBs, with the BH RLC channels of an IAB-MT and the Uu Relay RLC channels of a relay UE, except SRB0 and broadcast MRBs, and performs the LTM configuration release of 5.3.5.18.7 for the MCG and the SCG. -/
abbrev reestSuspendsAtInitiation : Rule (RrcDeed [reestSuspendAll, ltmRelease]) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ reestAttempts x = false ∧ x.deed ∈ [reestSuspendAll, ltmRelease]
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) reestSuspendAll)
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) ltmRelease (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestSuspendsAtInitiation.watch : Watch reestSuspendsAtInitiation where read := rrcDeeds [reestSuspendAll, ltmRelease]

/-- What every initiation releases or tells, each with the fact that it needs: successHO-Config, successPSCell-Config of the PCell, sl-L2RelayUE-Config, sl-L2RemoteUE-Config, the SRAP entity and ncr-FwdConfig if configured; an NCR-MT tells NCR-Fwd to cease forwarding;
with an SL indirect path, the cell identity and relay UE ID of sl-IndirectPathAddChange are released and upper layers asked to release its PC5 unicast link; with an N3C indirect path, n3c-IndirectPathAddChange and n3c-ExtIndirectPathAddChange are released; as N3C relay UE, n3c-IndirectPathConfigRelay; in both last cases the non-3GPP connection is taken as unused. -/
def reestAlwaysTable : List (Act × Act) :=
  [(releasing "successHO-Config", configuredWith "successHO-Config"), (releasing "successPSCell-Config of the PCell", configuredWith "successPSCell-Config of the PCell"),
   (releasing "sl-L2RelayUE-Config", configuredWith "sl-L2RelayUE-Config"), (releasing "sl-L2RemoteUE-Config", configuredWith "sl-L2RemoteUE-Config"),
   (releasing "SRAP entity", configuredWith "SRAP entity"), (releasing "ncr-FwdConfig", configuredWith "ncr-FwdConfig"), (ceaseForwarding, ncrMt),
   (releasesSlIndirectIds, slIndirectPath), (pc5ReleaseOfIndirectPath, slIndirectPath), (releasing "n3c-IndirectPathAddChange", n3cIndirectPath),
   (releasing "n3c-ExtIndirectPathAddChange", n3cIndirectPath), (nonGppUnused, n3cIndirectPath), (releasing "n3c-IndirectPathConfigRelay", n3cRelay), (nonGppUnused, n3cRelay)]
def reestAlwaysDeeds : List Act := reestAlwaysTable.map (·.1)

/-- Upon initiation, the UE does each deed of this table whose fact holds. -/
abbrev reestReleasesOnInitiation : Rule (RrcDeed reestAlwaysDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ (reestAlwaysTable.any fun (d, f) => x.deed == d && x.is f) = true
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) ceaseForwarding [ncrMt])
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) nonGppUnused [n3cRelay] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestReleasesOnInitiation.watch : Watch reestReleasesOnInitiation where read := rrcDeeds reestAlwaysDeeds

/-- What a UE with a DAPS bearer does upon initiation, toward the source SpCell: reset of the source MAC and release of its configuration; for each DAPS bearer, release of its RLC entity or entities (38.322 5.1.3) and logical channel, and reconfiguration of its PDCP entity to release DAPS (38.323);
for each SRB, release of its PDCP entity, and of its RLC entity and logical channel; release of the physical channel configuration; discard of the keys used there, if any. -/
def reestDapsDeeds : List Act :=
  [carriesOut "reset of the source MAC and release of the source MAC configuration", releasing "RLC entities and logical channel of each DAPS bearer for the source SpCell, as 38.322 5.1.3",
   carriesOut "reconfiguration of the PDCP entity of each DAPS bearer to release DAPS, as 38.323", releasing "PDCP entity of each SRB for the source SpCell",
   releasing "RLC entity and logical channel of each SRB for the source SpCell, as 38.322 5.1.3", releasing "physical channel configuration of the source SpCell",
   discarding "KgNB, KRRCenc, KRRCint, KUPint and KUPenc used in the source SpCell"]

abbrev reestDapsSource : Rule (RrcDeed reestDapsDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ x.is (configuredWith "DAPS bearer") = true ∧ x.deed ∈ reestDapsDeeds
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (releasing "physical channel configuration of the source SpCell") [configuredWith "DAPS bearer"])
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (releasing "physical channel configuration of the source SpCell") [configuredWith "DAPS bearer"] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestDapsSource.watch : Watch reestDapsSource where read := rrcDeeds reestDapsDeeds

/-! ### Cell selection, relay selection -/

/-- The UE acts as L2 U2N Remote UE without MP through an L2 U2N Relay UE, or as L2 Intermediate U2N Relay UE. -/
def reestRemoteCase {l : List Act} (x : RrcDeed l) : Bool := (x.is remoteUe && x.isNot (configuredWith "MP through an L2 U2N Relay UE")) || x.is intermediateRelay
/-- Fact, said before the cause: the UE has decided to release its PC5-RRC connection with the U2N Relay UE; without it, the UE keeps it. -/
def reestReleasesPc5 := fact "deciding to release its PC5-RRC connection with the U2N Relay UE"
def reestIntermediateCapable := fact "capable of L2 Intermediate U2N Relay UE"
def reestRelaySuitable := considering "the connected L2 U2N Relay UE" "suitable"
def reestSelectionDeeds : List Act := [pc5Release, cellSelection, relaySelection, reestRelaySuitable, actsAs "5.3.7.3a"]

/-- Upon initiation, a Remote UE without MP through a relay, or an Intermediate Relay UE, that decides to release its PC5-RRC connection with the relay asks upper layers to release the PC5 unicast link, and performs cell selection, relay selection, or both (write first the one that it does). -/
abbrev reestRemoteReleasing : Rule (RrcDeed reestSelectionDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ reestRemoteCase x = true ∧ x.is reestReleasesPc5 = true ∧ x.deed ∈ [pc5Release, cellSelection, relaySelection]
  demands x := x.done = true ∨ (x.deed = cellSelection ∧ x.didEarlier relaySelection = true) ∨ (x.deed = relaySelection ∧ x.didEarlier cellSelection = true)
  respected := reestLater [reestInitiation, cellSelection] (upon (meetsInRrc reestRlfMcg) relaySelection [remoteUe, reestReleasesPc5] (done := false))
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) pc5Release [remoteUe, reestReleasesPc5] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRemoteReleasing.watch : Watch reestRemoteReleasing where read := rrcDeeds reestSelectionDeeds

/-- Such a UE that keeps the PC5-RRC connection takes its relay as suitable and goes on as 5.3.7.3a says. -/
abbrev reestRemoteKeeping : Rule (RrcDeed reestSelectionDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ reestRemoteCase x = true ∧ x.isNot reestReleasesPc5 = true ∧ x.deed ∈ [reestRelaySuitable, actsAs "5.3.7.3a"]
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (actsAs "5.3.7.3a") [remoteUe])
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) (actsAs "5.3.7.3a") [remoteUe] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRemoteKeeping.watch : Watch reestRemoteKeeping where read := rrcDeeds reestSelectionDeeds

/-- Any other UE capable of L2 U2N Remote UE or of L2 Intermediate U2N Relay UE performs cell selection, relay selection, or both (write first the one that it does). -/
abbrev reestCapableSelects : Rule (RrcDeed reestSelectionDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ reestRemoteCase x = false ∧ (x.is remoteCapable || x.is reestIntermediateCapable) = true ∧ x.deed ∈ [cellSelection, relaySelection]
  demands x := x.done = true ∨ (x.deed = cellSelection ∧ x.didEarlier relaySelection = true) ∨ (x.deed = relaySelection ∧ x.didEarlier cellSelection = true)
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) relaySelection [remoteCapable])
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) cellSelection [remoteCapable] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestCapableSelects.watch : Watch reestCapableSelects where read := rrcDeeds reestSelectionDeeds

/-- A UE capable of neither performs cell selection as 38.304 says. -/
abbrev reestOthersSelectCell : Rule (RrcDeed reestSelectionDeeds) where
  sources := [⟨"38.331", "5.3.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier reestInitiation = true ∧ reestRemoteCase x = false ∧ (x.is remoteCapable || x.is reestIntermediateCapable) = false ∧ x.deed = cellSelection
  demands x := x.done = true
  respected := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) cellSelection)
  broken := reestLater [reestInitiation] (upon (meetsInRrc reestRlfMcg) cellSelection (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestOthersSelectCell.watch : Watch reestOthersSelectCell where read := rrcDeeds reestSelectionDeeds

/-! ## Pairs -/

theorem reestInitiatesOnTrigger_apart_reestOnlyOnTriggers : Apart reestInitiatesOnTrigger reestOnlyOnTriggers := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem reestInitiatesOnTrigger_apart_reestNotUnready : Apart reestInitiatesOnTrigger reestNotUnready := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.1)⟩
/-- An initiation that is not done, on no trigger, by a UE without AS security. -/
def reestOnlyOnTriggers_with_reestNotUnready : Agree reestOnlyOnTriggers reestNotUnready :=
  ⟨upon (meetsInRrc reestCellUnsuitable) reestInitiation [] (done := false), by decide +kernel⟩
theorem reestRemoteReleasing_apart_reestRemoteKeeping : Apart reestRemoteReleasing reestRemoteKeeping := ⟨fun x h k => x.notBoth reestReleasesPc5 h.2.2.1 k.2.2.1⟩
theorem reestRemoteReleasing_apart_reestCapableSelects : Apart reestRemoteReleasing reestCapableSelects := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2.1)⟩
theorem reestRemoteReleasing_apart_reestOthersSelectCell : Apart reestRemoteReleasing reestOthersSelectCell := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2.1)⟩
theorem reestRemoteKeeping_apart_reestCapableSelects : Apart reestRemoteKeeping reestCapableSelects := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2.1)⟩
theorem reestRemoteKeeping_apart_reestOthersSelectCell : Apart reestRemoteKeeping reestOthersSelectCell := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2.1)⟩
theorem reestCapableSelects_apart_reestOthersSelectCell : Apart reestCapableSelects reestOthersSelectCell := ⟨fun _ h k => Bool.noConfusion (h.2.2.1.symm.trans k.2.2.1)⟩

/-- A request of upper layers to release the connection is no trigger of the re-establishment. -/
theorem reestIdleInstead_apart_upperGoesToIdle : Apart reestIdleInstead upperGoesToIdle := ⟨fun x h k => by
  have hv : x.cause.verb = (askedByUpper "").verb := by
    have := k.1; simp only [upperAsked, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have := h.1
  simp [reestTriggered, RrcDeed.after, RrcDeed.got, hv, askedByUpper, meetsInRrc, toldByLower, expires, receivesRrc] at this⟩

end FiveG.NrRrc
