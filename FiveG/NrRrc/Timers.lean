import FiveG.NrRrc.FailDetection

/-! The timers and the counters of 38.331 clause 7.1 and 7.2.

The table of 7.1.1 is informative: it sums up what the procedures ask, often in fewer words, and it does not name every case where a procedure starts or stops a timer. Its rules here say only what it says: that the timer starts, stops or has this effect in the cases that it names. They do not say that nothing else does; that is for the rules of each procedure.
An event of the table is the fact `timersEvent "…"` of the turn `timersNow`, in the words of the tables below. Several may hold together. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## The table of 7.1.1 -/

def timersNow := meetsInRrc "event for the timers of 7.1.1"
def timersEvent (what : String) : Act := { verb := "meets the event of 7.1.1", name := what }
/-- For each timer, the events that start it. T312 is the same for both cell groups, each with the T310 of its SpCell. -/
def timersStarts : List (String × List String) :=
  [("T300", ["RRCSetupRequest transmitted"]),
   ("T301", ["RRCReestablishmentRequest transmitted"]),
   ("T302", ["RRCReject received during an establishment or a resumption", "RRCRelease with waitTime received"]),
   ("T304", ["RRCReconfiguration with reconfigurationWithSync of the MCG and without sl-PathSwitchConfig received", "RRCReconfiguration with reconfigurationWithSync of an SCG not indicated as deactivated received", "conditional reconfiguration executed", "LTM cell switch triggered, as lower layers indicate", "LTM cell switch of the MCG after a cell selection while T311 ran"]),
   ("T310", ["N310 consecutive out-of-sync indications for the SpCell"]),
   ("T311", ["start of the re-establishment"]),
   ("T312", ["measurement report triggered for a measurement identity with T312 and useT312 true while T310 of the SpCell runs"]),
   ("T316", ["MCGFailureInformation transmitted"]),
   ("T319", ["RRCResumeRequest or RRCResumeRequest1 transmitted, not for SDT"]),
   ("T319a", ["RRCResumeRequest or RRCResumeRequest1 transmitted for SDT"]),
   ("T320", ["t320 received", "cell (re)selection to NR from another RAT with a validity time for dedicated priorities"]),
   ("T321", ["measConfig with a reportConfig of type reportCGI received"]),
   ("T322", ["measConfig with a reportConfigNR of type reportSFTD and drx-SFTD-NeighMeas true received"]),
   ("T325", ["RRCRelease with deprioritisationTimer received"]),
   ("T330", ["LoggedMeasurementConfiguration received"]),
   ("T331", ["RRCRelease with measIdleDuration received"]),
   ("T342", ["UEAssistanceInformation with DelayBudgetReport transmitted"]),
   ("T345", ["UEAssistanceInformation with overheatingAssistance transmitted"]),
   ("T346a", ["UEAssistanceInformation with drx-Preference transmitted"]),
   ("T346b", ["UEAssistanceInformation with maxBW-Preference transmitted"]),
   ("T346c", ["UEAssistanceInformation with maxCC-Preference transmitted"]),
   ("T346d", ["UEAssistanceInformation with maxMIMO-LayerPreference transmitted"]),
   ("T346e", ["UEAssistanceInformation with minSchedulingOffsetPreference transmitted"]),
   ("T346f", ["UEAssistanceInformation with releasePreference transmitted"]),
   ("T346h", ["UEAssistanceInformation with musim-GapPreferenceList, musim-GapPriorityPreferenceList or musim-GapKeepPreference transmitted"]),
   ("T346i", ["UEAssistanceInformation with scg-DeactivationPreference transmitted"]),
   ("T346j", ["UEAssistanceInformation with rlm-MeasRelaxationState transmitted"]),
   ("T346k", ["UEAssistanceInformation with bfd-MeasRelaxationState transmitted"]),
   ("T346l", ["UEAssistanceInformation with ul-TrafficInfo for the QoS flow transmitted"]),
   ("T346m", ["UEAssistanceInformation with multiRx-PreferenceFR2 transmitted"]),
   ("T346n", ["UEAssistanceInformation with musim-CapRestriction on affected or avoided bands or combinations of bands transmitted"]),
   ("T346o", ["UEAssistanceInformation with gapOccasionCancelRatio transmitted"]),
   ("T346p", ["UEAssistanceInformation with lpwus-OffsetPreference transmitted"]),
   ("T346q", ["UEAssistanceInformation with fbs-Preference transmitted"]),
   ("T346g", ["UEAssistanceInformation with musim-PreferredRRC-State transmitted"]),
   ("T348", ["UEAssistanceInformation with musim-CapRestriction on serving cells, or on the release of an SCell, the PSCell or the SCG, transmitted"]),
   ("T350", ["DedicatedSIBRequest with requestedSIB-List, requestedPosSIB-List or requestedPeriodicAD-PosSIB-List transmitted"]),
   ("T380", ["t380 received in RRCRelease"]),
   ("T390", ["access attempt barred for the Access Category"]),
   ("T400", ["RRCReconfigurationSidelink transmitted"]),
   ("T420", ["RRCReconfiguration with sl-PathSwitchConfig, and without sl-IndirectPathMaintain, received"]),
   ("T421", ["RRCReconfiguration with sl-IndirectPathAddChange, and without sl-IndirectPathMaintain, received"]),
   ("T430", ["SIB19 received", "RRCReconfiguration with reconfigurationWithSync received, for the target cell", "conditional reconfiguration executed, for the target cell", "satellite switch with resynchronization"])]
/-- For each timer, the events that stop it. -/
def timersStops : List (String × List String) :=
  [("T300", ["RRCSetup or RRCReject received", "cell re-selection", "relay (re)selection or cell selection by a L2 U2N Remote UE", "connection establishment aborted by upper layers"]),
   ("T301", ["RRCReestablishment or RRCSetup received", "selected cell no longer suitable", "selected L2 U2N Relay UE no longer suitable", "NotificationMessageSidelink with relayUE-HO or relayUE-CellReselection received"]),
   ("T302", ["entry in RRC_CONNECTED", "entry in RRC_IDLE", "cell re-selection", "cell change by relay (re)selection or cell selection of a L2 U2N Remote UE", "RRCReject received"]),
   ("T304", ["random access on the SpCell completed", "RACH-less handover completed, as lower layers indicate", "LTM RACH-less cell switch completed, as lower layers indicate", "release of the SCG, for its own timer"]),
   ("T310", ["N311 consecutive in-sync indications for the SpCell", "RRCReconfiguration with reconfigurationWithSync for the cell group received", "MobilityFromNRCommand received", "reconfiguration of rlf-TimersAndConstants", "start of the re-establishment", "conditional reconfiguration with reconfigurationWithSync for the cell group executed", "LTM cell switch triggered, as lower layers indicate", "start of the MCG failure information", "release of the SCG, for its own timer"]),
   ("T311", ["selection of a suitable NR cell", "selection of a suitable L2 U2N Relay UE", "selection of a cell of another RAT"]),
   ("T312", ["N311 consecutive in-sync indications for the SpCell", "RRCReconfiguration with reconfigurationWithSync for the cell group received", "MobilityFromNRCommand received", "start of the re-establishment", "reconfiguration of rlf-TimersAndConstants", "start of the MCG failure information", "conditional reconfiguration with reconfigurationWithSync for the cell group executed", "LTM cell switch triggered, as lower layers indicate", "expiry of T310 of the SpCell", "release of the SCG, for its own timer"]),
   ("T316", ["RRCRelease received", "RRCReconfiguration with reconfigurationWithSync for the PCell received", "MobilityFromNRCommand received", "start of the re-establishment"]),
   ("T319", ["RRCResume, RRCSetup, RRCRelease or RRCReject received", "cell re-selection", "relay (re)selection"]),
   ("T319a", ["RRCResume, RRCSetup, RRCRelease or RRCReject received", "failure to resume the connection for SDT of 5.3.13.5", "cell re-selection"]),
   ("T320", ["entry in RRC_CONNECTED", "RRCRelease received", "PLMN or SNPN selection asked by NAS", "entry in RRC_IDLE from RRC_INACTIVE", "cell (re)selection to another RAT"]),
   ("T321", ["information for all fields of cgi-info acquired", "measConfig that removes the reportConfig of type reportCGI received", "cell found not to broadcast SIB1"]),
   ("T322", ["SFTD results acquired", "measConfig that removes the reportConfig of type reportSFTD received"]),
   ("T325", ["PLMN or SNPN selection asked by NAS"]),
   ("T330", ["memory for the log exceeded", "start of the release of the logged measurement configuration"]),
   ("T331", ["RRCSetup or RRCResume received", "RRCRelease with an idle/inactive measurement configuration received", "cell (re)selection outside the configured validity area", "cell re-selection to another RAT"]),
   ("T342", ["delayBudgetReportingConfig released during a re-establishment or a resumption", "delayBudgetReportingConfig set to release received"]),
   ("T345", ["overheatingAssistanceConfig released during a re-establishment", "start of a resumption", "overheatingAssistanceConfig set to release received"]),
   ("T346a", ["drx-PreferenceConfig released during a re-establishment or a resumption", "drx-PreferenceConfig set to release received", "MR-DC release"]),
   ("T346b", ["maxBW-PreferenceConfig released during a re-establishment or a resumption", "maxBW-PreferenceConfig set to release received", "MR-DC release"]),
   ("T346c", ["maxCC-PreferenceConfig released during a re-establishment or a resumption", "maxCC-PreferenceConfig set to release received", "MR-DC release"]),
   ("T346d", ["maxMIMO-LayerPreferenceConfig released during a re-establishment or a resumption", "maxMIMO-LayerPreferenceConfig set to release received", "MR-DC release"]),
   ("T346e", ["minSchedulingOffsetPreferenceConfig released during a re-establishment or a resumption", "minSchedulingOffsetPreferenceConfig set to release received", "MR-DC release"]),
   ("T346f", ["releasePreferenceConfig released during a re-establishment or a resumption", "releasePreferenceConfig set to release received"]),
   ("T346h", ["musim-GapAssistanceConfig released during a re-establishment or a resumption", "musim-GapAssistanceConfig set to release received"]),
   ("T346i", ["scg-DeactivationPreferenceConfig released during a re-establishment or a resumption", "scg-DeactivationPreferenceConfig set to release received"]),
   ("T346j", ["rlm-RelaxationReportingConfig released during a re-establishment or a resumption", "rlm-RelaxationReportingConfig set to release received", "MR-DC release"]),
   ("T346k", ["bfd-RelaxationReportingConfig released during a re-establishment or a resumption", "bfd-RelaxationReportingConfig set to release received", "MR-DC release"]),
   ("T346l", ["ul-TrafficInfoReportingConfig released during a re-establishment or a resumption", "ul-TrafficInfoReportingConfig set to release received"]),
   ("T346m", ["multiRx-PreferenceReportingConfigFR2 released during a re-establishment or a resumption", "multiRx-PreferenceReportingConfigFR2 set to release received"]),
   ("T346n", ["musim-CapabilityRestrictionConfig released during a re-establishment or a resumption", "musim-CapabilityRestrictionConfig set to release received"]),
   ("T346o", ["gapOccasionCancelRatioReportConfig released during a re-establishment or a resumption", "gapOccasionCancelRatioReportConfig set to release received"]),
   ("T346p", ["lpwus-OffsetPreferenceConfig released during a re-establishment or a resumption", "lpwus-OffsetPreferenceConfig set to release received", "MR-DC release"]),
   ("T346q", ["fbs-PreferenceReportingConfig released during a re-establishment or a resumption", "fbs-PreferenceReportingConfig set to release received"]),
   ("T346g", ["RRCRelease received", "musim-LeaveAssistanceConfig set to release received"]),
   ("T348", ["RRCReconfiguration within the restriction of musim-CapRestriction received"]),
   ("T350", ["requested SIBs or posSIBs acquired", "onDemandSIB-Request released during a re-establishment", "onDemandSIB-Request set to release received", "RRCRelease received", "PCell changed in RRC_CONNECTED"]),
   ("T380", ["RRCResume or RRCSetup received", "RRCRelease received"]),
   ("T390", ["cell (re)selection", "relay (re)selection", "entry in RRC_CONNECTED", "RRCReconfiguration with reconfigurationWithSync received", "PCell changed in RRC_CONNECTED", "MobilityFromNRCommand received", "RRCRelease received"]),
   ("T400", ["RRCReconfigurationFailureSidelink or RRCReconfigurationCompleteSidelink received"]),
   ("T420", ["RRCReconfigurationComplete acknowledged by the target L2 U2N Relay UE"]),
   ("T421", ["RRCReconfigurationComplete acknowledged by the target L2 U2N Relay UE, with split SRB1 with duplication", "RRCReconfigurationCompleteSidelink received, without split SRB1 with duplication", "start of the indirect path failure information"]),
   ("T430", ["RRCReconfiguration with reconfigurationWithSync received, for the source cell", "conditional reconfiguration executed, for the source cell", "satellite switch with resynchronization, for the source cell"])]
/-- For each timer, what its expiry does, with the case where it does so; "" when it always does. -/
def timersExpiries : List (String × String × String) :=
  [("T300", "", "actions of 5.3.3.7"),
   ("T301", "", "go to RRC_IDLE"),
   ("T302", "", "barring alleviation told to upper layers, as in 5.3.14.4"),
   ("T304", "timer of the MCG, on a handover from NR or within NR, a path switch from a relay to a cell, or an LTM cell switch, without DAPS bearer or with a radio link failure in the source PCell", "start of the re-establishment"), ("T304", "timer of the MCG, on a handover to NR", "actions of the specifications of the source RAT"), ("T304", "timer of the MCG, with a DAPS bearer and no radio link failure in the source PCell", "start of the failure information"), ("T304", "timer of the SCG", "start of the SCG failure information of 5.7.3"),
   ("T310", "timer of the MCG, without AS security", "go to RRC_IDLE"), ("T310", "timer of the MCG, with AS security", "MCG failure information of 5.7.3b, re-establishment of 5.3.7 or, with a DAPS bearer, procedure of 5.3.10.3"), ("T310", "timer of the SCG", "start of the SCG failure information of 5.7.3"),
   ("T311", "", "go to RRC_IDLE"),
   ("T312", "timer of the MCG", "MCG failure information of 5.7.3b, or re-establishment"), ("T312", "timer of the SCG", "start of the SCG failure information of 5.7.3"),
   ("T316", "", "actions of 5.7.3b.5"),
   ("T319", "", "actions of 5.3.13.5"),
   ("T319a", "", "actions of 5.3.13.5"),
   ("T320", "", "cell reselection priorities of dedicated signalling discarded"),
   ("T321", "", "start of the measurement reporting, and end of these measurements"),
   ("T322", "", "start of the measurement reporting, and end of these measurements"),
   ("T325", "", "end of the deprioritisation of the frequencies or of NR, and its stored requests discarded"),
   ("T330", "", "actions of 5.5a.1.4"),
   ("T331", "", "actions of 5.7.8.3"),
   ("T346g", "", "actions of 5.3.8.6"),
   ("T380", "", "actions of 5.3.13"),
   ("T390", "", "actions of 5.3.14.4"),
   ("T400", "", "sidelink radio link failure actions of 5.8.9.3"),
   ("T420", "", "re-establishment of 5.3.7"),
   ("T421", "", "failure reporting of 5.7.3c"),
   ("T430", "", "actions of 5.2.2.6")]
/-- The timers whose expiry asks for no action. -/
def timersSilent : List String := ["T342", "T345", "T346a", "T346b", "T346c", "T346d", "T346e", "T346f", "T346h", "T346i", "T346j", "T346k", "T346l", "T346m", "T346n", "T346o", "T346p", "T346q", "T350"]
def timersNames : List String := timersStarts.map (·.1)
def timersMeets {l : List Act} (x : RrcDeed l) (table : List (String × List String)) : Bool := ((table.lookup x.deed.name).getD []).any fun e => x.is (timersEvent e)

/-- Each timer of the table starts on the events of its row: T300 when RRCSetupRequest is transmitted, T310 after N310 consecutive out-of-sync indications for the SpCell, T316 when MCGFailureInformation is transmitted, T331 on an RRCRelease with measIdleDuration, those of the assistance information when UEAssistanceInformation with their field is transmitted, and so on for each row of `timersStarts`. -/
abbrev timersStart : Rule (RrcDeed (timersNames.map starts)) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = timersNow ∧ timersMeets x timersStarts = true
  demands x := x.done = true
  respected := siOn timersNow (starts "T316") [timersEvent "MCGFailureInformation transmitted"]
  broken := siOn timersNow (starts "T316") [timersEvent "MCGFailureInformation transmitted"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStart.watch : Watch timersStart where read := rrcDeeds (timersNames.map starts)

/-- Each timer of the table, if it runs, stops on the events of its row in `timersStops`: T300 when RRCSetup or RRCReject is received, on a cell re-selection, on a relay (re)selection or cell selection by a L2 U2N Remote UE and when upper layers abort the establishment; and so on for each row. -/
abbrev timersStop : Rule (RrcDeed (timersNames.map stops)) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = timersNow ∧ x.runs x.deed.name = true ∧ timersMeets x timersStops = true
  demands x := x.done = true
  respected := siOn timersNow (stops "T316") [timerRuns "T316", timersEvent "RRCRelease received"]
  broken := siOn timersNow (stops "T316") [timerRuns "T316", timersEvent "RRCRelease received"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStop.watch : Watch timersStop where read := rrcDeeds (timersNames.map stops)

def timersEffect (what : String) : Act := { verb := "does, as 7.1.1 sums up,", name := what }
/-- Fact: the timer that expired is in this case. -/
def timersCase (what : String) : Act := { verb := "has the expired timer in the case", name := what }
def timersEffects : List Act := (timersExpiries.map fun r => timersEffect r.2.2).eraseDups
/-- When a timer of the table expires, the UE does what its row in `timersExpiries` says, in the case that it says: for T310 of the MCG, for example, it goes to RRC_IDLE without AS security, and otherwise starts one of the procedures for a failed MCG; for T310 of the SCG it starts the SCG failure information. -/
abbrev timersExpire : Rule (RrcDeed timersEffects) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (timersExpiries.any fun (t, when_, what) => x.after (expires t) && x.deed.name == what && (when_ == "" || x.is (timersCase when_))) = true
  demands x := x.done = true
  respected := siOn (expires "T311") (timersEffect "go to RRC_IDLE")
  broken := siOn (expires "T311") (timersEffect "go to RRC_IDLE") [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersExpire.watch : Watch timersExpire where read := rrcDeeds timersEffects

def timersReacts := carriesOut "action because of the expiry of a timer"
/-- The expiry of T342, T345, T350, and of T346a to T346q except T346g, asks for no action. -/
abbrev timersNoAction : Rule (RrcDeed [timersReacts]) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (timersSilent.any fun t => x.after (expires t)) = true
  demands x := x.done = false
  respected := siOn (expires "T342") timersReacts [] false
  broken := siOn (expires "T350") timersReacts
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersNoAction.watch : Watch timersNoAction where read := rrcDeeds [timersReacts]

def timersRestricts := applying "temporary UE capability restriction of the last musim-CapRestriction"
def timersWithoutScg := applying "temporary restriction that the SCG is not supported"
def timersPsCellNamed := fact "having named the PSCell, by its ServCellIndex, among the cells to release of its last musim-CapRestriction"
/-- After the expiry of T348, the UE may apply the capability restriction that its last UEAssistanceInformation with musim-CapRestriction indicated; and, if this message named the PSCell by its ServCellIndex among the cells to release, the restriction that no SCG is supported. -/
abbrev timersMayRestrict : Rule (RrcDeed [timersRestricts, timersWithoutScg]) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.after (expires "T348") = true ∧ (x.isDeed timersRestricts || x.is timersPsCellNamed) = true
  demands x := x.done = true
  respected := siOn (expires "T348") timersWithoutScg [timersPsCellNamed]
  broken := siOn (expires "T348") timersRestricts [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersMayRestrict.watch : Watch timersMayRestrict where read := rrcDeeds [timersRestricts, timersWithoutScg]

/-- Deed: the UE keeps its instances of this timer, one for each of these. Cause: it is configured with the timer. -/
def timersConfigured (timer : String) : Act := meetsInRrc "configuration of a timer with several instances" timer
def timersOnePer (thing : String) : Act := carriesOut ("upkeep of one instance of the timer per " ++ thing)
def timersInstances : List (String × List String) := [("cell group", ["T346a", "T346b", "T346c", "T346d", "T346e", "T346j", "T346k", "T346p"]), ("QoS flow", ["T346l"]), ("Access Category", ["T390"])]
def timersInstanceCases : List (Act × SiCase) := timersInstances.map fun (thing, ts) => (timersOnePer thing, fun x => ts.contains x.cause.value)
/-- The UE maintains one instance of T346a to T346e, T346j, T346k and T346p for each cell group, of T346l for each QoS flow, and of T390 for each Access Category. -/
abbrev timersPerThing : Rule (RrcDeed (timersInstanceCases.map (·.1))) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (timersConfigured x.cause.value) = true ∧ (timersInstances.any fun r => r.2.contains x.cause.value) = true ∧ siInCases x timersInstanceCases
  demands x := x.done = siDue x timersInstanceCases
  respected := siOn (timersConfigured "T346a") (timersOnePer "cell group")
  broken := siOn (timersConfigured "T346l") (timersOnePer "cell group")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersPerThing.watch : Watch timersPerThing where read := rrcDeeds (timersInstanceCases.map (·.1))

/-! ## The value zero -/

/-- Cause: the UE applies this value, in the unit of the field, to a timer that it is to start. Fact: the text says something else of this timer for the value zero. -/
def timersApplies (value : String) : Act := meetsInRrc "value applied to a timer to start" value
def timersSaidOtherwise := fact "with something else stated explicitly for the value zero of the timer"
def timersAtOnce := carriesOut "start of the timer, and its expiry at once"
/-- A timer to which the UE applies the value zero starts and expires at once, unless the text says explicitly otherwise; with another value it does not expire at once. -/
abbrev timersZero : Rule (RrcDeed [timersAtOnce]) where
  sources := [⟨"38.331", "7.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (timersApplies x.cause.value) = true ∧ (x.cause.value == "0" && x.is timersSaidOtherwise) = false
  demands x := x.done = (x.cause.value == "0")
  respected := siOn (timersApplies "0") timersAtOnce
  broken := siOn (timersApplies "0") timersAtOnce [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersZero.watch : Watch timersZero where read := rrcDeeds [timersAtOnce]

/-! ## The counters -/

/-- Causes, for the SpCell of a cell group: lower layers give one indication; a counter reaches its constant, N310 or N311. The others: an RRCReconfiguration with reconfigurationWithSync for the group; the start of the re-establishment. -/
def timersIndication (which group : String) : Act := toldByLower (which ++ " indication") group
def timersReaches (counter group : String) : Act := meetsInRrc ("counter at its maximum: " ++ counter) group
def timersWithSync (group : String) : Act := meetsInRrc "RRCReconfiguration with reconfigurationWithSync for the cell group" group
def timersReest (group : String) : Act := meetsInRrc "start of the connection re-establishment" group
def timersResets (counter : String) : Act := carriesOut ("reset of the counter " ++ counter)
def timersCounts (counter : String) : Act := carriesOut ("increment of the counter " ++ counter)
def timersOn (c : String → Act) : SiCase := fun x => x.cause == c x.cause.value
def timersBoth : SiCase := fun x => timersOn timersWithSync x || timersOn timersReest x
def timersT310 : SiCase := fun x => reconfRuns x t310 x.cause.value
def timersCounterCases : List (Act × SiCase) :=
  [(timersResets "N310", fun x => timersOn (timersIndication "in-sync") x || timersBoth x), (timersResets "N311", fun x => timersOn (timersIndication "out-of-sync") x || timersBoth x), (timersCounts "N310", fun x => timersOn (timersIndication "out-of-sync") x && !timersT310 x), (timersCounts "N311", fun x => timersOn (timersIndication "in-sync") x && timersT310 x)]
def timersCounterCauses {l : List Act} (x : RrcDeed l) : Bool := [timersIndication "in-sync", timersIndication "out-of-sync", timersWithSync, timersReest].any fun c => x.cause == c x.cause.value
/-- For the SpCell of each cell group, the UE counts the consecutive out-of-sync indications of lower layers while T310 is stopped, for N310, and the consecutive in-sync ones while T310 runs, for N311. It resets the first count on an in-sync indication, the second on an out-of-sync one, and both on an RRCReconfiguration with reconfigurationWithSync for this cell group and when it starts the connection re-establishment. It does not count out-of-sync indications while T310 runs, nor in-sync ones while it is stopped. -/
abbrev timersCounters : Rule (RrcDeed (timersCounterCases.map (·.1))) where
  sources := [⟨"38.331", "7.2"⟩, ⟨"38.331", "7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := timersCounterCauses x = true ∧ siInCases x timersCounterCases
  demands x := x.done = siDue x timersCounterCases
  respected := siOn (timersIndication "out-of-sync" "MCG") (timersCounts "N310")
  broken := siOn (timersIndication "out-of-sync" "MCG") (timersCounts "N310") [timerRuns t310]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersCounters.watch : Watch timersCounters where read := rrcDeeds (timersCounterCases.map (·.1))

def timersMaxCases : List (Act × SiCase) := [(starts t310, fun x => failAbout x.deed x.cause.value && timersOn (timersReaches "N310") x), (stops t310, fun x => failAbout x.deed x.cause.value && timersOn (timersReaches "N311") x)]
/-- When the first count reaches the constant N310, the UE starts T310 for this SpCell; when the second reaches N311, it stops it. It does neither for the other cell group. -/
abbrev timersAtMaximum : Rule (RrcDeed (timersMaxCases.map (·.1))) where
  sources := [⟨"38.331", "7.2"⟩, ⟨"38.331", "7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = timersReaches "N310" x.cause.value ∨ x.cause = timersReaches "N311" x.cause.value) ∧ siInCases x timersMaxCases
  demands x := x.done = siDue x timersMaxCases
  respected := siOn (timersReaches "N310" "SCG") (reconfOn (starts t310) "SCG")
  broken := siOn (timersReaches "N310" "SCG") (starts t310)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersAtMaximum.watch : Watch timersAtMaximum where read := rrcDeeds (timersMaxCases.map (·.1))

/-! ## The subjects -/

/-- A UE starts and stops timers, some of which expire. -/
def timersTableScenario : List Event := siCourse
  [siPlain timersNow [timersEvent "RRCSetupRequest transmitted"] [starts "T300"] ++ siPlain timersNow [timerRuns "T300", timersEvent "RRCSetup or RRCReject received", timersEvent "entry in RRC_CONNECTED"] [stops "T300"] ++ uponCause (expires "T342") [] [timersReacts] ++ uponCause (expires "T348") [timersRestricts] ++
   siPlain (expires "T310") [timersCase "timer of the SCG"] [timersEffect "start of the SCG failure information of 5.7.3"] ++ uponCause (timersConfigured "T390") [timersOnePer "Access Category"] ++ uponCause (timersApplies "0") [timersAtOnce]]
def timersTableSubject : Subject where
  title := "Timers"
  members := [⟨timersStart.watch⟩, ⟨timersStop.watch⟩, ⟨timersExpire.watch⟩, ⟨timersNoAction.watch⟩, ⟨timersMayRestrict.watch⟩, ⟨timersPerThing.watch⟩, ⟨timersZero.watch⟩]
  scenario := timersTableScenario
  together := Or.inr (by decide +kernel)

/-- The link of the PCell fails for two indications, N310 being 2, and comes back. -/
def timersCountScenario : List Event := siCourse
  [siPlain (timersIndication "out-of-sync" "MCG") [] [timersCounts "N310", timersResets "N311"] ++ uponCause (timersIndication "out-of-sync" "MCG") [timersCounts "N310", timersResets "N311"] ++ uponCause (timersReaches "N310" "MCG") [starts t310] ++
   siPlain (timersIndication "in-sync" "MCG") [timerRuns t310] [timersCounts "N311", timersResets "N310"] [timersCounts "N310"] ++ uponCause (timersReaches "N311" "MCG") [stops t310]]
def timersCountSubject : Subject where
  title := "Counters N310 and N311"
  members := [⟨timersCounters.watch⟩, ⟨timersAtMaximum.watch⟩]
  scenario := timersCountScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
