import FiveG.NrRrc.ReconfSync
import FiveG.NrRrc.Release
import FiveG.NrRrc.Reject

/-! The configuration of a cell group, its release and the reconfiguration with sync (38.331 5.3.5.4, 5.3.5.5.1, 5.3.5.5.2). These rules read RRCReconfiguration, and RRCSetup and RRCResume, which also bring the configuration of the MCG. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)

/-! ## Release of the secondary cell group -/

/-- Deed: the UE releases the SCG, which E-UTRA or NR triggered. -/
def reconfReleasesScg (trigger : String) : Act := actsAs "5.3.5.4" trigger
def reconfScgMac := configuredWith "SCG MAC"
/-- Kinds of things in the configuration of the UE, for `reconfHas`: each is of one cell group. -/
def reconfRlcBearer (group : String) : String := "RLC bearer of the " ++ group
def reconfBhChannel (group : String) : String := "BH RLC channel of the " ++ group
def reconfUuChannel (group : String) : String := "Uu Relay RLC channel of the " ++ group
def reconfSCell (group : String) : String := "SCell of the " ++ group
def reconfScgApp := "application layer measurement configuration of the SCG"
def reconfScgCondEntries := hasInfoIn "VarConditionalReconfig of the SCG"
/-- Facts on the VarConditionalReconfig of the MCG: it has entries without subsequentCondReconfig whose message has no reconfigurationWithSync in masterCellGroup; it has, in an entry with subsequentCondReconfig, condExecutionCondSCG. -/
def reconfMcgPlainEntries := hasInfoIn "VarConditionalReconfig of the MCG" "entries without subsequentCondReconfig and without a sync of the MCG"
def reconfSrb5Reports := hasInfoIn "application layer measurement reports for SRB5" "not fully submitted"
def reconfServingSecuritySet := hasInfoIn "VarServingSecurityCellSetID" "servingSecurityCellSetId"
def reconfReleasedBy (trigger : String) : SiCase := fun x => x.didEarlier (reconfReleasesScg trigger)
def reconfScgTimer (t : String) : SiCase := fun x => reconfItem x == "SCG" && reconfRuns x t "SCG"
def reconfFreeCases : List (Act × SiCase) :=
  [(carriesOut "reset of the SCG MAC", siAll [reconfScgMac]), (actsAs "5.3.5.5.3", fun x => reconfOwns x (reconfRlcBearer "SCG")), (actsAs "5.3.5.5.10", fun x => reconfOwns x (reconfBhChannel "SCG")), (releasing "SCG configuration", siAlways)] ++
  setupAppLayerSteps.map (fun d => (d, fun x => reconfOwns x reconfScgApp)) ++
  [(discarding "application layer measurement reports for SRB5 not fully submitted to lower layers", siAll [reconfSrb5Reports]), (discarding "all entries of the VarConditionalReconfig of the SCG", siAll [reconfScgCondEntries]),
   (discarding "entries of the VarConditionalReconfig of the MCG without subsequentCondReconfig and without a sync of the MCG", fun x => reconfReleasedBy "NR" x && x.is reconfMcgPlainEntries), (removesSecurityCellSet, fun x => reconfReleasedBy "NR" x && x.is reconfServingSecuritySet),
   (discarding "condExecutionCondSCG of an entry with subsequentCondReconfig", fun x => reconfReleasedBy "NR" x && reconfOwns x "condExecutionCondSCG of an entry with subsequentCondReconfig"), (actsAs "36.331 5.3.5.9.7", reconfReleasedBy "E-UTRA"),
   (stops t310, reconfScgTimer t310), (stops t312, reconfScgTimer t312), (stops t304, reconfScgTimer t304)]
def reconfFreeShared : List Act := [actsAs "5.3.5.5.3", actsAs "5.3.5.5.10", removesSecurityCellSet, stops t310, stops t312, stops t304] ++ setupAppLayerSteps
/-- When the SCG is released, by E-UTRA or by NR, the UE resets the SCG MAC if it is configured, performs the release of 5.3.5.5.3 for each RLC bearer and of 5.3.5.5.10 for each BH RLC channel of the SCG, and releases the SCG configuration.
    For each application layer measurement configuration of the SCG it forwards measConfigAppLayerId and tells upper layers of the release, releases the configuration with its fields in the two variables, discards the reports not fully submitted and takes itself as not configured to report for it; it also discards the reports meant for SRB5 that are not fully submitted. It removes all entries of the VarConditionalReconfig of the SCG.
    If NR triggered the release, and only then, it removes from the one of the MCG the entries without subsequentCondReconfig whose message does not have reconfigurationWithSync in masterCellGroup, the condExecutionCondSCG of each entry with subsequentCondReconfig, and servingSecurityCellSetId from VarServingSecurityCellSetID. If E-UTRA did, and only then, it performs 36.331 5.3.5.9.7. It stops T310, T312 and T304 of the SCG, if they run. -/
abbrev reconfFreesScg : Rule (RrcDeed (reconfFreeCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (reconfReleasedBy "NR" (x.retag []) = true ∨ reconfReleasedBy "E-UTRA" (x.retag []) = true) ∧ reconfJudged x reconfFreeCases reconfFreeShared
  demands x := x.done = siDue x reconfFreeCases
  respected := reconfAt [] (releasing "SCG configuration") (earlier := [reconfReleasesScg "NR"])
  broken := reconfAt [] (actsAs "36.331 5.3.5.9.7") (earlier := [reconfReleasesScg "NR"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfFreesScg.watch : Watch reconfFreesScg where read := rrcDeeds (reconfFreeCases.map (·.1))

/-! ## The parts of the configuration -/

/-- The fields of CellGroupConfig, each with the clause that applies it. -/
def reconfGroupFields : List (List String × String) :=
  [(["rlc-BearerToReleaseList", "rlc-BearerToReleaseListExt"], "5.3.5.5.3"), (["rlc-BearerToAddModList"], "5.3.5.5.4"), (["mac-CellGroupConfig"], "5.3.5.5.5"), (["sCellToReleaseList"], "5.3.5.5.8"), (["spCellConfig"], "5.3.5.5.7"),
   (["sCellToAddModList"], "5.3.5.5.9"), (["bh-RLC-ChannelToReleaseList"], "5.3.5.5.10"), (["bh-RLC-ChannelToAddModList"], "5.3.5.5.11"), (["uu-RelayRLC-ChannelToReleaseList"], "5.3.5.5.12"), (["uu-RelayRLC-ChannelToAddModList"], "5.3.5.5.13"), (["ncr-FwdConfig"], "5.3.5.5.14")]
def reconfWithSync : SiCase := siField generalWithSync
def reconfMayDeny := considering "itself allowed to deny UL transmissions within autonomousDenialSlots and autonomousDenialValidity" "yes"
def reconfPartsCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.5.2", reconfWithSync)] ++ reconfGroupFields.map (fun (fs, c) => (actsAs c, fun x => fs.any x.message.has)) ++
  ["all radio bearers, except the SRBs of the source cell group", "SCG transmission for all radio bearers"].map (fun b => (resuming b, fun x => reconfWithSync x && x.is (resumeSuspended b))) ++
  ["BH RLC channels", "SCG transmission for BH RLC channels"].map (fun b => (resuming b, fun x => reconfWithSync x && x.is iabMt && x.is (resumeSuspended b))) ++ [(reconfMayDeny, siField "autonomousDenialParameters")]

/-- For each of these fields of a CellGroupConfig, and only with it, the UE acts as its clause says: reconfigurationWithSync in spCellConfig, 5.3.5.5.2; the two lists of RLC bearers to release, 5.3.5.5.3; rlc-BearerToAddModList, 5.3.5.5.4; mac-CellGroupConfig, 5.3.5.5.5; sCellToReleaseList, 5.3.5.5.8; spCellConfig, 5.3.5.5.7; sCellToAddModList, 5.3.5.5.9; the BH RLC channels to release, 5.3.5.5.10, or to add or modify, 5.3.5.5.11; the Uu Relay RLC channels to release, 5.3.5.5.12, or to add or modify, 5.3.5.5.13; ncr-FwdConfig, 5.3.5.5.14. With autonomousDenialParameters it takes itself as allowed to deny UL transmissions within these parameters.
    With reconfigurationWithSync it also resumes what is suspended of the radio bearers, but for the SRBs of the source cell group, and of the SCG transmission for all radio bearers; as IAB-MT, of the BH RLC channels and of the SCG transmission for them. -/
abbrev reconfAppliesParts : Rule (RrcDeed (reconfPartsCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ reconfJudged x reconfPartsCases (reconfPartsCases.map (·.1) |>.filter fun a => a.verb == "resumes" || a == actsAs "5.3.5.5.3" || a == actsAs "5.3.5.5.10")
  demands x := x.done = siDue x reconfPartsCases
  respected := reconfAt [("masterCellGroup", present), ("spCellConfig", present)] (actsAs "5.3.5.5.7")
  broken := reconfAt [("masterCellGroup", present), ("sCellToReleaseList", "1")] (actsAs "5.3.5.5.9")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfAppliesParts.watch : Watch reconfAppliesParts where read := rrcDeeds (reconfPartsCases.map (·.1))

def reconfDenies (group : String) : Act := reconfOn (carriesOut "autonomous denial of a transmission in an UL slot") group
def reconfDenial (group : String) : Act := configuredWith "autonomousDenialParameters" group
/-- Fact: over the serving cells of this cell group, during as many slots as autonomousDenialValidity says, up to and with this one, the UE has denied fewer UL slots than autonomousDenialSlots says. -/
def reconfFewDenied (group : String) : Act := { verb := "has denied fewer UL slots than autonomousDenialSlots during the last autonomousDenialValidity slots", name := group }
/-- A UE with autonomousDenialParameters for a cell group may deny a transmission in an UL slot of this cell group if it has denied there, by its own decision, fewer UL slots than autonomousDenialSlots during the number of slots of autonomousDenialValidity that ends with this slot. -/
abbrev reconfMayDenySlot : Rule (RrcDeed [carriesOut "autonomous denial of a transmission in an UL slot"]) where
  sources := [⟨"38.331", "5.3.5.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (reconfDenial (reconfItem x)) ∧ x.is (reconfFewDenied (reconfItem x))
  demands x := x.done = true
  respected := upon (meetsInRrc "in-device coexistence problem") (reconfDenies "MCG") [reconfDenial "MCG", reconfFewDenied "MCG"]
  broken := upon (meetsInRrc "in-device coexistence problem") (reconfDenies "MCG") [reconfDenial "MCG", reconfFewDenied "MCG"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfMayDenySlot.watch : Watch reconfMayDenySlot where read := rrcDeeds [carriesOut "autonomous denial of a transmission in an UL slot"]

/-- Once it has denied as many UL slots of the cell group as autonomousDenialSlots allows during that time, a UE with autonomousDenialParameters denies no other. -/
abbrev reconfDeniesNoMore : Rule (RrcDeed [carriesOut "autonomous denial of a transmission in an UL slot"]) where
  sources := [⟨"38.331", "5.3.5.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (reconfDenial (reconfItem x)) ∧ x.isNot (reconfFewDenied (reconfItem x))
  demands x := x.done = false
  respected := upon (meetsInRrc "in-device coexistence problem") (reconfDenies "SCG") [reconfDenial "SCG", reconfFewDenied "MCG"] (done := false)
  broken := upon (meetsInRrc "in-device coexistence problem") (reconfDenies "SCG") [reconfDenial "SCG", reconfFewDenied "MCG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfDeniesNoMore.watch : Watch reconfDeniesNoMore where read := rrcDeeds [carriesOut "autonomous denial of a transmission in an UL slot"]

theorem reconfMayDenySlot_apart_reconfDeniesNoMore : Apart reconfMayDenySlot reconfDeniesNoMore := ⟨fun x h k => x.notBoth _ h.2 k.2⟩

/-! ## Reconfiguration with sync -/

/-- The UE executes a reconfiguration with sync. -/
def reconfSyncing {l : List Act} (x : RrcDeed l) : Bool := reconfGroupHeeds x && x.message.has generalWithSync
/-- Before AS security is activated, a reconfiguration with sync makes the UE go to RRC_IDLE with the release cause 'other', and ends there: T304 does not start. -/
abbrev reconfNoSyncWithoutSecurity : Rule (RrcDeed [goesToIdle causeOther, starts t304]) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReconfiguration ∧ x.isNot reconfUnable ∧ x.isNot reconfNasInvalid ∧ x.message.has generalWithSync ∧ x.isNot asSecurityOn
  demands x := x.done = (x.deed == goesToIdle causeOther)
  respected := reconfAt [("masterCellGroup", present), (generalWithSync, present)] (goesToIdle causeOther)
  broken := reconfAt [("masterCellGroup", present), (generalWithSync, present)] (starts t304)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfNoSyncWithoutSecurity.watch : Watch reconfNoSyncWithoutSecurity where read := rrcDeeds [goesToIdle causeOther, starts t304]

def reconfMcgSync : SiCase := fun x => reconfHasSync x
def reconfSwitchSync : SiCase := siField reconfPathSwitch
def reconfNewRelay : SiCase := fun x => reconfSwitchSync x && !x.message.has reconfMaintain
def reconfCellSync : SiCase := fun x => !reconfSwitchSync x
def reconfSyncTimer (t : String) : SiCase := fun x => reconfTimerGroup x == reconfGroup x.message && reconfRuns x t (reconfGroup x.message)
/-- Both ways of it: a sync with DAPS keeps the source, the other does not. -/
def reconfDapsSync : SiCase := fun x => reconfCellSync x && reconfDaps x
def reconfPlainSync : SiCase := fun x => reconfCellSync x && !reconfDaps x
/-- The deed is about what this field of the message says. -/
def reconfAbout (f : String) : SiCase := fun x => x.message.get f == some (reconfItem x)
/-- Facts on the target: another cell than the current SpCell; its NTN-Config is configured; for an LTM candidate, the DL is already synchronised; the timing of the MIB is known, or not needed for the access. Fact: VarLTM-ExecutionConditionList is not empty. -/
def reconfOtherCell := fact "with a target SpCell other than the current one"
def reconfTargetNtn := configuredWith "NTN-Config" "target cell"
def reconfDlSynced := fact "already synchronised to the DL of the indicated LTM candidate cell"
def reconfMibNotNeeded := fact "knowing the timing of the target SpCell, or not needing it for its access"
def reconfLtmConditions := hasInfoIn "VarLTM-ExecutionConditionList"
/-- Deeds, each about what its name ends with. -/
def reconfAppliesIdentity := applying "as C-RNTI of this cell group, the newUE-Identity"
def reconfTargetRelay := considering "as target L2 U2N Relay UE, the one with the targetRelayUE-Identity"
def reconfLinkWithRelay := informsUpper "trigger of PC5 unicast link establishment with the target L2 U2N Relay UE"
def reconfTargetOn (frequency : String) : Act := considering ("as target SpCell, on " ++ frequency ++ ", the cell with the physCellId")
def reconfOwnFrequency := "the SSB frequency of the source SpCell"
def reconfGivenFrequency := "the SSB frequency of frequencyInfoDL"
def reconfFreshRlc := establishing "RLC entity for the target cell group, configured as for the source one"
def reconfFreshChannel := establishing "logical channel for the target cell group, configured as for the source one"
/-- The bearer that the deed is about: a DAPS bearer, by daps-Config or already, or an SRB. -/
def reconfDapsItem : SiCase := fun x => x.message.says "daps-Config" (reconfItem x) || reconfOwns x "DAPS bearer" || reconfOwns x "SRB"
/-- The fields of reconfigurationWithSync that no other step applies. -/
def reconfOtherSyncFields : List String := ["rach-ConfigDedicated", "smtc", "daps-UplinkPowerConfig", "ltm-SchedulingRequestInfo", "sl-IndirectPathMaintain"]
def reconfSyncCases : List (Act × SiCase) :=
  [(stops t430, fun x => x.runs t430), (stops t310, fun x => !reconfDaps x && reconfSyncTimer t310 x), (stops t312, reconfSyncTimer t312), (stops t316, fun x => reconfMcgSync x && x.runs t316),
   (releaseSetsElapsedT316, fun x => reconfMcgSync x && x.runs t316 && x.is releaseFastRecoveryReport), (releaseSetsPsCellId, fun x => reconfMcgSync x && x.runs t316 && x.is releaseFastRecoveryReport),
   (releaseClearsRlfReport, fun x => reconfMcgSync x && x.runs t316 && x.isNot releaseFastRecoveryReport && x.is setupRlfHere), (resuming "MCG transmission", fun x => reconfMcgSync x && x.is reestMcgSuspended),
   (reconfAppliesIdentity, reconfAbout "newUE-Identity"), (pc5Release, fun x => x.is remoteUe && !x.message.has reconfMaintain),
   (reconfTargetRelay, fun x => reconfNewRelay x && reconfAbout "targetRelayUE-Identity" x), (reconfStarts t420 "t420 of sl-PathSwitchConfig", reconfNewRelay), (reconfLinkWithRelay, fun x => reconfNewRelay x && reconfAbout "targetRelayUE-Identity" x),
   (applying "default configuration of SL-RLC1 of 9.2.4 for SRB1", reconfNewRelay), (considering "as target L2 U2N Relay UE, the one connected on the indirect path" "with its PC5 connection maintained", fun x => reconfSwitchSync x && x.message.has reconfMaintain),
   (reconfStarts t304 "t304 of reconfigurationWithSync", fun x => reconfCellSync x && reconfTimerGroup x == reconfGroup x.message && (reconfMcgSync x || !reconfScgOff x)),
   (reconfTargetOn reconfGivenFrequency, fun x => reconfCellSync x && x.message.has "frequencyInfoDL" && reconfAbout "physCellId" x), (reconfTargetOn reconfOwnFrequency, fun x => reconfCellSync x && !x.message.has "frequencyInfoDL" && reconfAbout "physCellId" x),
   (actsAs "5.3.5.18.1a", fun x => reconfCellSync x && (x.is reconfByLtm || (x.is reconfOtherCell && x.is reconfLtmConditions))), (carriesOut "start of synchronisation to the DL of the target SpCell", fun x => reconfCellSync x && !(x.is reconfByLtm && x.is reconfDlSynced)),
   (applying "specified BCCH configuration of 9.1.1.1", reconfCellSync), (siAcquires mib, reconfCellSync), (reconfStarts t430 "ntn-UlSyncValidityDuration, from the subframe of epochTime, of the NTN-Config of the target cell", fun x => reconfCellSync x && x.is reconfTargetNtn)] ++
  [(establishing "MAC entity for the target cell group, configured as the one of the source cell group", reconfDapsSync), (reconfFreshRlc, fun x => reconfDapsSync x && reconfDapsItem x), (reconfFreshChannel, fun x => reconfDapsSync x && reconfDapsItem x), (suspending "SRBs of the source cell group", reconfDapsSync),
   (macReset, reconfPlainSync), (considering "the SCell" "in deactivated state", fun x => reconfPlainSync x && !reconfFull x && reconfOwns x (reconfSCell (reconfGroup x.message)) && !x.message.says "sCellToAddModList" (reconfItem x)),
   (asksLower "apply spCellConfigCommon for the target SpCell", fun x => reconfCellSync x && x.message.has "spCellConfigCommon"), (asksLower "apply rach-LessHO for the target SpCell", fun x => reconfPlainSync x && x.message.has reconfRachLess),
   (asksLower "apply the other fields of reconfigurationWithSync", fun x => reconfCellSync x && reconfOtherSyncFields.any x.message.has)]
def reconfSyncShared : List Act := [stops t310, stops t312, pc5Release, macReset, siAcquires mib, applying "specified BCCH configuration of 9.1.1.1", releaseClearsRlfReport, asksLower "apply the other fields of reconfigurationWithSync", stops t430]

/-- On a reconfiguration with sync, with AS security activated, the UE does each of these in its case, and only then. It stops T430, T312 of the cell group, and, unless a DAPS bearer is configured, T310 of the cell group, if they run. For the MCG, it resumes a suspended MCG transmission, and if T316 runs it stops T316 and, if it supports the RLF report for fast MCG recovery, sets elapsedTimeT316 and pSCellId in VarRLF-Report, or else clears VarRLF-Report. It applies newUE-Identity as its C-RNTI. An L2 U2N Remote UE asks upper layers to trigger the release of the PC5 unicast link with its source relay, unless the message has sl-IndirectPathMaintain.
    With sl-PathSwitchConfig and without sl-IndirectPathMaintain, it takes the relay of targetRelayUE-Identity as its target, starts T420 with t420, asks upper layers to establish the PC5 link with it, and applies the default configuration of SL-RLC1 for SRB1; with both fields, it takes the relay that it is connected to as its target and maintains the PC5 connection.
    Without sl-PathSwitchConfig, it starts T304 of the cell group with t304, unless this is an SCG that the outer message says to be deactivated. It takes as target the cell with physCellId, on the SSB frequency of frequencyInfoDL, or of the source SpCell without that field. It modifies the LTM execution conditions as in 5.3.5.18.1a in an LTM cell switch, and otherwise if the target is another cell and VarLTM-ExecutionConditionList is not empty. It starts to synchronise to the DL of the target, unless it has done so for an LTM candidate, applies the BCCH configuration of 9.1.1.1, acquires the MIB, which a UE that does not need its timing may omit, starts T430 if the target has NTN-Config, and has lower layers apply spCellConfigCommon and the remaining fields.
    There, with a DAPS bearer, it creates a MAC entity for the target, establishes for each DAPS bearer and each SRB an RLC entity and a logical channel, all configured as for the source, and suspends the SRBs of the source. Without one, it resets the MAC of the cell group, takes as deactivated the SCells of the cell group that are not in sCellToAddModList, and has lower layers apply rach-LessHO if it is there. -/
abbrev reconfExecutesSync : Rule (RrcDeed (reconfSyncCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfSyncing x ∧ (x.deed ≠ siAcquires mib ∨ x.isNot reconfMibNotNeeded) ∧ reconfJudged x reconfSyncCases reconfSyncShared
  demands x := x.done = siDue x reconfSyncCases
  respected := reconfAt [("masterCellGroup", present), (generalWithSync, present)] (reconfStarts t304 "t304 of reconfigurationWithSync") [asSecurityOn]
  broken := reconfAt [("secondaryCellGroup", present), (generalWithSync, present)] (reconfOn (reconfStarts t304 "t304 of reconfigurationWithSync") "SCG") [asSecurityOn, reconfScgStateOutside] (way := reconfScgOnSrb1)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfExecutesSync.watch : Watch reconfExecutesSync where read := rrcDeeds (reconfSyncCases.map (·.1))

/-- On reconfigurationWithSync an L2 U2N Relay UE either asks upper layers to trigger the release of the PC5 unicast link with its Remote UEs or child UEs, or sends them NotificationMessageSidelink as 5.8.9.10 says: one of the two. -/
abbrev reconfRelayTells : Rule (RrcDeed [actsAs "5.8.9.10"]) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfSyncing x ∧ (x.is relayUe ∨ x.is intermediateRelay)
  demands x := x.done = !x.didEarlier rejectPc5Indication
  respected := reconfAt [("masterCellGroup", present), (generalWithSync, present)] (actsAs "5.8.9.10") [asSecurityOn, relayUe] (done := false) (earlier := [rejectPc5Indication])
  broken := reconfAt [("masterCellGroup", present), (generalWithSync, present)] (actsAs "5.8.9.10") [asSecurityOn, relayUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfRelayTells.watch : Watch reconfRelayTells where read := rrcDeeds [actsAs "5.8.9.10"]

/-! ## The subjects -/

/-- A UE releases its SCG, which NR triggers; another gets a configuration for its IAB part; a third denies UL slots up to the limit; a fourth gets a sync before security. -/
def reconfCellGroupScenario : List Event :=
  let known := [asSecurityOn, generalNrScg, reconfScgMac, reconfHas (reconfRlcBearer "SCG") "4", reconfHas reconfScgApp "1", reconfScgCondEntries, reconfMcgPlainEntries, reconfOn (timerRuns t310) "SCG"]
  siCourse [reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", releaseValue)])) known [reconfFreeCases] ["SCG", "1", "4"] [] [actsAs "5.3.5.10", reconfReleasesScg "NR"],
    reconfTurn (receivesRrc (reconfMsg [("masterCellGroup", present), ("spCellConfig", present), (generalWithSync, present), ("bh-RLC-ChannelToAddModList", "1"), ("autonomousDenialParameters", present)])) [asSecurityOn, iabMt, resumeSuspended "BH RLC channels"] [reconfPartsCases],
    siPlain (meetsInRrc "in-device coexistence problem") [reconfDenial "MCG", reconfFewDenied "MCG"] [reconfDenies "MCG"] ++ ceasing [reconfFewDenied "MCG"] ++ uponCause (meetsInRrc "in-device coexistence problem") [] [reconfDenies "MCG"],
    siPlain (receivesRrc (reconfMsg [("masterCellGroup", present), (generalWithSync, present)])) [] [goesToIdle causeOther] [starts t304]]
def reconfCellGroupSubject : Subject where
  title := "Cell groups: release, parts, autonomous denial"
  members := [⟨reconfFreesScg.watch⟩, ⟨reconfAppliesParts.watch⟩, ⟨reconfMayDenySlot.watch⟩, ⟨reconfDeniesNoMore.watch⟩, ⟨reconfNoSyncWithoutSecurity.watch⟩]
  scenario := reconfCellGroupScenario
  together := Or.inr (by decide +kernel)

/-- A handover while T310 and T316 run, for a UE with an SCell; a DAPS handover of a relay UE; a switch of a remote UE to another relay. -/
def reconfExecutionScenario : List Event :=
  let sync := [("masterCellGroup", present), (generalWithSync, present), ("newUE-Identity", "77")]
  siCourse [reconfTurn (receivesRrc (reconfMsg (sync ++ [("physCellId", "12"), ("spCellConfigCommon", present)]))) [asSecurityOn, timerRuns t310, timerRuns t316, releaseFastRecoveryReport, reconfHas (reconfSCell "MCG") "1", reconfTargetNtn] [reconfSyncCases] ["77", "12", "1"],
    reconfTurn (receivesRrc (reconfMsg (sync ++ [("physCellId", "12"), ("daps-Config", "DRB 1")]))) [asSecurityOn, relayUe, reconfHas "SRB" "SRB 1", timerRuns t310] [reconfSyncCases] ["77", "12", "DRB 1", "SRB 1"] ++ [(.deed, actsAs "5.8.9.10")],
    reconfTurn (receivesRrc (reconfMsg (sync ++ [(reconfPathSwitch, present), ("targetRelayUE-Identity", "9")]))) [asSecurityOn, remoteUe] [reconfSyncCases] ["77", "9"]]
def reconfExecutionSubject : Subject where
  title := "Execution of a reconfiguration with sync"
  members := [⟨reconfExecutesSync.watch⟩, ⟨reconfRelayTells.watch⟩]
  scenario := reconfExecutionScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
