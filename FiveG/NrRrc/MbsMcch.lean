import FiveG.NrRrc.FailWords
import FiveG.NrRrc.Paging
import FiveG.NrRrc.SiCell

/-! MCCH, the channel that tells how MBS sessions are sent: its scheduling, its changes and its acquisition, for MBS broadcast (38.331 5.9.1 and 5.9.2) and for MBS multicast in RRC_INACTIVE (5.10.1 and 5.10.2).

The two have one form. `which` is "broadcast" or "multicast": the message is MBSBroadcastConfiguration on MCCH, or MBSMulticastConfiguration on multicast MCCH; the search space is the one of searchSpaceMCCH, or of searchSpaceMulticastMCCH; the RNTI is MCCH-RNTI, or Multicast MCCH-RNTI. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc inSib1 interestedInBroadcast)

def mbsKinds := ["broadcast", "multicast"]
def mbsMessage (which : String) : String := if which == "broadcast" then "MBSBroadcastConfiguration" else "MBSMulticastConfiguration"

/-! ## The scheduling -/

/-- Cause, for the network: a transmission window of this MCCH, one in each repetition period, in a cell that uses it. Facts: the MCCH information changes with this modification period, because new MBS services start, or for another reason; searchSpaceMCCH, or searchSpaceMulticastMCCH, is zero. -/
def mbsWindow (which : String) : Act := meetsInRrc "transmission window of MCCH in its repetition period" which
def mbsStartsNew (which : String) : Act := { fact "with new MBS services that start with this modification period of MCCH" with value := which }
def mbsOtherChange (which : String) : Act := { fact "with another change of the MCCH information in this modification period" with value := which }
def mbsSearchZero (which : String) : Act := { fact "with the search space of MCCH set to zero" with value := which }
/-- Deed: the PDCCH of the MCCH, addressed to its RNTI, carries the change notification with these two bits. -/
def mbsNotifies (which : String) (bits : List (String × String)) : Act := { verb := "notifies on PDCCH a change of MCCH information for", name := which, about := pack ({ name := which, fields := bits } : RrcMessage) }
def mbsNotifyKinds : List Act := mbsKinds.map fun w => FiveG.NrIdle.kind (mbsNotifies w [])
/-- The network transmits the MCCH information periodically, in the transmission window of each repetition period, and in no other time. -/
abbrev mbsPeriodic : Rule (RrcDeed ((mbsKinds.map fun w => submission (mbsMessage w)))) where
  sources := [⟨"38.331", "5.9.1.2"⟩, ⟨"38.331", "5.10.1.2"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.done = true ∨ x.cause ∈ mbsKinds.map mbsWindow
  demands x := x.done = mbsKinds.any fun w => x.cause == mbsWindow w && x.deed.name == mbsMessage w
  respected := siOn (mbsWindow "broadcast") (submitsNamed (mbsMessage "broadcast"))
  broken := siOn (mbsWindow "broadcast") (submitsNamed (mbsMessage "broadcast")) [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsPeriodic.watch : Watch mbsPeriodic where read := rrcDeeds ((mbsKinds.map fun w => submission (mbsMessage w)))

/-- Deed: PDCCH for the MCCH message, addressed to MCCH-RNTI, or to Multicast MCCH-RNTI, goes out in at least one occasion of the window for each transmitted SSB. -/
def mbsOnEachSsb (which : String) : Act := carriesOut ("transmission, for each transmitted SSB, of PDCCH with the RNTI of MCCH for " ++ which)
/-- In the transmission window, the network sends the PDCCH for the message, addressed to MCCH-RNTI, or to Multicast MCCH-RNTI, in at least one monitoring occasion of each transmitted SSB: the UE counts on it, and may receive the message with the SSB that it likes. -/
abbrev mbsEachSsb : Rule (RrcDeed (mbsKinds.map mbsOnEachSsb)) where
  sources := [⟨"38.331", "5.9.1.2"⟩, ⟨"38.331", "5.10.1.2"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := (mbsKinds.any fun w => x.cause == mbsWindow w && x.isDeed (mbsOnEachSsb w)) = true
  demands x := x.done = true
  respected := upon (mbsWindow "broadcast") (mbsOnEachSsb "broadcast")
  broken := upon (mbsWindow "broadcast") (mbsOnEachSsb "broadcast") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsEachSsb.watch : Watch mbsEachSsb where read := rrcDeeds (mbsKinds.map mbsOnEachSsb)

/-- When some MCCH information changes, the network notifies the UEs from the beginning of the modification period, on the PDCCH that schedules MCCH, in every repetition of this period; and not in a period without a change. For broadcast, the most significant of the two bits is 1 when new MBS services start, and the least significant one is 1 for any other change. For multicast, the least significant bit is 1, and the other one is reserved. -/
abbrev mbsNotifiesChange : Rule (RrcDeed mbsNotifyKinds) where
  sources := [⟨"38.331", "5.9.1.3"⟩, ⟨"38.331", "5.10.1.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.cause = mbsWindow x.deed.name
  demands x := x.done = (x.is (mbsStartsNew x.deed.name) || x.is (mbsOtherChange x.deed.name)) ∧ (x.done = true → if x.deed.name = "broadcast" then (unpack x.deed.about : RrcMessage).says "MSB" "1" = x.is (mbsStartsNew "broadcast") ∧ (unpack x.deed.about : RrcMessage).says "LSB" "1" = x.is (mbsOtherChange "broadcast") else (unpack x.deed.about : RrcMessage).says "LSB" "1" = true)
  respected := siOn (mbsWindow "broadcast") (mbsNotifies "broadcast" [("MSB", "1"), ("LSB", "0")]) [mbsStartsNew "broadcast"]
  broken := siOn (mbsWindow "broadcast") (mbsNotifies "broadcast" [("MSB", "1"), ("LSB", "1")]) [mbsStartsNew "broadcast"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsNotifiesChange.watch : Watch mbsNotifiesChange where read := rrcDeeds mbsNotifyKinds

/-- Cause: a modification period of this MCCH begins. Deed: the network changes the information that it sends there. -/
def mbsPeriodBegins (which : String) : Act := meetsInRrc "beginning of a modification period of MCCH" which
def mbsChanges (which : String) : Act := { carriesOut "change of the information transmitted on MCCH" with value := which }
/-- The information on MCCH changes only at the beginning of a modification period: within a period, all its transmissions are the same. -/
abbrev mbsChangesAtPeriod : Rule (RrcDeed (mbsKinds.map mbsChanges)) where
  sources := [⟨"38.331", "5.9.1.3"⟩, ⟨"38.331", "5.10.1.3"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.done = true
  demands x := x.cause = mbsPeriodBegins x.deed.value
  respected := siOn (mbsPeriodBegins "multicast") (mbsChanges "multicast")
  broken := siOn (mbsWindow "multicast") (mbsChanges "multicast")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsChangesAtPeriod.watch : Watch mbsChangesAtPeriod where read := rrcDeeds (mbsKinds.map mbsChanges)

/-- Cause: the UE looks for MCCH messages in a transmission window. Deed: it takes the monitoring occasions from there. -/
def mbsListens (which : String) : Act := meetsInRrc "reception of MCCH messages in a transmission window" which
def mbsOccasionsOf (source which : String) : Act := applying ("PDCCH monitoring occasions of " ++ source ++ " for " ++ which ++ " MCCH messages")
def mbsOccasionCases : List (Act × SiCase) := mbsKinds.flatMap fun w =>
  [(mbsOccasionsOf "SIB1, with their mapping to SSBs of 38.213," w, fun x => x.cause == mbsListens w && x.is (mbsSearchZero w)), (mbsOccasionsOf "the search space that the field indicates" w, fun x => x.cause == mbsListens w && x.isNot (mbsSearchZero w))]
/-- For the messages of MCCH, or of multicast MCCH, the PDCCH monitoring occasions in the transmission window are those of SIB1, with their mapping to SSBs, when searchSpaceMCCH, or searchSpaceMulticastMCCH, is zero; otherwise they are those of the search space that the field indicates. -/
abbrev mbsOccasions : Rule (RrcDeed (mbsOccasionCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.1.2"⟩, ⟨"38.331", "5.10.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (mbsListens x.cause.value) = true ∧ siInCases x mbsOccasionCases
  demands x := x.done = siDue x mbsOccasionCases
  respected := siOn (mbsListens "broadcast") (mbsOccasionsOf "SIB1, with their mapping to SSBs of 38.213," "broadcast") [mbsSearchZero "broadcast"]
  broken := siOn (mbsListens "broadcast") (mbsOccasionsOf "SIB1, with their mapping to SSBs of 38.213," "broadcast") [mbsSearchZero "multicast"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsOccasions.watch : Watch mbsOccasions where read := rrcDeeds (mbsOccasionCases.map (·.1))

/-- Fact: the occasions of the window in time order, 1 for one that overlaps an uplink symbol of tdd-UL-DL-ConfigurationCommon and 0 for the others; and N, how many SSBs are transmitted by ssb-PositionsInBurst of SIB1. Deed: the occasion at this place, from 1, is taken for the K-th transmitted SSB, in ascending order of index. -/
def mbsWindowHas (overlaps : List Nat) (ssbs : Nat) : Act := { verb := "has in the transmission window of MCCH the monitoring occasions", about := pack (ssbs :: overlaps) }
def mbsMapping := "mapping of a PDCCH monitoring occasion for an MCCH message to a transmitted SSB"
def mbsMaps (place ssb : Nat) : Act := (carriesOut mbsMapping).of (pack [place, ssb])
def mbsMapsRight (window said : List Nat) : Bool := match window, said with
  | n :: overlaps, [place, k] => 1 ≤ place && place ≤ overlaps.length && overlaps[place - 1]? == some 0 && ((overlaps.take place).count 0 - 1) % n + 1 == k
  | _, _ => false
/-- When the search space is not zero, the occasions of the window that do not overlap UL symbols are numbered from one, and the occasion numbered x times N plus K goes with the K-th of the N transmitted SSBs, themselves numbered from one in ascending order of index. An occasion that overlaps an UL symbol goes with none. -/
abbrev mbsOccasionOfSsb : Rule (RrcDeed [carriesOut mbsMapping]) where
  sources := [⟨"38.331", "5.9.1.2"⟩, ⟨"38.331", "5.10.1.2"⟩]
  strength := .must
  actors := ["UE", "NG-RAN"]
  applies x := x.done = true ∧ x.isNot (mbsSearchZero x.cause.value) = true ∧ (x.known.any fun a => a.verb == (mbsWindowHas [] 0).verb) = true
  demands x := (x.known.find? fun a => a.verb == (mbsWindowHas [] 0).verb).all (fun a => mbsMapsRight (unpack a.about) (unpack x.deed.about)) = true
  respected := siOn (mbsListens "broadcast") (mbsMaps 4 1) [mbsWindowHas [0, 1, 0, 0] 2]
  broken := siOn (mbsListens "broadcast") (mbsMaps 4 2) [mbsWindowHas [0, 1, 0, 0] 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsOccasionOfSsb.watch : Watch mbsOccasionOfSsb where read := rrcDeeds [carriesOut mbsMapping]

/-! ## Who acquires, and when -/

/-- Facts: the UE is MBS capable; is interested in an MBS broadcast service; is receiving one by a broadcast MRB; is receiving MBS multicast data in RRC_INACTIVE; its active BWP has the common search space of searchSpaceMCCH; it cannot acquire MBS broadcast without disrupting the reception of unicast, SDT or MBS multicast data. -/
def mbsCapable := supporting "MBS"
def mbsReceiving := fact "receiving data via a broadcast MRB"
def mbsReceivingMulticast := fact "receiving MBS multicast data in RRC_INACTIVE"
def mbsBwp := fact "with an active BWP that has the common search space of searchSpaceMCCH"
def mbsDisrupts := fact "unable to acquire MBS broadcast without disrupting its reception of unicast, SDT or MBS multicast data"
def mbsWants : SiCase := fun x => x.is interestedInBroadcast || x.is mbsReceiving
/-- The acquisition procedure of broadcast, or multicast, is for this UE. -/
def mbsBroadcastUe : SiCase := fun x => x.is mbsCapable && mbsWants x && (siIdleOrInactive x || (x.inState connectedState && x.is mbsBwp))
def mbsMulticastUe : SiCase := fun x => x.is siMulticastInactive && x.inState inactiveState
/-- Causes: the UE becomes interested in an MBS broadcast service; enters a cell that provides SIB20, after power on or mobility for example; receives SIB20 of an SCell in dedicated signalling; gets a change notification; selects or re-selects a cell that provides SIB24, other than the one where it was configured for multicast; updates a PTM configuration. Fact: it knows that its multicast sessions are not available for RRC_INACTIVE in the new cell. -/
def mbsBecomes := meetsInRrc "new interest in an MBS broadcast service"
def mbsEntersSib20 := meetsInRrc "entry in a cell that provides SIB20"
def mbsSCellSib20 := meetsInRrc "reception of sCellSIB20"
def mbsNotice (which bit : String) : Act := meetsInRrc ("change notification on PDCCH for the MCCH of " ++ which) bit
def mbsEntersSib24 := meetsInRrc "selection or reselection of a new cell that provides SIB24"
def mbsPtmUpdate := meetsInRrc "need to update the PTM configuration"
def mbsNotAvailable := fact "aware that its joined multicast sessions are not available for RRC_INACTIVE in the new cell"
def mbsAcquires (which : String) : Act := actsAs (if which == "broadcast" then "5.9.2.3" else "5.10.2.3")
/-- Services that start, for the most significant bit; another change, for the least significant one. -/
def mbsNewServices := "MSB"
def mbsModified := "LSB"
def mbsAcquireCases : List (Act × SiCase) :=
  [(mbsAcquires "broadcast", fun x => mbsBroadcastUe x && ([mbsBecomes, mbsEntersSib20, mbsSCellSib20].contains x.cause || (x.cause == mbsNotice "broadcast" mbsNewServices && x.is interestedInBroadcast) || (x.cause == mbsNotice "broadcast" mbsModified && x.is mbsReceiving))),
   (mbsAcquires "multicast", fun x => mbsMulticastUe x && (x.cause == mbsPtmUpdate || (x.cause == mbsEntersSib24 && x.isNot mbsNotAvailable) || (x.cause == mbsNotice "multicast" mbsModified && x.is mbsReceivingMulticast)))]
/-- What the text leaves open: a UE that cannot acquire broadcast without a disruption; a notification of a change that is not about what the UE wants, or that comes to a UE configured for multicast that is not receiving any. -/
def mbsOpen : SiCase := fun x => x.is mbsDisrupts || (x.cause == mbsNotice "broadcast" mbsNewServices && x.isNot interestedInBroadcast && mbsWants x) || (x.cause == mbsNotice "broadcast" mbsModified && x.isNot mbsReceiving && mbsWants x) || (x.cause == mbsNotice "multicast" mbsModified && x.isNot mbsReceivingMulticast && mbsMulticastUe x)
def mbsAcquireCauses : List Act := [mbsBecomes, mbsEntersSib20, mbsSCellSib20, mbsNotice "broadcast" mbsNewServices, mbsNotice "broadcast" mbsModified, mbsEntersSib24, mbsPtmUpdate, mbsNotice "multicast" mbsModified]
/-- An MBS capable UE that is interested in an MBS broadcast service, or receives one, in RRC_IDLE, RRC_INACTIVE, or RRC_CONNECTED with an active BWP that has the common search space of searchSpaceMCCH, applies the MCCH information acquisition when it becomes interested, enters a cell that provides SIB20, or receives SIB20 of an SCell; when it is interested, on a notification that new MBS services start; when it receives data by a broadcast MRB, on a notification of another change.
    A UE configured to receive MBS multicast in RRC_INACTIVE applies, in this state, the multicast MCCH information acquisition to update its PTM configuration; when it selects a new cell, or re-selects one, that provides SIB24, unless it knows that its joined sessions are not available there for RRC_INACTIVE; and, when it is receiving multicast data, on a notification of a change. Another UE applies neither.
    What the UE does when the acquisition would disrupt its other reception, and on a notification that is not about what it receives or wants, is left open. -/
abbrev mbsAcquiresWhen : Rule (RrcDeed (mbsAcquireCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.1.1"⟩, ⟨"38.331", "5.9.2.1"⟩, ⟨"38.331", "5.9.2.2"⟩, ⟨"38.331", "5.9.1.3"⟩, ⟨"38.331", "5.10.1.1"⟩, ⟨"38.331", "5.10.1.3"⟩, ⟨"38.331", "5.10.2.1"⟩, ⟨"38.331", "5.10.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := mbsAcquireCauses.contains x.cause = true ∧ mbsOpen (x.retag []) = false ∧ siInCases x mbsAcquireCases
  demands x := x.done = siDue x mbsAcquireCases
  respected := siOn mbsEntersSib20 (mbsAcquires "broadcast") [inRrc idleState, mbsCapable, interestedInBroadcast]
  broken := siOn mbsEntersSib24 (mbsAcquires "multicast") [inRrc inactiveState, siMulticastInactive, mbsNotAvailable]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAcquiresWhen.watch : Watch mbsAcquiresWhen where read := rrcDeeds (mbsAcquireCases.map (·.1))

/-- The UE may acquire MBS broadcast only if it can do so without disrupting its reception of unicast, SDT or MBS multicast data. -/
abbrev mbsNoDisruption : Rule (RrcDeed [mbsAcquires "broadcast", carriesOut "acquisition of MBSBroadcastConfiguration on MCCH", carriesOut "reception of MBS broadcast data"]) where
  sources := [⟨"38.331", "5.9.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is mbsDisrupts = true
  demands x := x.done = false
  respected := siOn mbsEntersSib20 (mbsAcquires "broadcast") [interestedInBroadcast, mbsDisrupts] false
  broken := siOn mbsEntersSib20 (carriesOut "reception of MBS broadcast data") [interestedInBroadcast, mbsDisrupts]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsNoDisruption.watch : Watch mbsNoDisruption where read := rrcDeeds [mbsAcquires "broadcast", carriesOut "acquisition of MBSBroadcastConfiguration on MCCH", carriesOut "reception of MBS broadcast data"]

/-- Cause: a Paging has GroupPaging. -/
def mbsGroupPaging := meetsInRrc "GroupPaging in a Paging message"
/-- A UE configured to receive multicast in RRC_INACTIVE may also apply the acquisition when it receives a Paging with GroupPaging. -/
abbrev mbsMayOnPaging : Rule (RrcDeed [mbsAcquires "multicast"]) where
  sources := [⟨"38.331", "5.10.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = mbsGroupPaging ∧ mbsMulticastUe (x.retag []) = true
  demands x := x.done = true
  respected := siOn mbsGroupPaging (mbsAcquires "multicast") [inRrc inactiveState, siMulticastInactive]
  broken := siOn mbsGroupPaging (mbsAcquires "multicast") [inRrc inactiveState, siMulticastInactive] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMayOnPaging.watch : Watch mbsMayOnPaging where read := rrcDeeds [mbsAcquires "multicast"]

/-! ## How it acquires -/

/-- Deed: the UE acquires the message in the cell concerned, from this time. Fact: the RRCRelease that configures the UE for multicast in RRC_INACTIVE lacks the PTM configuration of a session whose G-RNTI the UE is not told to stop monitoring. -/
def mbsFrom (which time : String) : Act := { carriesOut ("acquisition of " ++ mbsMessage which) with value := time }
def mbsAtSlot := "from the slot of the change notification"
def mbsNextPeriod := "at the next repetition period"
def mbsPtmLacking := fact "released with a multicast configuration for RRC_INACTIVE that lacks the PTM configuration of a session whose G-RNTI it is not told to stop monitoring"
def mbsByRelease : SiCase := fun x => x.got rrcRelease && x.is mbsPtmLacking
def mbsNoticed (which : String) : SiCase := fun x => x.didEarlier (mbsAcquires which) && (x.cause == mbsNotice which mbsNewServices || x.cause == mbsNotice which mbsModified)
def mbsFromCases : List (Act × SiCase) :=
  [(mbsFrom "broadcast" mbsAtSlot, mbsNoticed "broadcast"), (mbsFrom "broadcast" mbsNextPeriod, fun x => x.didEarlier (mbsAcquires "broadcast") && (x.cause == mbsEntersSib20 || x.cause == mbsSCellSib20)), (mbsFrom "multicast" mbsAtSlot, mbsNoticed "multicast"),
   (mbsFrom "multicast" mbsNextPeriod, fun x => (x.didEarlier (mbsAcquires "multicast") && (x.cause == mbsEntersSib24 || x.cause == mbsGroupPaging)) || (mbsByRelease x && x.is siMulticastInactive))]
/-- In an acquisition that a change notification triggers, the UE starts to acquire MBSBroadcastConfiguration, or MBSMulticastConfiguration, in the slot where it received the notification. It acquires the message at the next repetition period when it enters a cell that provides SIB20 or receives sCellSIB20; and, for multicast, when it selects or re-selects a cell that provides SIB24, when GroupPaging triggers the acquisition, and when RRCRelease configures it for multicast in RRC_INACTIVE without the PTM configuration of a session whose G-RNTI it is not told to stop monitoring. -/
abbrev mbsAcquiresFrom : Rule (RrcDeed (mbsFromCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.2.3"⟩, ⟨"38.331", "5.9.1.3"⟩, ⟨"38.331", "5.10.2.3"⟩, ⟨"38.331", "5.10.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ([mbsEntersSib20, mbsSCellSib20, mbsEntersSib24, mbsGroupPaging, mbsNotice "broadcast" mbsNewServices, mbsNotice "broadcast" mbsModified, mbsNotice "multicast" mbsModified].contains x.cause = true ∨ x.got rrcRelease = true) ∧ siInCases x mbsFromCases
  demands x := x.done = siDue x mbsFromCases
  respected := siAfterDeeds (siOn (mbsNotice "broadcast" mbsModified) (mbsFrom "broadcast" mbsAtSlot)) [mbsAcquires "broadcast"]
  broken := siAfterDeeds (siOn (mbsNotice "broadcast" mbsModified) (mbsFrom "broadcast" mbsNextPeriod)) [mbsAcquires "broadcast"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAcquiresFrom.watch : Watch mbsAcquiresFrom where read := rrcDeeds (mbsFromCases.map (·.1))

def mbsOld := applying "MCCH information acquired before"
def mbsNewInfo := fact "having acquired the new MCCH information since the change notification"
/-- After a change notification, the UE goes on with the MCCH information that it acquired before, until it has the new one, and then no longer. -/
abbrev mbsKeepsOld : Rule (RrcDeed [mbsOld]) where
  sources := [⟨"38.331", "5.9.1.3"⟩, ⟨"38.331", "5.10.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (mbsKinds.any fun w => x.cause == mbsNotice w mbsNewServices || x.cause == mbsNotice w mbsModified) = true ∧ (mbsWants (x.retag []) || x.is mbsReceivingMulticast) = true
  demands x := x.done = x.isNot mbsNewInfo
  respected := siOn (mbsNotice "broadcast" mbsModified) mbsOld [mbsReceiving]
  broken := siOn (mbsNotice "broadcast" mbsModified) mbsOld [mbsReceiving, mbsNewInfo]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsKeepsOld.watch : Watch mbsKeepsOld where read := rrcDeeds [mbsOld]

/-- Fact: the procedure says something else of a field of the message, which it names. -/
def mbsExcepted := fact "told explicitly to keep MCCH information that the message does not have"
/-- The acquired message replaces all the MCCH information of its kind that the UE stored: a field that it does not have is no longer used, and nothing is taken as a change of what was there, unless a procedure says so explicitly. -/
abbrev mbsReplaces : Rule (RrcDeed (mbsKinds.map fun w => discarding ("all stored MCCH information of " ++ w))) where
  sources := [⟨"38.331", "5.9.2.2"⟩, ⟨"38.331", "5.10.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne (mbsKinds.map mbsMessage) = true ∧ x.isNot mbsExcepted = true
  demands x := x.done = mbsKinds.any fun w => x.got (mbsMessage w) && x.isDeed (discarding ("all stored MCCH information of " ++ w))
  respected := siOn (receivesRrc { name := mbsMessage "broadcast" }) (discarding "all stored MCCH information of broadcast")
  broken := siOn (receivesRrc { name := mbsMessage "broadcast" }) (discarding "all stored MCCH information of broadcast") [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsReplaces.watch : Watch mbsReplaces where read := rrcDeeds (mbsKinds.map fun w => discarding ("all stored MCCH information of " ++ w))

/-! ## Multicast sessions without data -/

/-- Causes: for the network, an active multicast session has no data for now, or is deactivated; for the UE, it was notified to stop monitoring the G-RNTIs of all the multicast sessions that it joined, or of some only. -/
def mbsNoData := meetsInRrc "multicast session without data for now, or deactivated"
def mbsStopAll := meetsInRrc "notification to stop monitoring the G-RNTIs of all joined multicast sessions"
def mbsStopSome := meetsInRrc "notification to stop monitoring the G-RNTI of a part of the joined multicast sessions"
def mbsTellsStop := carriesOut "notification, in MBSMulticastConfiguration, to stop monitoring the G-RNTI of the session"
/-- When an active multicast session has no data for now, or is deactivated, the network tells the UE in MBSMulticastConfiguration to stop monitoring its G-RNTI. -/
abbrev mbsToldToStop : Rule (RrcDeed [mbsTellsStop]) where
  sources := [⟨"38.331", "5.10.1.1"⟩]
  strength := .must
  actors := ["NG-RAN"]
  applies x := x.cause = mbsNoData
  demands x := x.done = true
  respected := siOn mbsNoData mbsTellsStop
  broken := siOn mbsNoData mbsTellsStop [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsToldToStop.watch : Watch mbsToldToStop where read := rrcDeeds [mbsTellsStop]

def mbsStopsMcch := carriesOut "end of the monitoring of the Multicast MCCH-RNTI in the cell of the notification"
/-- A UE that is told to stop monitoring the G-RNTIs of all the multicast sessions that it joined stops monitoring the Multicast MCCH-RNTI in the cell where it was told so. It does not when some of these sessions are not concerned. -/
abbrev mbsStopsMonitoring : Rule (RrcDeed [mbsStopsMcch]) where
  sources := [⟨"38.331", "5.10.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsStopAll ∨ x.cause = mbsStopSome
  demands x := x.done = decide (x.cause = mbsStopAll)
  respected := siOn mbsStopAll mbsStopsMcch
  broken := siOn mbsStopSome mbsStopsMcch
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsStopsMonitoring.watch : Watch mbsStopsMonitoring where read := rrcDeeds [mbsStopsMcch]

/-! ## The subjects -/

def mbsNetworkSubject : Subject where
  title := "MCCH: the network"
  members := [⟨mbsPeriodic.watch⟩, ⟨mbsEachSsb.watch⟩, ⟨mbsNotifiesChange.watch⟩, ⟨mbsChangesAtPeriod.watch⟩, ⟨mbsToldToStop.watch⟩]
  scenario := FiveG.Nas.story 1 "gNB" (aNetwork ++ uponCause (mbsPeriodBegins "broadcast") [mbsChanges "broadcast"] ++ knowing [mbsOtherChange "broadcast"] ++ uponCause (mbsWindow "broadcast") [mbsNotifies "broadcast" [("MSB", "0"), ("LSB", "1")], mbsOnEachSsb "broadcast", submitsNamed (mbsMessage "broadcast")] ++ uponCause mbsNoData [mbsTellsStop])
  together := Or.inr (by decide +kernel)
/-- A UE interested in broadcast enters a cell, then hears of a change; one configured for multicast selects a cell, is paged, and is told to stop. -/
def mbsMcchScenario : List Event := siCourse
  [siPlain mbsEntersSib20 [inRrc idleState, mbsCapable, interestedInBroadcast, mbsReceiving, mbsWindowHas [0, 1, 0, 0] 2] [mbsAcquires "broadcast", mbsFrom "broadcast" mbsNextPeriod] ++ siTurn (mbsListens "broadcast") [] mbsOccasionCases ++ uponCause (mbsListens "broadcast") [mbsOccasionsOf "the search space that the field indicates" "broadcast", mbsMaps 1 1, mbsMaps 3 2] ++
   uponCause (receivesRrc { name := mbsMessage "broadcast" }) [discarding "all stored MCCH information of broadcast"] ++ uponCause (mbsNotice "broadcast" mbsModified) [mbsAcquires "broadcast", mbsFrom "broadcast" mbsAtSlot, mbsOld],
   siPlain mbsEntersSib24 [inRrc inactiveState, siMulticastInactive] [mbsAcquires "multicast", mbsFrom "multicast" mbsNextPeriod] ++ uponCause mbsGroupPaging [mbsAcquires "multicast", mbsFrom "multicast" mbsNextPeriod] ++ uponCause mbsStopAll [mbsStopsMcch],
   siPlain mbsEntersSib20 [inRrc connectedState, mbsCapable, interestedInBroadcast, mbsBwp, mbsDisrupts] [] [mbsAcquires "broadcast"]]
def mbsMcchSubject : Subject where
  title := "MCCH: the UE"
  members := [⟨mbsOccasions.watch⟩, ⟨mbsOccasionOfSsb.watch⟩, ⟨mbsAcquiresWhen.watch⟩, ⟨mbsNoDisruption.watch⟩, ⟨mbsMayOnPaging.watch⟩, ⟨mbsAcquiresFrom.watch⟩, ⟨mbsKeepsOld.watch⟩, ⟨mbsReplaces.watch⟩, ⟨mbsStopsMonitoring.watch⟩]
  scenario := mbsMcchScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
