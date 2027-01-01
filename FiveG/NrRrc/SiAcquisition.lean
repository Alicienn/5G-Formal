import FiveG.NrRrc.SiWords
import FiveG.NrRrc.EstablishmentFailure

/-! How a UE acquires the MIB, SIB1 and the SI messages, what it asks for in RRC_CONNECTED, and what it does when essential system information is missing (38.331 5.2.2.3.1, 5.2.2.3.2, 5.2.2.3.5, 5.2.2.3.6, 5.2.2.5, 5.2.2.6). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc supportsOdSib1 inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## 5.2.2.3.1: MIB and SIB1 -/

/-- Cause: the UE starts the acquisition of the MIB and SIB1, on a change of system information or a PWS notification (`siOnChange`, `siOnPws`), or for another reason. -/
def siStartsAcquisition (reason : String := "") : Act := meetsInRrc "start of the acquisition of MIB and SIB1" reason
def siOnChange := "indication that the system information has changed"
def siOnPws := "PWS notification"
def siOnOther := "other reason"
def siStarted {l : List Act} (x : RrcDeed l) : Bool := x.after (siStartsAcquisition siOnChange) || x.after (siStartsAcquisition siOnPws) || x.after (siStartsAcquisition siOnOther)
def siSib1Search := configuredWith "common search space on the active BWP by searchSpaceSIB1"
def siPagingSearch := configuredWith "common search space on the active BWP by pagingSearchSpace"
def siLacksRequired := fact "without a stored valid version of a required SIB or posSIB"
def siSib1ThisPeriod := fact "having acquired SIB1 in the current modification period"
def siRequiredNotBroadcast := fact "with the SIB1 acquired in the current modification period setting to notBroadcasting the status of a required SIB or posSIB"
def siSib1Required := fact "in need of acquiring SIB1"
def siTakesMib := carriesOut "acquisition of the MIB as scheduled by 38.213"
def siTakesSib1 := carriesOut "acquisition of SIB1 as scheduled by 38.213"
/-- The UE is in one of the situations in which it looks for SIB1: outside RRC_CONNECTED, or while T311 runs; in RRC_CONNECTED with searchSpaceSIB1, either told of a change with pagingSearchSpace configured too, or lacking a required block when it has not taken SIB1 in this modification period or that SIB1 says the block is not broadcast. -/
def siSib1Occasion (x : RrcDeed []) : Bool :=
  siWithoutServing x || (x.inState connectedState && x.is siSib1Search &&
    ((x.is siPagingSearch && x.after (siStartsAcquisition siOnChange)) || (x.is siLacksRequired && (x.isNot siSib1ThisPeriod || x.is siRequiredNotBroadcast))))
def siAfterNotice (x : RrcDeed []) : Bool := x.after (siStartsAcquisition siOnChange) || x.after (siStartsAcquisition siOnPws)
def siWantsSib1 (x : RrcDeed []) : Bool := siSib1Occasion x && x.is siSib1Required
def siMissing := actsAs "5.2.2.5"
def siAsksSib1 := actsAs "5.2.2.3.3b"
def siMibSib1Cases : List (Act × SiCase) :=
  [(applying "specified BCCH configuration of 9.1.1.1", siAlways), (siTakesMib, siWithoutServing),
   (siTakesSib1, fun x => siWantsSib1 x && (x.is siSib1Scheduled || (x.is siOdConfigStored && siAfterNotice x))),
   (siAsksSib1, fun x => siWantsSib1 x && x.isNot siSib1Scheduled && x.is siOdConfigStored && !siAfterNotice x && siWithoutServing x),
   (siMissing, fun x => siWantsSib1 x && x.isNot siSib1Scheduled && x.isNot siOdConfigStored)]

/-- To acquire the MIB and SIB1, the UE applies the specified BCCH configuration. In RRC_IDLE, RRC_INACTIVE, or RRC_CONNECTED while T311 runs, it acquires the MIB. There, and in the three situations of RRC_CONNECTED with searchSpaceSIB1, when it needs SIB1: it acquires SIB1 if ssb-SubcarrierOffset says that it is transmitted; otherwise, with a stored valid od-SIB1-Config for the cell, it acquires SIB1 after a change or PWS notice, and asks for it by 5.2.2.3.3b in the other cases outside a connection; without that configuration it acts as 5.2.2.5 says. A UE that would disrupt its unicast or multicast reception in RRC_CONNECTED, or in RRC_INACTIVE while T319a runs, is not held to it. -/
abbrev siTakesMibAndSib1 : Rule (RrcDeed (siMibSib1Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siStarted x ∧ ¬ siExcused x ∧ siInCases x siMibSib1Cases
  demands x := x.done = siDue x siMibSib1Cases
  respected := siOn (siStartsAcquisition siOnOther) siTakesSib1 [inRrc idleState, siSib1Required, siSib1Scheduled]
  broken := siOn (siStartsAcquisition siOnOther) siTakesSib1 [inRrc idleState, siSib1Required, siOdConfigStored]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siTakesMibAndSib1.watch : Watch siTakesMibAndSib1 where read := rrcDeeds (siMibSib1Cases.map (·.1))

def siMibFails := meetsInRrc "inability to acquire the MIB"
def siSib1Fails := meetsInRrc "inability to acquire SIB1"
/-- The result of each acquisition with what follows. -/
def siOutcomeCases : List (Act × SiCase) :=
  [(siMissing, fun x => (x.after siMibFails && siWithoutServing x) || x.after siSib1Fails), (actsAs "5.2.2.4.1", fun x => x.got mib), (actsAs "5.2.2.4.2", fun x => x.got inSib1)]
/-- A UE unable to acquire the MIB, outside RRC_CONNECTED or while T311 runs, or unable to acquire SIB1, asked for or not, acts as 5.2.2.5 says. One that acquires the MIB performs the actions of 5.2.2.4.1, and one that acquires SIB1 those of 5.2.2.4.2. Neither result brings the actions of another. -/
abbrev siFollowsAcquisition : Rule (RrcDeed (siOutcomeCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.1"⟩, ⟨"38.331", "5.2.2.3.3b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after siMibFails ∨ x.after siSib1Fails ∨ x.got mib ∨ x.got inSib1) ∧ siInCases x siOutcomeCases
  demands x := x.done = siDue x siOutcomeCases
  respected := siOn (siAcquired mib) (actsAs "5.2.2.4.1") [inRrc idleState]
  broken := siOn siMibFails siMissing [inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siFollowsAcquisition.watch : Watch siFollowsAcquisition where read := rrcDeeds (siOutcomeCases.map (·.1))

/-! ## 5.2.2.3.2: SI messages -/

/-- What SIB1 says of the SI message concerned. `order`: its place, from 1, in the list that configures it; for schedulingInfoList2, its si-WindowPosition. `window`: si-WindowLength in slots. `slots`: slots in a radio frame. `before`: the number of SI messages in schedulingInfoList. `eighties`: how many of these have a periodicity of 8 radio frames.
From: 38.331 5.2.2.3.2 -/
def siSchedules (list : String) (order window slots before eighties : Nat) : Act := (meetsInRrc "acquisition of an SI message" list).of (pack [order, window, slots, before, eighties])
def siList1 := "schedulingInfoList"
def siList2 := "schedulingInfoList2"
def siPosList := "posSchedulingInfoList, offsetToSI-Used not configured"
def siPosListOffset := "posSchedulingInfoList, offsetToSI-Used configured"
/-- Deed: the UE takes this slot, of the radio frames for which SFN mod T is this, as the start of the SI-window. -/
def siWindowStart (slot frame : Nat) : Act := (considering "start of the SI-window").of (pack [slot, frame])
def siWindowKind := FiveG.NrIdle.kind (siWindowStart 0 0)
/-- The integer x of the text, from which slot and frame follow. -/
def siOffset (list : String) (order window before eighties : Nat) : Nat :=
  if list == siPosList then (before + order - 1) * window else if list == siPosListOffset then eighties * window + (order - 1) * window else (order - 1) * window
/-- The start that the text asks for. -/
def siRightStart (c : Act) : Option (List Nat) := match (unpack c.about : List Nat) with
  | [order, window, slots, before, eighties] =>
    let x := siOffset c.value order window before eighties
    some [x % slots, x / slots + if c.value == siPosListOffset then 8 else 0]
  | _ => none

/-- The SI-window starts at slot x mod N of the radio frames for which SFN mod T is x divided by N, rounded down, where N is the number of slots in a radio frame, T the periodicity of the message and w the window length. x is (n-1)w, with n the order of the message in schedulingInfoList; its si-WindowPosition for schedulingInfoList2; its order in schedulingInfoList followed by posSchedulingInfoList for the latter without offsetToSI-Used. With offsetToSI-Used, n is its order in posSchedulingInfoList, x adds one window for each message of schedulingInfoList with a periodicity of 8 frames, and 8 frames are added to the result. -/
abbrev siWindowPlace : Rule (RrcDeed [siWindowKind]) where
  sources := [⟨"38.331", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (meetsInRrc "").verb ∧ x.cause.name = "acquisition of an SI message" ∧ FiveG.NrIdle.kind x.deed = siWindowKind ∧ x.done = true
  demands x := some (unpack x.deed.about : List Nat) = siRightStart x.cause
  respected := upon (siSchedules siPosListOffset 2 5 10 4 3) (siWindowStart 0 10)
  broken := upon (siSchedules siList1 4 5 10 4 0) (siWindowStart 5 0)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siWindowPlace.watch : Watch siWindowPlace where read := rrcDeeds [siWindowKind]

def siSearchZero := sibHas inSib1 "searchSpaceOtherSystemInformation set to zero"
def siOccasionCases : List (Act × SiCase) :=
  [(applying "PDCCH monitoring occasions of SIB1 for the SI message, with their mapping to SSBs of 38.213", siAll [siSearchZero]),
   (applying "PDCCH monitoring occasions of the search space that searchSpaceOtherSystemInformation indicates, for the SI message", siNone [siSearchZero])]
def siAnyMessage {l : List Act} (x : RrcDeed l) : Bool := x.cause.verb == (meetsInRrc "").verb && x.cause.name == "acquisition of an SI message"
/-- For an SI message the UE takes the PDCCH monitoring occasions of SIB1 when searchSpaceOtherSystemInformation is zero, and those of the search space that it indicates when it is not. -/
abbrev siOccasionsBySearchSpace : Rule (RrcDeed (siOccasionCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siAnyMessage x ∧ siInCases x siOccasionCases
  demands x := x.done = siDue x siOccasionCases
  respected := upon (siSchedules siList1 1 5 10 4 0) (applying "PDCCH monitoring occasions of SIB1 for the SI message, with their mapping to SSBs of 38.213") [siSearchZero]
  broken := upon (siSchedules siList1 1 5 10 4 0) (applying "PDCCH monitoring occasions of SIB1 for the SI message, with their mapping to SSBs of 38.213") [siSearchZero] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siOccasionsBySearchSpace.watch : Watch siOccasionsBySearchSpace where read := rrcDeeds (siOccasionCases.map (·.1))

/-- Deed: the UE takes this PDCCH monitoring occasion of the SI-window, numbered from 1 without those that overlap uplink symbols, as the one of this SSB, numbered from 1 among the transmitted ones by ascending index, of so many. -/
def siMapsOccasion (occasion ssb transmitted : Nat) : Act := (considering "SSB of a PDCCH monitoring occasion in the SI-window").of (pack [occasion, ssb, transmitted])
def siMappingKind := FiveG.NrIdle.kind (siMapsOccasion 0 0 0)
def siMappingRight (a : Act) : Bool := match (unpack a.about : List Nat) with
  | [occasion, ssb, transmitted] => 1 ≤ occasion && (occasion - 1) % transmitted + 1 == ssb
  | _ => false
/-- Where searchSpaceOtherSystemInformation is not zero, the occasions of the SI-window that do not overlap uplink symbols are numbered from one, and those numbered xN+K go with the K-th of the N SSBs transmitted, numbered from one by ascending index. -/
abbrev siOccasionToSsb : Rule (RrcDeed [siMappingKind]) where
  sources := [⟨"38.331", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot siSearchZero ∧ FiveG.NrIdle.kind x.deed = siMappingKind ∧ x.done = true
  demands x := siMappingRight x.deed
  respected := upon (siSchedules siList1 1 5 10 4 0) (siMapsOccasion 6 2 4)
  broken := upon (siSchedules siList1 1 5 10 4 0) (siMapsOccasion 4 1 4)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siOccasionToSsb.watch : Watch siOccasionToSsb where read := rrcDeeds [siMappingKind]

def siWindowOpens := meetsInRrc "start of the SI-window of the SI message to acquire"
def siWindowOver := meetsInRrc "end of the SI-window without the SI message, with a further SI-window for it in the current modification period"
def siReceivesWindow := carriesOut "reception of PDCCH with SI-RNTI in the occasions for the SI message, until the end of the SI-window or the SI message"
def siReceivesNext := carriesOut "reception at the next SI-window of the SI message"
def siAllAsked := fact "with this acquisition, in possession of all SIBs and posSIBs requested in DedicatedSIBRequest"
/-- From the start of the SI-window the UE receives PDCCH with the SI-RNTI in the occasions for the message, until the window ends or the message is received; if it is not received by then, it tries again in the next SI-window of the message in the current modification period. A UE that would disrupt its unicast or multicast reception is not held to it. -/
abbrev siReceivesSiMessage : Rule (RrcDeed [siReceivesWindow, siReceivesNext]) where
  sources := [⟨"38.331", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ siExcused x ∧ ((x.after siWindowOpens ∧ x.deed = siReceivesWindow) ∨ (x.after siWindowOver ∧ x.deed = siReceivesNext))
  demands x := x.done = true
  respected := upon siWindowOver siReceivesNext [inRrc idleState]
  broken := upon siWindowOver siReceivesNext [inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siReceivesSiMessage.watch : Watch siReceivesSiMessage where read := rrcDeeds [siReceivesWindow, siReceivesNext]

def siMessageCases : List (Act × SiCase) := [(stops t350, fun x => x.is siAllAsked && x.runs t350), (actsAs "5.2.2.4", siAlways)]
/-- On acquiring an SI message the UE performs the actions of 5.2.2.4 for it. A running T350 stops when the UE now has all the SIBs and posSIBs that it requested in DedicatedSIBRequest, and goes on while one is missing. -/
abbrev siAfterSiMessage : Rule (RrcDeed (siMessageCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SystemInformation" ∧ siInCases x siMessageCases
  demands x := x.done = siDue x siMessageCases
  respected := siOn siMessageAcquired (stops t350) [siAllAsked, timerRuns t350]
  broken := siOn siMessageAcquired (stops t350) [siAllAsked, timerRuns t350] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siAfterSiMessage.watch : Watch siAfterSiMessage where read := rrcDeeds (siMessageCases.map (·.1))

/-! ## 5.2.2.3.5: on demand in RRC_CONNECTED -/

/-- Cause: the UE in RRC_CONNECTED finds that it lacks a valid version of SIBs or posSIBs that it needs. -/
def siLacksSome := meetsInRrc "lack of a valid version of required SIBs or posSIBs in RRC_CONNECTED"
def siOtherSearch := configuredWith "common search space on the active BWP by searchSpaceOtherSystemInformation"
def siOnDemand := configuredWith "onDemandSIB-Request"
/-- Facts: an SI message of the stored SIB1 contains a SIB, or posSIB, that the UE needs and lacks, with the status broadcasting or notBroadcasting. -/
def siNeedsSibOnAir := fact "lacking a required SIB whose SI message has the status broadcasting"
def siNeedsSibOffAir := fact "lacking a required SIB whose SI message has the status notBroadcasting"
def siNeedsPosOnAir := fact "lacking a requested posSIB whose SI message has the status broadcasting"
def siNeedsPosOffAir := fact "lacking a requested posSIB whose SI message has the status notBroadcasting"
def siNeedsSib : SiCase := siAny [siNeedsSibOnAir, siNeedsSibOffAir]
def siNeedsPos : SiCase := siAny [siNeedsPosOnAir, siNeedsPosOffAir]
/-- The UE can only get them by dedicated signalling: no common search space for other system information, or an L2 U2N Remote UE that lacks a SIB. -/
def siDedicatedOnly : SiCase := fun x => (x.isNot siOtherSearch && (siNeedsSib x || siNeedsPos x)) || (x.is remoteUe && siNeedsSib x)
def siFromAir : SiCase := fun x => !siDedicatedOnly x && x.is siOtherSearch
/-- SIBs, or posSIBs, are to be asked for. -/
def siSibsToAsk : SiCase := fun x => (siDedicatedOnly x && siNeedsSib x) || (siFromAir x && x.is siNeedsSibOffAir)
def siPosToAsk : SiCase := fun x => (siDedicatedOnly x && siNeedsPos x) || (siFromAir x && x.is siNeedsPosOffAir)
def siMayAsk : SiCase := fun x => x.is siOnDemand && !x.runs t350
def siConnectedCases : List (Act × SiCase) :=
  [(submission dedicatedSibRequest, fun x => siMayAsk x && (siSibsToAsk x || siPosToAsk x)), (starts t350, fun x => siMayAsk x && (siSibsToAsk x || siPosToAsk x)),
   (setsValue t350 "onDemandSIB-RequestProhibitTimer", fun x => siMayAsk x && (siSibsToAsk x || siPosToAsk x)),
   (siAcquires "SI messages broadcast with a required SIB", fun x => siFromAir x && x.is siNeedsSibOnAir), (siAcquires "SI messages broadcast with a requested posSIB", fun x => siFromAir x && x.is siNeedsPosOnAir),
   (siAcquires "SI messages requested for a required SIB", fun x => siFromAir x && x.is siNeedsSibOffAir && siMayAsk x), (siAcquires "SI messages requested for a requested posSIB", fun x => siFromAir x && x.is siNeedsPosOffAir && siMayAsk x),
   (considering "the si-BroadcastStatus of the stored SIB1" "the latest one", fun x => siFromAir x && (siNeedsSib x || siNeedsPos x) && x.isNot siSib1Scheduled && x.is siOdConfigStored && x.is supportsOdSib1)]

/-- A UE in RRC_CONNECTED that lacks a valid version of SIBs or posSIBs it needs asks for them with DedicatedSIBRequest, and starts T350 with onDemandSIB-RequestProhibitTimer, only when onDemandSIB-Request is configured and T350 does not run. Without common search space for other system information, or as an L2 U2N Remote UE that lacks a SIB, it asks for all of them, whatever their status. With it, the UE acquires the SI messages whose status is broadcasting, and asks for those whose status is notBroadcasting, then acquires them; when SIB1 is not scheduled and a valid od-SIB1-Config is stored, a UE supporting OD-SIB1 takes the si-BroadcastStatus of its stored SIB1 as the latest. -/
abbrev siOnDemandInConnected : Rule (RrcDeed (siConnectedCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siLacksSome ∧ x.inState connectedState ∧ ¬ siExcused x ∧ siInCases x siConnectedCases
  demands x := x.done = siDue x siConnectedCases
  respected := upon siLacksSome (submitsNamed dedicatedSibRequest) [inConnected, siNeedsSibOffAir, siOnDemand]
  broken := upon siLacksSome (submitsNamed dedicatedSibRequest) [inConnected, siNeedsSibOffAir, siOnDemand] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siOnDemandInConnected.watch : Watch siOnDemandInConnected where read := rrcDeeds (siConnectedCases.map (·.1))

/-! ## 5.2.2.3.6: the DedicatedSIBRequest -/

def siPosControl := configuredWith "onDemandPosSIB-RequestCtrlParam"
def siPosPeriodic := givenByUpper "need of periodic delivery of the posSIBs"
def siPosPeriodicOver := givenByUpper "end of the need of the periodic delivery requested before"
def siPeriodicAsked : SiCase := fun x => siPosToAsk x && x.is siPosControl && (x.is siPosPeriodic || x.is siPosPeriodicOver)
/-- The fields of DedicatedSIBRequest, each with when it is there. -/
def siRequestFields : List (String × SiCase) :=
  [("requestedSIB-List", siSibsToAsk), ("requestedPeriodicAD-PosSIB-List-r19", siPeriodicAsked), ("deliveryStatusReq", siPeriodicAsked), ("requestedPosSIB-List-r16", fun x => siPosToAsk x && !siPeriodicAsked x)]

/-- DedicatedSIBRequest has requestedSIB-List when it asks for SIBs. The posSIBs that it asks for go in requestedPeriodicAD-PosSIB-List-r19, with deliveryStatusReq, when onDemandPosSIB-RequestCtrlParam is configured and upper layers need their periodic delivery or no longer need the one requested before; in requestedPosSIB-List-r16 otherwise. A list is absent when the message asks for nothing that belongs in it. -/
abbrev siDedicatedRequestContent : Rule (RrcDeed [submission dedicatedSibRequest]) where
  sources := [⟨"38.331", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siLacksSome ∧ x.submits dedicatedSibRequest ∧ x.done = true
  demands x := siRequestFields.all fun (f, c) => x.sent.has f == c (x.retag [])
  respected := upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }) [inConnected, siNeedsSibOffAir, siOnDemand]
  broken := upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedPosSIB-List-r16", "posSibType1-1")] }) [inConnected, siNeedsPosOffAir, siOnDemand, siPosControl, siPosPeriodic]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDedicatedRequestContent.watch : Watch siDedicatedRequestContent where read := rrcDeeds [submission dedicatedSibRequest]

/-! ## 5.2.2.5: essential system information missing -/

/-- A UE unable to acquire the MIB or SIB1 considers the cell barred and re-selects another cell on the same frequency, as 38.304 says, when it is in RRC_IDLE, in RRC_INACTIVE, or in RRC_CONNECTED while T311 runs; in RRC_CONNECTED without T311 it does not. -/
abbrev siBarsWithoutEssential : Rule (RrcDeed [siCellBarred, siReselectsSameFrequency]) where
  sources := [⟨"38.331", "5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after siMibFails ∨ x.after siSib1Fails) ∧ x.deed ∈ [siCellBarred, siReselectsSameFrequency]
  demands x := x.done = siWithoutServing x
  respected := upon siMibFails siCellBarred [inRrc idleState]
  broken := upon siMibFails siCellBarred [inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siBarsWithoutEssential.watch : Watch siBarsWithoutEssential where read := rrcDeeds [siCellBarred, siReselectsSameFrequency]

/-! ## 5.2.2.6: T430 -/

def siUplinkLost := tellsLower "loss of UL synchronisation"
def siUplinkBack := tellsLower "UL synchronisation obtained"
def siUplinkWasLost := fact "since the expiry of T430, without UL synchronisation"
def siT430Cases : List (Act × SiCase) := [(siUplinkLost, siAll [inConnected]), (siAcquires "SIB19", siAll [inConnected])]
/-- When T430 of the serving cell expires in RRC_CONNECTED, the UE tells lower layers that UL synchronisation is lost and acquires SIB19. -/
abbrev siLosesUplink : Rule (RrcDeed (siT430Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t430) ∧ siDue x siT430Cases
  demands x := x.done = true
  respected := upon (expires t430) siUplinkLost [inConnected]
  broken := upon (expires t430) siUplinkLost [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siLosesUplink.watch : Watch siLosesUplink where read := rrcDeeds (siT430Cases.map (·.1))

/-- Cause: UL synchronisation is obtained again. The UE chooses the moment, at the subframe of epochTime or before it, once it has SIB19. -/
def siUplinkObtained := meetsInRrc "UL synchronisation obtained"
def siSib19Since := fact "having acquired SIB19 since the expiry of T430"
/-- After that, the UE tells lower layers that UL synchronisation is obtained at the moment when it obtains it, which comes after the acquisition of SIB19; it does not say so before. -/
abbrev siRegainsUplink : Rule (RrcDeed [siUplinkBack]) where
  sources := [⟨"38.331", "5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState connectedState ∧ x.is siUplinkWasLost ∧ x.deed = siUplinkBack
  demands x := x.done = (x.after siUplinkObtained && x.is siSib19Since)
  respected := siOn siUplinkObtained siUplinkBack [inConnected, siUplinkWasLost, siSib19Since]
  broken := siOn (siAcquired "SIB2") siUplinkBack [inConnected, siUplinkWasLost]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRegainsUplink.watch : Watch siRegainsUplink where read := rrcDeeds [siUplinkBack]

end FiveG.NrRrc
