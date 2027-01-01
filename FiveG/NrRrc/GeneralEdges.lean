import FiveG.NrRrc.GeneralSubjects

/-! Further rules of the general clauses of 38.331 (4.2.1, 4.2.2, 5.1.2, 5.1.3, 5.3.1.1, 5.3.1.2), beside those of `General.lean`: what a UE leaves undone in a state, the order in which it works, AS security at a resumption, the use of COUNT and of the algorithms.

## How to write it

* `generalHoldsStates l` says in which RRC states of NR a UE is at one time.
* `generalBeginsMessage m` is the start of the processing of a received message. The fact `generalEarlierMessage` holds while the processing of a message received before it is not complete, begun or not.
* `generalStep c n` is the step of rank `n` of clause `c`, counted in the order in which the description leads the UE through it: a step that is repeated for each entry of a list has a rank for each time.
* `generalExecutes c` is the execution of a subclause of clause 5 by a UE; what calls for it is a fact.
* `generalUsesCount u` is the protection of a PDU with the COUNT of `u`; the fact `generalCountUsed u` says that the same was done before. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact story)
open FiveG.Gtpu (Packs pack unpack join partsOf part)

/-! ## The RRC states (4.2.1) -/

/-- What the UE does not monitor: an L2 U2N Remote UE monitors no paging channel for CN paging with 5G-S-TMSI in RRC_IDLE and RRC_INACTIVE, nor for RAN paging with fullI-RNTI in RRC_INACTIVE;
in RRC_INACTIVE, a UE looks on the control channels of the shared data channel for data scheduled for it only while T319a runs. The wait for the answers of a random access procedure is an act of MAC, and group scheduling of MBS is no data scheduled for this UE: neither is written as this deed. -/
abbrev generalLeavesUnmonitored : Rule (RrcDeed [generalCnPaging, generalRanPaging, generalDataMonitoring]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.deed = generalCnPaging ∧ x.is remoteUe ∧ (x.inState idleState ∨ x.inState inactiveState)) ∨ (x.deed = generalRanPaging ∧ x.is remoteUe ∧ x.inState inactiveState) ∨
    (x.deed = generalDataMonitoring ∧ x.inState inactiveState ∧ ¬ x.runs t319a)
  demands x := x.done = false
  respected := upon (meetsInRrc "a paging occasion") generalCnPaging [FiveG.NrIdle.inRrc idleState, remoteUe] (done := false)
  broken := upon (meetsInRrc "a monitoring occasion") generalDataMonitoring [FiveG.NrIdle.inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalLeavesUnmonitored.watch : Watch generalLeavesUnmonitored where read := rrcDeeds [generalCnPaging, generalRanPaging, generalDataMonitoring]

def generalRnaUpdate := carriesOut "RAN-based notification area update"
def generalOutsideRna := meetsInRrc "move to a cell outside the configured RAN-based notification area"

/-- In RRC_INACTIVE, the UE updates its RAN-based notification area periodically, each time T380 expires, and when it has moved out of the configured area. -/
abbrev generalUpdatesRna : Rule (RrcDeed [generalRnaUpdate]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ (x.after (FiveG.Nas.expires t380) ∨ x.after generalOutsideRna)
  demands x := x.done = true
  respected := upon generalOutsideRna generalRnaUpdate [FiveG.NrIdle.inRrc inactiveState]
  broken := upon (FiveG.Nas.expires t380) generalRnaUpdate [FiveG.NrIdle.inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalUpdatesRna.watch : Watch generalUpdatesRna where read := rrcDeeds [generalRnaUpdate]

/-- Deed: at this moment the UE is in these RRC states of NR. -/
def generalHoldsStates (states : List String) : Act := { verb := "is in the RRC states of NR", about := pack ({ fields := states.map fun s => (s, present) } : RrcMessage) }
def generalStatesHeld {l : List Act} (x : RrcDeed l) : List String := ((unpack x.deed.about : RrcMessage).fields.map (·.1))

/-- A UE is in one RRC state of NR at a time: RRC_IDLE, RRC_INACTIVE or RRC_CONNECTED, never none and never two. -/
abbrev generalOneState : Rule (RrcDeed [{ verb := (generalHoldsStates []).verb }]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := generalStatesHeld x ∈ [[idleState], [inactiveState], [connectedState]]
  respected := upon (meetsInRrc "a look at the UE") (generalHoldsStates [inactiveState])
  broken := upon (meetsInRrc "a look at the UE") (generalHoldsStates [inactiveState, connectedState])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalOneState.watch : Watch generalOneState where read := rrcDeeds [{ verb := (generalHoldsStates []).verb }]

/-! ## SRB2 (4.2.2) -/

/-- The network adds SRB2, in RRCReconfiguration or RRCResume, only after the AS security activation. It need not wait for the answer of the UE: a SecurityModeCommand that it has sent before, as its last message or since the cause, is enough (5.3.1.1). -/
abbrev generalSrb2OnlyAfterSecurity : Rule (RrcDeed [submission rrcReconfiguration, submission rrcResume]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.sent.says generalSrbAdd "2"
  demands x := x.is asSecurityOn ∨ x.answers [securityModeCommand] ∨ generalCommandSentEarlier x = true
  respected := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] }) [asSecurityOn]
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb2OnlyAfterSecurity.watch : Watch generalSrb2OnlyAfterSecurity where read := rrcDeeds [submission rrcReconfiguration, submission rrcResume]

/-- SRB2 and a DRB come with the NAS message that accepts the PDU session. -/
def generalDownlinkPiggyback_with_generalSrb2OnlyAfterSecurity : Agree generalDownlinkPiggyback generalSrb2OnlyAfterSecurity :=
  ⟨upon (meetsInRrc "a PDU session to set up") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1"), (generalNasList, present), (generalBearerConfig, present)] }) [asSecurityOn], by decide +kernel⟩

/-! ## The order of the work (5.1.2) -/

def generalBeginsMessage (message : String) : Act := { verb := "begins to process the received message", about := FiveG.Nas.letters message }
def generalEarlierMessage := fact "with a message received earlier whose processing is not complete"

/-- The UE processes the messages in the order in which RRC received them, one after the other: it begins one only when the processing of every message received before it is complete. -/
abbrev generalMessagesInOrder : Rule (RrcDeed [{ verb := (generalBeginsMessage "").verb }]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.isNot generalEarlierMessage
  respected := upon (meetsInRrc "the end of the work on a message") (generalBeginsMessage rrcReconfiguration)
  broken := upon (meetsInRrc "a second message waiting") (generalBeginsMessage rrcReconfiguration) [generalEarlierMessage]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMessagesInOrder.watch : Watch generalMessagesInOrder where read := rrcDeeds [{ verb := (generalBeginsMessage "").verb }]

def generalStep (clause : String) (rank : Nat) : Act := { verb := "executes the step of a clause", about := pack ({ name := clause, numbers := [("rank", rank)] } : RrcMessage) }
def generalStepOf (a : Act) : String × Nat := let m : RrcMessage := unpack a.about; (m.name, (m.number "rank").getD 0)
/-- The steps of the same clause executed since the cause. -/
def generalStepsBefore {l : List Act} (x : RrcDeed l) : List Nat :=
  (x.earlier.filter fun a => a.verb == (generalStep "" 0).verb && (generalStepOf a).1 == (generalStepOf x.deed).1).map fun a => (generalStepOf a).2

/-- Within a clause, the UE executes the steps in the order of the description: no step comes after one of a higher rank. -/
abbrev generalStepsInOrder : Rule (RrcDeed [{ verb := (generalStep "" 0).verb }]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := ∀ n ∈ generalStepsBefore x, n < (generalStepOf x.deed).2
  respected := { (upon (meetsInRrc "a call of the clause") (generalStep "5.3.5.3" 3) : RrcDeed [{ verb := (generalStep "" 0).verb }]) with earlier := [generalStep "5.3.5.3" 1, generalStep "5.3.5.5" 4] }
  broken := { (upon (meetsInRrc "a call of the clause") (generalStep "5.3.5.3" 3) : RrcDeed [{ verb := (generalStep "" 0).verb }]) with earlier := [generalStep "5.3.5.3" 4] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalStepsInOrder.watch : Watch generalStepsInOrder where read := rrcDeeds [{ verb := (generalStep "" 0).verb }]

/-! ## A UE in (NG)EN-DC (5.1.3) -/

def generalExecutes (clause : String) : Act := { verb := "executes the subclause of clause 5", about := FiveG.Nas.letters clause }
/-- Facts, said before the cause: what calls for the subclause. A subclause under execution, here or in 36.331, refers to it; it applies to a message received on SRB3, which is established; it applies to fields, IEs, UE variables or timers of 38.331 that the UE is configured with. -/
def generalReferred := fact "executing a subclause that refers to this one"
def generalOnSrb3 := fact "with a message received on SRB3 to which the subclause applies"
def generalForConfigured := fact "configured with fields, IEs, UE variables or timers to which the subclause applies"

/-- A UE in EN-DC or NGEN-DC executes a subclause of clause 5 of 38.331 only for one of three reasons: a subclause under execution refers to it, it applies to a message received on SRB3, or it applies to something of 38.331 that the UE is configured with. -/
abbrev generalEnDcExecutesOnCall : Rule (RrcDeed [{ verb := (generalExecutes "").verb }]) where
  sources := [⟨"38.331", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (generalModeHolds x.known "EN-DC" ∨ generalModeHolds x.known "NGEN-DC")
  demands x := x.is generalReferred ∨ x.is generalOnSrb3 ∨ x.is generalForConfigured
  respected := upon (meetsInRrc "a message on SRB3") (generalExecutes "5.3.5.3") [generalNrScgOfLte, generalToEpc, generalOnSrb3]
  broken := upon (meetsInRrc "a paging occasion") (generalExecutes "5.3.2.3") [generalNrScgOfLte, generalToEpc]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalEnDcExecutesOnCall.watch : Watch generalEnDcExecutesOnCall where read := rrcDeeds [{ verb := (generalExecutes "").verb }]

/-! ## AS security at a resumption (5.3.1.1, 5.3.1.2) -/

def generalSdtResume := meetsInRrc "start of the resume procedure for SDT"
def generalSrb2ForSdt := configuredWith "SRB2 for SDT"
def generalDrbsForSdt := configuredWith "DRBs for SDT"
def generalDrbsForSdtSecured := configuredWith "security for DRBs for SDT"
def generalReactivates (bearers : String) : Act := asksLower ("re-activate ciphering and integrity protection for " ++ bearers)

/-- What the UE does when it starts the resume procedure for SDT, with the facts that each deed needs: AS security active again for SRB1, for SRB2 if it is configured for SDT, and for the DRBs configured for SDT that have security;
the PDCP entities of the same bearers re-established and resumed, whether a DRB has security or not. -/
def generalSdtTable : List (Act × List Act) :=
  [(generalReactivates "SRB1", []), (generalReactivates "SRB2", [generalSrb2ForSdt]), (generalReactivates "the DRBs for SDT", [generalDrbsForSdt, generalDrbsForSdtSecured]),
   (reestablishing "PDCP of SRB1", []), (resuming "PDCP of SRB1", []), (reestablishing "PDCP of SRB2", [generalSrb2ForSdt]), (resuming "PDCP of SRB2", [generalSrb2ForSdt]),
   (reestablishing "PDCP of the DRBs for SDT", [generalDrbsForSdt]), (resuming "PDCP of the DRBs for SDT", [generalDrbsForSdt])]
def generalSdtDeeds : List Act := generalSdtTable.map (·.1)

/-- When it starts the resume procedure for SDT, in RRC_INACTIVE, the UE does each deed of `generalSdtTable` whose facts hold. -/
abbrev generalSdtReactivates : Rule (RrcDeed generalSdtDeeds) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after generalSdtResume ∧ (generalSdtTable.any fun (d, needs) => x.deed == d && needs.all x.is) = true
  demands x := x.done = true
  respected := upon generalSdtResume (generalReactivates "SRB1")
  broken := upon generalSdtResume (resuming "PDCP of SRB2") [generalSrb2ForSdt] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSdtReactivates.watch : Watch generalSdtReactivates where read := rrcDeeds generalSdtDeeds

def generalResumption := meetsInRrc "resumption of the suspended RRC connection"
def generalAsKeys : List Act := [kgnb, kRrcInt, kRrcEnc, kUpInt, kUpEnc].map derives

/-- The AS keys also change when the connection is resumed: the UE derives a new KgNB, and from it new keys for the integrity protection and the ciphering of RRC signalling and of user data. -/
abbrev generalKeysChangeOnResume : Rule (RrcDeed generalAsKeys) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after generalResumption
  demands x := x.done = true
  respected := upon generalResumption (derives kgnb)
  broken := upon generalResumption (derives kUpEnc) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalKeysChangeOnResume.watch : Watch generalKeysChangeOnResume where read := rrcDeeds generalAsKeys

/-! ## COUNT and algorithms (5.3.1.2) -/

/-- What makes one use of a COUNT. `key`: the security key; `bearer`: the identity of the radio bearer; `downlink`: the direction.
From: 38.331 5.3.1.2
Also: COUNT -/
structure CountUse where
  key : String := ""
  bearer : String := ""
  downlink : Bool := false
  count : Nat := 0
deriving DecidableEq
instance : Packs CountUse where
  pack u := join [pack u.key, pack u.bearer, pack u.downlink, pack u.count]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

def generalUsesCount (u : CountUse) : Act := { verb := "protects another PDU with the COUNT", about := pack u }
def generalCountUsed (u : CountUse) : Act := { verb := "has protected a PDU with the COUNT", about := pack u }

/-- No COUNT serves twice with the same key: the network sees to it that no PDU is protected with a key, a radio bearer identity, a direction and a COUNT that have all served together before. Two bearers, or the two directions of one, may have the same COUNT. -/
abbrev generalCountUsedOnce : Rule (RrcDeed [{ verb := (generalUsesCount {}).verb }]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := x.isNot (generalCountUsed (unpack x.deed.about))
  respected := upon (meetsInRrc "data to send") (generalUsesCount ⟨kUpEnc, "DRB 1", true, 7⟩) [generalCountUsed ⟨kUpEnc, "DRB 2", true, 7⟩]
  broken := upon (meetsInRrc "data to send on a new bearer") (generalUsesCount ⟨kUpEnc, "DRB 1", true, 0⟩) [generalCountUsed ⟨kUpEnc, "DRB 1", true, 0⟩]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalCountUsedOnce.watch : Watch generalCountUsedOnce where read := rrcDeeds [{ verb := (generalUsesCount {}).verb }]

/-- The protection of one radio bearer. `keyToUse`: the master key or the secondary key; `integrity`, `ciphering`: the algorithms, `none` for a DRB without that protection.
From: 38.331 5.3.1.2
Also: keyToUse, integrityProtAlgorithm, cipheringAlgorithm -/
structure BearerAlgorithms where
  bearer : String := ""
  keyToUse : String := "master"
  integrity : Option String := none
  ciphering : Option String := none
deriving DecidableEq
instance : Packs BearerAlgorithms where
  pack b := join [pack b.bearer, pack b.keyToUse, pack b.integrity, pack b.ciphering]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

def generalProtectsBearers (l : List BearerAlgorithms) : Act := { verb := "protects its radio bearers with the algorithms", about := pack l }
/-- Two algorithms agree, or one of the bearers has none. -/
def generalSameOrNone (a b : Option String) : Bool := a.isNone || b.isNone || a == b

/-- All the bearers with the same keyToUse have one integrity protection algorithm and one ciphering algorithm: SRB1 to SRB6 and the DRBs, except a DRB without that protection. -/
abbrev generalCommonAlgorithms : Rule (RrcDeed [{ verb := (generalProtectsBearers []).verb }]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true
  demands x := ∀ a ∈ (unpack x.deed.about : List BearerAlgorithms), ∀ b ∈ (unpack x.deed.about : List BearerAlgorithms),
    a.keyToUse = b.keyToUse → generalSameOrNone a.integrity b.integrity = true ∧ generalSameOrNone a.ciphering b.ciphering = true
  respected := upon (meetsInRrc "a configuration") (generalProtectsBearers [⟨"SRB1", "master", some "nia2", some "nea2"⟩, ⟨"DRB 1", "master", none, some "nea2"⟩, ⟨"DRB 2", "secondary", some "nia1", some "nea1"⟩])
  broken := upon (meetsInRrc "a configuration") (generalProtectsBearers [⟨"SRB1", "master", some "nia2", some "nea2"⟩, ⟨"SRB2", "master", some "nia2", some "nea1"⟩])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalCommonAlgorithms.watch : Watch generalCommonAlgorithms where read := rrcDeeds [{ verb := (generalProtectsBearers []).verb }]

/-! ## Scenarios -/

/-- A Remote UE in RRC_IDLE; a UE in RRC_INACTIVE that updates its area, resumes for SDT, then resumes the connection; a UE in EN-DC with two messages to process. -/
def generalEdgesScenario : List Event :=
  story 1 "Remote" (aUe ++ knowing [FiveG.NrIdle.inRrc idleState, remoteUe] ++ uponCause (meetsInRrc "a paging occasion") [generalHoldsStates [idleState]] [generalCnPaging, generalRanPaging] ++ settling) ++
  story 101 "UE" (aUe ++ knowing [FiveG.NrIdle.inRrc inactiveState, generalSrb2ForSdt] ++
    uponCause (FiveG.Nas.expires t380) [generalRnaUpdate] [generalDataMonitoring] ++
    uponCause generalSdtResume [generalReactivates "SRB1", generalReactivates "SRB2", reestablishing "PDCP of SRB1", resuming "PDCP of SRB1", reestablishing "PDCP of SRB2", resuming "PDCP of SRB2"] ++
    uponCause generalResumption generalAsKeys ++
    uponCause (meetsInRrc "a configuration") [generalProtectsBearers [⟨"SRB1", "master", some "nia2", some "nea2"⟩, ⟨"DRB 1", "master", none, some "nea2"⟩]] ++ settling) ++
  story 201 "EnDc" (aUe ++ knowing [generalNrScgOfLte, generalToEpc, generalOnSrb3] ++
    uponCause (meetsInRrc "a message on SRB3") [generalBeginsMessage rrcReconfiguration, generalExecutes "5.3.5.3", generalStep "5.3.5.3" 1, generalStep "5.3.5.3" 2] ++ settling)

def generalEdgesSubject : Subject where
  title := "What a UE leaves undone in a state, the order of its work, and its security when it resumes"
  members := [⟨generalLeavesUnmonitored.watch⟩, ⟨generalUpdatesRna.watch⟩, ⟨generalOneState.watch⟩, ⟨generalMessagesInOrder.watch⟩, ⟨generalStepsInOrder.watch⟩, ⟨generalEnDcExecutesOnCall.watch⟩,
    ⟨generalSdtReactivates.watch⟩, ⟨generalKeysChangeOnResume.watch⟩, ⟨generalCommonAlgorithms.watch⟩]
  scenario := generalEdgesScenario
  together := Or.inr (by decide +kernel)

/-- The network activates security, adds SRB2 with a DRB, and protects its first two PDUs. -/
def generalCountScenario : List Event :=
  story 1 "NW" (aNetwork ++ uponCause (receivesRrc { name := rrcSetupComplete }) [submitsRrc { name := securityModeCommand }, submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] }] ++
    knowing [asSecurityOn] ++ uponCause (meetsInRrc "data to send") [generalUsesCount ⟨kUpEnc, "DRB 1", true, 0⟩] ++
    knowing [generalCountUsed ⟨kUpEnc, "DRB 1", true, 0⟩] ++ uponCause (meetsInRrc "data to send") [generalUsesCount ⟨kUpEnc, "DRB 1", true, 1⟩] ++ settling)

def generalCountSubject : Subject where
  title := "SRB2 after the activation of AS security, and a COUNT for each PDU"
  members := [⟨generalSrb2OnlyAfterSecurity.watch⟩, ⟨generalCountUsedOnce.watch⟩]
  scenario := generalCountScenario
  together := Or.inr (by decide +kernel)

-- the first bearers after the activation, with the algorithms of the command repeated
example : generalAlgorithmsWithSync.watch.judge (story 1 "NW" (aNetwork ++ knowing [generalSameAlgorithms] ++ uponCause (meetsInRrc "need of new bearers") [submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present)] }] ++ settling)) = [] := by decide +kernel
-- RRCReestablishment, integrity protected only
example : generalProtectedOnceActive.watch.judge (story 1 "NW" (aNetwork ++ knowing [asSecurityOn] ++ uponCause (receivesRrc { name := rrcReestablishmentRequest }) [generalProtects { name := rrcReestablishment } generalIntegrityOnly] ++ settling)) = [] := by decide +kernel

end FiveG.NrRrc
