import FiveG.NrRrc.Reading

/-! The RRC connection release (38.331 5.3.8): what the network may do with it, and what the UE does on RRCRelease before the branch of suspendConfig.

## How the delay is written

The UE does nothing of 5.3.8.3 when RRCRelease arrives. Its actions come under a later cause: `meetsInRrc releaseDelayOver`, written when 60 ms have passed since the reception, or `toldByLower releaseAcknowledged`, written when lower layers say earlier that the receipt was acknowledged.
Under such a cause the RRCRelease is the last message received before it (`x.pending`), and `x.since` is the time of its reception. A rule checks the timing with the time of each deed: not before 60 ms under the first cause, not after 60 ms under the second.
The actions upon going to RRC_IDLE that 5.3.8.3 calls (`goesToIdle`) follow in the same turn; their rules are in `FiveG/NrRrc/Idle.lean`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-! ## When the actions of RRCRelease are due -/

/-- The cause is the end of the delay of an RRCRelease, or the acknowledgement of its receipt: the actions of 5.3.8.3 are due now. -/
def releaseNow {l : List Act} (x : RrcDeed l) : Bool :=
  (x.after (meetsInRrc releaseDelayOver) || x.after (toldByLower releaseAcknowledged)) && x.pending.name == rrcRelease
/-- The same, with AS security activated: the UE goes on with the message. -/
def releaseSecured {l : List Act} (x : RrcDeed l) : Bool := releaseNow x && x.is asSecurityOn
/-- The same, with suspendConfig in the message: the branch of the suspension. -/
def releaseSuspending {l : List Act} (x : RrcDeed l) : Bool := releaseSecured x && x.pending.has suspendConfig
/-- The deed follows, in its turn, the call of the actions upon going to RRC_IDLE. -/
def idleTurn {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => a.verb == (actsAs "").verb && a.name == "5.3.11"
/-- Causes that end in RRC_IDLE without the UE entering it or selecting a cell by 5.3.11: an inter-RAT cell reselection from RRC_INACTIVE or RRC_IDLE, an inter-RAT cell selected while T311 ran, an E-UTRA cell selected for EPS fallback for IMS voice (5.4.3.5). -/
def idleInterRatReselection := meetsInRrc "inter-RAT cell reselection"
def idleInterRatWhileT311 := meetsInRrc "selection of an inter-RAT cell while T311 runs"
def idleEpsFallbackCell := meetsInRrc "selection of an E-UTRA cell for EPS fallback for IMS voice"
def idleExcepted {l : List Act} (x : RrcDeed l) : Bool :=
  (x.after idleInterRatReselection && (x.inState inactiveState || x.inState idleState)) || x.after idleInterRatWhileT311 || x.after idleEpsFallbackCell

/-- The turn of a suspension, before any call of 5.3.11. -/
def releaseSuspendTurn {l : List Act} (x : RrcDeed l) : Bool := releaseSuspending x && !idleTurn x
/-- The cases that 5.3.8.3 with suspendConfig and 5.3.11 share. -/
def releaseOrIdle {l : List Act} (x : RrcDeed l) : Bool := releaseSuspendTurn x || idleTurn x
/-- Going to RRC_IDLE was triggered by an RRCRelease: its actions are due now, or, for a slice that reads them at once, it has just come. -/
def idleByRelease {l : List Act} (x : RrcDeed l) : Bool := releaseNow x || x.got rrcRelease
/-- That RRCRelease. -/
def idleReleaseMsg {l : List Act} (x : RrcDeed l) : RrcMessage := if x.got rrcRelease then x.message else x.pending

/-- Two rules on different deeds never meet. -/
theorem releaseDeedsDiffer {l : List Act} (x : RrcDeed l) {a b : Act} (h : x.deed = a) (k : x.deed = b) (n : a ≠ b) : False := n (h.symm.trans k)

theorem releaseNowVerb {l : List Act} (x : RrcDeed l) (h : releaseNow x = true) : x.cause.verb = "meets in RRC" ∨ x.cause.verb = "is told by lower layers" := by
  simp only [releaseNow, RrcDeed.after, meetsInRrc, toldByLower, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨h | h, _⟩
  · exact Or.inl h.1.1
  · exact Or.inr h.1.1

/-- The actions of RRCRelease are not due under the reception of a message. -/
theorem releaseNotGot {l : List Act} (x : RrcDeed l) (n : String) (h : releaseNow x = true) (k : x.got n = true) : False := by
  have e := releaseNowVerb x h
  simp only [RrcDeed.got, receivesRrc, Bool.and_eq_true, beq_iff_eq] at k
  rcases e with e | e <;> rw [e] at k <;> exact absurd k.1 (by decide)

/-- Nor under the expiry of a timer. -/
theorem releaseNotExpiry {l : List Act} (x : RrcDeed l) (t : String) (h : releaseNow x = true) (k : x.after (expires t) = true) : False := by
  have e := releaseNowVerb x h
  simp only [RrcDeed.after, expires, Bool.and_eq_true, beq_iff_eq] at k
  rcases e with e | e <;> rw [e] at k <;> exact absurd k.1.1 (by decide)

/-- To write a situation shortly: this deed, 60 ms after this RRCRelease was received. -/
def releaseAt {l : List Act} (m : RrcMessage) (deed : Act) (known : List Act := []) (done : Bool := true) (cause : Act := meetsInRrc releaseDelayOver) (time : Nat := 60000) : RrcDeed l :=
  { deed := deed, done := done, cause := cause, pending := m, known := known, time := time, sent := sentBy deed }
def releaseMsg (fields : List (String × String) := []) : RrcMessage := { name := rrcRelease, fields := fields }

/-! ## The network -/

/-- The network suspends the connection of a UE in RRC_CONNECTED only once SRB2 and at least one DRB or multicast MRB are set up; for an IAB-MT or an NCR-MT, SRB2 is enough. The facts are those of the network about the UE. -/
abbrev releaseSuspendNeedsBearers : Rule (RrcDeed [submission rrcRelease]) where
  sources := [⟨"38.331", "5.3.8.1"⟩, ⟨"38.331", "5.3.8.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcRelease ∧ x.done = true ∧ x.sent.has suspendConfig ∧ x.is inConnected
  demands x := x.is srb2Up ∧ (x.is drbUp ∨ x.is iabMt ∨ x.is ncrMt)
  respected := upon noAct (submitsRrc (releaseMsg [(suspendConfig, present)])) [inConnected, srb2Up, drbUp]
  broken := upon noAct (submitsRrc (releaseMsg [(suspendConfig, present)])) [inConnected, srb2Up]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSuspendNeedsBearers.watch : Watch releaseSuspendNeedsBearers where read := rrcDeeds [submission rrcRelease]

/-- The network may use RRCRelease to redirect the UE to another frequency. -/
abbrev releaseMayRedirect : Rule (RrcDeed [submission rrcRelease]) where
  sources := [⟨"38.331", "5.3.8.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcRelease ∧ x.sent.has redirectedCarrierInfo
  demands x := x.done = true
  respected := upon noAct (submitsRrc (releaseMsg [(redirectedCarrierInfo, "nr")])) [inConnected]
  broken := upon noAct (submitsRrc (releaseMsg [(redirectedCarrierInfo, "nr")])) [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayRedirect.watch : Watch releaseMayRedirect where read := rrcDeeds [submission rrcRelease]

/-! ## The delay -/

/-- Deeds of 5.3.8.3 by which the timing of its actions is judged: the first timers stopped, the call of 5.3.11 with cause 'other', the entry in RRC_INACTIVE, the application of suspendConfig. -/
def releaseTimedDeeds : List Act :=
  [stops t380, stops t320, stops t316, stops t350, stops t346g, stops t348, goesToIdle causeOther, entersRrc inactiveState, applying "received suspendConfig, except nextHopChainingCount"]

/-- The time of a deed fits the cause: no earlier than 60 ms after the reception when the delay ends, no later than 60 ms when the acknowledgement of lower layers comes first. -/
def releaseTimely {l : List Act} (x : RrcDeed l) : Bool :=
  if x.after (toldByLower releaseAcknowledged) then decide (x.time ≤ x.since + 60000) else decide (x.since + 60000 ≤ x.time)

/-- The UE does none of the actions of 5.3.8.3 when RRCRelease arrives: they wait for the end of the delay. -/
abbrev releaseWaits : Rule (RrcDeed releaseTimedDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcRelease ∧ x.deed ∈ releaseTimedDeeds
  demands x := x.done = false
  respected := gets (releaseMsg []) (stops t380) [timerRuns t380] (done := false)
  broken := gets (releaseMsg []) (stops t380) [timerRuns t380]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseWaits.watch : Watch releaseWaits where read := rrcDeeds releaseTimedDeeds

/-- The actions of RRCRelease start 60 ms after its reception, or earlier when lower layers indicate that its receipt was acknowledged, whichever comes first. -/
abbrev releaseInTime : Rule (RrcDeed releaseTimedDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseNow x = true ∧ x.done = true ∧ x.deed ∈ releaseTimedDeeds
  demands x := releaseTimely x = true
  respected := releaseAt (releaseMsg []) (stops t380) [timerRuns t380]
  broken := releaseAt (releaseMsg []) (stops t380) [timerRuns t380] (time := 30000)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseInTime.watch : Watch releaseInTime where read := rrcDeeds releaseTimedDeeds

/-- Starting the actions when lower layers indicate that the receipt was acknowledged is an option of the UE. -/
abbrev releaseMayActOnAck : Rule (RrcDeed releaseTimedDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := releaseNow x = true ∧ x.after (toldByLower releaseAcknowledged) ∧ x.deed ∈ releaseTimedDeeds
  demands x := x.done = true
  respected := releaseAt (releaseMsg []) (stops t380) [timerRuns t380] (cause := toldByLower releaseAcknowledged) (time := 10000)
  broken := releaseAt (releaseMsg []) (stops t380) [timerRuns t380] (done := false) (cause := toldByLower releaseAcknowledged) (time := 10000)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayActOnAck.watch : Watch releaseMayActOnAck where read := rrcDeeds releaseTimedDeeds

/-! ## First actions, with or without AS security -/

def releaseStoppedTimers : List Act := [stops t380, stops t320, stops t316, stops t350, stops t346g, stops t348]

/-- When the actions are due, the UE stops T380, T320, T316, T350, T346g and T348, those of them that run. -/
abbrev releaseStopsTimers : Rule (RrcDeed releaseStoppedTimers) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseNow x = true ∧ x.deed ∈ releaseStoppedTimers ∧ x.runs x.deed.name
  demands x := x.done = true
  respected := releaseAt (releaseMsg []) (stops t350) [timerRuns t350]
  broken := releaseAt (releaseMsg []) (stops t350) [timerRuns t350] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseStopsTimers.watch : Watch releaseStopsTimers where read := rrcDeeds releaseStoppedTimers

def releaseFastRecoveryReport := supporting "RLF-Report for the fast MCG recovery procedure"
def releaseSetsElapsedT316 := setsValue "elapsedTimeT316 of VarRLF-Report" "time elapsed on T316"
def releaseSetsPsCellId := setsValue "pSCellId of VarRLF-Report" "global cell identity of the PSCell, else its physical cell identity and carrier frequency"
def releaseClearsRlfReport := discarding "information of VarRLF-Report"
def releaseT316Deeds : List Act := [releaseSetsElapsedT316, releaseSetsPsCellId, releaseClearsRlfReport]
/-- What T316 running asks: with support of RLF-Report for fast MCG recovery, the two fields of VarRLF-Report; without it, clearing VarRLF-Report. -/
def releaseT316Asks {l : List Act} (x : RrcDeed l) : Bool :=
  (x.is releaseFastRecoveryReport && [releaseSetsElapsedT316, releaseSetsPsCellId].contains x.deed) || (x.isNot releaseFastRecoveryReport && x.deed == releaseClearsRlfReport)

/-- When T316 runs, a UE that supports RLF-Report for the fast MCG recovery procedure sets elapsedTimeT316 to the time T316 has run, and pSCellId to the global cell identity of the PSCell, if it has it, or else to its physical cell identity and carrier frequency; another UE clears VarRLF-Report. -/
abbrev releaseT316Report : Rule (RrcDeed releaseT316Deeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseT316Asks x = true ∧ releaseNow x = true ∧ x.runs t316
  demands x := x.done = true
  respected := releaseAt (releaseMsg []) releaseSetsElapsedT316 [timerRuns t316, releaseFastRecoveryReport]
  broken := releaseAt (releaseMsg []) releaseClearsRlfReport [timerRuns t316] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseT316Report.watch : Watch releaseT316Report where read := rrcDeeds releaseT316Deeds

/-- The other branch is left out: a UE with that support does not clear VarRLF-Report, and one without it does not set those two fields. -/
abbrev releaseT316NotOther : Rule (RrcDeed releaseT316Deeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseT316Asks x = false ∧ releaseNow x = true ∧ x.runs t316 ∧ x.deed ∈ releaseT316Deeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg []) releaseClearsRlfReport [timerRuns t316, releaseFastRecoveryReport] (done := false)
  broken := releaseAt (releaseMsg []) releaseClearsRlfReport [timerRuns t316, releaseFastRecoveryReport]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseT316NotOther.watch : Watch releaseT316NotOther where read := rrcDeeds releaseT316Deeds

def releaseIgnoresFields := ignores "every field of RRCRelease but waitTime"

/-- Without AS security activated, the UE ignores every field of RRCRelease except waitTime. -/
abbrev releaseIgnoresWithoutSecurity : Rule (RrcDeed [releaseIgnoresFields]) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asSecurityOn ∧ releaseNow x = true ∧ x.deed = releaseIgnoresFields
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(waitTime, "10")]) releaseIgnoresFields
  broken := releaseAt (releaseMsg [(waitTime, "10")]) releaseIgnoresFields (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIgnoresWithoutSecurity.watch : Watch releaseIgnoresWithoutSecurity where read := rrcDeeds [releaseIgnoresFields]

def releaseStoresPriorities := storing "cell reselection priority information of cellReselectionPriorities"
def releaseAppliesBroadcastPriorities := applying "cell reselection priority information broadcast in the system information"
def releaseStoresDeprioritisation := storing "deprioritisationReq, until T325 expires or is stopped"
def releaseCnTypeToUpper := informsUpper "available CN types and the received cnType, once a cell is selected"
def releaseForEpsFallback := considering "the RRC connection release" "for EPS fallback for IMS voice"
def releaseAppliesSuspendConfig := applying "received suspendConfig, except nextHopChainingCount"
/-- Deeds that only the fields of RRCRelease other than waitTime lead to. -/
def releaseFieldDeeds : List Act :=
  [releaseCnTypeToUpper, releaseForEpsFallback, releaseStoresPriorities, starts t320, releaseAppliesBroadcastPriorities, starts t325, releaseStoresDeprioritisation, starts t331,
    releaseAppliesSuspendConfig, entersRrc inactiveState, starts t380]

/-- Without AS security activated, the procedure ends with the actions upon going to RRC_IDLE: the UE does nothing that the other fields of the message would ask, waitTime apart, which 5.3.11 uses. -/
abbrev releaseNothingElseWithoutSecurity : Rule (RrcDeed releaseFieldDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asSecurityOn ∧ releaseNow x = true ∧ x.deed ∈ releaseFieldDeeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(cellReselectionPriorities, present)]) releaseStoresPriorities (done := false)
  broken := releaseAt (releaseMsg [(cellReselectionPriorities, present)]) releaseStoresPriorities
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNothingElseWithoutSecurity.watch : Watch releaseNothingElseWithoutSecurity where read := rrcDeeds releaseFieldDeeds

/-- The calls of the actions upon going to RRC_IDLE that 5.3.8 makes, with either release cause. -/
def releaseIdleCalls : List Act := [goesToIdle causeOther, goesToIdle causeFailure]

/-- When the release goes to RRC_IDLE: without AS security, or with it and without suspendConfig. -/
def releaseToIdle {l : List Act} (x : RrcDeed l) : Bool := x.isNot asSecurityOn || !x.pending.has suspendConfig

/-- Without AS security activated, or without suspendConfig in the message, the UE performs the actions upon going to RRC_IDLE with the release cause 'other'. -/
abbrev releaseGoesIdle : Rule (RrcDeed releaseIdleCalls) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseToIdle x = true ∧ releaseNow x = true ∧ x.deed = goesToIdle causeOther
  demands x := x.done = true
  respected := releaseAt (releaseMsg []) (goesToIdle causeOther) [asSecurityOn]
  broken := releaseAt (releaseMsg []) (goesToIdle causeOther) [asSecurityOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseGoesIdle.watch : Watch releaseGoesIdle where read := rrcDeeds releaseIdleCalls

/-- With AS security activated and suspendConfig in the message, the UE does not perform the actions upon going to RRC_IDLE. -/
abbrev releaseNotIdleWhenSuspended : Rule (RrcDeed releaseIdleCalls) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseToIdle x = false ∧ releaseNow x = true ∧ x.deed = goesToIdle causeOther
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(suspendConfig, present)]) (goesToIdle causeOther) [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg [(suspendConfig, present)]) (goesToIdle causeOther) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNotIdleWhenSuspended.watch : Watch releaseNotIdleWhenSuspended where read := rrcDeeds releaseIdleCalls

/-! ## Redirection, priorities, deprioritisation, idle measurements -/

def releaseRedirectDeeds : List Act := [releaseCnTypeToUpper, releaseForEpsFallback]

/-- What the redirection to E-UTRA asks: with cnType, the indication to upper layers; with voiceFallbackIndication, the EPS fallback. -/
def releaseRedirectAsks {l : List Act} (x : RrcDeed l) : Bool :=
  x.pending.says redirectedCarrierInfo "eutra" && ((x.pending.has cnTypeField && x.deed == releaseCnTypeToUpper) || (x.pending.has voiceFallbackIndication && x.deed == releaseForEpsFallback))

/-- Redirected to E-UTRA, the UE tells upper layers, after cell selection, the available CN types and the cnType received, if cnType is in the message; it takes the release as one for EPS fallback for IMS voice, if voiceFallbackIndication is. -/
abbrev releaseRedirectToEutra : Rule (RrcDeed releaseRedirectDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseRedirectAsks x = true ∧ releaseSecured x = true
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(redirectedCarrierInfo, "eutra"), (cnTypeField, "epc")]) releaseCnTypeToUpper [asSecurityOn]
  broken := releaseAt (releaseMsg [(redirectedCarrierInfo, "eutra"), (cnTypeField, "epc")]) releaseCnTypeToUpper [asSecurityOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRedirectToEutra.watch : Watch releaseRedirectToEutra where read := rrcDeeds releaseRedirectDeeds

/-- Without a redirection to E-UTRA, or without the field, the UE neither gives upper layers the CN types nor takes the release as one for EPS fallback. -/
abbrev releaseRedirectNotOther : Rule (RrcDeed releaseRedirectDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseRedirectAsks x = false ∧ releaseSecured x = true ∧ x.deed ∈ releaseRedirectDeeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(redirectedCarrierInfo, "eutra")]) releaseForEpsFallback [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg [(redirectedCarrierInfo, "nr"), (voiceFallbackIndication, "true")]) releaseForEpsFallback [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRedirectNotOther.watch : Watch releaseRedirectNotOther where read := rrcDeeds releaseRedirectDeeds

def releasePriorityDeeds : List Act := [releaseStoresPriorities, starts t320, releaseAppliesBroadcastPriorities]
/-- What the message asks of priorities: with cellReselectionPriorities, store them, and start T320 if t320 is there; without them, apply those of the system information. -/
def releasePriorityAsks {l : List Act} (x : RrcDeed l) : Bool :=
  let has := x.pending.has cellReselectionPriorities
  (has && x.deed == releaseStoresPriorities) || (has && x.pending.has t320Field && x.deed == starts t320) || (!has && x.deed == releaseAppliesBroadcastPriorities)

/-- With cellReselectionPriorities, the UE stores them, and starts T320 with the value of t320 if the message has it; without them, it applies the priorities broadcast in the system information. -/
abbrev releasePriorities : Rule (RrcDeed releasePriorityDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releasePriorityAsks x = true ∧ releaseSecured x = true
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(cellReselectionPriorities, present), (t320Field, "min5")]) (starts t320) [asSecurityOn]
  broken := releaseAt (releaseMsg []) releaseAppliesBroadcastPriorities [asSecurityOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasePriorities.watch : Watch releasePriorities where read := rrcDeeds releasePriorityDeeds

/-- The other cases are left out: no broadcast priorities applied when the message has its own, T320 not started without t320, nothing stored nor T320 started without cellReselectionPriorities. -/
abbrev releasePrioritiesNotOther : Rule (RrcDeed releasePriorityDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releasePriorityAsks x = false ∧ releaseSecured x = true ∧ x.deed ∈ releasePriorityDeeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(cellReselectionPriorities, present)]) (starts t320) [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg [(cellReselectionPriorities, present)]) (starts t320) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasePrioritiesNotOther.watch : Watch releasePrioritiesNotOther where read := rrcDeeds releasePriorityDeeds

def releaseDeprioritisationDeeds : List Act := [starts t325, releaseStoresDeprioritisation]
def releaseDeprioritisationSupport := supporting "RRC connection release with deprioritisation"
/-- deprioritisationReq is in the message and the UE supports the release with deprioritisation. -/
def releaseDeprioritises {l : List Act} (x : RrcDeed l) : Bool := x.pending.has deprioritisationReq && x.is releaseDeprioritisationSupport

/-- With deprioritisationReq, a UE that supports it starts or restarts T325 with the deprioritisationTimer signalled, and keeps the request until T325 expires or is stopped. -/
abbrev releaseDeprioritisation : Rule (RrcDeed releaseDeprioritisationDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseDeprioritises x = true ∧ releaseSecured x = true ∧ x.deed ∈ releaseDeprioritisationDeeds
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(deprioritisationReq, present)]) (starts t325) [asSecurityOn, releaseDeprioritisationSupport]
  broken := releaseAt (releaseMsg [(deprioritisationReq, present)]) (starts t325) [asSecurityOn, releaseDeprioritisationSupport] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseDeprioritisation.watch : Watch releaseDeprioritisation where read := rrcDeeds releaseDeprioritisationDeeds

/-- Without the request, or without that support, the UE neither starts T325 nor stores a request because of this release. -/
abbrev releaseNoDeprioritisation : Rule (RrcDeed releaseDeprioritisationDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseDeprioritises x = false ∧ releaseSecured x = true ∧ x.deed ∈ releaseDeprioritisationDeeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(deprioritisationReq, present)]) (starts t325) [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg [(deprioritisationReq, present)]) (starts t325) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNoDeprioritisation.watch : Watch releaseNoDeprioritisation where read := rrcDeeds releaseDeprioritisationDeeds

def releaseIdleMeasurementStop : List Act := [stops t331, actsAs "5.7.8.3"]

/-- With measIdleConfig in the message, a UE whose T331 runs stops it and performs the actions of 5.7.8.3. -/
abbrev releaseStopsT331 : Rule (RrcDeed releaseIdleMeasurementStop) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSecured x = true ∧ x.pending.has measIdleConfig ∧ x.runs t331 ∧ x.deed ∈ releaseIdleMeasurementStop
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(measIdleConfig, releaseValue)]) (actsAs "5.7.8.3") [asSecurityOn, timerRuns t331]
  broken := releaseAt (releaseMsg [(measIdleConfig, releaseValue)]) (actsAs "5.7.8.3") [asSecurityOn, timerRuns t331] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseStopsT331.watch : Watch releaseStopsT331 where read := rrcDeeds releaseIdleMeasurementStop

def releaseStoresIdleDuration := storing "measIdleDuration in VarMeasIdleConfig"
/-- The fields of measIdleConfig that the UE stores when they are there, each with where it goes. -/
def releaseIdleFields : List (String × Act) :=
  [("measIdleCarrierListNR", storing "measIdleCarrierListNR in VarMeasIdleConfig"), ("measIdleCarrierListEUTRA", storing "measIdleCarrierListEUTRA in VarMeasIdleConfig"),
    ("validityAreaList", storing "validityAreaList in VarMeasIdleConfig"), ("measReselectionCarrierListNR", storing "measReselectionCarrierListNR in VarMeasReselectionConfig"),
    ("measReselectionValidityDuration", storing "measReselectionValidityDuration in VarMeasReselectionConfig"), ("measIdleValidityDuration", storing "measIdleValidityDuration in VarEnhMeasIdleConfig")]
def releaseIdleSetupDeeds : List Act := [releaseStoresIdleDuration, starts t331] ++ releaseIdleFields.map (·.2)

/-- What measIdleConfig set to setup asks: measIdleDuration, T331, and the fields of the table that it has. -/
def releaseIdleMeasAsks {l : List Act} (x : RrcDeed l) : Bool :=
  x.pending.says measIdleConfig setupValue && ([releaseStoresIdleDuration, starts t331].contains x.deed || releaseIdleFields.any (fun (f, d) => x.pending.has f && x.deed == d))

/-- With measIdleConfig set to setup, the UE stores measIdleDuration in VarMeasIdleConfig, starts T331 with it, and stores each field of the table that the configuration has, where the table says. -/
abbrev releaseIdleMeasurementSetup : Rule (RrcDeed releaseIdleSetupDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseIdleMeasAsks x = true ∧ releaseSecured x = true
  demands x := x.done = true
  respected := releaseAt (releaseMsg [(measIdleConfig, setupValue), ("validityAreaList", present)]) (storing "validityAreaList in VarMeasIdleConfig") [asSecurityOn]
  broken := releaseAt (releaseMsg [(measIdleConfig, setupValue)]) (starts t331) [asSecurityOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIdleMeasurementSetup.watch : Watch releaseIdleMeasurementSetup where read := rrcDeeds releaseIdleSetupDeeds

/-- Without measIdleConfig set to setup, the UE does not start T331 nor store idle measurement fields because of this release, and with it, it does not store a field that the configuration does not have. -/
abbrev releaseIdleMeasurementNotOther : Rule (RrcDeed releaseIdleSetupDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseIdleMeasAsks x = false ∧ releaseSecured x = true ∧ x.deed ∈ releaseIdleSetupDeeds
  demands x := x.done = false
  respected := releaseAt (releaseMsg [(measIdleConfig, releaseValue)]) (starts t331) [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg [(measIdleConfig, releaseValue)]) (starts t331) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIdleMeasurementNotOther.watch : Watch releaseIdleMeasurementNotOther where read := rrcDeeds releaseIdleSetupDeeds

/-! ## Pairs -/

def releaseSuspendNeedsBearers_with_releaseMayRedirect : Agree releaseSuspendNeedsBearers releaseMayRedirect :=
  ⟨upon noAct (submitsRrc (releaseMsg [(suspendConfig, present), (redirectedCarrierInfo, "nr")])) [inConnected, srb2Up, drbUp], by decide +kernel⟩
theorem releaseWaits_apart_releaseInTime : Apart releaseWaits releaseInTime := ⟨fun x h k => releaseNotGot x rrcRelease k.1 h.1⟩
theorem releaseWaits_apart_releaseMayActOnAck : Apart releaseWaits releaseMayActOnAck := ⟨fun x h k => releaseNotGot x rrcRelease k.1 h.1⟩
def releaseInTime_with_releaseMayActOnAck : Agree releaseInTime releaseMayActOnAck :=
  ⟨releaseAt (releaseMsg []) (stops t380) [timerRuns t380] (cause := toldByLower releaseAcknowledged) (time := 10000), by decide +kernel⟩
theorem releaseT316Report_apart_releaseT316NotOther : Apart releaseT316Report releaseT316NotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseGoesIdle_apart_releaseNotIdleWhenSuspended : Apart releaseGoesIdle releaseNotIdleWhenSuspended := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releasePriorities_apart_releasePrioritiesNotOther : Apart releasePriorities releasePrioritiesNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseRedirectToEutra_apart_releaseRedirectNotOther : Apart releaseRedirectToEutra releaseRedirectNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseIdleMeasurementSetup_apart_releaseIdleMeasurementNotOther : Apart releaseIdleMeasurementSetup releaseIdleMeasurementNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseDeprioritisation_apart_releaseNoDeprioritisation : Apart releaseDeprioritisation releaseNoDeprioritisation := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩

end FiveG.NrRrc
