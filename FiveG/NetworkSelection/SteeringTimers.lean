import FiveG.NetworkSelection.Reading

/-! The SOR-CMCI rules and the timers Tsor-cm, with which the home network controls when a phone in connected mode leaves it for steering of roaming (23.122 C.4.1, C.4.2). Which SOR-CMCI applies, and how it is stored, is in `SteeringGeneral.lean`. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## The values -/

/-- A value of a timer Tsor-cm: seconds, or `none` for infinity. The higher of two. -/
def higherValue : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none
def lowerValue : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a
def highestOf : List (Option Nat) → Option (Option Nat)
  | [] => none
  | v :: rest => some (rest.foldl higherValue v)
/-- A criterion on an attribute of the PDU session or on the service matches this one. -/
def CmciRule.fits (r : CmciRule) (t : SteeringTimer) : Bool :=
  match r.kind with
  | .dnn => r.dnn.isSome && r.dnn == t.dnn
  | .sst => r.sst.isSome && r.sst == t.sst
  | .sstSd => r.sst.isSome && r.sd.isSome && r.sst == t.sst && r.sd == t.sd
  | .securityCheck | .matchAll => false
  | service => t.service == some service
/-- The value that the SOR-CMCI gives for this PDU session or service: the highest of the matching criteria; if no other criterion matches, that of the match all criterion; `none` without any. -/
def SteeringTimer.given (t : SteeringTimer) : Option (Option Nat) :=
  let own := t.rules.filter (·.fits t)
  highestOf ((if own.isEmpty then t.rules.filter (·.kind == .matchAll) else own).map (·.seconds))
/-- The timer that runs with this value; none for zero. -/
def unlessZero (v : Option (Option Nat)) : Option (Option Nat) := if v == some (some 0) then none else v
def SteeringTimer.atSteering (t : SteeringTimer) : Option (Option Nat) := unlessZero t.given
/-- Infinity stays; another value does not exceed the highest of the running timers. -/
def SteeringTimer.forNewItem (t : SteeringTimer) : Option (Option Nat) := unlessZero (t.given.map fun v => if v.isNone then none else lowerValue v t.highest)
/-- Infinity is set in any case. Zero stops the timer, a smaller value replaces the current one. A timer that does not run is not started for a finite value. -/
def SteeringTimer.withNewCmci (t : SteeringTimer) : Option (Option Nat) :=
  match t.given with
  | none => t.before
  | some none => some none
  | some v => unlessZero (t.before.map (lowerValue v))

/-- An SOR-CMCI has any number of rules with a PDU session attribute type criterion or a service type criterion, at most one with the criterion of an unsuccessful security check and at most one that matches all. A PDU session attribute is a DNN, an S-NSSAI SST, or an S-NSSAI SST and SD. Each rule gives a value for the timer Tsor-cm, which may be infinity. -/
abbrev cmciHasItsForm : Rule (List CmciRule) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["HPLMN", "subscribed SNPN"]
  applies _ := True
  demands x := ((x.filter (·.kind == .securityCheck)).length ≤ 1 ∧ (x.filter (·.kind == .matchAll)).length ≤ 1) ∧ (x.all fun r => r.dnn.isSome == (r.kind == .dnn) && r.sst.isSome == [.sst, .sstSd].contains r.kind && r.sd.isSome == (r.kind == .sstSd)) = true
  respected := [{ kind := .voice, seconds := none }, { kind := .matchAll, seconds := some 60 }]
  broken := [{ kind := .matchAll, seconds := some 30 }, { kind := .matchAll, seconds := some 60 }]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciHasItsForm.watch : Watch cmciHasItsForm where read := carried "gives an SOR-CMCI"

/-- After a successful security check, the phone starts, for each PDU session or service with a matching criterion in the SOR-CMCI, a timer Tsor-cm with the value included there, if it is not zero. If several criteria apply to the same one, the highest value applies. The match all criterion is for the PDU sessions and services that no other criterion matches. Without an SOR-CMCI rule, without a match, or with zero as highest value, no timer is started. -/
abbrev timerAtSteering : Rule SteeringTimer where
  sources := [⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.moment = .steering
  demands x := x.after = x.atSteering
  respected := { rules := [{ kind := .voice, seconds := some 60 }, { kind := .sst, sst := some 1, seconds := some 30 }], sst := some 1, service := some .voice, after := some (some 60) }
  broken := { rules := [{ kind := .voice, seconds := some 60 }, { kind := .sst, sst := some 1, seconds := some 30 }], sst := some 1, service := some .voice, after := some (some 30) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerAtSteering.watch : Watch timerAtSteering where read := carried "decides on a Tsor-cm timer"

/-- While timers Tsor-cm run, the phone starts one for a newly established PDU session or service with a matching criterion: with infinity if this is the value of the SOR-CMCI; with another value, if it is not zero, but at most the highest current value of the running timers, none of which stands at zero. -/
abbrev timerOfNewItem : Rule SteeringTimer where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.moment = .newItem ∧ x.highest ≠ some 0
  demands x := x.after = x.forNewItem
  respected := { moment := .newItem, rules := [{ kind := .matchAll, seconds := some 60 }], highest := some 20, after := some (some 20) }
  broken := { moment := .newItem, rules := [{ kind := .matchAll, seconds := some 60 }], highest := some 20, after := some (some 60) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerOfNewItem.watch : Watch timerOfNewItem where read := carried "decides on a Tsor-cm timer"

/-- When a new SOR-CMCI arrives while timers Tsor-cm run, and has a matching criterion for an ongoing PDU session or service: infinity starts its timer or becomes the value of the running one; a smaller value than the current one replaces it; zero stops the timer. In all other cases, the running timer is unchanged. -/
abbrev timerAtNewCmci : Rule SteeringTimer where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.moment = .newCmci
  demands x := x.after = x.withNewCmci
  respected := { moment := .newCmci, rules := [{ kind := .voice, seconds := some 10 }], service := some .voice, before := some (some 40), after := some (some 10) }
  broken := { moment := .newCmci, rules := [{ kind := .voice, seconds := some 50 }], service := some .voice, before := some (some 40), after := some (some 50) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerAtNewCmci.watch : Watch timerAtNewCmci where read := carried "decides on a Tsor-cm timer"

def tsorValuesScenario : List Event := story 1 "ue 1" [(.deed, givesCmciRules [{ kind := .voice, seconds := none }, { kind := .matchAll, seconds := some 60 }]),
  (.deed, setsSteeringTimer { rules := [{ kind := .voice, seconds := some 60 }, { kind := .sst, sst := some 1, seconds := some 30 }], sst := some 1, service := some .voice, after := some (some 60) }),
  (.deed, setsSteeringTimer { moment := .newItem, rules := [{ kind := .matchAll, seconds := some 60 }], highest := some 20, after := some (some 20) }),
  (.deed, setsSteeringTimer { moment := .newCmci, rules := [{ kind := .voice, seconds := some 10 }], service := some .voice, before := some (some 40), after := some (some 10) })]

def tsorValuesSubject : Subject where
  title := "23.122: SOR-CMCI rules and the values of the timers Tsor-cm"
  members := [⟨cmciHasItsForm.watch⟩, ⟨timerAtSteering.watch⟩, ⟨timerOfNewItem.watch⟩, ⟨timerAtNewCmci.watch⟩]
  scenario := tsorValuesScenario
  together := Or.inr (by decide +kernel)

/-! ## Start and stop -/

/-- The phone supports at least one SOR-CMCI rule for the criterion MMTEL voice call and one for the match all criterion. -/
abbrev cmciRulesSupported : Rule (IdleDeed [supportsVoiceRule, supportsMatchAllRule]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := supportsVoiceRule }
  broken := { deed := supportsVoiceRule, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciRulesSupported.watch : Watch cmciRulesSupported where read := occasions [supportsVoiceRule, supportsMatchAllRule]

/-- The phone ignores the SOR-CMCI rules with a criterion that it does not support. -/
abbrev unsupportedRuleIgnored : Rule (IdleDeed [usesCmciRule]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is cmciUnsupportedRule
  demands x := x.done = false
  respected := { deed := usesCmciRule, done := false, known := [cmciUnsupportedRule] }
  broken := { deed := usesCmciRule, known := [cmciUnsupportedRule] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedRuleIgnored.watch : Watch unsupportedRuleIgnored where read := occasions [usesCmciRule]

/-- The timers Tsor-cm are applicable only in automatic network selection mode. -/
abbrev timersInAutomaticModeOnly : Rule (IdleDeed [startsSecurityTimer, startsOtherTimer]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := x.is automaticMode
  respected := { deed := startsOtherTimer, known := [automaticMode] }
  broken := { deed := startsOtherTimer, known := [manualMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersInAutomaticModeOnly.watch : Watch timersInAutomaticModeOnly where read := occasions [startsSecurityTimer, startsOtherTimer]

/-- If the security check is not successful and the stored SOR-CMCI has the criterion for this, the phone starts the associated timer Tsor-cm with the value included there, if it is not zero, and stops all other running timers Tsor-cm. -/
abbrev securityCriterionUsed : Rule (IdleDeed [startsSecurityTimer, stopsOtherTimers]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∧ x.is steeringCheckFails ∧ x.is securityCriterionStored ∧ (x.deed = startsSecurityTimer ∨ x.is steeringTimersRun)
  demands x := x.done = (x.deed == stopsOtherTimers || !x.is securityValueZero)
  respected := { deed := startsSecurityTimer, known := [automaticMode, securityCriterionStored, steeringCheckFails] }
  broken := { deed := startsSecurityTimer, done := false, known := [automaticMode, securityCriterionStored, steeringCheckFails] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCriterionUsed.watch : Watch securityCriterionUsed where read := occasions [startsSecurityTimer, stopsOtherTimers]

/-- While this timer runs, the phone starts no other timer Tsor-cm. -/
abbrev noOtherTimerMeanwhile : Rule (IdleDeed [startsOtherTimer]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is securityTimerRuns
  demands x := x.done = false
  respected := { deed := startsOtherTimer, done := false, known := [securityTimerRuns] }
  broken := { deed := startsOtherTimer, known := [securityTimerRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherTimerMeanwhile.watch : Watch noOtherTimerMeanwhile where read := occasions [startsOtherTimer]

/-- If a later security check is successful, the phone stops this timer. -/
abbrev securityTimerStops : Rule (IdleDeed [stopsSecurityTimer]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringVerified ∧ x.is securityTimerRuns
  demands x := x.done = true
  respected := { deed := stopsSecurityTimer, known := [securityTimerRuns, steeringVerified] }
  broken := { deed := stopsSecurityTimer, done := false, known := [securityTimerRuns, steeringVerified] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityTimerStops.watch : Watch securityTimerStops where read := occasions [stopsSecurityTimer]

/-- The phone stops a timer Tsor-cm upon the release of its PDU session or the end of its service. -/
abbrev itemTimerStops : Rule (IdleDeed [stopsItsTimer]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is itemOfTimerEnds
  demands x := x.done = true
  respected := { deed := stopsItsTimer, known := [itemOfTimerEnds] }
  broken := { deed := stopsItsTimer, done := false, known := [itemOfTimerEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def itemTimerStops.watch : Watch itemTimerStops where read := occasions [stopsItsTimer]

/-- The phone stops all running timers Tsor-cm when it enters idle mode, not due to a lower layer failure; when it cannot recover the N1 NAS signalling connection; when it enters 5GMM-CONNECTED mode with RRC inactive indication; when it switches to manual network selection mode; when it selects a cell of another access technology than NG-RAN and satellite NG-RAN; and when the SOR-CMCI received over N1 NAS signalling contains no rule. After an unsuccessful security check, it keeps them running if the stored SOR-CMCI has no criterion for this. -/
abbrev steeringTimersStop : Rule (IdleDeed [stopsSteeringTimers]) where
  sources := [⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringTimersRun ∧ ((x.is idleByItself ∨ x.is connectionUnrecovered ∨ x.is rrcInactiveEntered) ∨ x.is switchedToManual ∨ x.is otherTechnologySelected ∨ (x.is steeringVerified ∧ (x.is cmciReceived ∧ x.is cmciIsEmpty)) ∨ (x.is steeringRefresh ∧ x.is refreshFromPacket ∧ (x.is cmciReceived ∧ x.is cmciIsEmpty)) ∨ (x.is steeringCheckFails ∧ ¬ x.is securityCriterionStored))
  demands x := x.done = !x.is steeringCheckFails
  respected := { deed := stopsSteeringTimers, known := [steeringTimersRun, switchedToManual] }
  broken := { deed := stopsSteeringTimers, done := false, known := [steeringTimersRun, switchedToManual] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringTimersStop.watch : Watch steeringTimersStop where read := occasions [stopsSteeringTimers]

def tsorTimersSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, supportsVoiceRule)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, cmciUnsupportedRule), (.omission, usesCmciRule)] ++
  story 6 "ue 3" [(.fact, isUe), (.fact, automaticMode), (.deed, startsOtherTimer)] ++
  story 9 "ue 4" [(.fact, isUe), (.fact, automaticMode), (.fact, securityCriterionStored), (.cause, steeringCheckFails), (.deed, startsSecurityTimer)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, securityTimerRuns), (.omission, startsOtherTimer)] ++
  story 17 "ue 6" [(.fact, isUe), (.fact, securityTimerRuns), (.cause, steeringVerified), (.deed, stopsSecurityTimer)] ++
  story 21 "ue 7" [(.fact, isUe), (.cause, itemOfTimerEnds), (.deed, stopsItsTimer)] ++
  story 24 "ue 8" [(.fact, isUe), (.fact, steeringTimersRun), (.cause, switchedToManual), (.deed, stopsSteeringTimers)]

def tsorTimersSubject : Subject where
  title := "23.122: start and stop of the timers Tsor-cm"
  members := [⟨cmciRulesSupported.watch⟩, ⟨unsupportedRuleIgnored.watch⟩, ⟨timersInAutomaticModeOnly.watch⟩, ⟨securityCriterionUsed.watch⟩,
    ⟨noOtherTimerMeanwhile.watch⟩, ⟨securityTimerStops.watch⟩, ⟨itemTimerStops.watch⟩, ⟨steeringTimersStop.watch⟩]
  scenario := tsorTimersSubjectScenario
  together := Or.inr (by decide +kernel)

/-! ## Leaving connected mode -/

/-- The phone need not enter idle mode for steering: it has an emergency PDU session, is asked for one or for an emergency services fallback, is registered for emergency services, or is configured for high priority access. -/
def exemptFromIdle (known : List Act) : Bool := [emergencyPduSession, upperLayersAskEmergency, registeredForEmergency, highPriority].any known.contains

/-- A phone with timers Tsor-cm running applies as C.4.2 says an SOR-CMCI that it receives alone, successfully checked. It does not follow C.4.2 when the SOR-CMCI received over N1 NAS signalling contains no rule, and stops applying the SOR-CMCI when it selects a cell of another access technology than NG-RAN and satellite NG-RAN, which ends the steering procedure. -/
abbrev cmciRulesFollowed : Rule (IdleDeed [followsCmciRules]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.2"⟩, ⟨"23.122", "C.4.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is cmciReceived ∧ x.is cmciIsEmpty) ∨ x.is otherTechnologySelected ∨ (x.is (inFlow "C.4.3") ∧ x.is steeringVerified ∧ x.is cmciReceived ∧ x.is steeringTimersRun)
  demands x := x.done = !((x.is cmciReceived && x.is cmciIsEmpty) || x.is otherTechnologySelected)
  respected := { deed := followsCmciRules, known := [inFlow "C.4.3", cmciReceived, steeringTimersRun, steeringVerified] }
  broken := { deed := followsCmciRules, known := [cmciReceived, cmciIsEmpty] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciRulesFollowed.watch : Watch cmciRulesFollowed where read := occasions [followsCmciRules]

/-- The phone does not follow the SOR-CMCI to release emergency services or their PDU session; and if it is configured with high priority access in the selected PLMN or SNPN, any service or PDU session. -/
abbrev exemptServicesKept : Rule (IdleDeed [forcesRelease]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is serviceIsEmergency ∨ x.is highPriority
  demands x := x.done = false
  respected := { deed := forcesRelease, done := false, known := [serviceIsEmergency] }
  broken := { deed := forcesRelease, known := [serviceIsEmergency] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exemptServicesKept.watch : Watch exemptServicesKept where read := occasions [forcesRelease]

/-- When no timer Tsor-cm is started, or the last running one expires or is stopped because its PDU session was released or its service stopped, a phone in 5GMM-CONNECTED mode for which there is or may be a higher priority network performs the de-registration procedure that releases all PDU sessions and services. It is not required of a phone exempt because of emergency services or high priority access. As long as a timer runs, the phone waits; with the value infinity, until the PDU session is released or the service is stopped. -/
abbrev deregistersWhenTimersEnd : Rule (IdleDeed [deregistersForSteering]) where
  sources := [⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringTimersRun ∨ ((x.is noTimerStarted ∨ x.is lastTimerEnds) ∧ x.is higherPossible ∧ x.is (connected .gpp) ∧ exemptFromIdle x.known = false)
  demands x := x.done = !x.is steeringTimersRun
  respected := { deed := deregistersForSteering, known := [higherPossible, connected .gpp, lastTimerEnds] }
  broken := { deed := deregistersForSteering, done := false, known := [higherPossible, connected .gpp, lastTimerEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersWhenTimersEnd.watch : Watch deregistersWhenTimersEnd where read := occasions [deregistersForSteering]

/-- The phone attempts to obtain service on a higher priority network, in a PLMN as if timer T had expired and in an SNPN as 4.9.3 says, if there is or may be one: once it is in idle mode after this de-registration, and when it stops running timers Tsor-cm because it entered idle mode, could not recover the connection or entered RRC inactive. A phone exempt because of emergency services or high priority access does so after the release of the emergency PDU session or high priority service, once in idle mode or RRC inactive. -/
abbrev attemptAfterTimers : Rule (IdleDeed [periodicSearchNow, searchesHigherSnpn]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ((x.deed == searchesHigherSnpn) == x.is onNonSubscribedSnpn) = true ∧ ¬ x.is emergencyPduSession ∧ ¬ x.is waitsForSteering ∧ ((x.is higherPossible ∧ ((x.is steeringTimersRun ∧ (x.is idleByItself ∨ x.is connectionUnrecovered ∨ x.is rrcInactiveEntered)) ∨ (x.is deregisteredForSteering ∧ x.is idleNow))) ∨ (x.is exemptEnded ∧ (x.is idleNow ∨ x.is rrcInactive)))
  demands x := x.done = true
  respected := { deed := periodicSearchNow, known := [higherPossible, deregisteredForSteering, idleNow] }
  broken := { deed := periodicSearchNow, done := false, known := [higherPossible, deregisteredForSteering, idleNow] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptAfterTimers.watch : Watch attemptAfterTimers where read := occasions [periodicSearchNow, searchesHigherSnpn]

/-- When the phone selects a cell of another access technology than NG-RAN and satellite NG-RAN, the end of the steering procedure triggers no further action. -/
abbrev nothingOnOtherTechnology : Rule (IdleDeed [periodicSearchNow, searchesHigherSnpn, deregistersForSteering]) where
  sources := [⟨"23.122", "C.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is otherTechnologySelected
  demands x := x.done = false
  respected := { deed := periodicSearchNow, done := false, known := [otherTechnologySelected] }
  broken := { deed := periodicSearchNow, known := [otherTechnologySelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingOnOtherTechnology.watch : Watch nothingOnOtherTechnology where read := occasions [periodicSearchNow, searchesHigherSnpn, deregistersForSteering]

/-- The phone need not enter idle mode for steering when the SOR-CMCI received over N1 NAS signalling contains no rule, when it switches to manual network selection mode, and when the last timer Tsor-cm expires or stops while it is exempt because of emergency services or high priority access. -/
abbrev mayStayOutOfIdle : Rule (IdleDeed [staysOutOfIdle]) where
  sources := [⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.is cmciReceived ∧ x.is cmciIsEmpty) ∨ x.is switchedToManual ∨ (x.is lastTimerEnds ∧ exemptFromIdle x.known = true)
  demands x := x.done = true
  respected := { deed := staysOutOfIdle, known := [switchedToManual] }
  broken := { deed := staysOutOfIdle, done := false, known := [switchedToManual] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStayOutOfIdle.watch : Watch mayStayOutOfIdle where read := occasions [staysOutOfIdle]

def tsorEndSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.4.3"), (.fact, cmciReceived), (.fact, steeringTimersRun), (.cause, steeringVerified), (.deed, followsCmciRules)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, serviceIsEmergency), (.omission, forcesRelease)] ++
  story 10 "ue 3" [(.fact, isUe), (.fact, higherPossible), (.fact, connected .gpp), (.cause, lastTimerEnds), (.deed, deregistersForSteering)] ++
  story 15 "ue 4" [(.fact, isUe), (.fact, higherPossible), (.fact, deregisteredForSteering), (.fact, idleNow), (.deed, periodicSearchNow)] ++
  story 20 "ue 5" [(.fact, isUe), (.cause, otherTechnologySelected), (.omission, periodicSearchNow)] ++
  story 23 "ue 6" [(.fact, isUe), (.cause, switchedToManual), (.deed, staysOutOfIdle)]

def tsorEndSubject : Subject where
  title := "23.122: what follows from the SOR-CMCI"
  members := [⟨cmciRulesFollowed.watch⟩, ⟨exemptServicesKept.watch⟩, ⟨deregistersWhenTimersEnd.watch⟩, ⟨attemptAfterTimers.watch⟩,
    ⟨nothingOnOtherTechnology.watch⟩, ⟨mayStayOutOfIdle.watch⟩]
  scenario := tsorEndSubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
