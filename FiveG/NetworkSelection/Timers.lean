import FiveG.NetworkSelection.CapabilityLists
import FiveG.NetworkSelection.Reading

/-! The values of the timers of 23.122, the time between periodic attempts, and the room in the lists (23.122 3.1, 4.4.3.3.1.1, 4.4.3.3.1.2, 4.4.3.5, 4.4.4.2). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- T counts as for a phone that uses EC-GSM-IoT, Category M1 or Category NB1: it supports nothing else, or uses one of them when T starts. -/
def SearchTimer.iot (t : SearchTimer) : Bool := t.iotOnly || (t.iotToo && t.usingIot)
def multipleBetween (step low high n : Nat) : Bool := n % step == 0 && decide (low ≤ n) && decide (n ≤ high)
/-- The values that T can have, in minutes. -/
def SearchTimer.inRange (t : SearchTimer) : Bool :=
  let m := t.multiplier.getD 1
  if t.disaster then multipleBetween 30 30 2400 t.used
  else if t.iot then multipleBetween 120 120 4800 t.used || multipleBetween 240 5040 14400 t.used
  else if t.sharedSatellite then multipleBetween (6 * m) (6 * m) (480 * m) t.used
  else multipleBetween 6 6 480 t.used
/-- The default value of T, in minutes. The text gives none for a phone without support of the IoT technologies that is in its VPLMN by satellite with a shared MCC. -/
def SearchTimer.default (t : SearchTimer) : Option Nat :=
  if t.disaster then some 60 else if t.iot then some 4320 else if t.sharedSatellite && !t.iotToo then none else some 60
/-- PeriodicSearchTimerNonLSP sets T now. -/
def SearchTimer.byNonLsp (t : SearchTimer) : Bool := !t.disaster && t.onLsp && t.nonLsp.isSome

/-- Timer T is in the range 6 minutes to 8 hours, in steps of 6 minutes. Through satellite access with a shared MCC, all these values are multiplied by the integer M of the SIM, one by default. For a phone that only supports EC-GSM-IoT, Category M1 or Category NB1, or that uses one of them when T starts, the range is 2 to 240 hours, in steps of 2 hours up to 80 hours and of 4 hours from 84 hours. For a phone registered or attached for disaster roaming services, it is 30 minutes to 40 hours, in steps of 30 minutes. The rule is not judged where another parameter, MinimumPeriodicSearchTimer or PeriodicSearchTimerNonLSP, sets T. -/
abbrev searchTimerRange : Rule SearchTimer where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.noAttempts = false ∧ x.minimum = none ∧ x.byNonLsp = false
  demands x := x.inRange = true
  respected := { stored := some 12, used := 12 }
  broken := { stored := some 10, used := 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchTimerRange.watch : Watch searchTimerRange where read := carried "applies the timer T"

/-- T has the value stored in the SIM or, if none is stored, the default: 60 minutes; 72 hours for a phone that only supports EC-GSM-IoT, Category M1 or Category NB1, or uses one of them when T starts. If this is less than the MinimumPeriodicSearchTimer, T is set to the latter. -/
abbrev searchTimerValue : Rule SearchTimer where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.noAttempts = false ∧ x.byNonLsp = false ∧ (x.stored.or x.default).isSome = true
  demands x := x.used = max ((x.stored.or x.default).getD 0) (x.minimum.getD 0)
  respected := { iotOnly := true, used := 4320 }
  broken := { minimum := some 90, used := 60 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchTimerValue.watch : Watch searchTimerValue where read := carried "applies the timer T"

/-- A phone configured with the MinimumPeriodicSearchTimer uses no value for T that is less than it. -/
abbrev neverBelowMinimum : Rule SearchTimer where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.noAttempts = false ∧ x.minimum.isSome = true
  demands x := x.minimum.getD 0 ≤ x.used
  respected := { minimum := some 90, used := 90 }
  broken := { minimum := some 90, used := 60 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neverBelowMinimum.watch : Watch neverBelowMinimum where read := carried "applies the timer T"

/-- If the phone is configured with the PeriodicSearchTimerNonLSP and camped in a combination of the lower selection-priority list that is not in the "Operator Controlled PLMN Selector with Access Technology", T is set to this value for an implementation specific window of time. -/
abbrev nonLspTimer : Rule SearchTimer where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.noAttempts = false ∧ x.byNonLsp = true
  demands x := some x.used = x.nonLsp
  respected := { nonLsp := some 12, onLsp := true, used := 12 }
  broken := { nonLsp := some 12, onLsp := true, used := 60 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonLspTimer.watch : Watch nonLspTimer where read := carried "applies the timer T"

/-- The least and, if there is one, the greatest value of a timer or of a duration, in seconds. The maximum possible value of T is 8 hours, or 240 hours for a phone that supports EC-GSM-IoT, Category M1 or Category NB1. The averaging window is shorter than TSENSE. -/
def TimerValue.bounds (t : TimerValue) : Option (Nat × Option Nat) :=
  if [timerTd, timerTe, timerTf, timerTg, timerTh].contains t.timer then some (0, some (if t.iot then 864000 else 28800))
  else if [timerTs, timerTl].contains t.timer then some (0, some (86400))
  else if t.timer = timerTsense then some (120, some (t.limit))
  else if t.timer = averagingWindow then some (0, some (t.limit - 1))
  else if t.timer = areaPeriod then some (43200, some (86400))
  else if t.timer = emergencyListKept then some (0, some (60))
  else if [snpnForbiddenTimer, csgExclusionTimer].contains t.timer then some (3600, none)
  else none

/-- TD, TE, TF, TG and TH do not exceed the maximum possible value of the background scanning timer T: 8 hours, or 240 hours for a phone supporting EC-GSM-IoT, Category M1 or Category NB1. TS and TL do not exceed 24 hours. TSENSE is at least 2 minutes and at most the value applicable for T, and the averaging window is shorter than TSENSE. The lists of forbidden areas are deleted with a period of 12 to 24 hours, and the list of emergency call failures at the latest 60 seconds after the emergency call is no longer needed or is terminated. The timer of the entries of the lists of temporarily forbidden SNPNs is not shorter than 60 minutes, nor is the time for which a CSG of the Operator CSG list refused with cause #25 is kept out of the permitted CSG list. -/
abbrev timerBounds : Rule TimerValue where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.3.5"⟩, ⟨"23.122", "4.4.4.2"⟩, ⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩, ⟨"23.122", "3.1A"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.bounds.isSome = true
  demands x := (x.bounds.any fun b => decide (b.1 ≤ x.seconds) && b.2.all fun most => decide (x.seconds ≤ most)) = true
  respected := { timer := timerTe, seconds := 28800 }
  broken := { timer := timerTe, seconds := 28801 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerBounds.watch : Watch timerBounds where read := carried "applies the timer value"

/-- The number of entries that the phone can store is implementation specific but at least one, for the "forbidden PLMNs for GPRS service", for each list of PLMNs or SNPNs without a capability, and for the "PLMNs with associated access technology restrictions". -/
abbrev roomInTheLists : Rule ListRoom where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.list ∈ forbiddenForGprs :: restrictedTechnologies :: capabilityLists.map (·.list)
  demands x := 1 ≤ x.entries
  respected := { list := noVoiceInN1, entries := 1 }
  broken := { list := noVoiceInN1, entries := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roomInTheLists.watch : Watch roomInTheLists where read := carried "has room for entries in the list"

/-- The first periodic attempt for a higher priority PLMN is made after at least 2 minutes and at most the time configured for T: only after switch on, or also upon selecting a VPLMN if Fast First Higher Priority PLMN search is enabled. In disaster roaming, the first one is made after such a time from the completion of the registration, attach or tracking area update for disaster roaming services. -/
abbrev firstAttempt : Rule PeriodicAttempt where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.first = true ∧ x.postponed = false ∧ [higherPrioritySearch, disasterPeriodicSearch].contains x.kind = true
  demands x := 120 ≤ x.after ∧ x.after ≤ x.timer ∧ (x.kind = higherPrioritySearch → x.afterSelection = true → x.fast = true)
  respected := { kind := higherPrioritySearch, after := 120, timer := 3600, first := true }
  broken := { kind := higherPrioritySearch, after := 120, timer := 3600, first := true, afterSelection := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstAttempt.watch : Watch firstAttempt where read := carried "makes a periodic attempt"

/-- The following periodic attempts are made at time T after the last one, which may have been one for signal level enhanced network selection if the phone is not in disaster roaming. A postponed one comes later. -/
abbrev followingAttempts : Rule PeriodicAttempt where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.first = false ∧ [higherPrioritySearch, disasterPeriodicSearch].contains x.kind = true
  demands x := x.after = x.timer ∨ (x.postponed = true ∧ x.timer ≤ x.after)
  respected := { kind := higherPrioritySearch, after := 3600, timer := 3600 }
  broken := { kind := higherPrioritySearch, after := 1800, timer := 3600 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followingAttempts.watch : Watch followingAttempts where read := carried "makes a periodic attempt"

def timersScenario : List Event := story 1 "ue 1" [(.deed, appliesSearchTimer { stored := some 12, used := 12 }), (.deed, appliesSearchTimer { minimum := some 90, used := 90 }), (.deed, appliesSearchTimer { nonLsp := some 6, onLsp := true, used := 6 }),
  (.deed, appliesTimerValue { timer := timerTsense, seconds := 300, limit := 3600 }), (.deed, reservesRoom forbiddenForGprs 4), (.deed, makesPeriodicAttempt { kind := higherPrioritySearch, after := 300, timer := 3600, first := true }),
  (.deed, makesPeriodicAttempt { kind := higherPrioritySearch, after := 3600, timer := 3600 })]

def timersSubject : Subject where
  title := "23.122: timers and room in the lists"
  members := [⟨searchTimerRange.watch⟩, ⟨searchTimerValue.watch⟩, ⟨neverBelowMinimum.watch⟩, ⟨nonLspTimer.watch⟩,
    ⟨timerBounds.watch⟩, ⟨roomInTheLists.watch⟩, ⟨firstAttempt.watch⟩, ⟨followingAttempts.watch⟩]
  scenario := timersScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
