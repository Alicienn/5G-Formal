import FiveG.Nas.Mobility.Vocabulary

/-! The periodic registration update timer, the mobile reachable timer, the de-registration timers and T3502 (24.501 5.3.7, 5.3.8). -/
namespace FiveG.Nas

def amfStartsNon3gppImplicitCases : List StepCase :=
  [([registeredNon3gpp], [], [starts non3gppImplicitTimer])]

/-- When the N1 NAS signalling connection over non-3GPP access is released, the AMF starts the non-3GPP implicit de-registration timer of a UE registered over non-3GPP access. -/
abbrev amfStartsNon3gppImplicit : Rule (Step non3gppReleased) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStartsNon3gppImplicitCases
  demands x := x.done = true
  respected := { facts := [(registeredNon3gpp, true)], deed := starts non3gppImplicitTimer, done := true }
  broken := { facts := [(registeredNon3gpp, true)], deed := starts non3gppImplicitTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStartsNon3gppImplicit.watch : Watch amfStartsNon3gppImplicit where read := fun es => onlyAbout (amfStartsNon3gppImplicitCases.flatMap (·.2.2)) (networkSteps non3gppReleased .whole es)

def ueStartsNon3gppTimerCases : List StepCase :=
  [([registeredNon3gpp], [], [resets non3gppDeregTimer, starts non3gppDeregTimer])]

/-- Then the UE registered over non-3GPP access resets and starts the non-3GPP de-registration timer. -/
abbrev ueStartsNon3gppTimer : Rule (Step non3gppReleased) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsNon3gppTimerCases
  demands x := x.done = true
  respected := { facts := [(registeredNon3gpp, true)], deed := resets non3gppDeregTimer, done := true }
  broken := { facts := [(registeredNon3gpp, true)], deed := resets non3gppDeregTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsNon3gppTimer.watch : Watch ueStartsNon3gppTimer where read := fun es => onlyAbout (ueStartsNon3gppTimerCases.flatMap (·.2.2)) (ueSteps non3gppReleased .whole es)

def stopsNon3gppTimerCases : List StepCase :=
  [([runs non3gppDeregTimer], [], [stops non3gppDeregTimer])]

/-- The non-3GPP de-registration timer is stopped when the UE enters 5GMM-CONNECTED mode or 5GMM-DEREGISTERED over non-3GPP access, and when a NAS signalling connection over non-3GPP access is established. -/
abbrev stopsNon3gppTimer : Rule (Step entersNon3gppConnectedOrDeregistered) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsNon3gppTimerCases
  demands x := x.done = true
  respected := { facts := [((runs non3gppDeregTimer), true)], deed := stops non3gppDeregTimer, done := true }
  broken := { facts := [((runs non3gppDeregTimer), true)], deed := stops non3gppDeregTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsNon3gppTimer.watch : Watch stopsNon3gppTimer where read := fun es => onlyAbout (stopsNon3gppTimerCases.flatMap (·.2.2)) (ueSteps entersNon3gppConnectedOrDeregistered .whole es)

/-- The cases of `stopsNon3gppTimerOnConnection`.
Differs: FiveG.Nas.stopsNon3gppTimerCases, the same cases for another rule -/
def stopsNon3gppTimerOnConnectionCases : List StepCase :=
  [([runs non3gppDeregTimer], [], [stops non3gppDeregTimer])]

/-- The same when a NAS signalling connection over non-3GPP access is established. -/
abbrev stopsNon3gppTimerOnConnection : Rule (Step non3gppConnectionEstablished) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsNon3gppTimerOnConnectionCases
  demands x := x.done = true
  respected := { facts := [((runs non3gppDeregTimer), true)], deed := stops non3gppDeregTimer, done := true }
  broken := { facts := [((runs non3gppDeregTimer), true)], deed := stops non3gppDeregTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsNon3gppTimerOnConnection.watch : Watch stopsNon3gppTimerOnConnection where read := fun es => onlyAbout (stopsNon3gppTimerOnConnectionCases.flatMap (·.2.2)) (ueSteps non3gppConnectionEstablished .whole es)

def non3gppImplicitLongerCases : List StepCase :=
  [([], [], [implicitNotLonger])]

/-- The non-3GPP implicit de-registration timer is longer than the non-3GPP de-registration timer. -/
abbrev non3gppImplicitLonger : Rule (Step setsTimerValues) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase non3gppImplicitLongerCases
  demands x := x.done = false
  respected := { facts := [], deed := implicitNotLonger, done := false }
  broken := { facts := [], deed := implicitNotLonger, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "the AMF does not send the value of its non-3GPP implicit de-registration timer"
def non3gppImplicitLonger.watch : Watch non3gppImplicitLonger where read := fun es => onlyAbout (non3gppImplicitLongerCases.flatMap (·.2.2)) (networkSteps setsTimerValues .whole es)

def appliesT3512Cases : List StepCase :=
  [([], [t3512Deactivated], [appliesT3512InTaiList])]

/-- The UE applies the T3512 value of the REGISTRATION ACCEPT in all tracking areas of its TAI list until a new value is received. -/
abbrev appliesT3512 : Rule (Step getsT3512) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesT3512Cases
  demands x := x.done = true
  respected := { facts := [(t3512Deactivated, false)], deed := appliesT3512InTaiList, done := true }
  broken := { facts := [(t3512Deactivated, false)], deed := appliesT3512InTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesT3512.watch : Watch appliesT3512 where read := fun es => onlyAbout (appliesT3512Cases.flatMap (·.2.2)) (ueSteps getsT3512 .whole es)

def noPeriodicWhenDeactivatedCases : List StepCase :=
  [([t3512Off], [], [periodicUpdate]),
   ([onlyNon3gppRegistered], [], [periodicUpdate])]

/-- With T3512 deactivated or zero, or registered over non-3GPP access only, the UE performs no periodic registration update. -/
abbrev noPeriodicWhenDeactivated : Rule (Step periodicMoment) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPeriodicWhenDeactivatedCases
  demands x := x.done = false
  respected := { facts := [(t3512Off, true)], deed := periodicUpdate, done := false }
  broken := { facts := [(t3512Off, true)], deed := periodicUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPeriodicWhenDeactivated.watch : Watch noPeriodicWhenDeactivated where read := fun es => onlyAbout (noPeriodicWhenDeactivatedCases.flatMap (·.2.2)) (ueSteps periodicMoment .whole es)

def t3512StartsInIdleCases : List StepCase :=
  [([], [strictlyPeriodicIndicated], [resets t3512, starts t3512])]

/-- Without strictly periodic registration timer, T3512 is reset and started with its initial value when the UE changes to 5GMM-IDLE mode over 3GPP access. -/
abbrev t3512StartsInIdle : Rule (Step toIdleOver3gpp) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3512StartsInIdleCases
  demands x := x.done = true
  respected := { facts := [(strictlyPeriodicIndicated, false)], deed := resets t3512, done := true }
  broken := { facts := [(strictlyPeriodicIndicated, false)], deed := resets t3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3512StartsInIdle.watch : Watch t3512StartsInIdle where read := fun es => onlyAbout (t3512StartsInIdleCases.flatMap (·.2.2)) (ueSteps toIdleOver3gpp .whole es)

def t3512StopsOutOfIdleCases : List StepCase :=
  [([runs t3512], [strictlyPeriodicIndicated], [stops t3512])]

/-- Without strictly periodic registration timer, T3512 is stopped when the UE enters 5GMM-CONNECTED mode or 5GMM-DEREGISTERED over 3GPP access; with it, only on entry into 5GMM-DEREGISTERED. -/
abbrev t3512StopsOutOfIdle : Rule (Step entersConnectedOrDeregistered3gpp) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3512StopsOutOfIdleCases
  demands x := x.done = true
  respected := { facts := [((runs t3512), true), (strictlyPeriodicIndicated, false)], deed := stops t3512, done := true }
  broken := { facts := [((runs t3512), true), (strictlyPeriodicIndicated, false)], deed := stops t3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3512StopsOutOfIdle.watch : Watch t3512StopsOutOfIdle where read := fun es => onlyAbout (t3512StopsOutOfIdleCases.flatMap (·.2.2)) (ueSteps entersConnectedOrDeregistered3gpp .whole es)

def strictT3512AfterRegistrationCases : List StepCase :=
  [([strictlyPeriodicIndicated], [], [starts t3512])]

/-- With strictly periodic registration timer, T3512 is started with its initial value after the completion of the registration procedure. -/
abbrev strictT3512AfterRegistration : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase strictT3512AfterRegistrationCases
  demands x := x.done = true
  respected := { facts := [(strictlyPeriodicIndicated, true)], deed := starts t3512, done := true }
  broken := { facts := [(strictlyPeriodicIndicated, true)], deed := starts t3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictT3512AfterRegistration.watch : Watch strictT3512AfterRegistration where read := fun es => onlyAbout (strictT3512AfterRegistrationCases.flatMap (·.2.2)) (ueSteps completesRegistration .whole es)

def strictT3512KeptCases : List StepCase :=
  [([strictlyPeriodicIndicated], [], [stops t3512, resets t3512])]

/-- With it, the UE neither stops nor resets T3512 when it enters 5GMM-CONNECTED mode or changes to 5GMM-IDLE mode. -/
abbrev strictT3512Kept : Rule (Step toIdleOver3gpp) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase strictT3512KeptCases
  demands x := x.done = false
  respected := { facts := [(strictlyPeriodicIndicated, true)], deed := stops t3512, done := false }
  broken := { facts := [(strictlyPeriodicIndicated, true)], deed := stops t3512, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictT3512Kept.watch : Watch strictT3512Kept where read := fun es => onlyAbout (strictT3512KeptCases.flatMap (·.2.2)) (ueSteps toIdleOver3gpp .whole es)

def strictT3512KeptWhenConnectedCases : List StepCase :=
  [([strictlyPeriodicIndicated], [entersDeregistered3gpp], [stops t3512, resets t3512])]

/-- Nor when it enters 5GMM-CONNECTED mode. -/
abbrev strictT3512KeptWhenConnected : Rule (Step entersConnectedOrDeregistered3gpp) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase strictT3512KeptWhenConnectedCases
  demands x := x.done = false
  respected := { facts := [(strictlyPeriodicIndicated, true), (entersDeregistered3gpp, false)], deed := stops t3512, done := false }
  broken := { facts := [(strictlyPeriodicIndicated, true), (entersDeregistered3gpp, false)], deed := stops t3512, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictT3512KeptWhenConnected.watch : Watch strictT3512KeptWhenConnected where read := fun es => onlyAbout (strictT3512KeptWhenConnectedCases.flatMap (·.2.2)) (ueSteps entersConnectedOrDeregistered3gpp .whole es)

def t3512ExpiryCases : List StepCase :=
  [([registeredForEmergency], [], [deregistersLocally]),
   ([], [registeredForEmergency, notIdle3gpp, notNormalNorNonAllowed], [periodicUpdate]),
   ([notNormalNorNonAllowed], [registeredForEmergency], [periodicDelayed]),
   ([strictlyPeriodicIndicated, notIdle3gpp], [registeredForEmergency], [resets t3512, starts t3512])]

/-- When T3512 expires: a UE registered for emergency services performs no periodic registration update and de-registers locally; otherwise, in 5GMM-IDLE mode over 3GPP access, in 5GMM-REGISTERED.NORMAL-SERVICE or NON-ALLOWED-SERVICE, it performs the periodic registration update, and in another state it delays it until it returns there; with strictly periodic registration timer, a UE not in 5GMM-IDLE mode resets and restarts T3512. -/
abbrev t3512Expiry : Rule (Step (expires t3512)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3512ExpiryCases
  demands x := x.done = true
  respected := { facts := [(registeredForEmergency, true)], deed := deregistersLocally, done := true }
  broken := { facts := [(registeredForEmergency, true)], deed := deregistersLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3512Expiry.watch : Watch t3512Expiry where read := fun es => onlyAbout (t3512ExpiryCases.flatMap (·.2.2)) (ueSteps (expires t3512) .whole es)

def noPeriodicForEmergencyCases : List StepCase :=
  [([registeredForEmergency], [], [periodicUpdate])]

/-- A UE registered for emergency services does not initiate a periodic registration update at the expiry of T3512. -/
abbrev noPeriodicForEmergency : Rule (Step (expires t3512)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPeriodicForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(registeredForEmergency, true)], deed := periodicUpdate, done := false }
  broken := { facts := [(registeredForEmergency, true)], deed := periodicUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPeriodicForEmergency.watch : Watch noPeriodicForEmergency where read := fun es => onlyAbout (noPeriodicForEmergencyCases.flatMap (·.2.2)) (ueSteps (expires t3512) .whole es)

def mayReregisterAfterEmergencyCases : List StepCase :=
  [([], [], [regainsNormalService])]

/-- Camping on a suitable cell, it may register again to regain normal service. -/
abbrev mayReregisterAfterEmergency : Rule (Step emergencyRegisteredSuitable) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReregisterAfterEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := regainsNormalService, done := true }
  broken := { facts := [], deed := regainsNormalService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReregisterAfterEmergency.watch : Watch mayReregisterAfterEmergency where read := fun es => onlyAbout (mayReregisterAfterEmergencyCases.flatMap (·.2.2)) (ueSteps emergencyRegisteredSuitable .whole es)

def reachableTimerValueCases : List StepCase :=
  [([], [registeredForEmergency], [reachableLonger]),
   ([registeredForEmergency], [], [reachableEqual])]

/-- The AMF gives the mobile reachable timer a value longer than T3512 for a UE not registered for emergency services, and equal to T3512 for one registered for emergency services. -/
abbrev reachableTimerValue : Rule (Step setsTimerValues) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase reachableTimerValueCases
  demands x := x.done = true
  respected := { facts := [(registeredForEmergency, false)], deed := reachableLonger, done := true }
  broken := { facts := [(registeredForEmergency, false)], deed := reachableLonger, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "the AMF does not send the value of its mobile reachable timer"
def reachableTimerValue.watch : Watch reachableTimerValue where read := fun es => onlyAbout (reachableTimerValueCases.flatMap (·.2.2)) (networkSteps setsTimerValues .whole es)

def reachableTimerOnReleaseCases : List StepCase :=
  [([], [], [resets reachableTimer, starts reachableTimer])]

/-- When the AMF releases the NAS signalling connection, it resets and starts the mobile reachable timer. -/
abbrev reachableTimerOnRelease : Rule (Step amfReleases) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase reachableTimerOnReleaseCases
  demands x := x.done = true
  respected := { facts := [], deed := resets reachableTimer, done := true }
  broken := { facts := [], deed := resets reachableTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachableTimerOnRelease.watch : Watch reachableTimerOnRelease where read := fun es => onlyAbout (reachableTimerOnReleaseCases.flatMap (·.2.2)) (networkSteps amfReleases .whole es)

def timersStopOnConnectionCases : List StepCase :=
  [([runs reachableTimer], [], [stops reachableTimer]),
   ([runs implicitTimer], [], [stops implicitTimer])]

/-- When a NAS signalling connection is established for the UE, the AMF stops the mobile reachable timer and the implicit de-registration timer. -/
abbrev timersStopOnConnection : Rule (Step nasConnectionEstablished) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase timersStopOnConnectionCases
  demands x := x.done = true
  respected := { facts := [((runs reachableTimer), true)], deed := stops reachableTimer, done := true }
  broken := { facts := [((runs reachableTimer), true)], deed := stops reachableTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStopOnConnection.watch : Watch timersStopOnConnection where read := fun es => onlyAbout (timersStopOnConnectionCases.flatMap (·.2.2)) (networkSteps nasConnectionEstablished .whole es)

def non3gppImplicitStopsCases : List StepCase :=
  [([runs non3gppImplicitTimer], [], [stops non3gppImplicitTimer])]

/-- When a NAS signalling connection over non-3GPP access is established, the AMF stops the non-3GPP implicit de-registration timer. -/
abbrev non3gppImplicitStops : Rule (Step non3gppConnectionEstablished) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase non3gppImplicitStopsCases
  demands x := x.done = true
  respected := { facts := [((runs non3gppImplicitTimer), true)], deed := stops non3gppImplicitTimer, done := true }
  broken := { facts := [((runs non3gppImplicitTimer), true)], deed := stops non3gppImplicitTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppImplicitStops.watch : Watch non3gppImplicitStops where read := fun es => onlyAbout (non3gppImplicitStopsCases.flatMap (·.2.2)) (networkSteps non3gppConnectionEstablished .whole es)

def reachableExpiryCases : List StepCase :=
  [([registeredForEmergency], [], [deregistersLocally]),
   ([], [registeredForEmergency], [starts implicitTimer])]

/-- When the mobile reachable timer expires, the AMF de-registers locally a UE registered for emergency services, and otherwise starts the implicit de-registration timer over 3GPP access. -/
abbrev reachableExpiry : Rule (Step (expires reachableTimer)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase reachableExpiryCases
  demands x := x.done = true
  respected := { facts := [(registeredForEmergency, true)], deed := deregistersLocally, done := true }
  broken := { facts := [(registeredForEmergency, true)], deed := deregistersLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachableExpiry.watch : Watch reachableExpiry where read := fun es => onlyAbout (reachableExpiryCases.flatMap (·.2.2)) (networkSteps (expires reachableTimer) .whole es)

def implicitTimerWithMicoCases : List StepCase :=
  [([micoAsActive], [], [starts implicitTimer])]

/-- When MICO mode is active, the AMF starts the 3GPP implicit de-registration timer as soon as the UE goes to 5GMM-IDLE mode over 3GPP access. -/
abbrev implicitTimerWithMico : Rule (Step entersIdle) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase implicitTimerWithMicoCases
  demands x := x.done = true
  respected := { facts := [(micoAsActive, true)], deed := starts implicitTimer, done := true }
  broken := { facts := [(micoAsActive, true)], deed := starts implicitTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitTimerWithMico.watch : Watch implicitTimerWithMico where read := fun es => onlyAbout (implicitTimerWithMicoCases.flatMap (·.2.2)) (networkSteps entersIdle .whole es)

def implicitExpiryCases : List StepCase :=
  [([], [], [deregistersImplicitly])]

/-- When the implicit de-registration timer expires before the UE contacts the network, the network de-registers the UE implicitly. -/
abbrev implicitExpiry : Rule (Step (expires implicitTimer)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase implicitExpiryCases
  demands x := x.done = true
  respected := { facts := [], deed := deregistersImplicitly, done := true }
  broken := { facts := [], deed := deregistersImplicitly, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitExpiry.watch : Watch implicitExpiry where read := fun es => onlyAbout (implicitExpiryCases.flatMap (·.2.2)) (networkSteps (expires implicitTimer) .whole es)

def non3gppImplicitExpiryCases : List StepCase :=
  [([], [], [deregistersImplicitly, enteredDeregisteredNon3gpp])]

/-- When the non-3GPP implicit de-registration timer expires, the network de-registers the UE implicitly and enters 5GMM-DEREGISTERED over non-3GPP access for it. -/
abbrev non3gppImplicitExpiry : Rule (Step (expires non3gppImplicitTimer)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase non3gppImplicitExpiryCases
  demands x := x.done = true
  respected := { facts := [], deed := deregistersImplicitly, done := true }
  broken := { facts := [], deed := deregistersImplicitly, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppImplicitExpiry.watch : Watch non3gppImplicitExpiry where read := fun es => onlyAbout (non3gppImplicitExpiryCases.flatMap (·.2.2)) (networkSteps (expires non3gppImplicitTimer) .whole es)

def non3gppDeregExpiryCases : List StepCase :=
  [([], [], [enteredDeregisteredNon3gpp])]

/-- When the non-3GPP de-registration timer expires, the UE enters 5GMM-DEREGISTERED over non-3GPP access. -/
abbrev non3gppDeregExpiry : Rule (Step (expires non3gppDeregTimer)) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase non3gppDeregExpiryCases
  demands x := x.done = true
  respected := { facts := [], deed := enteredDeregisteredNon3gpp, done := true }
  broken := { facts := [], deed := enteredDeregisteredNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppDeregExpiry.watch : Watch non3gppDeregExpiry where read := fun es => onlyAbout (non3gppDeregExpiryCases.flatMap (·.2.2)) (ueSteps (expires non3gppDeregTimer) .whole es)

def timersCoverT3346Cases : List StepCase :=
  [([t3346OverT3512], [deregistrationFor "3GPP access"], [sumOverT3346]),
   ([t3346OverNon3gppTimer], [deregistrationFor "Non-3GPP access"], [implicitPlus8])]

/-- Giving T3346 in a DEREGISTRATION REQUEST for non-3GPP access, a REGISTRATION REJECT of a mobility and periodic registration update or a SERVICE REJECT, longer than T3512, the AMF makes the mobile reachable timer and the implicit de-registration timer add up to more than T3346; giving it in a DEREGISTRATION REQUEST for 3GPP access or in those rejects, longer than the non-3GPP de-registration timer, it sets the non-3GPP implicit de-registration timer to T3346 plus 8 minutes. -/
abbrev timersCoverT3346 : Rule (Step givesT3346Long) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase timersCoverT3346Cases
  demands x := x.done = true
  respected := { facts := [(t3346OverT3512, true), ((deregistrationFor "3GPP access"), false)], deed := sumOverT3346, done := true }
  broken := { facts := [(t3346OverT3512, true), ((deregistrationFor "3GPP access"), false)], deed := sumOverT3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "the AMF does not send the values of its timers"
def timersCoverT3346.watch : Watch timersCoverT3346 where read := fun es => onlyAbout (timersCoverT3346Cases.flatMap (·.2.2)) (networkSteps givesT3346Long .whole es)

def deregTimerCoversT3346Cases : List StepCase :=
  [([t3346OverNon3gppTimer], [deregistrationFor "Non-3GPP access"], [deregTimerPlus4])]

/-- Given T3346 in a DEREGISTRATION REQUEST for 3GPP access, a REGISTRATION REJECT of a mobility and periodic registration update or a SERVICE REJECT, longer than the non-3GPP de-registration timer, the UE sets this timer to T3346 plus 4 minutes. -/
abbrev deregTimerCoversT3346 : Rule (Step getsT3346Long) where
  sources := [⟨"24.501", "5.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deregTimerCoversT3346Cases
  demands x := x.done = true
  respected := { facts := [(t3346OverNon3gppTimer, true), ((deregistrationFor "Non-3GPP access"), false)], deed := deregTimerPlus4, done := true }
  broken := { facts := [(t3346OverNon3gppTimer, true), ((deregistrationFor "Non-3GPP access"), false)], deed := deregTimerPlus4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregTimerCoversT3346.watch : Watch deregTimerCoversT3346 where read := fun es => onlyAbout (deregTimerCoversT3346Cases.flatMap (·.2.2)) (ueSteps getsT3346Long .whole es)

def appliesT3502Cases : List StepCase :=
  [([inRegistrationAcceptMessage, t3502Given], [t3502DeactivatedGiven], [appliesT3502InArea]),
   ([inInitialRejectProtected], [t3502DeactivatedGiven], [appliesT3502Protected])]

/-- The UE applies the T3502 value of a REGISTRATION ACCEPT in all tracking areas of its registration area until a new value comes; that of an integrity protected REGISTRATION REJECT of an initial registration until a new one comes with integrity protection or a new PLMN or SNPN is selected. -/
abbrev appliesT3502 : Rule (Step getsT3502) where
  sources := [⟨"24.501", "5.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesT3502Cases
  demands x := x.done = true
  respected := { facts := [(inRegistrationAcceptMessage, true), (t3502Given, true), (t3502DeactivatedGiven, false)], deed := appliesT3502InArea, done := true }
  broken := { facts := [(inRegistrationAcceptMessage, true), (t3502Given, true), (t3502DeactivatedGiven, false)], deed := appliesT3502InArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesT3502.watch : Watch appliesT3502 where read := fun es => onlyAbout (appliesT3502Cases.flatMap (·.2.2)) (ueSteps getsT3502 .whole es)

def defaultT3502Cases : List StepCase :=
  [([unprotectedT3502Reject], [], [usesDefaultT3502]),
   ([inRegistrationAcceptMessage], [t3502Given, periodicRequested], [usesDefaultT3502]),
   ([t3502DeactivatedGiven], [], [usesDefaultT3502])]

/-- The UE uses the default value of T3502 when a REGISTRATION REJECT of an initial registration gives it without integrity protection; when a REGISTRATION ACCEPT gives none and the registration was not periodic; when it has no stored value; when the network says it is deactivated; and when, in a new PLMN outside the equivalent PLMNs or a new SNPN, its registrations failed with the registration attempt counter at 5. -/
abbrev defaultT3502 : Rule (Step getsT3502) where
  sources := [⟨"24.501", "5.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase defaultT3502Cases
  demands x := x.done = true
  respected := { facts := [(unprotectedT3502Reject, true)], deed := usesDefaultT3502, done := true }
  broken := { facts := [(unprotectedT3502Reject, true)], deed := usesDefaultT3502, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultT3502.watch : Watch defaultT3502 where read := fun es => onlyAbout (defaultT3502Cases.flatMap (·.2.2)) (ueSteps getsT3502 .whole es)

def defaultT3502OtherwiseCases : List StepCase :=
  [([noStoredT3502], [], [usesDefaultT3502]),
   ([newNetworkFiveFailures], [], [usesDefaultT3502])]

/-- The UE uses the default value of T3502 when it has no stored value, and in a new PLMN that is not equivalent or a new SNPN when its registration attempt counter is at 5 after a failed initial registration without a REGISTRATION REJECT from there, or after a failed mobility and periodic registration update. -/
abbrev defaultT3502Otherwise : Rule (Step t3502Moment) where
  sources := [⟨"24.501", "5.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase defaultT3502OtherwiseCases
  demands x := x.done = true
  respected := { facts := [(noStoredT3502, true)], deed := usesDefaultT3502, done := true }
  broken := { facts := [(noStoredT3502, true)], deed := usesDefaultT3502, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultT3502Otherwise.watch : Watch defaultT3502Otherwise where read := fun es => onlyAbout (defaultT3502OtherwiseCases.flatMap (·.2.2)) (ueSteps t3502Moment .whole es)

end FiveG.Nas
