import FiveG.Nas.General.Vocabulary
import FiveG.Nas.Mobility.Vocabulary

/-! What MICO mode and T3346 exclude (24.501 5.3.6, 5.3.9) -/
namespace FiveG.Nas

def micoAtStake := mmCause "the UE could deactivate its AS layer and activate MICO mode"
def activeTimeReceived := fact "one that received a T3324 value in the last registration"
def t3324JustExpired := fact "one whose T3324 has just expired"
def micoAnswered := mmCause "the network accepts a registration, as far as MICO mode is concerned"
def micoWasAsked := fact "answering a UE that asked for MICO mode"
def strictTimerSaid := fact "answering a UE that said that it supports the strictly periodic registration timer"
def sendsMicoIndication := mmDeed "gives a MICO indication"
def saysStrictTimerThere := mmDeed "says in the MICO indication that the strictly periodic registration timer is supported"
def asksMicoTimers := mmCause "the UE asks for the timer values of MICO mode in a registration request"
def givesActiveTimeThere := fact "including an active time value in its request"
def micoStarts := mmCause "MICO mode is activated, as far as the timers of searches and places are concerned"
def stopsSearchTimers := mmDeed "stops one of the timers T, TF, TG, TS, TSENSE and TNSU, or a timer of an entry of the lists of PLMNs or LSP PLMNs not allowed to operate at the present UE location"
def congestedAmfRejects := mmCause "the AMF sends a 5GMM reject message while general NAS level congestion control is active"
def putsT3346InReject := mmDeed "includes a value of T3346 in this message"
def wantsMmProcedure := mmCause "the UE wants to initiate a 5GMM procedure, as far as T3346 is concerned"
def t3346Bars := fact "one whose T3346 is running or deactivated"
def sgcEmergency := fact "in need of signalling for emergency services or emergency services fallback"
def coverageReport := fact "in need to report unavailability information for discontinuous coverage"
def exemptByProcedure := fact "in one of the cases in which the clause of this procedure lets it start the procedure while T3346 runs"
def startsMmProcedure := mmDeed "initiates this procedure"

def micoOnlyInThoseCasesCases : List StepCase :=
  [([], [normalOrNonAllowed], [activatesMicoNoCell]),
   ([], [idleMode3gpp, t3324JustExpired], [activatesMicoNoCell]),
   ([activeTimeReceived], [t3324JustExpired], [activatesMicoNoCell])]

/-- The UE activates MICO mode only in 5GMM-IDLE mode over 3GPP access without a T3324 value received, or when T3324 expires; in both cases only in 5GMM-REGISTERED.NORMAL-SERVICE or 5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
abbrev micoOnlyInThoseCases : Rule (Step micoAtStake) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoOnlyInThoseCasesCases
  demands x := x.done = false
  respected := { facts := [(normalOrNonAllowed, false)], deed := activatesMicoNoCell, done := false }
  broken := { facts := [(normalOrNonAllowed, false)], deed := activatesMicoNoCell, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoOnlyInThoseCases.watch : Watch micoOnlyInThoseCases where read := fun es => onlyAbout (micoOnlyInThoseCasesCases.flatMap (·.2.2)) (ueSteps micoAtStake .whole es)

def micoOnlyWhenAskedCases : List StepCase :=
  [([], [micoWasAsked], [sendsMicoIndication]),
   ([], [strictTimerSaid], [saysStrictTimerThere])]

/-- The network gives no MICO indication to a UE that did not ask for MICO mode, and does not say in it that the strictly periodic registration timer is supported to a UE that did not say that it supports it. -/
abbrev micoOnlyWhenAsked : Rule (Step micoAnswered) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase micoOnlyWhenAskedCases
  demands x := x.done = false
  respected := { facts := [(micoWasAsked, false)], deed := sendsMicoIndication, done := false }
  broken := { facts := [(micoWasAsked, false)], deed := sendsMicoIndication, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoOnlyWhenAsked.watch : Watch micoOnlyWhenAsked where read := fun es => onlyAbout (micoOnlyWhenAskedCases.flatMap (·.2.2)) (networkSteps micoAnswered .whole es)

def t3512OnlyWithActiveTimeCases : List StepCase :=
  [([], [givesActiveTimeThere], [asksT3512Value])]

/-- The UE asks for a particular T3512 value for MICO mode, in the Requested T3512 value IE, only together with an active time value. -/
abbrev t3512OnlyWithActiveTime : Rule (Step asksMicoTimers) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3512OnlyWithActiveTimeCases
  demands x := x.done = false
  respected := { facts := [(givesActiveTimeThere, false)], deed := asksT3512Value, done := false }
  broken := { facts := [(givesActiveTimeThere, false)], deed := asksT3512Value, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3512OnlyWithActiveTime.watch : Watch t3512OnlyWithActiveTime where read := fun es => onlyAbout (t3512OnlyWithActiveTimeCases.flatMap (·.2.2)) (ueSteps asksMicoTimers .whole es)

def micoKeepsSearchTimersCases : List StepCase :=
  [([], [], [stopsSearchTimers])]

/-- When MICO mode is activated, the UE does not stop the timers of its network searches, T, TF, TG, TS, TSENSE and TNSU, nor those of the entries of the lists of PLMNs and LSP PLMNs not allowed to operate at the present UE location. -/
abbrev micoKeepsSearchTimers : Rule (Step micoStarts) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoKeepsSearchTimersCases
  demands x := x.done = false
  respected := { facts := [], deed := stopsSearchTimers, done := false }
  broken := { facts := [], deed := stopsSearchTimers, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoKeepsSearchTimers.watch : Watch micoKeepsSearchTimers where read := fun es => onlyAbout (micoKeepsSearchTimersCases.flatMap (·.2.2)) (ueSteps micoStarts .whole es)

def mayGiveT3346InRejectCases : List StepCase :=
  [([], [], [putsT3346InReject])]

/-- While general NAS level congestion control is active, the AMF may include a T3346 value in its 5GMM reject messages. -/
abbrev mayGiveT3346InReject : Rule (Step congestedAmfRejects) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveT3346InRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := putsT3346InReject, done := true }
  broken := { facts := [], deed := putsT3346InReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveT3346InReject.watch : Watch mayGiveT3346InReject where read := fun es => onlyAbout (mayGiveT3346InRejectCases.flatMap (·.2.2)) (networkSteps congestedAmfRejects .whole es)

def t3346BarsProceduresCases : List StepCase :=
  [([t3346Bars], [highPriority, sgcEmergency, coverageReport, exemptByProcedure], [startsMmProcedure])]

/-- While T3346 runs or is deactivated, the UE initiates a 5GMM procedure only if it is configured for high priority access, needs signalling for emergency services or emergency services fallback, reports unavailability for discontinuous coverage, or is in an exception that the clause of this procedure gives. -/
abbrev t3346BarsProcedures : Rule (Step wantsMmProcedure) where
  sources := [⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3346BarsProceduresCases
  demands x := x.done = false
  respected := { facts := [(t3346Bars, true), (highPriority, false), (sgcEmergency, false), (coverageReport, false), (exemptByProcedure, false)], deed := startsMmProcedure, done := false }
  broken := { facts := [(t3346Bars, true), (highPriority, false), (sgcEmergency, false), (coverageReport, false), (exemptByProcedure, false)], deed := startsMmProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3346BarsProcedures.watch : Watch t3346BarsProcedures where read := fun es => onlyAbout (t3346BarsProceduresCases.flatMap (·.2.2)) (ueSteps wantsMmProcedure .whole es)

end FiveG.Nas
