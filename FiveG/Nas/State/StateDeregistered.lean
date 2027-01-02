import FiveG.Nas.State.States

/-! What the UE does in each substate of 5GMM-DEREGISTERED (24.501 5.2.2.3). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## In the substates of 5GMM-DEREGISTERED -/

def inNormalDereg := genCause "the UE in 5GMM-DEREGISTERED.NORMAL-SERVICE may have to register"
def inLimitedDereg := genCause "the UE in 5GMM-DEREGISTERED.LIMITED-SERVICE may have to register"
def attemptingEvent3gpp := genCause "an event reaches the UE in 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION over 3GPP access"
def attemptingEventNon := genCause "an event reaches the UE in 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION over non-3GPP access"
def inSearchDereg := genCause "the UE is in 5GMM-DEREGISTERED.PLMN-SEARCH"
def inNoSupi := genCause "the UE in 5GMM-DEREGISTERED.NO-SUPI wants a service"
def inNoCellDereg := genCause "the UE is in 5GMM-DEREGISTERED.NO-CELL-AVAILABLE"
def inRegistrationNeeded := genCause "the UE is in 5GMM-DEREGISTERED.INITIAL-REGISTRATION-NEEDED"
def t3346Expired := fact "with timer T3346 just expired"
def t3502Expired := fact "with timer T3502 just expired"
def t3511Expired := fact "with timer T3511 just expired"
def highPriorityPlmn := fact "configured for high priority access in the selected PLMN"
def highPrioritySnpn := fact "configured for high priority access in the selected SNPN"
def cellGivesNormal := fact "entering a cell that provides normal service"
def newNetwork := fact "entering a new PLMN or SNPN"
def equivalentToTimerNetwork := fact "in a network equivalent to the one where it started timer T3346"
def taiIsNew := fact "with a current TAI that has changed"
def statusNotUpdated := fact "with 5GS update status 5U2 NOT UPDATED"
def exceptionalData := fact "in possession of exceptional event data of the upper layers that it may send by exception data reporting"
def t3346ForException := fact "with timer T3346 already running for MO exception data"
def wantsEmergencySession := fact "asked by the upper layers for an emergency PDU session"
def fasterRecovery := fact "supporting faster service recovery and configured for it in N1 mode"
def enteredByFailureInitial := fact "in this state because of the abnormal case d1 or e of 5.5.1.2.7"
def shortEvent := fact "detecting the ShortTimerEvent"
def stopsLeft := fact "with fewer attempts to stop T3511 than MaxNumShortTimerStop"
def longEvent := fact "detecting the LongTimerEvent"
def registersLeft := fact "with fewer registrations while T3502 runs than MaxNumLongTimerReg"
def networkSelected := fact "having selected a new PLMN or SNPN"
def newPlmnSelected := fact "having selected a new PLMN"
def cellFound := fact "having found a cell"
def registrationStillNeeded := fact "still needing its registration"
def accessAllowed := fact "in a selected cell where its access is allowed"
def startsEmergencyRegistration := genDeed "initiates an initial registration procedure for emergency services"
def registersWithTypeInitial := genDeed "initiates an initial registration procedure with the type initial registration, for an emergency PDU session"
def countsStop := genDeed "increments the counter of attempts to stop T3511"
def countsRegistration := genDeed "increments the counter of attempts to register while T3502 is running"
def selectsNetwork := genDeed "performs PLMN selection or SNPN selection"
def resetsAttempts := genDeed "resets the registration attempt counter"
def choosesSubstateOfCell := genDeed "chooses the substate that suits the cell found"
def performsCellSelection := genDeed "performs cell selection"

def normalRegistersCases : List StepCase :=
  [([], [runs "T3346"], [startsInitialRegistration]),
   ([t3346Expired], [], [startsInitialRegistration])]

/-- In NORMAL-SERVICE the UE initiates an initial registration procedure when T3346 does not run, or else when it expires. -/
abbrev normalRegisters : Rule (Step inNormalDereg) where
  sources := [⟨"24.501", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase normalRegistersCases
  demands x := x.done = true
  respected := { facts := [(runs "T3346", false)], deed := startsInitialRegistration, done := true }
  broken := { facts := [(runs "T3346", false)], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalRegisters.watch : Watch normalRegisters where read := fun es => onlyAbout (normalRegistersCases.flatMap (·.2.2)) (ueSteps inNormalDereg .whole es)

def normalMayRegisterEarlyCases : List StepCase :=
  [([runs "T3346", wantsEmergencyRegistration], [], [startsEmergencyRegistration]),
   ([runs "T3346", highPriorityPlmn], [], [startsInitialRegistration]),
   ([runs "T3346", highPrioritySnpn], [], [startsInitialRegistration])]

/-- In NORMAL-SERVICE, even with T3346 running, the UE may register for emergency services, and a UE configured for high priority access in the selected PLMN or SNPN may initiate an initial registration. -/
abbrev normalMayRegisterEarly : Rule (Step inNormalDereg) where
  sources := [⟨"24.501", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase normalMayRegisterEarlyCases
  demands x := x.done = true
  respected := { facts := [(runs "T3346", true), (wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [(runs "T3346", true), (wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalMayRegisterEarly.watch : Watch normalMayRegisterEarly where read := fun es => onlyAbout (normalMayRegisterEarlyCases.flatMap (·.2.2)) (ueSteps inNormalDereg .whole es)

def normalWaitsForTimerCases : List StepCase :=
  [([runs "T3346"], [t3346Expired, wantsEmergencyRegistration, highPriorityPlmn, highPrioritySnpn], [startsInitialRegistration])]

/-- In NORMAL-SERVICE, while T3346 runs, a UE that is not configured for high priority access waits for its expiry before it initiates an initial registration that is not for emergency services. -/
abbrev normalWaitsForTimer : Rule (Step inNormalDereg) where
  sources := [⟨"24.501", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase normalWaitsForTimerCases
  demands x := x.done = false
  respected := { facts := [(runs "T3346", true), (t3346Expired, false), (wantsEmergencyRegistration, false), (highPriorityPlmn, false), (highPrioritySnpn, false)], deed := startsInitialRegistration, done := false }
  broken := { facts := [(runs "T3346", true), (t3346Expired, false), (wantsEmergencyRegistration, false), (highPriorityPlmn, false), (highPrioritySnpn, false)], deed := startsInitialRegistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalWaitsForTimer.watch : Watch normalWaitsForTimer where read := fun es => onlyAbout (normalWaitsForTimerCases.flatMap (·.2.2)) (ueSteps inNormalDereg .whole es)

def limitedRegistersCases : List StepCase :=
  [([cellGivesNormal], [], [startsInitialRegistration])]

/-- In LIMITED-SERVICE the UE initiates an initial registration procedure when it enters a cell that provides normal service. -/
abbrev limitedRegisters : Rule (Step inLimitedDereg) where
  sources := [⟨"24.501", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase limitedRegistersCases
  demands x := x.done = true
  respected := { facts := [(cellGivesNormal, true)], deed := startsInitialRegistration, done := true }
  broken := { facts := [(cellGivesNormal, true)], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedRegisters.watch : Watch limitedRegisters where read := fun es => onlyAbout (limitedRegistersCases.flatMap (·.2.2)) (ueSteps inLimitedDereg .whole es)

def limitedMayRegisterForEmergencyCases : List StepCase :=
  [([], [], [startsEmergencyRegistration])]

/-- In LIMITED-SERVICE the UE may initiate an initial registration for emergency services. -/
abbrev limitedMayRegisterForEmergency : Rule (Step inLimitedDereg) where
  sources := [⟨"24.501", "5.2.2.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase limitedMayRegisterForEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedMayRegisterForEmergency.watch : Watch limitedMayRegisterForEmergency where read := fun es => onlyAbout (limitedMayRegisterForEmergencyCases.flatMap (·.2.2)) (ueSteps inLimitedDereg .whole es)

def attemptingRegistersCases : List StepCase :=
  [([t3502Expired], [], [startsInitialRegistration]),
   ([t3511Expired], [], [startsInitialRegistration]),
   ([t3346Expired], [], [startsInitialRegistration]),
   ([newNetwork, plmnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([newNetwork, snpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([newNetwork, localSnpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([newNetwork, onboardingSnpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([newNetwork, plmnNotForbidden], [equivalentToTimerNetwork, taForbidden], [startsInitialRegistration]),
   ([newNetwork, snpnNotForbidden], [equivalentToTimerNetwork, taForbidden], [startsInitialRegistration]),
   ([newNetwork, localSnpnNotForbidden], [equivalentToTimerNetwork, taForbidden], [startsInitialRegistration]),
   ([newNetwork, onboardingSnpnNotForbidden], [equivalentToTimerNetwork, taForbidden], [startsInitialRegistration]),
   ([taiIsNew, plmnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([taiIsNew, snpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([taiIsNew, localSnpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([taiIsNew, onboardingSnpnNotForbidden], [runs "T3346", taForbidden], [startsInitialRegistration]),
   ([statusNotUpdated], [runs "T3511", runs "T3502", runs "T3346"], [startsInitialRegistration])]

/-- In ATTEMPTING-REGISTRATION over 3GPP access the UE initiates an initial registration at the expiry of T3502, T3511 or T3346; when it enters a new PLMN or SNPN, or, without T3346 running, when its TAI changes, unless the network or the tracking area is in a forbidden list that applies, or T3346 runs and the new network is equivalent to the one where it started; and when its update status is 5U2 and none of the three timers runs. -/
abbrev attemptingRegisters : Rule (Step attemptingEvent3gpp) where
  sources := [⟨"24.501", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase attemptingRegistersCases
  demands x := x.done = true
  respected := { facts := [(t3502Expired, true)], deed := startsInitialRegistration, done := true }
  broken := { facts := [(t3502Expired, true)], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingRegisters.watch : Watch attemptingRegisters where read := fun es => onlyAbout (attemptingRegistersCases.flatMap (·.2.2)) (ueSteps attemptingEvent3gpp .whole es)

def attemptingMayRegisterCases : List StepCase :=
  [([wantsEmergencyRegistration], [], [startsEmergencyRegistration]),
   ([highPriorityPlmn, runs "T3502"], [], [startsInitialRegistration]),
   ([highPriorityPlmn, runs "T3346"], [], [startsInitialRegistration]),
   ([highPriorityPlmn, runs "T3447"], [], [startsInitialRegistration]),
   ([highPrioritySnpn, runs "T3502"], [], [startsInitialRegistration]),
   ([highPrioritySnpn, runs "T3346"], [], [startsInitialRegistration]),
   ([nbN1, exceptionalData], [t3346ForException], [startsInitialRegistration]),
   ([wantsEmergencySession], [], [registersWithTypeInitial]),
   ([fasterRecovery, enteredByFailureInitial, runs "T3511", shortEvent, stopsLeft], [], [startsInitialRegistration, countsStop]),
   ([fasterRecovery, enteredByFailureInitial, runs "T3502", longEvent, registersLeft], [], [reenablesN1, startsInitialRegistration, countsRegistration])]

/-- In ATTEMPTING-REGISTRATION over 3GPP access the UE may register for emergency services whatever timers run; may register even with T3502, T3346 or T3447 running when it is configured for high priority access in the selected PLMN, or with T3502 or T3346 running in the selected SNPN; may register in NB-N1 mode for exceptional data unless T3346 already runs for such data, even with T3502 or T3511 running; may register with the type initial registration for an emergency PDU session; and with faster service recovery, in this state after the abnormal case d1 or e of 5.5.1.2.7, may register and count it on a ShortTimerEvent while T3511 runs, or re-enable N1 mode, register and count it on a LongTimerEvent while T3502 runs, as long as the counter is below its maximum. -/
abbrev attemptingMayRegister : Rule (Step attemptingEvent3gpp) where
  sources := [⟨"24.501", "5.2.2.3.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase attemptingMayRegisterCases
  demands x := x.done = true
  respected := { facts := [(wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [(wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingMayRegister.watch : Watch attemptingMayRegister where read := fun es => onlyAbout (attemptingMayRegisterCases.flatMap (·.2.2)) (ueSteps attemptingEvent3gpp .whole es)

def attemptingRegistersNonCases : List StepCase :=
  [([t3502Expired], [], [startsInitialRegistration]),
   ([t3511Expired], [], [startsInitialRegistration]),
   ([t3346Expired], [], [startsInitialRegistration]),
   ([newNetwork], [runs "T3346"], [startsInitialRegistration]),
   ([newNetwork], [equivalentToTimerNetwork], [startsInitialRegistration]),
   ([statusNotUpdated], [runs "T3511", runs "T3502", runs "T3346"], [startsInitialRegistration])]

/-- In ATTEMPTING-REGISTRATION over non-3GPP access the UE initiates an initial registration at the expiry of T3502, T3511 or T3346; when it enters a new PLMN or SNPN, unless T3346 runs and the network is equivalent to the one where it started; and when its update status is 5U2 and none of the three timers runs. -/
abbrev attemptingRegistersNon : Rule (Step attemptingEventNon) where
  sources := [⟨"24.501", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase attemptingRegistersNonCases
  demands x := x.done = true
  respected := { facts := [(t3502Expired, true)], deed := startsInitialRegistration, done := true }
  broken := { facts := [(t3502Expired, true)], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingRegistersNon.watch : Watch attemptingRegistersNon where read := fun es => onlyAbout (attemptingRegistersNonCases.flatMap (·.2.2)) (ueSteps attemptingEventNon .whole es)

def attemptingMayRegisterNonCases : List StepCase :=
  [([wantsEmergencyRegistration], [], [startsEmergencyRegistration]),
   ([highPriorityPlmn, runs "T3502"], [], [startsInitialRegistration]),
   ([highPriorityPlmn, runs "T3346"], [], [startsInitialRegistration]),
   ([wantsEmergencySession], [], [registersWithTypeInitial])]

/-- In ATTEMPTING-REGISTRATION over non-3GPP access the UE may register for emergency services whatever timers run, may register even with T3502 or T3346 running when it is configured for high priority access in the selected PLMN, and may register with the type initial registration for an emergency PDU session. -/
abbrev attemptingMayRegisterNon : Rule (Step attemptingEventNon) where
  sources := [⟨"24.501", "5.2.2.3.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase attemptingMayRegisterNonCases
  demands x := x.done = true
  respected := { facts := [(wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [(wantsEmergencyRegistration, true)], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingMayRegisterNon.watch : Watch attemptingMayRegisterNon where read := fun es => onlyAbout (attemptingMayRegisterNonCases.flatMap (·.2.2)) (ueSteps attemptingEventNon .whole es)

def searchRegistersCases : List StepCase :=
  [([], [], [selectsNetwork]),
   ([networkSelected], [], [resetsAttempts, startsInitialRegistration])]

/-- In PLMN-SEARCH the UE selects a PLMN or an SNPN; if the one selected is new, it resets the registration attempt counter and initiates the initial registration procedure. -/
abbrev searchRegisters : Rule (Step inSearchDereg) where
  sources := [⟨"24.501", "5.2.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase searchRegistersCases
  demands x := x.done = true
  respected := { facts := [], deed := selectsNetwork, done := true }
  broken := { facts := [], deed := selectsNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchRegisters.watch : Watch searchRegisters where read := fun es => onlyAbout (searchRegistersCases.flatMap (·.2.2)) (ueSteps inSearchDereg .whole es)

def searchMayRegisterForEmergencyCases : List StepCase :=
  [([newPlmnSelected, cellWithoutNormalService], [], [startsEmergencyRegistration])]

/-- In PLMN-SEARCH the UE may register for emergency services when the selected cell of the new PLMN is known not to be able to provide normal service. -/
abbrev searchMayRegisterForEmergency : Rule (Step inSearchDereg) where
  sources := [⟨"24.501", "5.2.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase searchMayRegisterForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(newPlmnSelected, true), (cellWithoutNormalService, true)], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [(newPlmnSelected, true), (cellWithoutNormalService, true)], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchMayRegisterForEmergency.watch : Watch searchMayRegisterForEmergency where read := fun es => onlyAbout (searchMayRegisterForEmergencyCases.flatMap (·.2.2)) (ueSteps inSearchDereg .whole es)

/-- In NO-SUPI the UE may initiate the initial registration procedure for emergency services. -/
abbrev noSupiMayRegisterForEmergency : Rule (Step inNoSupi) where
  sources := [⟨"24.501", "5.2.2.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase limitedMayRegisterForEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSupiMayRegisterForEmergency.watch : Watch noSupiMayRegisterForEmergency where read := fun es => onlyAbout (limitedMayRegisterForEmergencyCases.flatMap (·.2.2)) (ueSteps inNoSupi .whole es)

def noCellSelectsCellCases : List StepCase :=
  [([], [], [performsCellSelection]),
   ([cellFound], [], [choosesSubstateOfCell])]

/-- In 5GMM-DEREGISTERED.NO-CELL-AVAILABLE the UE performs cell selection and, when it finds a cell, chooses a substate that suits it. -/
abbrev noCellSelectsCell : Rule (Step inNoCellDereg) where
  sources := [⟨"24.501", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCellSelectsCellCases
  demands x := x.done = true
  respected := { facts := [], deed := performsCellSelection, done := true }
  broken := { facts := [], deed := performsCellSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellSelectsCell.watch : Watch noCellSelectsCell where read := fun es => onlyAbout (noCellSelectsCellCases.flatMap (·.2.2)) (ueSteps inNoCellDereg .whole es)

def registrationNeededRegistersCases : List StepCase :=
  [([registrationStillNeeded, accessAllowed], [], [startsInitialRegistration])]

/-- In INITIAL-REGISTRATION-NEEDED the UE initiates the initial registration procedure, if it still needs it, as soon as its access is allowed in the selected cell. -/
abbrev registrationNeededRegisters : Rule (Step inRegistrationNeeded) where
  sources := [⟨"24.501", "5.2.2.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registrationNeededRegistersCases
  demands x := x.done = true
  respected := { facts := [(registrationStillNeeded, true), (accessAllowed, true)], deed := startsInitialRegistration, done := true }
  broken := { facts := [(registrationStillNeeded, true), (accessAllowed, true)], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationNeededRegisters.watch : Watch registrationNeededRegisters where read := fun es => onlyAbout (registrationNeededRegistersCases.flatMap (·.2.2)) (ueSteps inRegistrationNeeded .whole es)

/-- In INITIAL-REGISTRATION-NEEDED the UE may initiate the registration procedure for emergency services. -/
abbrev registrationNeededMayRegisterForEmergency : Rule (Step inRegistrationNeeded) where
  sources := [⟨"24.501", "5.2.2.3.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase limitedMayRegisterForEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := startsEmergencyRegistration, done := true }
  broken := { facts := [], deed := startsEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationNeededMayRegisterForEmergency.watch : Watch registrationNeededMayRegisterForEmergency where read := fun es => onlyAbout (limitedMayRegisterForEmergencyCases.flatMap (·.2.2)) (ueSteps inRegistrationNeeded .whole es)

end FiveG.Nas
