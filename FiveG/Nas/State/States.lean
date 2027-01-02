import FiveG.Nas.General.Vocabulary
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Mobility.Vocabulary
import FiveG.Nas.Registration.Vocabulary

/-! The states of 5GMM in the UE and in the network, their substates, and what the UE does in each (24.501 5.1.3, 5.2). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## Substates and their choice -/

def poweredOn := genCause "the UE is switched on"
def choosesAfterPowerOn := genCause "the UE chooses the substate that follows PLMN-SEARCH after power on"
def choosesWhenBack := genCause "the UE returns to 5GMM-DEREGISTERED from another 5GMM state"
def entersDeregisteredCase := genCause "something happens that ends the registration, or the UE is switched on"
def initialRegistrationDone := genCause "the initial registration procedure of the UE succeeds"
def inNullState := genCause "the UE in 5GMM-NULL has a 5GS mobility management function to perform"
def wantsContext := genCause "the UE in 5GMM-DEREGISTERED wants a 5GMM context"
def periodicDueOverNon3gpp := genCause "the periodic registration update is due for a UE in 5GMM-REGISTERED over non-3GPP access"
def registeredMay := genCause "the UE in 5GMM-REGISTERED has a reason for a mobility registration update, a periodic one or a service request"
def choosesECallInactive := genCause "the UE in 5GMM-DEREGISTERED checks whether it goes to eCALL-INACTIVE"
def signalsInECallInactive := genCause "the UE in 5GMM-DEREGISTERED.eCALL-INACTIVE has signalling to send to the network or receives a paging"
def leavesECallInactive := genCause "an event reaches the UE in 5GMM-DEREGISTERED.eCALL-INACTIVE"
def updateFails := genCause "a mobility or periodic registration update of the UE fails"
def signalsInAttemptingUpdate := genCause "the UE in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE has a 5GMM procedure to initiate or data to send or receive"
def actsWithoutCell := genCause "the UE in 5GMM-REGISTERED.NO-CELL-AVAILABLE has a 5GMM procedure to initiate"
def updateHindered := genCause "the UE has a mobility or periodic registration update to perform and cannot"
def signalsInUpdateNeeded := genCause "the UE in 5GMM-REGISTERED.UPDATE-NEEDED has a 5GMM procedure to initiate"
def requestInNetworkDeregistered := genCause "the network, for which the UE is in 5GMM-DEREGISTERED, receives a request of the UE"
def usimValid := fact "with a USIM present and valid"
def subscriberEntryValid := fact "with a valid entry in the list of subscriber data"
def noCellSelectable := fact "where no cell can be selected"
def usimMissing := fact "without a USIM, or with a USIM that it considers invalid"
def entryWithoutIdentifier := fact "with a selected entry of the list of subscriber data that has no subscription identifier"
def noValidEntry := fact "without any valid entry in the list of subscriber data"
def suitableCellFound := fact "having found a suitable cell"
def plmnNotForbidden := fact "in a PLMN cell whose PLMN identity is in none of the forbidden PLMN lists"
def snpnNotForbidden := fact "in an SNPN cell, the SNPN neither selected for localized services nor for onboarding, and its identity in none of the lists of permanently and temporarily forbidden SNPNs that go with the selected entry or PLMN subscription"
def localSnpnNotForbidden := fact "in the cell of an SNPN selected for localized services whose identity is in none of the lists of SNPNs forbidden for localized services that go with the selected entry or PLMN subscription"
def onboardingSnpnNotForbidden := fact "in the cell of an SNPN for onboarding services whose identity is in none of the lists of SNPNs forbidden for onboarding services"
def taForbidden := fact "in a tracking area that is in one of the lists of 5GS forbidden tracking areas"
def cellWithoutNormalService := fact "in a selected cell known not to be able to provide normal service"
def manualSelection := fact "in manual network selection mode"
def selectedNetworkWithoutCell := fact "without any cell found for the selected PLMN or SNPN"
def eCallOnly := fact "configured for eCall only mode"
def eCallTimersDone := fact "with T3444 and T3445 expired or not running"
def plmnSelected := fact "having selected a PLMN"
def needsECall := fact "needing to perform an eCall over IMS"
def needsTestCall := fact "needing to perform a test or reconfiguration call to a non-emergency number"
def over3gpp := fact "acting over 3GPP access"
def overNon3gpp := fact "acting over non-3GPP access"
def deregistrationPerformed := fact "with a de-registration performed by the UE or by the network"
def rejectedRegistration := fact "with a registration request rejected by the AMF in a way that ends the registration"
def serviceRejected := fact "with a service request rejected by the AMF in a way that ends the registration"
def justSwitchedOn := fact "switched on"
def emergencyIdlePeriodicExpired := fact "registered for emergency services and in 5GMM-IDLE, its periodic registration update timer expired"
def noCellFound := fact "having found no cell"
def noForbiddenPlace := fact "in a PLMN and a tracking area that are in none of the forbidden lists"
def mustRegisterInitially := fact "having to perform an initial registration, for instance after the network asked for a re-registration"
def needsReselection := fact "needing a PLMN or SNPN reselection"
def usimTaken := fact "having lost its USIM, which was removed"
def coverageLost := fact "having lost coverage"
def deactivatedByUser := fact "deactivated by the user"
def askedForECall := fact "asked by the upper layers for an eCall over IMS or an IMS emergency session"
def askedForTestCall := fact "asked by the upper layers for a test or reconfiguration call to a non-emergency number that the HPLMN designates"
def noAnswerToUpdate := fact "without answer from the network to its registration update"
def updateAbnormal := fact "with a registration update that ended in one of the ways of 5.3.9, 5.5.1.3.5 or 5.5.1.3.7 that lead to an attempt again"
def micoActive := fact "with MICO mode active"
def hasToSend := fact "having mobile originated signalling or user data to send"
def accessBarredByUac := fact "barred by unified access control"
def connectionRejected := fact "having its N1 NAS signalling connection establishment rejected by the network"
def resumptionFailed := fact "in 5GMM-CONNECTED with RRC inactive indication, told that the RRC connection was not resumed and that access is barred for all categories but 0 and 2"
def answeringPaging := fact "answering a paging or a notification"
def performsNoFunction := genDeed "performs a 5GS mobility management function"
def initiatesMobility := genDeed "initiates a registration procedure for mobility or periodic registration update"
def initiatesPeriodic := genDeed "initiates a periodic registration update procedure"
def initiatesDeregistration := genDeed "initiates a de-registration procedure"
def initiatesOther5gmm := genDeed "initiates another 5GMM procedure"
def signalsToNetwork := genDeed "initiates 5GMM signalling towards the network"
def originatesECall := genDeed "originates an eCall over IMS"
def originatesTestCall := genDeed "originates a test or reconfiguration call to a non-emergency number"
def answersToPaging := genDeed "answers a paging request"
def leavesECall := genDeed "leaves 5GMM-DEREGISTERED.eCALL-INACTIVE"
def exchangesData := genDeed "sends or receives user data"
def considersECallTimersExpired := genDeed "considers T3444 and T3445 as expired"
def selectsCell := genDeed "selects a cell as 38.304 or 36.304 says"
def answersInitialRegistration := genDeed "answers an initial registration procedure of the UE"
def answersDeregistration := genDeed "answers a de-registration procedure of the UE"
def establishesCallSoon := genDeed "uses the relevant 5GMM and 5GSM procedures to establish the eCall over IMS or the IMS emergency session at the earliest opportunity"
def establishesTestCall := genDeed "once registered, uses the relevant 5GMM and 5GSM procedures to establish the non-emergency call"
def actsPerSubstate := genDeed "behaves as the clause of its substate says"

def nullStateDoesNothingCases : List StepCase :=
  [([], [], [performsNoFunction])]

/-- In 5GMM-NULL, where 5GS services are disabled, the UE performs no 5GS mobility management function. -/
abbrev nullStateDoesNothing : Rule (Step inNullState) where
  sources := [⟨"24.501", "5.1.3.2.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullStateDoesNothingCases
  demands x := x.done = false
  respected := { facts := [], deed := performsNoFunction, done := false }
  broken := { facts := [], deed := performsNoFunction, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullStateDoesNothing.watch : Watch nullStateDoesNothing where read := fun es => onlyAbout (nullStateDoesNothingCases.flatMap (·.2.2)) (ueSteps inNullState .whole es)

def contextComesByInitialRegistrationCases : List StepCase :=
  [([], [], [startsInitialRegistration])]

/-- A UE in 5GMM-DEREGISTERED starts the initial registration procedure to establish a 5GMM context. -/
abbrev contextComesByInitialRegistration : Rule (Step wantsContext) where
  sources := [⟨"24.501", "5.1.3.2.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase contextComesByInitialRegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := startsInitialRegistration, done := true }
  broken := { facts := [], deed := startsInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextComesByInitialRegistration.watch : Watch contextComesByInitialRegistration where read := fun es => onlyAbout (contextComesByInitialRegistrationCases.flatMap (·.2.2)) (ueSteps wantsContext .whole es)

def registeredMayUpdateCases : List StepCase :=
  [([], [], [initiatesMobility, startsServiceRequest])]

/-- A UE in 5GMM-REGISTERED may initiate the registration procedure for mobility and periodic update, and the service request procedure. -/
abbrev registeredMayUpdate : Rule (Step registeredMay) where
  sources := [⟨"24.501", "5.1.3.2.1.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase registeredMayUpdateCases
  demands x := x.done = true
  respected := { facts := [], deed := initiatesMobility, done := true }
  broken := { facts := [], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredMayUpdate.watch : Watch registeredMayUpdate where read := fun es => onlyAbout (registeredMayUpdateCases.flatMap (·.2.2)) (ueSteps registeredMay .whole es)

def noPeriodicOverNon3gppCases : List StepCase :=
  [([], [], [initiatesPeriodic])]

/-- A UE in 5GMM-REGISTERED over non-3GPP access does not initiate the periodic registration update procedure. -/
abbrev noPeriodicOverNon3gpp : Rule (Step periodicDueOverNon3gpp) where
  sources := [⟨"24.501", "5.1.3.2.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPeriodicOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [], deed := initiatesPeriodic, done := false }
  broken := { facts := [], deed := initiatesPeriodic, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPeriodicOverNon3gpp.watch : Watch noPeriodicOverNon3gpp where read := fun es => onlyAbout (noPeriodicOverNon3gppCases.flatMap (·.2.2)) (ueSteps periodicDueOverNon3gpp .whole es)

def registeredAfterInitialCases : List StepCase :=
  [([], [], [enters registeredState, actsPerSubstate])]

/-- The UE enters 5GMM-REGISTERED when its initial registration procedure is performed, and then behaves as the clause of its substate says. -/
abbrev registeredAfterInitial : Rule (Step initialRegistrationDone) where
  sources := [⟨"24.501", "5.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredAfterInitialCases
  demands x := x.done = true
  respected := { facts := [], deed := enters registeredState, done := true }
  broken := { facts := [], deed := enters registeredState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredAfterInitial.watch : Watch registeredAfterInitial where read := fun es => onlyAbout (registeredAfterInitialCases.flatMap (·.2.2)) (ueSteps initialRegistrationDone .whole es)

def eCallInactiveChosenCases : List StepCase :=
  [([over3gpp, eCallOnly, eCallTimersDone, plmnSelected], [overNon3gpp, needsECall, needsTestCall], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"])]

/-- The UE chooses eCALL-INACTIVE when it is configured for eCall only mode, T3444 and T3445 have expired or do not run, a PLMN is selected, and it needs neither an eCall over IMS nor a test or reconfiguration call; the access is 3GPP access. -/
abbrev eCallInactiveChosen : Rule (Step choosesECallInactive) where
  sources := [⟨"24.501", "5.1.3.2.1.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactiveChosenCases
  demands x := x.done = true
  respected := { facts := [(over3gpp, true), (eCallOnly, true), (eCallTimersDone, true), (plmnSelected, true), (overNon3gpp, false), (needsECall, false), (needsTestCall, false)], deed := enters "5GMM-DEREGISTERED.eCALL-INACTIVE", done := true }
  broken := { facts := [(over3gpp, true), (eCallOnly, true), (eCallTimersDone, true), (plmnSelected, true), (overNon3gpp, false), (needsECall, false), (needsTestCall, false)], deed := enters "5GMM-DEREGISTERED.eCALL-INACTIVE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveChosen.watch : Watch eCallInactiveChosen where read := fun es => onlyAbout (eCallInactiveChosenCases.flatMap (·.2.2)) (ueSteps choosesECallInactive .whole es)

def eCallInactiveNotOtherwiseCases : List StepCase :=
  [([overNon3gpp], [], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"]),
   ([], [eCallOnly], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"]),
   ([], [eCallTimersDone], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"]),
   ([], [plmnSelected], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"]),
   ([needsECall], [], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"]),
   ([needsTestCall], [], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"])]

/-- The UE does not choose eCALL-INACTIVE over non-3GPP access, nor when one of the conditions of that substate is not met: eCall only mode, T3444 and T3445 not running, a PLMN selected, no eCall over IMS and no test or reconfiguration call to perform. -/
abbrev eCallInactiveNotOtherwise : Rule (Step choosesECallInactive) where
  sources := [⟨"24.501", "5.1.3.2.1.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactiveNotOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(overNon3gpp, true)], deed := enters "5GMM-DEREGISTERED.eCALL-INACTIVE", done := false }
  broken := { facts := [(overNon3gpp, true)], deed := enters "5GMM-DEREGISTERED.eCALL-INACTIVE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveNotOtherwise.watch : Watch eCallInactiveNotOtherwise where read := fun es => onlyAbout (eCallInactiveNotOtherwiseCases.flatMap (·.2.2)) (ueSteps choosesECallInactive .whole es)

def eCallInactiveSilentCases : List StepCase :=
  [([], [needsECall, needsTestCall], [signalsToNetwork]),
   ([], [], [answersToPaging])]

/-- In eCALL-INACTIVE the UE initiates no signalling towards the network but to originate an eCall over IMS or a test or reconfiguration call to a non-emergency number, and answers no paging. -/
abbrev eCallInactiveSilent : Rule (Step signalsInECallInactive) where
  sources := [⟨"24.501", "5.1.3.2.1.3.8"⟩, ⟨"24.501", "5.2.2.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactiveSilentCases
  demands x := x.done = false
  respected := { facts := [(needsECall, false), (needsTestCall, false)], deed := signalsToNetwork, done := false }
  broken := { facts := [(needsECall, false), (needsTestCall, false)], deed := signalsToNetwork, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveSilent.watch : Watch eCallInactiveSilent where read := fun es => onlyAbout (eCallInactiveSilentCases.flatMap (·.2.2)) (ueSteps signalsInECallInactive .whole es)

def eCallInactiveCallsCases : List StepCase :=
  [([needsECall], [], [originatesECall]),
   ([needsTestCall], [], [originatesTestCall])]

/-- In eCALL-INACTIVE the UE may originate an eCall over IMS, or a test or reconfiguration call to a non-emergency number. -/
abbrev eCallInactiveCalls : Rule (Step signalsInECallInactive) where
  sources := [⟨"24.501", "5.1.3.2.1.3.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase eCallInactiveCallsCases
  demands x := x.done = true
  respected := { facts := [(needsECall, true)], deed := originatesECall, done := true }
  broken := { facts := [(needsECall, true)], deed := originatesECall, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveCalls.watch : Watch eCallInactiveCalls where read := fun es => onlyAbout (eCallInactiveCallsCases.flatMap (·.2.2)) (ueSteps signalsInECallInactive .whole es)

def eCallInactiveLeftCases : List StepCase :=
  [([usimTaken], [], [enters noSupi]),
   ([coverageLost], [], [enters plmnSearch]),
   ([deactivatedByUser], [], [enters nullState]),
   ([askedForECall], [], [enters attemptingRegistration, establishesCallSoon]),
   ([askedForTestCall], [], [enters attemptingRegistration, establishesTestCall])]

/-- The UE leaves eCALL-INACTIVE for NO-SUPI when the USIM is removed, for PLMN-SEARCH when coverage is lost, for 5GMM-NULL when the user deactivates it, and for ATTEMPTING-REGISTRATION when the upper layers ask for an eCall over IMS, an IMS emergency session or a test or reconfiguration call, which it then establishes: the first two at the earliest opportunity, the last once registered. -/
abbrev eCallInactiveLeft : Rule (Step leavesECallInactive) where
  sources := [⟨"24.501", "5.2.2.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactiveLeftCases
  demands x := x.done = true
  respected := { facts := [(usimTaken, true)], deed := enters noSupi, done := true }
  broken := { facts := [(usimTaken, true)], deed := enters noSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveLeft.watch : Watch eCallInactiveLeft where read := fun es => onlyAbout (eCallInactiveLeftCases.flatMap (·.2.2)) (ueSteps leavesECallInactive .whole es)

def eCallInactiveLeftOnlyThenCases : List StepCase :=
  [([], [usimTaken, coverageLost, deactivatedByUser, askedForECall, askedForTestCall], [leavesECall])]

/-- The UE leaves eCALL-INACTIVE for none but these five events: USIM removed, coverage lost, deactivation by the user, request for an eCall over IMS or an IMS emergency session, request for a test or reconfiguration call. -/
abbrev eCallInactiveLeftOnlyThen : Rule (Step leavesECallInactive) where
  sources := [⟨"24.501", "5.2.2.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactiveLeftOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(usimTaken, false), (coverageLost, false), (deactivatedByUser, false), (askedForECall, false), (askedForTestCall, false)], deed := leavesECall, done := false }
  broken := { facts := [(usimTaken, false), (coverageLost, false), (deactivatedByUser, false), (askedForECall, false), (askedForTestCall, false)], deed := leavesECall, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveLeftOnlyThen.watch : Watch eCallInactiveLeftOnlyThen where read := fun es => onlyAbout (eCallInactiveLeftOnlyThenCases.flatMap (·.2.2)) (ueSteps leavesECallInactive .whole es)

def attemptingUpdateChosenCases : List StepCase :=
  [([noAnswerToUpdate], [], [enters attemptingUpdate]),
   ([updateAbnormal], [], [enters attemptingUpdate])]

/-- The UE chooses 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE when a mobility or periodic registration update fails without answer from the network, or in the circumstances of 5.3.9, 5.5.1.3.5 and 5.5.1.3.7. -/
abbrev attemptingUpdateChosen : Rule (Step updateFails) where
  sources := [⟨"24.501", "5.1.3.2.1.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase attemptingUpdateChosenCases
  demands x := x.done = true
  respected := { facts := [(noAnswerToUpdate, true)], deed := enters attemptingUpdate, done := true }
  broken := { facts := [(noAnswerToUpdate, true)], deed := enters attemptingUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingUpdateChosen.watch : Watch attemptingUpdateChosen where read := fun es => onlyAbout (attemptingUpdateChosenCases.flatMap (·.2.2)) (ueSteps updateFails .whole es)

def attemptingUpdateOnlyCases : List StepCase :=
  [([], [], [startsServiceRequest, initiatesOther5gmm, exchangesData])]

/-- In ATTEMPTING-REGISTRATION-UPDATE the UE initiates no 5GMM procedure other than the mobility or periodic registration update and the de-registration, and no data is sent or received. -/
abbrev attemptingUpdateOnly : Rule (Step signalsInAttemptingUpdate) where
  sources := [⟨"24.501", "5.1.3.2.1.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase attemptingUpdateOnlyCases
  demands x := x.done = false
  respected := { facts := [], deed := startsServiceRequest, done := false }
  broken := { facts := [], deed := startsServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptingUpdateOnly.watch : Watch attemptingUpdateOnly where read := fun es => onlyAbout (attemptingUpdateOnlyCases.flatMap (·.2.2)) (ueSteps signalsInAttemptingUpdate .whole es)

def noCellNoProcedureCases : List StepCase :=
  [([], [micoActive], [initiatesMobility, startsServiceRequest, initiatesDeregistration, initiatesOther5gmm]),
   ([micoActive], [hasToSend], [initiatesMobility, startsServiceRequest, initiatesDeregistration, initiatesOther5gmm])]

/-- In 5GMM-REGISTERED.NO-CELL-AVAILABLE, over 3GPP access, a UE that does not leave MICO mode to send something initiates no 5GMM procedure but cell and PLMN reselection. -/
abbrev noCellNoProcedure : Rule (Step actsWithoutCell) where
  sources := [⟨"24.501", "5.1.3.2.1.4.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCellNoProcedureCases
  demands x := x.done = false
  respected := { facts := [(micoActive, false)], deed := initiatesMobility, done := false }
  broken := { facts := [(micoActive, false)], deed := initiatesMobility, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellNoProcedure.watch : Watch noCellNoProcedure where read := fun es => onlyAbout (noCellNoProcedureCases.flatMap (·.2.2)) (ueSteps actsWithoutCell .whole es)

def noCellLeavesMicoCases : List StepCase :=
  [([micoActive, hasToSend], [], [deactivatesMico])]

/-- A UE in 5GMM-REGISTERED.NO-CELL-AVAILABLE with MICO mode active may deactivate MICO mode at any time, by activating the access stratum, when it has mobile originated signalling or user data to send. -/
abbrev noCellLeavesMico : Rule (Step actsWithoutCell) where
  sources := [⟨"24.501", "5.1.3.2.1.4.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase noCellLeavesMicoCases
  demands x := x.done = true
  respected := { facts := [(micoActive, true), (hasToSend, true)], deed := deactivatesMico, done := true }
  broken := { facts := [(micoActive, true), (hasToSend, true)], deed := deactivatesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLeavesMico.watch : Watch noCellLeavesMico where read := fun es => onlyAbout (noCellLeavesMicoCases.flatMap (·.2.2)) (ueSteps actsWithoutCell .whole es)

def updateNeededEnteredCases : List StepCase :=
  [([over3gpp, accessBarredByUac], [], [enters updateNeeded]),
   ([connectionRejected], [], [enters updateNeeded]),
   ([resumptionFailed], [], [enters updateNeeded])]

/-- The UE may enter 5GMM-REGISTERED.UPDATE-NEEDED when it has to perform a mobility or periodic registration update and unified access control bars it over 3GPP access, the network rejects the N1 NAS signalling connection, or the RRC connection is not resumed and access is barred for all categories but 0 and 2. -/
abbrev updateNeededEntered : Rule (Step updateHindered) where
  sources := [⟨"24.501", "5.1.3.2.1.4.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase updateNeededEnteredCases
  demands x := x.done = true
  respected := { facts := [(over3gpp, true), (accessBarredByUac, true)], deed := enters updateNeeded, done := true }
  broken := { facts := [(over3gpp, true), (accessBarredByUac, true)], deed := enters updateNeeded, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateNeededEntered.watch : Watch updateNeededEntered where read := fun es => onlyAbout (updateNeededEnteredCases.flatMap (·.2.2)) (ueSteps updateHindered .whole es)

def updateNeededOnlyCases : List StepCase :=
  [([], [answeringPaging], [startsServiceRequest]),
   ([], [], [initiatesOther5gmm])]

/-- In UPDATE-NEEDED the UE initiates no 5GMM procedure but the mobility or periodic registration update, a service request that answers a paging or a notification, and the de-registration. -/
abbrev updateNeededOnly : Rule (Step signalsInUpdateNeeded) where
  sources := [⟨"24.501", "5.1.3.2.1.4.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateNeededOnlyCases
  demands x := x.done = false
  respected := { facts := [(answeringPaging, false)], deed := startsServiceRequest, done := false }
  broken := { facts := [(answeringPaging, false)], deed := startsServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateNeededOnly.watch : Watch updateNeededOnly where read := fun es => onlyAbout (updateNeededOnlyCases.flatMap (·.2.2)) (ueSteps signalsInUpdateNeeded .whole es)

def networkMayAnswerCases : List StepCase :=
  [([], [], [answersInitialRegistration, answersDeregistration])]

/-- The network, for which the UE is in 5GMM-DEREGISTERED, may answer an initial registration procedure or a de-registration procedure that the UE initiates. -/
abbrev networkMayAnswer : Rule (Step requestInNetworkDeregistered) where
  sources := [⟨"24.501", "5.1.3.2.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase networkMayAnswerCases
  demands x := x.done = true
  respected := { facts := [], deed := answersInitialRegistration, done := true }
  broken := { facts := [], deed := answersInitialRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayAnswer.watch : Watch networkMayAnswer where read := fun es => onlyAbout (networkMayAnswerCases.flatMap (·.2.2)) (networkSteps requestInNetworkDeregistered .whole es)

def deregisteredEnteredCases : List StepCase :=
  [([deregistrationPerformed], [], [enters deregistered, actsPerSubstate]),
   ([rejectedRegistration], [], [enters deregistered, actsPerSubstate]),
   ([serviceRejected], [], [enters deregistered, actsPerSubstate]),
   ([justSwitchedOn], [], [enters deregistered, actsPerSubstate]),
   ([emergencyIdlePeriodicExpired], [], [enters deregistered, actsPerSubstate])]

/-- The UE enters 5GMM-DEREGISTERED when the UE or the network performs a de-registration, the AMF rejects its registration request or its service request, it is switched on, or it is registered for emergency services in 5GMM-IDLE and its periodic registration update timer expires; it then behaves as the clause of its substate says. -/
abbrev deregisteredEntered : Rule (Step entersDeregisteredCase) where
  sources := [⟨"24.501", "5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deregisteredEnteredCases
  demands x := x.done = true
  respected := { facts := [(deregistrationPerformed, true)], deed := enters deregistered, done := true }
  broken := { facts := [(deregistrationPerformed, true)], deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregisteredEntered.watch : Watch deregisteredEntered where read := fun es => onlyAbout (deregisteredEnteredCases.flatMap (·.2.2)) (ueSteps entersDeregisteredCase .whole es)

def searchAtPowerOnCases : List StepCase :=
  [([usimValid], [], [enters plmnSearch]),
   ([subscriberEntryValid], [], [enters plmnSearch]),
   ([eCallOnly], [], [considersECallTimersExpired])]

/-- A UE that is switched on starts in PLMN-SEARCH if its USIM is there and valid or the list of subscriber data has valid entries; one that is configured for eCall only mode considers T3444 and T3445 as expired. -/
abbrev searchAtPowerOn : Rule (Step poweredOn) where
  sources := [⟨"24.501", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase searchAtPowerOnCases
  demands x := x.done = true
  respected := { facts := [(usimValid, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(usimValid, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchAtPowerOn.watch : Watch searchAtPowerOn where read := fun es => onlyAbout (searchAtPowerOnCases.flatMap (·.2.2)) (ueSteps poweredOn .whole es)

def substateAfterPowerOnCases : List StepCase :=
  [([noCellSelectable], [], [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"]),
   ([usimMissing], [snpnMode], [enters noSupi]),
   ([snpnMode, entryWithoutIdentifier, usimMissing], [], [enters noSupi]),
   ([snpnMode, noValidEntry], [], [enters noSupi]),
   ([suitableCellFound, plmnNotForbidden], [taForbidden, eCallOnly], [enters normalService]),
   ([suitableCellFound, snpnNotForbidden], [taForbidden, eCallOnly], [enters normalService]),
   ([suitableCellFound, localSnpnNotForbidden], [taForbidden, eCallOnly], [enters normalService]),
   ([suitableCellFound, onboardingSnpnNotForbidden], [taForbidden, eCallOnly], [enters normalService]),
   ([cellWithoutNormalService], [eCallOnly], [enters limitedService]),
   ([manualSelection, selectedNetworkWithoutCell], [], [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"]),
   ([eCallOnly], [noCellSelectable, usimMissing, selectedNetworkWithoutCell], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"])]

/-- After PLMN-SEARCH at power on, the UE goes to NO-CELL-AVAILABLE when no cell can be selected, or in manual selection when the selected network has no cell; to NO-SUPI without a valid USIM, or in SNPN access operation mode without a usable entry; to NORMAL-SERVICE in a suitable cell whose network and tracking area are in no forbidden list; to LIMITED-SERVICE when the cell cannot give normal service; to eCALL-INACTIVE when it is configured for eCall only mode and has a cell and a USIM. The text gives no order between cases that hold together; the last one is read as the more special. -/
abbrev substateAfterPowerOn : Rule (Step choosesAfterPowerOn) where
  sources := [⟨"24.501", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase substateAfterPowerOnCases
  demands x := x.done = true
  respected := { facts := [(noCellSelectable, true)], deed := enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE", done := true }
  broken := { facts := [(noCellSelectable, true)], deed := enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def substateAfterPowerOn.watch : Watch substateAfterPowerOn where read := fun es => onlyAbout (substateAfterPowerOnCases.flatMap (·.2.2)) (ueSteps choosesAfterPowerOn .whole es)

def substateWhenBackCases : List StepCase :=
  [([], [], [selectsCell]),
   ([noCellFound], [], [enters "5GMM-DEREGISTERED.NO-CELL-AVAILABLE"]),
   ([usimMissing], [], [enters noSupi]),
   ([suitableCellFound, noForbiddenPlace], [mustRegisterInitially, needsReselection, eCallOnly], [enters normalService]),
   ([mustRegisterInitially], [needsReselection, usimMissing], [enters attemptingRegistration]),
   ([needsReselection], [usimMissing, noCellFound], [enters plmnSearch]),
   ([cellWithoutNormalService], [eCallOnly, needsReselection], [enters limitedService]),
   ([eCallOnly, eCallTimersDone], [needsReselection, noCellFound, usimMissing, mustRegisterInitially], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"])]

/-- A UE back in 5GMM-DEREGISTERED selects a cell, and its substate is NO-CELL-AVAILABLE until a cell is found; NO-SUPI without a valid USIM; NORMAL-SERVICE in a suitable cell of a PLMN and a tracking area in no forbidden list; ATTEMPTING-REGISTRATION when an initial registration is to be performed; PLMN-SEARCH when a reselection is needed; LIMITED-SERVICE when the cell cannot give normal service; eCALL-INACTIVE for eCall only mode with T3444 and T3445 not running, when PLMN-SEARCH is not required. -/
abbrev substateWhenBack : Rule (Step choosesWhenBack) where
  sources := [⟨"24.501", "5.2.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase substateWhenBackCases
  demands x := x.done = true
  respected := { facts := [], deed := selectsCell, done := true }
  broken := { facts := [], deed := selectsCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def substateWhenBack.watch : Watch substateWhenBack where read := fun es => onlyAbout (substateWhenBackCases.flatMap (·.2.2)) (ueSteps choosesWhenBack .whole es)

end FiveG.Nas
