import FiveG.Nas.State.States
import FiveG.Nas.State.StateDeregistered

/-! What the UE does in each substate of 5GMM-REGISTERED (24.501 5.2.3.2). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## In the substates of 5GMM-REGISTERED -/

def inNormalReg := genCause "an event reaches the UE in 5GMM-REGISTERED.NORMAL-SERVICE"
def inNonAllowedReg := genCause "an event reaches the UE in 5GMM-REGISTERED.NON-ALLOWED-SERVICE"
def updatingEvent3gpp := genCause "an event reaches the UE in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE over 3GPP access"
def updatingEventNon := genCause "an event reaches the UE in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access"
def inLimitedReg := genCause "an event reaches the UE in 5GMM-REGISTERED.LIMITED-SERVICE"
def inSearchReg := genCause "the UE is in 5GMM-REGISTERED.PLMN-SEARCH"
def inNoCellReg := genCause "the UE is in 5GMM-REGISTERED.NO-CELL-AVAILABLE"
def inUpdateNeeded := genCause "an event reaches the UE in 5GMM-REGISTERED.UPDATE-NEEDED"
def updateConditionMet := fact "meeting a condition of 5.5.1.3.2 for a mobility registration update"
def periodicConditionMet := fact "meeting the condition of 5.5.1.3.2 for a periodic registration update"
def serviceConditionMet := fact "meeting a condition of 5.6.1 for a service request"
def pagedOver3gpp := fact "paged over 3GPP access"
def musimIgnoresPaging := fact "a MUSIM UE that chooses by the paging information not to answer"
def eCallTimerExpired := fact "with timer T3444 or T3445 just expired"
def actsAsNetworkRelay := fact "acting as a 5G ProSe UE-to-network relay UE, with the conditions of 5.5.4 met"
def offsetExpired := fact "with the timer of the discontinuous coverage maximum time offset just expired"
def wantsSession := fact "asked by the upper layers for a PDU session"
def notified3gpp := fact "having received a NOTIFICATION with access type 3GPP access"
def wantsImsService := fact "asked by the upper layers for an MMTEL voice call, an MMTEL video call or MO IMS registration related signalling"
def inListedNonAllowed := fact "in a current TAI that is in its stored list of non-allowed tracking areas"
def outsideListedAllowed := fact "camped in the registration area in a current TAI that is not in its stored list of allowed tracking areas"
def taiInList := fact "in a current TAI that is part of the TAI list"
def timingReconnects := fact "supporting the reconnection on a change of the RAN timing synchronization status"
def timingChanged := fact "with an indication that the RAN timing synchronization status changed"
def enteredByFailureUpdate := fact "in this state because of the abnormal case d1 or e of 5.5.1.3.7"
def newSnpnSelected := fact "having selected a new SNPN"
def holderOrEquivalentSnpns := fact "supporting access to an SNPN with the credentials of a credentials holder, or with a new SNPN equivalent to the former one"
def globallyUniqueSnpns := fact "having a last registered SNPN and a newly selected SNPN both identified by globally unique SNPN identities"
def barringOver := fact "told by the lower layers that the barring is alleviated for the access category of its registration update"
def deregStillNeeded := fact "still needing its de-registration"
def requestAnswersPaging := fact "sending a service request that answers a paging"
def signalsEmergency := fact "initiating signalling for emergency services or emergency services fallback"
def respondsToPaging := genDeed "responds to the paging"
def relaysAuthentication := genDeed "initiates the authentication and key agreement procedure for the 5G ProSe relay"
def sendsUserData := genDeed "sends user data"
def sendsSignalling := genDeed "sends signalling information"
def deregistersForOff := genDeed "initiates the signalling of a de-registration with the type switch off"
def deregistersNormally := genDeed "initiates the signalling of a de-registration with the type normal de-registration"
def behavesAs535 := genDeed "behaves as 5.3.5 says"
def entersSubstateAfterBarring := genDeed "enters the new substate that suits it"
def startsDeregSignalling := genDeed "starts the signalling of the de-registration procedure"
def performsECallInactivity := genDeed "performs the eCall inactivity procedure"

def normalServiceActsCases : List StepCase :=
  [([updateConditionMet], [], [initiatesMobility]),
   ([over3gpp, periodicConditionMet], [overNon3gpp], [initiatesPeriodic]),
   ([serviceConditionMet], [], [startsServiceRequest]),
   ([pagedOver3gpp], [musimIgnoresPaging], [respondsToPaging]),
   ([eCallOnly, eCallTimerExpired], [], [performsECallInactivity]),
   ([t3511Expired], [], [initiatesMobility]),
   ([actsAsNetworkRelay], [], [relaysAuthentication])]

/-- In 5GMM-REGISTERED.NORMAL-SERVICE the UE initiates the mobility registration update, over 3GPP access the periodic one, and the service request, when their conditions are met; responds to paging, which exists over 3GPP access only and which a MUSIM UE may leave unanswered; performs the eCall inactivity procedure at the expiry of T3444 or T3445 when configured for eCall only mode; initiates a registration update at the expiry of T3511; and as a UE-to-network relay initiates the authentication and key agreement. -/
abbrev normalServiceActs : Rule (Step inNormalReg) where
  sources := [⟨"24.501", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase normalServiceActsCases
  demands x := x.done = true
  respected := { facts := [(updateConditionMet, true)], deed := initiatesMobility, done := true }
  broken := { facts := [(updateConditionMet, true)], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalServiceActs.watch : Watch normalServiceActs where read := fun es => onlyAbout (normalServiceActsCases.flatMap (·.2.2)) (ueSteps inNormalReg .whole es)

def normalServiceNoPeriodicNonCases : List StepCase :=
  [([overNon3gpp], [], [initiatesPeriodic])]

/-- In 5GMM-REGISTERED.NORMAL-SERVICE the UE does not initiate the periodic registration update over non-3GPP access. -/
abbrev normalServiceNoPeriodicNon : Rule (Step inNormalReg) where
  sources := [⟨"24.501", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase normalServiceNoPeriodicNonCases
  demands x := x.done = false
  respected := { facts := [(overNon3gpp, true)], deed := initiatesPeriodic, done := false }
  broken := { facts := [(overNon3gpp, true)], deed := initiatesPeriodic, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalServiceNoPeriodicNon.watch : Watch normalServiceNoPeriodicNon where read := fun es => onlyAbout (normalServiceNoPeriodicNonCases.flatMap (·.2.2)) (ueSteps inNormalReg .whole es)

def nonAllowedActsCases : List StepCase :=
  [([], [], [behavesAs535]),
   ([eCallOnly, eCallTimerExpired], [], [performsECallInactivity])]

/-- In 5GMM-REGISTERED.NON-ALLOWED-SERVICE the UE behaves as 5.3.5 says, and when configured for eCall only mode performs the eCall inactivity procedure at the expiry of T3444 or T3445. -/
abbrev nonAllowedActs : Rule (Step inNonAllowedReg) where
  sources := [⟨"24.501", "5.2.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nonAllowedActsCases
  demands x := x.done = true
  respected := { facts := [], deed := behavesAs535, done := true }
  broken := { facts := [], deed := behavesAs535, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonAllowedActs.watch : Watch nonAllowedActs where read := fun es => onlyAbout (nonAllowedActsCases.flatMap (·.2.2)) (ueSteps inNonAllowedReg .whole es)

def updatingUpdatesCases : List StepCase :=
  [([t3502Expired], [], [initiatesMobility]),
   ([t3511Expired], [], [initiatesMobility]),
   ([t3346Expired], [], [initiatesMobility]),
   ([offsetExpired], [], [initiatesMobility]),
   ([newNetwork, runs "T3346", plmnNotForbidden], [equivalentToTimerNetwork, taForbidden], [initiatesMobility]),
   ([taiIsNew, plmnNotForbidden], [runs "T3346", taForbidden], [initiatesMobility]),
   ([taiIsNew, snpnNotForbidden], [runs "T3346", taForbidden], [initiatesMobility]),
   ([taiIsNew, localSnpnNotForbidden], [runs "T3346", taForbidden], [initiatesMobility]),
   ([taiIsNew, onboardingSnpnNotForbidden], [runs "T3346", taForbidden], [initiatesMobility]),
   ([pagedOver3gpp], [musimIgnoresPaging], [initiatesMobility]),
   ([notified3gpp], [], [initiatesMobility]),
   ([statusNotUpdated], [runs "T3511", runs "T3502", runs "T3346"], [initiatesMobility]),
   ([timingReconnects, timingChanged], [], [initiatesMobility]),
   ([eCallOnly, eCallTimerExpired], [], [performsECallInactivity])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over 3GPP access the UE initiates a registration update at the expiry of T3502, T3511, T3346 or the discontinuous coverage timer; when it enters a new network that is not equivalent to the one where the running T3346 started, with its PLMN and TAI in no forbidden list; when its TAI changes without T3346 running, with the network and the TAI in no forbidden list that applies; when it is paged or notified for 3GPP access, except that a MUSIM UE may leave a paging unanswered; when its update status is 5U2 and no timer runs; when the RAN timing synchronization status changes, if it supports that. It performs the eCall inactivity procedure at the expiry of T3444 or T3445 when configured for eCall only mode. -/
abbrev updatingUpdates : Rule (Step updatingEvent3gpp) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatingUpdatesCases
  demands x := x.done = true
  respected := { facts := [(t3502Expired, true)], deed := initiatesMobility, done := true }
  broken := { facts := [(t3502Expired, true)], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingUpdates.watch : Watch updatingUpdates where read := fun es => onlyAbout (updatingUpdatesCases.flatMap (·.2.2)) (ueSteps updatingEvent3gpp .whole es)

def updatingMayCases : List StepCase :=
  [([wantsEmergencySession], [], [initiatesMobility]),
   ([fallbackAsked], [], [initiatesMobility]),
   ([wantsSession, highPriorityPlmn], [], [initiatesMobility]),
   ([wantsSession, highPrioritySnpn], [runs "T3447"], [initiatesMobility]),
   ([], [], [deregistersLocally, startsEmergencyRegistration]),
   ([wantsImsService], [runs "T3346", inListedNonAllowed, outsideListedAllowed], [initiatesMobility]),
   ([nbN1, exceptionalData], [t3346ForException], [initiatesMobility]),
   ([taiInList], [], [deregistersNormally]),
   ([], [], [deregistersForOff]),
   ([fasterRecovery, enteredByFailureUpdate, runs "T3511", shortEvent, stopsLeft], [], [initiatesMobility, countsStop]),
   ([fasterRecovery, enteredByFailureUpdate, runs "T3502", longEvent, registersLeft], [], [reenablesN1, initiatesMobility, countsRegistration])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over 3GPP access the UE may initiate a registration update for an emergency PDU session or an emergency services fallback; for a PDU session when it is configured for high priority access, even with T3502, T3346 or, in a PLMN, T3447 running; for an IMS call or IMS registration signalling when T3346 does not run and the tracking area is allowed; in NB-N1 mode for exceptional data unless T3346 already runs for such data; with faster service recovery, after the abnormal case d1 or e of 5.5.1.3.7, on a ShortTimerEvent or a LongTimerEvent, counting it, as long as the counter is below its maximum. It may also de-register locally and register for emergency services, and send a normal de-registration in a TAI of its list, or one for switch-off, as the cut text of the clause lets read. -/
abbrev updatingMay : Rule (Step updatingEvent3gpp) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase updatingMayCases
  demands x := x.done = true
  respected := { facts := [(wantsEmergencySession, true)], deed := initiatesMobility, done := true }
  broken := { facts := [(wantsEmergencySession, true)], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingMay.watch : Watch updatingMay where read := fun es => onlyAbout (updatingMayCases.flatMap (·.2.2)) (ueSteps updatingEvent3gpp .whole es)

def updatingMayNotCases : List StepCase :=
  [([], [], [sendsUserData]),
   ([], [taiInList], [deregistersNormally])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over 3GPP access the UE sends no user data, and no normal de-registration in a TAI that is not in its list. -/
abbrev updatingMayNot : Rule (Step updatingEvent3gpp) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatingMayNotCases
  demands x := x.done = false
  respected := { facts := [], deed := sendsUserData, done := false }
  broken := { facts := [], deed := sendsUserData, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingMayNot.watch : Watch updatingMayNot where read := fun es => onlyAbout (updatingMayNotCases.flatMap (·.2.2)) (ueSteps updatingEvent3gpp .whole es)

def updatingUpdatesNonCases : List StepCase :=
  [([t3502Expired], [], [initiatesMobility]),
   ([t3511Expired], [], [initiatesMobility]),
   ([t3346Expired], [], [initiatesMobility]),
   ([statusNotUpdated], [runs "T3511", runs "T3502", runs "T3346"], [initiatesMobility])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access the UE initiates a registration update at the expiry of T3502, T3511 or T3346, and when its update status is 5U2 and none of them runs. -/
abbrev updatingUpdatesNon : Rule (Step updatingEventNon) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatingUpdatesNonCases
  demands x := x.done = true
  respected := { facts := [(t3502Expired, true)], deed := initiatesMobility, done := true }
  broken := { facts := [(t3502Expired, true)], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingUpdatesNon.watch : Watch updatingUpdatesNon where read := fun es => onlyAbout (updatingUpdatesNonCases.flatMap (·.2.2)) (ueSteps updatingEventNon .whole es)

def updatingMayNonCases : List StepCase :=
  [([wantsEmergencySession], [], [initiatesMobility]),
   ([wantsSession, highPriorityPlmn], [], [initiatesMobility]),
   ([wantsImsService], [runs "T3346"], [initiatesMobility]),
   ([], [], [deregistersLocally, startsEmergencyRegistration])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access the UE may initiate a registration update for an emergency PDU session, for a PDU session when it is configured for high priority access in the selected PLMN, even with T3346 or T3502 running, and for an IMS call or IMS registration signalling when T3346 does not run; it may de-register locally and register for emergency services even with T3346 running. -/
abbrev updatingMayNon : Rule (Step updatingEventNon) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase updatingMayNonCases
  demands x := x.done = true
  respected := { facts := [(wantsEmergencySession, true)], deed := initiatesMobility, done := true }
  broken := { facts := [(wantsEmergencySession, true)], deed := initiatesMobility, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingMayNon.watch : Watch updatingMayNon where read := fun es => onlyAbout (updatingMayNonCases.flatMap (·.2.2)) (ueSteps updatingEventNon .whole es)

def updatingMayNotNonCases : List StepCase :=
  [([], [], [sendsUserData]),
   ([], [runs "T3346"], [startsDeregSignalling])]

/-- In ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access the UE sends no user data, and does not initiate the signalling of a de-registration unless T3346 runs. -/
abbrev updatingMayNotNon : Rule (Step updatingEventNon) where
  sources := [⟨"24.501", "5.2.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatingMayNotNonCases
  demands x := x.done = false
  respected := { facts := [], deed := sendsUserData, done := false }
  broken := { facts := [], deed := sendsUserData, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingMayNotNon.watch : Watch updatingMayNotNon where read := fun es => onlyAbout (updatingMayNotNonCases.flatMap (·.2.2)) (ueSteps updatingEventNon .whole es)

def limitedRegActsCases : List StepCase :=
  [([], [], [performsCellSelection]),
   ([eCallOnly, eCallTimerExpired], [], [performsECallInactivity])]

/-- In 5GMM-REGISTERED.LIMITED-SERVICE the UE performs cell selection and reselection, and when configured for eCall only mode the eCall inactivity procedure at the expiry of T3444 or T3445. -/
abbrev limitedRegActs : Rule (Step inLimitedReg) where
  sources := [⟨"24.501", "5.2.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase limitedRegActsCases
  demands x := x.done = true
  respected := { facts := [], deed := performsCellSelection, done := true }
  broken := { facts := [], deed := performsCellSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedRegActs.watch : Watch limitedRegActs where read := fun es => onlyAbout (limitedRegActsCases.flatMap (·.2.2)) (ueSteps inLimitedReg .whole es)

def limitedRegMayCases : List StepCase :=
  [([], [], [deregistersLocally, startsEmergencyRegistration])]

/-- In 5GMM-REGISTERED.LIMITED-SERVICE the UE may de-register locally and initiate an initial registration for emergency services. -/
abbrev limitedRegMay : Rule (Step inLimitedReg) where
  sources := [⟨"24.501", "5.2.3.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase limitedRegMayCases
  demands x := x.done = true
  respected := { facts := [], deed := deregistersLocally, done := true }
  broken := { facts := [], deed := deregistersLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedRegMay.watch : Watch limitedRegMay where read := fun es => onlyAbout (limitedRegMayCases.flatMap (·.2.2)) (ueSteps inLimitedReg .whole es)

def searchRegActsCases : List StepCase :=
  [([], [], [selectsNetwork]),
   ([newPlmnSelected], [], [resetsAttempts, initiatesMobility]),
   ([newSnpnSelected, holderOrEquivalentSnpns, globallyUniqueSnpns], [], [resetsAttempts, initiatesMobility]),
   ([newSnpnSelected], [holderOrEquivalentSnpns], [startsInitialRegistration]),
   ([newSnpnSelected], [globallyUniqueSnpns], [startsInitialRegistration])]

/-- In 5GMM-REGISTERED.PLMN-SEARCH the UE selects a PLMN or an SNPN. In a new PLMN it resets the registration attempt counter and initiates a registration update. In a new SNPN it does so if it uses the credentials of a credentials holder or the SNPNs are equivalent, and both have globally unique identities; otherwise it initiates an initial registration. -/
abbrev searchRegActs : Rule (Step inSearchReg) where
  sources := [⟨"24.501", "5.2.3.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase searchRegActsCases
  demands x := x.done = true
  respected := { facts := [], deed := selectsNetwork, done := true }
  broken := { facts := [], deed := selectsNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchRegActs.watch : Watch searchRegActs where read := fun es => onlyAbout (searchRegActsCases.flatMap (·.2.2)) (ueSteps inSearchReg .whole es)

def searchRegMayCases : List StepCase :=
  [([newSnpnSelected], [holderOrEquivalentSnpns], [deregistersLocally]),
   ([newSnpnSelected], [globallyUniqueSnpns], [deregistersLocally]),
   ([newPlmnSelected, cellWithoutNormalService], [], [deregistersLocally, startsEmergencyRegistration])]

/-- In 5GMM-REGISTERED.PLMN-SEARCH the UE that has to register initially in a new SNPN may de-register locally first; it may also de-register locally and register for emergency services when the selected cell of the new PLMN is known not to be able to provide normal service. -/
abbrev searchRegMay : Rule (Step inSearchReg) where
  sources := [⟨"24.501", "5.2.3.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase searchRegMayCases
  demands x := x.done = true
  respected := { facts := [(newSnpnSelected, true), (holderOrEquivalentSnpns, false)], deed := deregistersLocally, done := true }
  broken := { facts := [(newSnpnSelected, true), (holderOrEquivalentSnpns, false)], deed := deregistersLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchRegMay.watch : Watch searchRegMay where read := fun es => onlyAbout (searchRegMayCases.flatMap (·.2.2)) (ueSteps inSearchReg .whole es)

/-- The cases of noCellRegActs.
Differs: FiveG.Nas.noCellSelectsCellCases, those of a UE that is not registered -/
def noCellRegActsCases : List StepCase :=
  [([], [], [performsCellSelection]),
   ([cellFound], [], [choosesSubstateOfCell])]

/-- In 5GMM-REGISTERED.NO-CELL-AVAILABLE the UE performs cell selection and, when it finds a cell, chooses a substate that suits it. -/
abbrev noCellRegActs : Rule (Step inNoCellReg) where
  sources := [⟨"24.501", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCellRegActsCases
  demands x := x.done = true
  respected := { facts := [], deed := performsCellSelection, done := true }
  broken := { facts := [], deed := performsCellSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellRegActs.watch : Watch noCellRegActs where read := fun es => onlyAbout (noCellRegActsCases.flatMap (·.2.2)) (ueSteps inNoCellReg .whole es)

def updateNeededActsCases : List StepCase :=
  [([], [], [performsCellSelection]),
   ([barringOver], [], [entersSubstateAfterBarring]),
   ([barringOver, updateStillNeeded], [], [initiatesMobility]),
   ([barringOver, deregStillNeeded], [], [startsDeregSignalling]),
   ([eCallOnly, eCallTimerExpired], [], [performsECallInactivity])]

/-- In UPDATE-NEEDED the UE performs cell selection and reselection; as soon as the lower layers tell that the barring is alleviated for the access category of its registration update it enters the substate that suits it and starts what it still needs, the registration update or the signalling of the de-registration; when configured for eCall only mode it performs the eCall inactivity procedure at the expiry of T3444 or T3445. -/
abbrev updateNeededActs : Rule (Step inUpdateNeeded) where
  sources := [⟨"24.501", "5.2.3.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateNeededActsCases
  demands x := x.done = true
  respected := { facts := [], deed := performsCellSelection, done := true }
  broken := { facts := [], deed := performsCellSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateNeededActs.watch : Watch updateNeededActs where read := fun es => onlyAbout (updateNeededActsCases.flatMap (·.2.2)) (ueSteps inUpdateNeeded .whole es)

def updateNeededNotCases : List StepCase :=
  [([], [], [sendsUserData]),
   ([], [requestAnswersPaging, signalsEmergency, barringOver], [sendsSignalling])]

/-- In UPDATE-NEEDED the UE sends no user data, and no signalling information but a service request that answers a paging or that starts signalling for emergency services or their fallback. -/
abbrev updateNeededNot : Rule (Step inUpdateNeeded) where
  sources := [⟨"24.501", "5.2.3.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateNeededNotCases
  demands x := x.done = false
  respected := { facts := [], deed := sendsUserData, done := false }
  broken := { facts := [], deed := sendsUserData, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateNeededNot.watch : Watch updateNeededNot where read := fun es => onlyAbout (updateNeededNotCases.flatMap (·.2.2)) (ueSteps inUpdateNeeded .whole es)

end FiveG.Nas
