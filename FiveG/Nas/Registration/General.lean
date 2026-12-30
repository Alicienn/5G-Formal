import FiveG.Nas.Registration.Vocabulary

/-! What registration is, its counters, and when the initial registration starts (24.501 5.5.1.1, 5.5.1.2.1, 5.5.1.2.2) -/
namespace FiveG.Nas

def onlyUeInitiatesRegistrationCases : List StepCase :=
  [([], [], [networkStartsRegistration])]

/-- A registration procedure is always initiated by the UE: the network does not initiate one. -/
abbrev onlyUeInitiatesRegistration : Rule (Step registrationWanted) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase onlyUeInitiatesRegistrationCases
  demands x := x.done = false
  respected := { facts := [], deed := networkStartsRegistration, done := false }
  broken := { facts := [], deed := networkStartsRegistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyUeInitiatesRegistration.watch : Watch onlyUeInitiatesRegistration where read := fun es => onlyAbout (onlyUeInitiatesRegistrationCases.flatMap (·.2.2)) (networkSteps registrationWanted .whole es)

def oneRegistrationAtATimeCases : List StepCase :=
  [([initiatedOver3gpp], [], [startsOverNon3gpp]),
   ([initiatedOverNon3gpp], [], [startsOver3gpp])]

/-- A UE that needs to register over both accesses in the same PLMN does not initiate the registration over one access while it is in 5GMM-REGISTERED-INITIATED over the other. -/
abbrev oneRegistrationAtATime : Rule (Step needsBothAccesses) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneRegistrationAtATimeCases
  demands x := x.done = false
  respected := { facts := [(initiatedOver3gpp, true)], deed := startsOverNon3gpp, done := false }
  broken := { facts := [(initiatedOver3gpp, true)], deed := startsOverNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneRegistrationAtATime.watch : Watch oneRegistrationAtATime where read := fun es => onlyAbout (oneRegistrationAtATimeCases.flatMap (·.2.2)) (ueSteps needsBothAccesses .whole es)

def ueKeepsNon3gppRegistrationCases : List StepCase :=
  [([], [], [keepsNon3gppState, keepsSecurityContext, keepsTheGuti, keepsNon3gppArea, keepsNon3gppUeTimer])]

/-- Registered with a PLMN over a non-3GPP access, the UE maintains, for this access, the registration state and its state machine, a registration area of a single TAI and the non-3GPP de-registration timer, and also the 5G NAS security context and the 5G-GUTI. -/
abbrev ueKeepsNon3gppRegistration : Rule (Step registeredOverNon3gppNow) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueKeepsNon3gppRegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsNon3gppState, done := true }
  broken := { facts := [], deed := keepsNon3gppState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueKeepsNon3gppRegistration.watch : Watch ueKeepsNon3gppRegistration where read := fun es => onlyAbout (ueKeepsNon3gppRegistrationCases.flatMap (·.2.2)) (ueSteps registeredOverNon3gppNow .whole es)

def amfKeepsNon3gppRegistrationCases : List StepCase :=
  [([], [], [keepsNon3gppState, keepsSecurityContext, keepsTheGuti, keepsNon3gppArea, keepsNon3gppAmfTimer])]

/-- For a UE registered over a non-3GPP access, the AMF maintains the same, with the non-3GPP implicit de-registration timer in place of the timer of the UE. -/
abbrev amfKeepsNon3gppRegistration : Rule (Step registeredOverNon3gppNow) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfKeepsNon3gppRegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsNon3gppState, done := true }
  broken := { facts := [], deed := keepsNon3gppState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfKeepsNon3gppRegistration.watch : Watch amfKeepsNon3gppRegistration where read := fun es => onlyAbout (amfKeepsNon3gppRegistrationCases.flatMap (·.2.2)) (networkSteps registeredOverNon3gppNow .whole es)

def resetsAttemptCounterCases : List StepCase :=
  [([justPoweredOn], [], [resets registrationCounter]),
   ([justGotUsim], [], [resets registrationCounter]),
   ([justRegistered], [], [resets registrationCounter]),
   ([justSelectedNetwork], [], [resets registrationCounter]),
   ([causeIs 11, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 12, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 13, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 15, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 27, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 31, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 62, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 72, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 73, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 74, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 75, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 76, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 77, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 78, justRefusedRegistration], [], [resets registrationCounter]),
   ([causeIs 3, justRefusedRegistration, invalidCounterBelowMax], [integrityProtected], [resets registrationCounter]),
   ([causeIs 6, justRefusedRegistration, invalidCounterBelowMax], [integrityProtected], [resets registrationCounter]),
   ([causeIs 7, justRefusedRegistration, invalidCounterBelowMax], [integrityProtected], [resets registrationCounter]),
   ([causeIs 11, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 12, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 13, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 15, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 27, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 62, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 72, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 74, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 75, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 76, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 77, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([causeIs 78, justDeregisteredByNetwork], [], [resets registrationCounter]),
   ([attemptingSubstate, justChangedTai], [], [resets registrationCounter]),
   ([attemptingSubstate, justExpiredT3502], [], [resets registrationCounter]),
   ([attemptingSubstate, justStartedT3346], [], [resets registrationCounter])]

/-- The UE resets the registration attempt counter when it is powered on, when a USIM is inserted, when a registration is completed with success, and when it selects a new PLMN or SNPN; when a registration is rejected with #11, #12, #13, #15, #27, #31, #62, #72 to #78, or with #3, #6 or #7 without integrity protection while the counter of invalid SIM/USIM events is below its maximum; when a de-registration by the network is completed with #11, #12, #13, #15, #27, #62, #72 or #74 to #78; and, in one of the two substates of attempting registration, when the TAI changes, T3502 expires or T3346 is started. -/
abbrev resetsAttemptCounter : Rule (Step attemptsMoment) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsAttemptCounterCases
  demands x := x.done = true
  respected := { facts := [(justPoweredOn, true)], deed := resets registrationCounter, done := true }
  broken := { facts := [(justPoweredOn, true)], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsAttemptCounter.watch : Watch resetsAttemptCounter where read := fun es => onlyAbout (resetsAttemptCounterCases.flatMap (·.2.2)) (ueSteps attemptsMoment .whole es)

def resetsAfterS1SuccessCases : List StepCase :=
  [([justDoneInS1, singleRegistration], [], [resetsAttempts3gpp, resetsLowerFailures3gpp])]

/-- In single-registration mode, the success of an EPS attach or tracking area updating of any kind in S1 mode makes the UE reset, for 3GPP access, the registration attempt counter and the attempt counter for lower layer failure. -/
abbrev resetsAfterS1Success : Rule (Step attemptsMoment) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsAfterS1SuccessCases
  demands x := x.done = true
  respected := { facts := [(justDoneInS1, true), (singleRegistration, true)], deed := resetsAttempts3gpp, done := true }
  broken := { facts := [(justDoneInS1, true), (singleRegistration, true)], deed := resetsAttempts3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsAfterS1Success.watch : Watch resetsAfterS1Success where read := fun es => onlyAbout (resetsAfterS1SuccessCases.flatMap (·.2.2)) (ueSteps attemptsMoment .whole es)

def resetsLowerLayerCounterCases : List StepCase :=
  [([justPoweredOn], [], [resetsLowerFailures]),
   ([justGotUsim], [], [resetsLowerFailures]),
   ([justConnected], [], [resetsLowerFailures]),
   ([justRegistered], [], [resetsLowerFailures]),
   ([justExpiredT3502], [], [resetsLowerFailures]),
   ([justSelectedCell], [], [resetsLowerFailures])]

/-- The UE resets its attempt counter for lower layer failure when it is powered on, when a USIM is inserted, when it enters 5GMM-CONNECTED mode, when a registration is completed with success, when T3502 expires, and when it selects in N1 mode a new suitable cell of the selected network or a new network. -/
abbrev resetsLowerLayerCounter : Rule (Step attemptsMoment) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsLowerLayerCounterCases
  demands x := x.done = true
  respected := { facts := [(justPoweredOn, true)], deed := resetsLowerFailures, done := true }
  broken := { facts := [(justPoweredOn, true)], deed := resetsLowerFailures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsLowerLayerCounter.watch : Watch resetsLowerLayerCounter where read := fun es => onlyAbout (resetsLowerLayerCounterCases.flatMap (·.2.2)) (ueSteps attemptsMoment .whole es)

def resetForgetsSuciCases : List StepCase :=
  [([], [], [deletesStoredSuci]),
   ([runsT3519], [], [stopsT3519Now])]

/-- When the registration attempt counter is reset, the UE deletes any stored SUCI and, if T3519 runs, stops it. -/
abbrev resetForgetsSuci : Rule (Step counterReset) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetForgetsSuciCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesStoredSuci, done := true }
  broken := { facts := [], deed := deletesStoredSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetForgetsSuci.watch : Watch resetForgetsSuci where read := fun es => onlyAbout (resetForgetsSuciCases.flatMap (·.2.2)) (ueSteps counterReset .whole es)

def resetsRetryCountersTooCases : List StepCase :=
  [([justStartedT3502], [], [resetsRetryCounters]),
   ([justResetAttempts], [], [resetsRetryCounters])]

/-- The start of T3502 and a reset of the registration attempt counter each reset the counter of attempts to stop T3511 and that of attempts to register while T3502 runs. -/
abbrev resetsRetryCountersToo : Rule (Step retryCountersMoment) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsRetryCountersTooCases
  demands x := x.done = true
  respected := { facts := [(justStartedT3502, true)], deed := resetsRetryCounters, done := true }
  broken := { facts := [(justStartedT3502, true)], deed := resetsRetryCounters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsRetryCountersToo.watch : Watch resetsRetryCountersToo where read := fun es => onlyAbout (resetsRetryCountersTooCases.flatMap (·.2.2)) (ueSteps retryCountersMoment .whole es)

def lowerLayersTellEmergencyCases : List StepCase :=
  [([], [], [tellsEmergencySupport])]

/-- The lower layers tell NAS whether the network supports emergency services for the UE in limited service state. -/
abbrev lowerLayersTellEmergency : Rule (Step knowsEmergencySupport) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lowerLayersTellEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := tellsEmergencySupport, done := true }
  broken := { facts := [], deed := tellsEmergencySupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayersTellEmergency.watch : Watch lowerLayersTellEmergency where read := fun es => onlyAbout (lowerLayersTellEmergencyCases.flatMap (·.2.2)) (ueSteps knowsEmergencySupport .whole es)

def weighsEmergencyIndicationCases : List StepCase :=
  [([], [], [weighsEmergencySupport])]

/-- The UE takes the indication of the lower layers on the support of emergency services in limited service state into account when it decides whether to register initially for emergency services. -/
abbrev weighsEmergencyIndication : Rule (Step decidesEmergencyRegistration) where
  sources := [⟨"24.501", "5.5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase weighsEmergencyIndicationCases
  demands x := x.done = true
  respected := { facts := [], deed := weighsEmergencySupport, done := true }
  broken := { facts := [], deed := weighsEmergencySupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weighsEmergencyIndication.watch : Watch weighsEmergencyIndication where read := fun es => onlyAbout (weighsEmergencyIndicationCases.flatMap (·.2.2)) (ueSteps decidesEmergencyRegistration .whole es)

def registrationTypeByPurposeCases : List StepCase :=
  [([forInitial], [], [typeInitial]),
   ([registersForEmergency], [], [typeEmergencyReg]),
   ([registeringForOnboarding], [], [typeOnboarding]),
   ([forDisasterRoaming], [], [typeDisaster]),
   ([forUpdate, onlyPeriodic], [], [typePeriodic]),
   ([forUpdate, disasterUpdate], [onlyPeriodic], [typeDisasterMobility]),
   ([forUpdate], [onlyPeriodic, disasterUpdate], [typeMobility]),
   ([forUpdate, needsNewGuti], [], [typeMobility])]

/-- The 5GS registration type IE says what the registration is for: an initial one, emergency services, onboarding services in SNPN, or disaster roaming services. -/
abbrev registrationTypeByPurpose : Rule (Step setsRegistrationType) where
  sources := [⟨"24.501", "5.5.1.2.1"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registrationTypeByPurposeCases
  demands x := x.done = true
  respected := { facts := [(forInitial, true)], deed := typeInitial, done := true }
  broken := { facts := [(forInitial, true)], deed := typeInitial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationTypeByPurpose.watch : Watch registrationTypeByPurpose where read := fun es => onlyAbout (registrationTypeByPurposeCases.flatMap (·.2.2)) (ueSteps setsRegistrationType .whole es)

def noMusimFeaturesInEmergencyCases : List StepCase :=
  [([], [], [setsCapability "N1 NAS signalling connection release", setsCapability "paging indication for voice services", setsCapability "reject paging request", setsCapability "paging restriction"])]

/-- In the REGISTRATION ACCEPT to a MUSIM UE that indicated emergency registration, or that is registered for emergency services and updates its registration, the network indicates support of none of these: reject paging request, paging restriction, N1 NAS signalling connection release, paging indication for voice services. -/
abbrev noMusimFeaturesInEmergency : Rule (Step acceptsMusimEmergency) where
  sources := [⟨"24.501", "5.5.1.2.1"⟩, ⟨"24.501", "5.5.1.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noMusimFeaturesInEmergencyCases
  demands x := x.done = false
  respected := { facts := [], deed := setsCapability "N1 NAS signalling connection release", done := false }
  broken := { facts := [], deed := setsCapability "N1 NAS signalling connection release", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMusimFeaturesInEmergency.watch : Watch noMusimFeaturesInEmergency where read := fun es => onlyAbout (noMusimFeaturesInEmergencyCases.flatMap (·.2.2)) (networkSteps acceptsMusimEmergency .whole es)

def initiatesInitialWhenNeededCases : List StepCase :=
  [([needs5gs], [], [startsInitial]),
   ([registersForEmergency], [], [startsInitial]),
   ([needsSmsOverNas], [], [startsInitial]),
   ([leftGeranOrUtran, attachedIn2g3g], [succeededSince2g3g], [startsInitial]),
   ([registeringForOnboarding], [], [startsInitial]),
   ([forDisasterRoaming], [], [startsInitial]),
   ([leavesUnavailability], [], [startsInitial])]

/-- In 5GMM-DEREGISTERED, the UE initiates the initial registration by a REGISTRATION REQUEST to the AMF: for 5GS services, emergency services, SMS over NAS, onboarding services in SNPN, disaster roaming services, or to resume normal services after an unavailability period; and when it comes to NG-RAN from GERAN or UTRAN after it started an attach or routing area updating there, or was handed over there by 5G-SRVCC, without any success in S1 mode or N1 mode since. -/
abbrev initiatesInitialWhenNeeded : Rule (Step initialNeeded) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase initiatesInitialWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(needs5gs, true)], deed := startsInitial, done := true }
  broken := { facts := [(needs5gs, true)], deed := startsInitial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesInitialWhenNeeded.watch : Watch initiatesInitialWhenNeeded where read := fun es => onlyAbout (initiatesInitialWhenNeededCases.flatMap (·.2.2)) (ueSteps initialNeeded .whole es)

def noSecondEmergencyRegistrationCases : List StepCase :=
  [([emergencyOnOtherAccess], [handsOverEmergencySession], [startsEmergencyHere]),
   ([overNon3gppNow, emergencyPossible3gpp], [], [startsEmergencyHere])]

/-- Already registered for emergency services over the other access, the UE does not initiate an initial registration for them over the current one, unless this is to hand over an existing emergency PDU session to it. And it initiates one over non-3GPP access only if it cannot register for emergency services over 3GPP access. -/
abbrev noSecondEmergencyRegistration : Rule (Step wantsEmergencyHere) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSecondEmergencyRegistrationCases
  demands x := x.done = false
  respected := { facts := [(emergencyOnOtherAccess, true), (handsOverEmergencySession, false)], deed := startsEmergencyHere, done := false }
  broken := { facts := [(emergencyOnOtherAccess, true), (handsOverEmergencySession, false)], deed := startsEmergencyHere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSecondEmergencyRegistration.watch : Watch noSecondEmergencyRegistration where read := fun es => onlyAbout (noSecondEmergencyRegistrationCases.flatMap (·.2.2)) (ueSteps wantsEmergencyHere .whole es)

def initialRequestTimersCases : List StepCase :=
  [([], [], [startsT3510Now]),
   ([t3502RunsNow], [], [stopsT3502Now]),
   ([t3511RunsNow], [], [stopsT3511Now])]

/-- With the REGISTRATION REQUEST of the initial registration, the UE starts T3510, and stops T3502 and T3511 if they run. -/
abbrev initialRequestTimers : Rule (Step sendsInitialRequest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase initialRequestTimersCases
  demands x := x.done = true
  respected := { facts := [], deed := startsT3510Now, done := true }
  broken := { facts := [], deed := startsT3510Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialRequestTimers.watch : Watch initialRequestTimers where read := fun es => onlyAbout (initialRequestTimersCases.flatMap (·.2.2)) (ueSteps sendsInitialRequest .whole es)

end FiveG.Nas
