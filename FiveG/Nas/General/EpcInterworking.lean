import FiveG.Nas.General.Vocabulary

/-! Interworking with E-UTRAN connected to EPC (24.501 4.8) -/
namespace FiveG.Nas

def supportsSingleRegistrationCases : List StepCase :=
  [([supportsS1], [], [supportsSingleMode])]

/-- A UE supporting S1 and N1 mode supports single-registration mode. -/
abbrev supportsSingleRegistration : Rule (Step ueChoosesInterworking) where
  sources := [⟨"24.501", "4.8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supportsSingleRegistrationCases
  demands x := x.done = true
  respected := { facts := [(supportsS1, true)], deed := supportsSingleMode, done := true }
  broken := { facts := [(supportsS1, true)], deed := supportsSingleMode, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a support does not show in one exchange"
def supportsSingleRegistration.watch : Watch supportsSingleRegistration where read := fun es => onlyAbout (supportsSingleRegistrationCases.flatMap (·.2.2)) (ueSteps ueChoosesInterworking .whole es)

def picksInterworkingModeCases : List StepCase :=
  [([withoutN26Unsupported], [], [singleWithN26]),
   ([withoutN26Supported], [dualCapable], [singleWithoutN26]),
   ([withoutN26Supported, dualCapable, choosesSingle], [], [singleWithoutN26]),
   ([interworksNon3gpp], [], [followsSingleOrDual])]

/-- Told that interworking without N26 is not supported, the UE works in single-registration mode with N26; told it is, without dual-registration support or choosing single-registration, it works as 4.8.2.3 says; for interworking with a TNGF or N3IWF, it follows 4.8.2.3 or 4.8.3 at its choice. -/
abbrev picksInterworkingMode : Rule (Step ueChoosesInterworking) where
  sources := [⟨"24.501", "4.8.1"⟩, ⟨"24.501", "4.8.2.1"⟩, ⟨"24.501", "4.8.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase picksInterworkingModeCases
  demands x := x.done = true
  respected := { facts := [(withoutN26Unsupported, true)], deed := singleWithN26, done := true }
  broken := { facts := [(withoutN26Unsupported, true)], deed := singleWithN26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def picksInterworkingMode.watch : Watch picksInterworkingMode where read := fun es => onlyAbout (picksInterworkingModeCases.flatMap (·.2.2)) (ueSteps ueChoosesInterworking .whole es)

def toS1WithoutN26Cases : List StepCase :=
  [([hasTransferableSession, canAttachHandover], [transferIsEmergency], [entersDeregNoCell, mapsSessionsToBearers, attachesHandover]),
   ([hasTransferableSession, canAttachHandover, transferIsEmergency], [], [entersDeregNoCell, mapsSessionsToBearers, attachesEmergencyHandover]),
   ([hasTransferableSession, canAttachHandover, transferIsMaOver3gpp], [transferIsEmergency], [givesAtsssInEsm]),
   ([hasTransferableSession], [canAttachHandover], [entersRegNoCellTau]),
   ([], [hasTransferableSession], [entersDeregAttach])]

/-- Changing to S1 mode in EMM-IDLE without N26: with a session it can carry and the handover attach available, the UE enters the deregistered substates, maps the sessions and attaches with a handover request, of emergency bearer services for an emergency session, with ATSSS parameters for an MA PDU session over 3GPP access; with such a session but without that attach, it enters the registered substates and updates its tracking area; with none, it enters the deregistered substates and attaches. -/
abbrev toS1WithoutN26 : Rule (Step ueToS1Idle) where
  sources := [⟨"24.501", "4.8.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase toS1WithoutN26Cases
  demands x := x.done = true
  respected := { facts := [(hasTransferableSession, true), (canAttachHandover, true), (transferIsEmergency, false)], deed := entersDeregNoCell, done := true }
  broken := { facts := [(hasTransferableSession, true), (canAttachHandover, true), (transferIsEmergency, false)], deed := entersDeregNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def toS1WithoutN26.watch : Watch toS1WithoutN26 where read := fun es => onlyAbout (toS1WithoutN26Cases.flatMap (·.2.2)) (ueSteps ueToS1Idle .whole es)

def afterHandoverAttachCases : List StepCase :=
  [([attachSucceeded], [], [resetsCountersAfterAttach, entersRegNoCell]),
   ([attachSucceeded, otherSessionsToMove], [], [movesOtherSessionsToEps]),
   ([], [attachSucceeded], [entersDeregNoCell])]

/-- After the attach succeeds, the UE resets its counters, enters the registered substates and moves its other sessions by stand-alone PDN connectivity; after it fails, it enters the deregistered substates. -/
abbrev afterHandoverAttach : Rule (Step ueAttachEnds) where
  sources := [⟨"24.501", "4.8.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase afterHandoverAttachCases
  demands x := x.done = true
  respected := { facts := [(attachSucceeded, true)], deed := resetsCountersAfterAttach, done := true }
  broken := { facts := [(attachSucceeded, true)], deed := resetsCountersAfterAttach, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterHandoverAttach.watch : Watch afterHandoverAttach where read := fun es => onlyAbout (afterHandoverAttachCases.flatMap (·.2.2)) (ueSteps ueAttachEnds .whole es)

def toN1WithoutN26Cases : List StepCase :=
  [([], [], [entersRegNormalEmmNoCell, mapsBearersToSessions, mobilityUpdate3gpp])]

/-- Changing to N1 mode in 5GMM-IDLE without N26, the UE enters 5GMM-REGISTERED.NORMAL-SERVICE and EMM-REGISTERED.NO-CELL-AVAILABLE, maps the bearers it moves to sessions, and registers for mobility updating over 3GPP access. -/
abbrev toN1WithoutN26 : Rule (Step ueToN1Idle) where
  sources := [⟨"24.501", "4.8.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase toN1WithoutN26Cases
  demands x := x.done = true
  respected := { facts := [], deed := entersRegNormalEmmNoCell, done := true }
  broken := { facts := [], deed := entersRegNormalEmmNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def toN1WithoutN26.watch : Watch toN1WithoutN26 where read := fun es => onlyAbout (toN1WithoutN26Cases.flatMap (·.2.2)) (ueSteps ueToN1Idle .whole es)

def afterN1RegistrationCases : List StepCase :=
  [([], [], [resetsCountersAfterN1]),
   ([canExistingSession, pdnIsEmergency], [], [transfersExistingEmergency]),
   ([canExistingSession, pdnIsMaPart], [pdnIsEmergency], [transfersMaRequest]),
   ([canExistingSession], [pdnIsMaPart, pdnIsEmergency], [transfersExisting]),
   ([], [canExistingSession], [establishesInitial])]

/-- Registered in N1 mode, the UE resets its counters and, if it can, transfers each PDN connection by a PDU session establishment of request type existing emergency PDU session, MA PDU request or existing PDU session; otherwise it establishes matching sessions as initial requests. -/
abbrev afterN1Registration : Rule (Step ueRegisteredInN1) where
  sources := [⟨"24.501", "4.8.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase afterN1RegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := resetsCountersAfterN1, done := true }
  broken := { facts := [], deed := resetsCountersAfterN1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterN1Registration.watch : Watch afterN1Registration where read := fun es => onlyAbout (afterN1RegistrationCases.flatMap (·.2.2)) (ueSteps ueRegisteredInN1 .whole es)

def non3gppToEpsCases : List StepCase :=
  [([], [], [attachesForNon3gppSession])]

/-- With non-3GPP sessions to move to EPS and no 3GPP registration, the UE attaches to EPS with a handover PDN connectivity request for one of them. -/
abbrev non3gppToEps : Rule (Step ueMovesNon3gppToEps) where
  sources := [⟨"24.501", "4.8.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase non3gppToEpsCases
  demands x := x.done = true
  respected := { facts := [], deed := attachesForNon3gppSession, done := true }
  broken := { facts := [], deed := attachesForNon3gppSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppToEps.watch : Watch non3gppToEps where read := fun es => onlyAbout (non3gppToEpsCases.flatMap (·.2.2)) (ueSteps ueMovesNon3gppToEps .whole es)

def movesRestToEpsCases : List StepCase :=
  [([attachSucceeded, otherSessionsToMove, interworksNon3gpp], [attachForEmergency], [movesOtherSessionsToEps])]

/-- After an attach whose default bearer is not for emergency, the UE moves each other session by UE requested PDN connectivity with a handover request type. -/
abbrev movesRestToEps : Rule (Step ueAttachEnds) where
  sources := [⟨"24.501", "4.8.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase movesRestToEpsCases
  demands x := x.done = true
  respected := { facts := [(attachSucceeded, true), (otherSessionsToMove, true), (interworksNon3gpp, true), (attachForEmergency, false)], deed := movesOtherSessionsToEps, done := true }
  broken := { facts := [(attachSucceeded, true), (otherSessionsToMove, true), (interworksNon3gpp, true), (attachForEmergency, false)], deed := movesOtherSessionsToEps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movesRestToEps.watch : Watch movesRestToEps where read := fun es => onlyAbout (movesRestToEpsCases.flatMap (·.2.2)) (ueSteps ueAttachEnds .whole es)

def epsToNon3gppCases : List StepCase :=
  [([], [], [registersNon3gppInitial])]

/-- With PDN connections to move to a TNGF or N3IWF and no N1 registration over non-3GPP access, the UE registers there. -/
abbrev epsToNon3gpp : Rule (Step ueMovesEpsToNon3gpp) where
  sources := [⟨"24.501", "4.8.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epsToNon3gppCases
  demands x := x.done = true
  respected := { facts := [], deed := registersNon3gppInitial, done := true }
  broken := { facts := [], deed := registersNon3gppInitial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsToNon3gpp.watch : Watch epsToNon3gpp where read := fun es => onlyAbout (epsToNon3gppCases.flatMap (·.2.2)) (ueSteps ueMovesEpsToNon3gpp .whole es)

def movesPdnToNon3gppCases : List StepCase :=
  [([], [], [transfersPdnToNon3gpp])]

/-- Then it transfers each PDN connection by a PDU session establishment of request type existing PDU session or existing emergency PDU session. -/
abbrev movesPdnToNon3gpp : Rule (Step ueRegisteredNon3gppForPdn) where
  sources := [⟨"24.501", "4.8.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase movesPdnToNon3gppCases
  demands x := x.done = true
  respected := { facts := [], deed := transfersPdnToNon3gpp, done := true }
  broken := { facts := [], deed := transfersPdnToNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movesPdnToNon3gpp.watch : Watch movesPdnToNon3gpp where read := fun es => onlyAbout (movesPdnToNon3gppCases.flatMap (·.2.2)) (ueSteps ueRegisteredNon3gppForPdn .whole es)

def dualModeRulesCases : List StepCase :=
  [([], [], [keepsSeparateContexts]),
   ([], [], [tellsLowerDual]),
   ([n1Only], [], [s1OnSamePlmn]),
   ([s1Only], [], [n1OnSamePlmn]),
   ([allPdnMoved], [mmeWithoutPdn], [entersEmmDeregistered])]

/-- In dual-registration mode, the UE keeps independent 5GMM and EMM contexts, tells the lower layers, registers in the other mode to the same or an equivalent PLMN, and enters EMM-DEREGISTERED after moving all PDN connections to 5GS unless the MME supports EMM-REGISTERED without PDN connection. -/
abbrev dualModeRules : Rule (Step ueInDualMode) where
  sources := [⟨"24.501", "4.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dualModeRulesCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsSeparateContexts, done := true }
  broken := { facts := [], deed := keepsSeparateContexts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dualModeRules.watch : Watch dualModeRules where read := fun es => onlyAbout (dualModeRulesCases.flatMap (·.2.2)) (ueSteps ueInDualMode .whole es)

def dualModeOptionsCases : List StepCase :=
  [([], [], [registersN1OrS1]),
   ([noSessionNoS1], [], [attachesWithPdn]),
   ([noSessionNoS1, mmeWithoutPdn], [], [attachesWithoutPdn]),
   ([sessionNoS1], [], [attachesDual]),
   ([sessionNoS1], [], [movesMoreToEps]),
   ([notInN1], [], [registersN1Dual]),
   ([allPdnMoved, mmeWithoutPdn], [], [staysEmmRegistered])]

/-- In dual-registration mode, the UE may register to N1, S1 or both; attach to EPS with or, if the MME allows, without PDN connection; move sessions to S1 mode by handover requests; register in N1 mode and move PDN connections there; and stay in EMM-REGISTERED after moving all PDN connections if the MME allows it. -/
abbrev dualModeOptions : Rule (Step ueInDualMode) where
  sources := [⟨"24.501", "4.8.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase dualModeOptionsCases
  demands x := x.done = true
  respected := { facts := [], deed := registersN1OrS1, done := true }
  broken := { facts := [], deed := registersN1OrS1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dualModeOptions.watch : Watch dualModeOptions where read := fun es => onlyAbout (dualModeOptionsCases.flatMap (·.2.2)) (ueSteps ueInDualMode .whole es)

def selectsCoreNetworkCases : List StepCase :=
  [([], [targetEpc, target5gc, usesCiotOpt], [selectsCoreByPlmn, givesCoreTypeToLower]),
   ([targetEpc], [], [selectsEpcEmm]),
   ([target5gc], [targetEpc], [selects5gc5gmm]),
   ([usesCiotOpt], [targetEpc, target5gc], [selectsCoreByCiot, givesCoreTypeToLower])]

/-- Where the cell connects to both cores, the UE selects one by PLMN selection, or for CIoT by the optimizations and preferred behaviours on each side, and tells the lower layers at initial registration; a target core network type from the NG-RAN decides instead. -/
abbrev selectsCoreNetwork : Rule (Step ueSelectsCore) where
  sources := [⟨"24.501", "4.8.4"⟩, ⟨"24.501", "4.8.4A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectsCoreNetworkCases
  demands x := x.done = true
  respected := { facts := [(targetEpc, false), (target5gc, false), (usesCiotOpt, false)], deed := selectsCoreByPlmn, done := true }
  broken := { facts := [(targetEpc, false), (target5gc, false), (usesCiotOpt, false)], deed := selectsCoreByPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsCoreNetwork.watch : Watch selectsCoreNetwork where read := fun es => onlyAbout (selectsCoreNetworkCases.flatMap (·.2.2)) (ueSteps ueSelectsCore .whole es)

def selectsEmergencyCoreTypeCases : List StepCase :=
  [([emergencyCoreInfo], [], [selectsEmergencyCore])]

/-- Told where IMS emergency services are supported and in a limited service state, the UE selects the core for emergency calls as H.2 of 23.167 says. -/
abbrev selectsEmergencyCoreType : Rule (Step ueSelectsCore) where
  sources := [⟨"24.501", "4.8.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectsEmergencyCoreTypeCases
  demands x := x.done = true
  respected := { facts := [(emergencyCoreInfo, true)], deed := selectsEmergencyCore, done := true }
  broken := { facts := [(emergencyCoreInfo, true)], deed := selectsEmergencyCore, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsEmergencyCoreType.watch : Watch selectsEmergencyCoreType where read := fun es => onlyAbout (selectsEmergencyCoreTypeCases.flatMap (·.2.2)) (ueSteps ueSelectsCore .whole es)

def mayDisableN1ForEpsCases : List StepCase :=
  [([], [], [disablesN1ForEps])]

/-- Needing a functionality of EPS only, the UE in 5GMM-IDLE may disable its N1 mode capability for 3GPP access. -/
abbrev mayDisableN1ForEps : Rule (Step ueNeedsEpsFeature) where
  sources := [⟨"24.501", "4.8.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDisableN1ForEpsCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1ForEps, done := true }
  broken := { facts := [], deed := disablesN1ForEps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDisableN1ForEps.watch : Watch mayDisableN1ForEps where read := fun es => onlyAbout (mayDisableN1ForEpsCases.flatMap (·.2.2)) (ueSteps ueNeedsEpsFeature .whole es)

def disablesN1On31Cases : List StepCase :=
  [([], [], [disablesN1For31])]

/-- A reject with cause #31 makes the UE disable its N1 mode capability for 3GPP access and enable E-UTRA if disabled. -/
abbrev disablesN1On31 : Rule (Step ueRedirectedToEpc) where
  sources := [⟨"24.501", "4.8.4A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disablesN1On31Cases
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1For31, done := true }
  broken := { facts := [], deed := disablesN1For31, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesN1On31.watch : Watch disablesN1On31 where read := fun es => onlyAbout (disablesN1On31Cases.flatMap (·.2.2)) (ueSteps ueRedirectedToEpc .whole es)

def redirectsConnectedUeCases : List StepCase :=
  [([], [], [commandsRegistrationNoRelease, rejectsWith31])]

/-- To redirect a UE in 5GMM-CONNECTED to EPC, the AMF asks for registration by the generic UE configuration update without release, then rejects that registration with cause #31. -/
abbrev redirectsConnectedUe : Rule (Step nwRedirectsToEpc) where
  sources := [⟨"24.501", "4.8.4A.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase redirectsConnectedUeCases
  demands x := x.done = true
  respected := { facts := [], deed := commandsRegistrationNoRelease, done := true }
  broken := { facts := [], deed := commandsRegistrationNoRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectsConnectedUe.watch : Watch redirectsConnectedUe where read := fun es => onlyAbout (redirectsConnectedUeCases.flatMap (·.2.2)) (networkSteps nwRedirectsToEpc .whole es)

end FiveG.Nas
