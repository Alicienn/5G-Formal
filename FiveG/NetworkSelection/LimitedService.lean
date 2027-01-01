import FiveG.NetworkSelection.Abnormal

/-! The limited service state: what brings a phone there, what it looks for, what it may ask for, and the changes between SNPN access operation mode and PLMNs (23.122 3.5). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- The answers of item c: for a PLMN, and for an SNPN. -/
def plmnAnswers : List String := [plmnNotAllowed, optionNotAuthorized, servingNetworkNotAuthorized, cause78, iabNotAuthorized]
def snpnAnswers : List String := [cause74, cause75, iabNotAuthorized]
def refusedWith (known : List Act) (causes : List String) : Bool := causes.any fun c => known.contains (isRejected c)
/-- The situations of the list of 3.5, each with its letter. The answers "PLMNs not allowed to operate at the present UE location", "Temporarily" and "Permanently not authorized for this SNPN" are causes #78, #74 and #75. -/
def limitedItems (known : List Act) : List (String × Bool) :=
  let has := known.contains
  let onCag := has supportsCag && has onCagCell && !has cellAsUserSelected
  [("a", has noSuitableCellDetected), ("b", if has snpnMode then has noSubscriberEntry else has noSim), ("c", refusedWith known (if has snpnMode then snpnAnswers else plmnAnswers)), ("d", refusedWith known [illegalMs, illegalUe, illegalMe]),
   ("e", refusedWith known [imsiUnknown]), ("f", (refusedWith known [gprsNotAllowed] && has attachedGprsOnly) || refusedWith known [epsNotAllowed, fiveGsNotAllowed]),
   ("i", onCag && !has noEntryForPlmn && !has cellCagAuthorized), ("j", has supportsCag && has onNonCagCell && !has cellAsUserSelected && has onlyViaCag), ("k", onCag && has noEntryForPlmn),
   ("l", has selectedForDisasterRoaming && has roamingWaitRuns && !has emergencyRegistration), ("m", has selectedPreviousDisaster && has returnWaitRuns && !has emergencyRegistration)]
/-- The items that normally cause a new selection in automatic mode: a, c and f and, for SNPNs with two or more entries in the "list of subscriber data", d. The phone is then in limited service only if nothing is available and allowable. -/
def selectsAnewFirst (known : List Act) (item : String) : Bool := known.contains automaticMode && !known.contains nothingAvailable && (if known.contains snpnMode then (if known.contains severalEntries then ["a", "c", "d", "f"] else []) else ["a", "c", "f"]).contains item
def limitedByItem (known : List Act) : Bool := (limitedItems known).any fun r => r.2 && !selectsAnewFirst known r.1
def limitedByAny (known : List Act) (items : List String) : Bool := items.any fun i => known.contains (limitedBy i)

/-! ## What brings a phone there, and what it does there -/

/-- The phone is in limited service state when: a) it finds no suitable cell of the selected PLMN or SNPN; b) it has no SIM or, for SNPNs, no valid entry in the "list of subscriber data"; c) a location registration is answered with PLMN not allowed, requested service option not authorized, serving network not authorized, PLMNs not allowed at the present location or IAB-node operation not authorized or, for an SNPN, temporarily or permanently not authorized for this SNPN or IAB-node operation not authorized; d) illegal MS or illegal ME; e) IMSI unknown in HLR; f) GPRS services not allowed, for a phone attached to GPRS services only, EPS services not allowed or 5GS services not allowed. A phone supporting CAG is there too when i) none of the CAG-IDs of its CAG cell is authorized, j) it is only allowed to access 5GS via CAG cells and is on a non-CAG cell, or k) its CAG cell is of a PLMN without an entry in the "CAG information list", unless the user selected this CAG-ID, or this PLMN without a CAG-ID. And l) while the timer that precludes registration for disaster roaming runs in the PLMN selected for it, or m) the one that precludes registration in the PLMN previously with disaster condition, except for emergency services. In automatic mode, items a, c and f and, for SNPNs with two or more entries in the "list of subscriber data", a, c, d and f normally cause a new selection first, so that they count when no network is available and allowable. -/
abbrev limitedServiceCases : Rule (IdleDeed [entersLimitedService]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := limitedByItem x.known = true
  demands x := x.done = true
  respected := { deed := entersLimitedService, known := [noSim] }
  broken := { deed := entersLimitedService, done := false, known := [noSim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedServiceCases.watch : Watch limitedServiceCases where read := occasions [entersLimitedService]

/-- After illegal MS or illegal ME, the SIM, or for SNPNs the corresponding entry of the "list of subscriber data" in the ME, is considered invalid. After IMSI unknown in HLR, the SIM is considered invalid for non-GPRS services. -/
abbrev subscriptionInvalid : Rule (IdleDeed [takesSimInvalid, takesEntryInvalid, takesSimInvalidForNonGprs]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = takesSimInvalid ∧ ¬ x.is snpnMode ∧ refusedWith x.known [illegalMs, illegalMe] = true) ∨ (x.deed = takesEntryInvalid ∧ x.is snpnMode ∧ refusedWith x.known [illegalMs, illegalUe, illegalMe] = true) ∨ (x.deed = takesSimInvalidForNonGprs ∧ x.is (isRejected imsiUnknown))
  demands x := x.done = true
  respected := { deed := takesSimInvalid, known := [isRejected illegalMs] }
  broken := { deed := takesSimInvalid, done := false, known := [isRejected illegalMs] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionInvalid.watch : Watch subscriptionInvalid where read := occasions [takesSimInvalid, takesEntryInvalid, takesSimInvalidForNonGprs]

/-- For items a to f, a phone that does not operate in SNPN access operation mode attempts to camp on an acceptable cell, irrespective of its PLMN identity. One that operates in this mode does so for item b. -/
abbrev campsOnAcceptableInLimited : Rule (IdleDeed [acceptableCellSearch]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (¬ x.is snpnMode ∧ limitedByAny x.known ["a", "b", "c", "d", "e", "f"] = true) ∨ (x.is snpnMode ∧ x.is (limitedBy "b"))
  demands x := x.done = true
  respected := { deed := acceptableCellSearch, known := [limitedBy "a"] }
  broken := { deed := acceptableCellSearch, done := false, known := [limitedBy "a"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def campsOnAcceptableInLimited.watch : Watch campsOnAcceptableInLimited where read := occasions [acceptableCellSearch]

/-- In limited service state with a valid SIM, and for item l, the phone searches for available and allowable PLMNs in the manner of 4.4.3.1 and, when indicated in the SIM, also of 4.4.3.4. For items a, c, d and f, a phone in SNPN access operation mode with a valid entry in the "list of subscriber data" searches for available and allowable SNPNs in the manner of 4.9.3.1. The exception is a phone that performs ProSe, V2X or A2X communication on the PLMN selected for it, which 3.1B to 3.1D keep from searching. -/
abbrev searchesInLimitedService : Rule (IdleDeed [searchAsAtSwitchOn, searchAsInvestigation, snpnSearchAsAtSwitchOn]) where
  sources := [⟨"23.122", "3.5"⟩, ⟨"23.122", "3.1B"⟩, ⟨"23.122", "3.1C"⟩, ⟨"23.122", "3.1D"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = snpnSearchAsAtSwitchOn ∧ x.is snpnMode ∧ ¬ x.is noSubscriberEntry ∧ limitedByAny x.known ["a", "c", "d", "f"] = true) ∨ (¬ (x.deed = snpnSearchAsAtSwitchOn) ∧ ¬ x.is snpnMode ∧ ¬ x.is sidelinkWhileLimited ∧ ((x.is validSim ∧ x.is inLimitedService) ∨ x.is (limitedBy "l")) ∧ (x.deed = searchAsInvestigation → x.is investigationInSim))
  demands x := x.done = true
  respected := { deed := searchAsAtSwitchOn, known := [validSim, inLimitedService] }
  broken := { deed := searchAsAtSwitchOn, done := false, known := [validSim, inLimitedService] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesInLimitedService.watch : Watch searchesInLimitedService where read := occasions [searchAsAtSwitchOn, searchAsInvestigation, snpnSearchAsAtSwitchOn]

/-- The registrations that a phone in limited service state may make: for emergencies, for access to RLOS if it has a SIM with normal use, and, unless it is in eCall only mode, all of them once it has a valid SIM, or for SNPNs a valid entry, and has found a suitable cell or performed a manual reselection. -/
def limitedLrAllowed (known : List Act) : Bool :=
  let has := known.contains
  has emergencyInitialRegistration || (!has snpnMode && ((has emergencyAttach && (!has eCallOnly || has attachIsEps)) || (has rlosAttach && !has eCallOnly))) ||
  ((has snpnMode || !has eCallOnly) && (if has snpnMode then !has noSubscriberEntry else has validSim) && (has onSuitableCell || has manualReselectionDone))

/-- In limited service state, no location registration request is made until a valid SIM, or for a phone in SNPN access operation mode a valid entry of the "list of subscriber data", is present, with either a suitable cell found or a manual network reselection performed. The exceptions are an initial registration for emergency services and, outside SNPN access operation mode, GPRS or EPS attach for emergency bearer services and EPS attach for access to RLOS. A phone in eCall only mode makes no request except EPS attach for emergency bearer services or an initial registration for emergency services. The registration for onboarding services in SNPN, which 4.9.4 allows, is not judged. -/
abbrev noLrInLimitedService : Rule (IdleDeed [makesLrRequest]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inLimitedService ∧ ¬ x.is registeringForOnboarding ∧ x.done = true
  demands x := limitedLrAllowed x.known = true
  respected := { deed := makesLrRequest, known := [inLimitedService, emergencyInitialRegistration] }
  broken := { deed := makesLrRequest, known := [inLimitedService] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLrInLimitedService.watch : Watch noLrInLimitedService where read := occasions [makesLrRequest]

/-- In limited service state, the phone need not make its presence known to the PLMN or SNPN on whose cell it has camped. -/
abbrev presenceNeedNotBeKnown : Rule (IdleDeed [staysUnknown]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inLimitedService
  demands x := x.done = true
  respected := { deed := staysUnknown, known := [inLimitedService] }
  broken := { deed := staysUnknown, done := false, known := [inLimitedService] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceNeedNotBeKnown.watch : Watch presenceNeedNotBeKnown where read := occasions [staysUnknown]

/-- In limited service state of a PLMN due to item a, c or f, the phone may initiate ProSe communications, V2X communication over PC5 and A2X communication over PC5 if necessary. -/
abbrev sidelinkInLimitedService : Rule (IdleDeed [proseCommunication, v2xCommunication, a2xCommunication]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ¬ x.is snpnMode ∧ x.is needsSidelink ∧ limitedByAny x.known ["a", "c", "f"] = true
  demands x := x.done = true
  respected := { deed := proseCommunication, known := [needsSidelink, limitedBy "a"] }
  broken := { deed := proseCommunication, done := false, known := [needsSidelink, limitedBy "a"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkInLimitedService.watch : Watch sidelinkInLimitedService where read := occasions [proseCommunication, v2xCommunication, a2xCommunication]

def limitedServiceScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, noSim), (.deed, entersLimitedService)] ++
  story 4 "ue 2" [(.fact, isUe), (.cause, isRejected illegalMs), (.deed, takesSimInvalid)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, limitedBy "a"), (.deed, acceptableCellSearch)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, validSim), (.fact, inLimitedService), (.deed, searchAsAtSwitchOn)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, inLimitedService), (.fact, emergencyInitialRegistration), (.deed, makesLrRequest)] ++
  story 18 "ue 6" [(.fact, isUe), (.fact, inLimitedService), (.deed, staysUnknown)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, needsSidelink), (.fact, limitedBy "a"), (.deed, proseCommunication)]

def limitedServiceSubject : Subject where
  title := "23.122: limited service state"
  members := [⟨limitedServiceCases.watch⟩, ⟨subscriptionInvalid.watch⟩, ⟨campsOnAcceptableInLimited.watch⟩, ⟨searchesInLimitedService.watch⟩,
    ⟨noLrInLimitedService.watch⟩, ⟨presenceNeedNotBeKnown.watch⟩, ⟨sidelinkInLimitedService.watch⟩]
  scenario := limitedServiceScenario
  together := Or.inr (by decide +kernel)

/-! ## Changes between SNPN access operation mode and PLMNs -/

/-- A phone enabled for SNPN may start operating in SNPN access operation mode over 3GPP access: to make an emergency call, if there is no available PLMN supporting emergency services and it determines that there is an available SNPN supporting them; to be configured with SNPN subscription parameters, if there is no available PLMN for normal services and it is configured with default UE credentials. -/
abbrev mayStartSnpnMode : Rule (IdleDeed [startsSnpnMode]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ¬ x.is snpnMode ∧ x.is enabledForSnpn ∧ ((x.is needsEmergencyCall ∧ x.is noEmergencyPlmn ∧ x.is emergencySnpnFound) ∨ (x.is wantsSnpnConfiguration ∧ x.is noPlmnForNormalService ∧ x.is hasDefaultCredentials))
  demands x := x.done = true
  respected := { deed := startsSnpnMode, known := [enabledForSnpn, needsEmergencyCall, noEmergencyPlmn, emergencySnpnFound] }
  broken := { deed := startsSnpnMode, done := false, known := [enabledForSnpn, needsEmergencyCall, noEmergencyPlmn, emergencySnpnFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartSnpnMode.watch : Watch mayStartSnpnMode where read := occasions [startsSnpnMode]

/-- Having done so, it may attempt to camp on a cell of the SNPN supporting emergency services, or perform SNPN selection for onboarding services in SNPN as 4.9.3.1.3 or 4.9.3.1.4 says. For item b of 3.5, or in the state "No SIM", a phone in SNPN access operation mode may also perform this selection if it is configured with the default UE credentials for primary authentication. -/
abbrev afterStartOfSnpnMode : Rule (IdleDeed [campsOnEmergencySnpn, onboardingSelection]) where
  sources := [⟨"23.122", "3.5"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ ((x.deed = campsOnEmergencySnpn ∧ x.is startedModeForEmergency ∧ x.is emergencySnpnFound) ∨ (x.deed = onboardingSelection ∧ x.is hasDefaultCredentials ∧ (x.is changedModeForOnboarding ∨ x.is (limitedBy "b") ∨ x.is inNoSimState)))
  demands x := x.done = true
  respected := { deed := campsOnEmergencySnpn, known := [snpnMode, startedModeForEmergency, emergencySnpnFound] }
  broken := { deed := campsOnEmergencySnpn, done := false, known := [snpnMode, startedModeForEmergency, emergencySnpnFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterStartOfSnpnMode.watch : Watch afterStartOfSnpnMode where read := occasions [campsOnEmergencySnpn, onboardingSelection]

/-- After the release of an emergency call for which it started to operate in SNPN access operation mode, the phone should stop operating in this mode and perform PLMN selection. -/
abbrev returnsToPlmnAfterCall : Rule (IdleDeed [stopsSnpnMode, performs plmnSelection]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := ((x.deed = stopsSnpnMode ∧ x.is snpnMode) ∨ (x.deed = performs plmnSelection ∧ ¬ x.is snpnMode)) ∧ x.is startedModeForEmergency ∧ x.is emergencyCallReleased
  demands x := x.done = true
  respected := { deed := stopsSnpnMode, known := [snpnMode, startedModeForEmergency, emergencyCallReleased] }
  broken := { deed := stopsSnpnMode, done := false, known := [snpnMode, startedModeForEmergency, emergencyCallReleased] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnsToPlmnAfterCall.watch : Watch returnsToPlmnAfterCall where read := occasions [stopsSnpnMode, performs plmnSelection]

/-- The phone may stop operating in SNPN access operation mode and perform PLMN selection after the onboarding services in SNPN for which it started this mode are complete; or, if it is enabled for SNPN, when it wants to select an SNPN for onboarding services in SNPN but finds no suitable one, and is configured with PLMN credentials in the USIM. -/
abbrev mayStopSnpnMode : Rule (IdleDeed [stopsSnpnMode, performs plmnSelection]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ((x.deed = stopsSnpnMode ∧ x.is snpnMode) ∨ (x.deed = performs plmnSelection ∧ ¬ x.is snpnMode)) ∧ ((x.is changedModeForOnboarding ∧ x.is onboardingComplete) ∨ (x.is enabledForSnpn ∧ x.is noOnboardingSnpn ∧ x.is hasPlmnCredentials))
  demands x := x.done = true
  respected := { deed := stopsSnpnMode, known := [snpnMode, changedModeForOnboarding, onboardingComplete] }
  broken := { deed := stopsSnpnMode, done := false, known := [snpnMode, changedModeForOnboarding, onboardingComplete] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStopSnpnMode.watch : Watch mayStopSnpnMode where read := occasions [stopsSnpnMode, performs plmnSelection]

/-- If a phone in SNPN access operation mode needs to make an emergency call, supports accessing a PLMN, and finds no available SNPN that supports emergency services, it stops operating in this mode and attempts to camp on a cell of a PLMN, so that emergency calls can be made. In limited service state this is so when it determines that an available PLMN supports emergency services; in the state "No SIM", without this condition. -/
abbrev leavesSnpnModeForCall : Rule (IdleDeed [stopsSnpnMode, campsOnEmergencyPlmn]) where
  sources := [⟨"23.122", "3.5"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ((x.deed = stopsSnpnMode ∧ x.is snpnMode) ∨ (x.deed = campsOnEmergencyPlmn ∧ ¬ x.is snpnMode)) ∧ x.is needsEmergencyCall ∧ x.is supportsPlmnAccess ∧ x.is noEmergencySnpn ∧ (x.is emergencyPlmnFound ∨ x.is inNoSimState)
  demands x := x.done = true
  respected := { deed := stopsSnpnMode, known := [snpnMode, needsEmergencyCall, supportsPlmnAccess, noEmergencySnpn, emergencyPlmnFound] }
  broken := { deed := stopsSnpnMode, done := false, known := [snpnMode, needsEmergencyCall, supportsPlmnAccess, noEmergencySnpn, emergencyPlmnFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesSnpnModeForCall.watch : Watch leavesSnpnModeForCall where read := occasions [stopsSnpnMode, campsOnEmergencyPlmn]

/-- The phone may re-start operating in SNPN access operation mode and perform SNPN selection after the release of an emergency call for which it stopped this mode. It may start this mode and perform SNPN selection after the configuration of SNPN subscription parameters in a PLMN via the user plane is complete. -/
abbrev mayReturnToSnpnMode : Rule (IdleDeed [startsSnpnMode, performs snpnSelection]) where
  sources := [⟨"23.122", "3.5"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ((x.deed = startsSnpnMode ∧ ¬ x.is snpnMode) ∨ (x.deed = performs snpnSelection ∧ x.is snpnMode)) ∧ ((x.is stoppedModeForEmergency ∧ x.is emergencyCallReleased) ∨ (x.is changedModeForConfiguration ∧ x.is snpnConfigurationComplete))
  demands x := x.done = true
  respected := { deed := startsSnpnMode, known := [stoppedModeForEmergency, emergencyCallReleased] }
  broken := { deed := startsSnpnMode, done := false, known := [stoppedModeForEmergency, emergencyCallReleased] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReturnToSnpnMode.watch : Watch mayReturnToSnpnMode where read := occasions [startsSnpnMode, performs snpnSelection]

/-- A phone that supports access to an SNPN providing access for localized services in SNPN, with this access enabled, and that is in limited service state because no SNPN is available, performs an SNPN selection as 4.9.3.1 says when the validity information of an SNPN of the lists of preferred SNPNs or GINs for localized services changes from not met to met. -/
abbrev selectionWhenValidityMet : Rule (IdleDeed [performs snpnSelection]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is supportsLocalizedServices ∧ x.is localizedServicesEnabled ∧ x.is inLimitedService ∧ x.is noSnpnAvailable ∧ x.is localizedValidityMet
  demands x := x.done = true
  respected := { deed := performs snpnSelection, known := [snpnMode, supportsLocalizedServices, localizedServicesEnabled, inLimitedService, noSnpnAvailable, localizedValidityMet] }
  broken := { deed := performs snpnSelection, done := false, known := [snpnMode, supportsLocalizedServices, localizedServicesEnabled, inLimitedService, noSnpnAvailable, localizedValidityMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionWhenValidityMet.watch : Watch selectionWhenValidityMet where read := occasions [performs snpnSelection]

/-- For items i and j, a phone in automatic PLMN selection mode performs PLMN selection as 4.4.3.1 says when the time validity information of CAG-IDs of a PLMN other than the current one changes from not authorized to authorized, if it has no PDU session for emergency services. If it has one, it attempts this selection after the release of the session, if these CAG-IDs are still authorized. -/
abbrev selectionWhenCagAuthorized : Rule (IdleDeed [proceduresOfSwitchOn]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∧ limitedByAny x.known ["i", "j"] = true ∧ ((x.is cagBecomesAuthorized ∧ ¬ x.is emergencyPduSession) ∨ (x.is emergencySessionReleased ∧ x.is cagStillAuthorized))
  demands x := x.done = true
  respected := { deed := proceduresOfSwitchOn, known := [automaticMode, limitedBy "i", cagBecomesAuthorized] }
  broken := { deed := proceduresOfSwitchOn, done := false, known := [automaticMode, limitedBy "i", cagBecomesAuthorized] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionWhenCagAuthorized.watch : Watch selectionWhenCagAuthorized where read := occasions [proceduresOfSwitchOn]

/-- With a PDU session for emergency services, the selection that the newly authorized CAG-IDs call for waits for its release: the phone does not perform it while the session is there. -/
abbrev cagSelectionAfterRelease : Rule (IdleDeed [proceduresOfSwitchOn]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∧ limitedByAny x.known ["i", "j"] = true ∧ x.is cagBecomesAuthorized ∧ x.is emergencyPduSession ∧ ¬ x.is emergencySessionReleased
  demands x := x.done = false
  respected := { deed := proceduresOfSwitchOn, done := false, known := [automaticMode, limitedBy "i", cagBecomesAuthorized, emergencyPduSession] }
  broken := { deed := proceduresOfSwitchOn, known := [automaticMode, limitedBy "i", cagBecomesAuthorized, emergencyPduSession] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagSelectionAfterRelease.watch : Watch cagSelectionAfterRelease where read := occasions [proceduresOfSwitchOn]

def modeChangeScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, enabledForSnpn), (.fact, needsEmergencyCall), (.fact, noEmergencyPlmn), (.fact, emergencySnpnFound), (.deed, startsSnpnMode)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, snpnMode), (.fact, startedModeForEmergency), (.fact, emergencySnpnFound), (.deed, campsOnEmergencySnpn)] ++
  story 12 "ue 3" [(.fact, isUe), (.fact, snpnMode), (.fact, startedModeForEmergency), (.cause, emergencyCallReleased), (.deed, stopsSnpnMode)] ++
  story 17 "ue 4" [(.fact, isUe), (.fact, snpnMode), (.fact, changedModeForOnboarding), (.cause, onboardingComplete), (.deed, stopsSnpnMode)] ++
  story 22 "ue 5" [(.fact, isUe), (.fact, snpnMode), (.fact, needsEmergencyCall), (.fact, supportsPlmnAccess), (.fact, noEmergencySnpn), (.fact, emergencyPlmnFound), (.deed, stopsSnpnMode)] ++
  story 29 "ue 6" [(.fact, isUe), (.fact, stoppedModeForEmergency), (.cause, emergencyCallReleased), (.deed, startsSnpnMode)] ++
  story 33 "ue 7" [(.fact, isUe), (.fact, snpnMode), (.fact, supportsLocalizedServices), (.fact, localizedServicesEnabled), (.fact, inLimitedService), (.fact, noSnpnAvailable), (.cause, localizedValidityMet), (.deed, performs snpnSelection)] ++
  story 41 "ue 8" [(.fact, isUe), (.fact, automaticMode), (.fact, limitedBy "i"), (.cause, cagBecomesAuthorized), (.deed, proceduresOfSwitchOn)] ++
  story 47 "ue 9" [(.fact, isUe), (.fact, automaticMode), (.fact, limitedBy "i"), (.fact, emergencyPduSession), (.cause, cagBecomesAuthorized), (.omission, proceduresOfSwitchOn)]

def modeChangeSubject : Subject where
  title := "23.122: changes between SNPN access operation mode and PLMNs"
  members := [⟨mayStartSnpnMode.watch⟩, ⟨afterStartOfSnpnMode.watch⟩, ⟨returnsToPlmnAfterCall.watch⟩, ⟨mayStopSnpnMode.watch⟩,
    ⟨leavesSnpnModeForCall.watch⟩, ⟨mayReturnToSnpnMode.watch⟩, ⟨selectionWhenValidityMet.watch⟩, ⟨selectionWhenCagAuthorized.watch⟩, ⟨cagSelectionAfterRelease.watch⟩]
  scenario := modeChangeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
