import FiveG.NetworkSelection.Reading

/-! The procedures of SNPN selection: which one is followed, registration, what follows a failure, manual selection, localized services, the state "No SIM" (23.122 4.9). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Which procedure, and the registration -/

/-- The phone performs the SNPN selection process if it operates in SNPN access operation mode over 3GPP access; otherwise it does not. -/
abbrev snpnSelectionProcess : Rule (IdleDeed [performs snpnSelection]) where
  sources := [⟨"23.122", "4.9.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = x.is snpnMode
  respected := { deed := performs snpnSelection, known := [snpnMode] }
  broken := { deed := performs snpnSelection, done := false, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSelectionProcess.watch : Watch snpnSelectionProcess where read := occasions [performs snpnSelection]

/-- If there is no registered SNPN, or registration is not possible because the registered and all equivalent SNPNs are unavailable or registration fails, the phone follows the automatic or the manual SNPN selection mode procedure, by its SNPN selection mode; if it needs to select an SNPN for onboarding services in SNPN, the one for these services, by its mode for them. A user reselection in manual mode follows the manual SNPN selection mode procedure. -/
abbrev snpnProcedureFollowed : Rule (IdleDeed [automaticSnpnProcedure, manualSnpnProcedure, automaticOnboardingProcedure, manualOnboardingProcedure]) where
  sources := [⟨"23.122", "4.9.3.1.0"⟩, ⟨"23.122", "4.9.3.2.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ (((x.is noRegisteredSnpn ∨ x.is registeredUnavailable ∨ x.is registrationFails) ∧ ¬ x.is keepsLooking ∧ ((¬ x.is needsOnboarding ∧ ((x.deed = automaticSnpnProcedure ∧ x.is automaticMode) ∨ (x.deed = manualSnpnProcedure ∧ x.is manualMode))) ∨ (x.is needsOnboarding ∧ ((x.deed = automaticOnboardingProcedure ∧ x.is automaticOnboardingMode) ∨ (x.deed = manualOnboardingProcedure ∧ x.is manualOnboardingMode))))) ∨ (x.is reselectionAsked ∧ x.is manualMode ∧ x.deed = manualSnpnProcedure))
  demands x := x.done = true
  respected := { deed := automaticSnpnProcedure, known := [snpnMode, automaticMode, noRegisteredSnpn] }
  broken := { deed := automaticSnpnProcedure, done := false, known := [snpnMode, automaticMode, noRegisteredSnpn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnProcedureFollowed.watch : Watch snpnProcedureFollowed where read := occasions [automaticSnpnProcedure, manualSnpnProcedure, automaticOnboardingProcedure, manualOnboardingProcedure]

/-- At switch on, the phone uses the SNPN selection mode for onboarding services in SNPN that was used before switching off. -/
abbrev onboardingModeAtSwitchOn : Rule (IdleDeed [previousOnboardingMode]) where
  sources := [⟨"23.122", "4.9.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is supportsOnboarding
  demands x := x.done = true
  respected := { deed := previousOnboardingMode, known := [switchedOn, supportsOnboarding] }
  broken := { deed := previousOnboardingMode, done := false, known := [switchedOn, supportsOnboarding] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingModeAtSwitchOn.watch : Watch onboardingModeAtSwitchOn where read := occasions [previousOnboardingMode]

/-- Once it has selected an SNPN in automatic mode, the phone attempts registration on it using the NG-RAN access technology and the subscriber identifier and credentials of the selected entry of the "list of subscriber data" or, if the PLMN subscription is selected, of the USIM. In user reselection, it does so if the SNPN is other than the previously selected one. -/
abbrev registersOnChosenSnpn : Rule (IdleDeed [registersWithSubscription]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is automaticMode ∧ x.is snpnSelected ∧ (x.is forUserReselection → ¬ x.is isPreviousSnpn)
  demands x := x.done = true
  respected := { deed := registersWithSubscription, known := [snpnMode, automaticMode, snpnSelected] }
  broken := { deed := registersWithSubscription, done := false, known := [snpnMode, automaticMode, snpnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnChosenSnpn.watch : Watch registersOnChosenSnpn where read := occasions [registersWithSubscription]

/-- If the phone is unable to select an SNPN for access for localized services in SNPN, the validity information of an entry of the lists for these services of the selected subscription is still met, it is not registered for emergency services and has no emergency PDU session, it re-attempts this SNPN selection, when it decides. -/
abbrev localizedTriedAgain : Rule (IdleDeed [localizedReattempt]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsLocalizedServices ∧ x.is localizedServicesEnabled ∧ x.is noLocalizedSnpn ∧ x.is localizedEntryStillMet ∧ ¬ x.is registeredForEmergency ∧ ¬ x.is emergencyPduSession
  demands x := x.done = true
  respected := { deed := localizedReattempt, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet] }
  broken := { deed := localizedReattempt, done := false, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedTriedAgain.watch : Watch localizedTriedAgain where read := occasions [localizedReattempt]

/-- This re-attempt, and the subsequent ones if still required, should be triggered if the validity information is still met. -/
abbrev localizedAgainWhileMet : Rule (IdleDeed [localizedReattemptLater]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is supportsLocalizedServices ∧ x.is localizedServicesEnabled ∧ x.is noLocalizedSnpn ∧ x.is localizedEntryStillMet ∧ ¬ x.is registeredForEmergency ∧ ¬ x.is emergencyPduSession
  demands x := x.done = true
  respected := { deed := localizedReattemptLater, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet] }
  broken := { deed := localizedReattemptLater, done := false, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedAgainWhileMet.watch : Watch localizedAgainWhileMet where read := occasions [localizedReattemptLater]

/-- If registration cannot be achieved because no SNPN is available, allowable, and identified by an SNPN identity in an entry of the "list of subscriber data" in the ME, the phone indicates "no service" to the user, waits until there is a new one, and then repeats the procedure. -/
abbrev noSnpnService : Rule (IdleDeed [indicatesNoService, waitsForSnpn, repeatsSnpnProcedure]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is automaticMode ∧ ((¬ (x.deed = repeatsSnpnProcedure) ∧ x.is noSnpnOfList) ∨ (x.deed = repeatsSnpnProcedure ∧ x.is waitsForSnpns ∧ x.is newSnpnOfList))
  demands x := x.done = true
  respected := { deed := indicatesNoService, known := [snpnMode, automaticMode, noSnpnOfList] }
  broken := { deed := indicatesNoService, done := false, known := [snpnMode, automaticMode, noSnpnOfList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSnpnService.watch : Watch noSnpnService where read := occasions [indicatesNoService, waitsForSnpn, repeatsSnpnProcedure]

/-- If there were SNPNs that were available, allowable, and identified by an SNPN identity in an entry of the "list of subscriber data" in the ME, but an LR failure made registration on them unsuccessful, the phone selects one of them again and enters a limited service state. -/
abbrev failedSnpnAgain : Rule (IdleDeed [selectsFailedSnpnAgain, entersLimitedService]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is automaticMode ∧ x.is snpnsOfListFailed
  demands x := x.done = true
  respected := { deed := selectsFailedSnpnAgain, known := [snpnMode, automaticMode, snpnsOfListFailed] }
  broken := { deed := selectsFailedSnpnAgain, done := false, known := [snpnMode, automaticMode, snpnsOfListFailed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedSnpnAgain.watch : Watch failedSnpnAgain where read := occasions [selectsFailedSnpnAgain, entersLimitedService]

/-- If an SNPN is removed from the "temporarily" or "permanently forbidden SNPNs" while the phone is in limited service state, it performs SNPN selection if it has no PDU session for emergency services, or else attempts it after the emergency PDU session is released. The same holds for the lists for localized services, if the phone supports access to an SNPN providing access for them and this access is enabled. -/
abbrev selectionWhenListShrinks : Rule (IdleDeed [performs snpnSelection]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is inLimitedService ∧ (((x.is leftSnpnList ∨ (x.is leftLocalizedList ∧ x.is supportsLocalizedServices ∧ x.is localizedServicesEnabled)) ∧ ¬ x.is emergencyPduSession) ∨ (x.is listLeftInEmergency ∧ x.is emergencySessionReleased))
  demands x := x.done = true
  respected := { deed := performs snpnSelection, known := [snpnMode, inLimitedService, leftSnpnList] }
  broken := { deed := performs snpnSelection, done := false, known := [snpnMode, inLimitedService, leftSnpnList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionWhenListShrinks.watch : Watch selectionWhenListShrinks where read := occasions [performs snpnSelection]

def snpnProceduresScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, snpnMode), (.deed, performs snpnSelection)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, snpnMode), (.fact, automaticMode), (.cause, noRegisteredSnpn), (.deed, automaticSnpnProcedure)] ++
  story 9 "ue 3" [(.fact, isUe), (.cause, switchedOn), (.fact, supportsOnboarding), (.deed, previousOnboardingMode)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, snpnMode), (.fact, automaticMode), (.fact, snpnSelected), (.deed, registersWithSubscription)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, supportsLocalizedServices), (.fact, localizedServicesEnabled), (.fact, noLocalizedSnpn), (.fact, localizedEntryStillMet), (.deed, localizedReattempt)] ++
  story 24 "ue 6" [(.fact, isUe), (.fact, supportsLocalizedServices), (.fact, localizedServicesEnabled), (.fact, noLocalizedSnpn), (.fact, localizedEntryStillMet), (.deed, localizedReattemptLater)] ++
  story 30 "ue 7" [(.fact, isUe), (.fact, snpnMode), (.fact, automaticMode), (.fact, noSnpnOfList), (.deed, indicatesNoService)] ++
  story 35 "ue 8" [(.fact, isUe), (.fact, snpnMode), (.fact, automaticMode), (.fact, snpnsOfListFailed), (.deed, selectsFailedSnpnAgain)] ++
  story 40 "ue 9" [(.fact, isUe), (.fact, snpnMode), (.fact, inLimitedService), (.cause, leftSnpnList), (.deed, performs snpnSelection)]

def snpnProceduresSubject : Subject where
  title := "23.122: procedures of SNPN selection"
  members := [⟨snpnSelectionProcess.watch⟩, ⟨snpnProcedureFollowed.watch⟩, ⟨onboardingModeAtSwitchOn.watch⟩, ⟨registersOnChosenSnpn.watch⟩,
    ⟨localizedTriedAgain.watch⟩, ⟨localizedAgainWhileMet.watch⟩, ⟨noSnpnService.watch⟩, ⟨failedSnpnAgain.watch⟩,
    ⟨selectionWhenListShrinks.watch⟩]
  scenario := snpnProceduresScenario
  together := Or.inr (by decide +kernel)

/-! ## SNPN selection held back by an emergency -/

/-- When an SNPN leaves a list of forbidden SNPNs, or one of those for localized services while this access is supported and enabled, and the phone in limited service state has an established emergency PDU session, it does not perform the SNPN selection that this brings about before the session is released. -/
abbrev noSelectionBeforeRelease : Rule (IdleDeed [selectsAfterListChange]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is inLimitedService ∧ (x.is leftSnpnList ∨ (x.is leftLocalizedList ∧ x.is supportsLocalizedServices ∧ x.is localizedServicesEnabled)) ∧ x.is emergencyPduSession
  demands x := x.done = false
  respected := { deed := selectsAfterListChange, done := false, known := [snpnMode, inLimitedService, emergencyPduSession, leftSnpnList] }
  broken := { deed := selectsAfterListChange, known := [snpnMode, inLimitedService, emergencyPduSession, leftSnpnList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSelectionBeforeRelease.watch : Watch noSelectionBeforeRelease where read := occasions [selectsAfterListChange]

/-- A phone registered for emergency services, or with an established emergency PDU session, does not re-attempt the SNPN selection for access for localized services in SNPN. -/
abbrev noLocalizedReattemptInEmergency : Rule (IdleDeed [localizedReattempt]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is registeredForEmergency ∨ x.is emergencyPduSession
  demands x := x.done = false
  respected := { deed := localizedReattempt, done := false, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet, emergencyPduSession] }
  broken := { deed := localizedReattempt, known := [supportsLocalizedServices, localizedServicesEnabled, noLocalizedSnpn, localizedEntryStillMet, emergencyPduSession] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalizedReattemptInEmergency.watch : Watch noLocalizedReattemptInEmergency where read := occasions [localizedReattempt]

def emergencyHoldsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, snpnMode), (.fact, inLimitedService), (.fact, emergencyPduSession), (.cause, leftSnpnList), (.omission, selectsAfterListChange)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, registeredForEmergency), (.omission, localizedReattempt)]

def emergencyHoldsSubject : Subject where
  title := "23.122: SNPN selection held back by an emergency"
  members := [⟨noSelectionBeforeRelease.watch⟩, ⟨noLocalizedReattemptInEmergency.watch⟩]
  scenario := emergencyHoldsScenario
  together := Or.inr (by decide +kernel)

/-! ## Manual SNPN selection -/

/-- The phone may indicate to the user whether the available SNPNs are in a list of "temporarily" or "permanently forbidden SNPNs". If it supports access to an SNPN providing access for localized services in SNPN, it may indicate whether an available SNPN is in a list of preferred SNPNs, or broadcasts a GIN of a list of preferred GINs, for these services and whether the validity information is met, and whether it is in a list of forbidden SNPNs for them. -/
abbrev snpnListsMayBeShown : Rule (IdleDeed [indicatesSnpnListed, indicatesLocalizedPreferred, indicatesLocalizedListed]) where
  sources := [⟨"23.122", "4.9.3.1.2"⟩, ⟨"23.122", "4.9.3.1.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.is manualSnpnProcedureRuns ∧ (x.deed = indicatesSnpnListed ∨ x.is supportsLocalizedServices)) ∨ (x.is manualOnboardingRuns ∧ x.deed = indicatesSnpnListed)
  demands x := x.done = true
  respected := { deed := indicatesSnpnListed, known := [manualSnpnProcedureRuns] }
  broken := { deed := indicatesSnpnListed, done := false, known := [manualSnpnProcedureRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnListsMayBeShown.watch : Watch snpnListsMayBeShown where read := occasions [indicatesSnpnListed, indicatesLocalizedPreferred, indicatesLocalizedListed]

/-- For each SNPN that it indicates, the phone forwards the human-readable network name along with the SNPN identity to the upper layers, if the system information broadcast for the SNPN includes this name. -/
abbrev snpnNameForwarded : Rule (IdleDeed [forwardsSnpnName]) where
  sources := [⟨"23.122", "4.9.3.1.2"⟩, ⟨"23.122", "4.9.3.1.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is manualSnpnProcedureRuns ∨ x.is manualOnboardingRuns) ∧ x.is snpnShown ∧ x.is snpnNameBroadcast
  demands x := x.done = true
  respected := { deed := forwardsSnpnName, known := [manualSnpnProcedureRuns, snpnShown, snpnNameBroadcast] }
  broken := { deed := forwardsSnpnName, done := false, known := [manualSnpnProcedureRuns, snpnShown, snpnNameBroadcast] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnNameForwarded.watch : Watch snpnNameForwarded where read := occasions [forwardsSnpnName]

/-- The user may select an SNPN. -/
abbrev userMaySelectSnpn : Rule (IdleDeed [snpnSelectionByUser]) where
  sources := [⟨"23.122", "4.9.3.1.2"⟩]
  strength := .may
  actors := ["user"]
  applies x := x.is manualSnpnProcedureRuns
  demands x := x.done = true
  respected := { deed := snpnSelectionByUser, known := [manualSnpnProcedureRuns] }
  broken := { deed := snpnSelectionByUser, done := false, known := [manualSnpnProcedureRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userMaySelectSnpn.watch : Watch userMaySelectSnpn where read := occasions [snpnSelectionByUser]

def manualSnpnScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, manualSnpnProcedureRuns), (.deed, indicatesSnpnListed)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, manualSnpnProcedureRuns), (.fact, snpnShown), (.fact, snpnNameBroadcast), (.deed, forwardsSnpnName)] ++
  story 9 "network 3" [(.fact, isUe), (.fact, manualSnpnProcedureRuns), (.deed, snpnSelectionByUser)]

def manualSnpnSubject : Subject where
  title := "23.122: manual SNPN selection"
  members := [⟨snpnListsMayBeShown.watch⟩, ⟨snpnNameForwarded.watch⟩, ⟨userMaySelectSnpn.watch⟩]
  scenario := manualSnpnScenario
  together := Or.inr (by decide +kernel)

/-! ## Onboarding services in SNPN -/

/-- Once the phone, or the user in manual mode, has selected the SNPN for onboarding services in SNPN, the phone attempts initial registration for these services on it, using the default UE credentials for primary authentication, over NG-RAN. -/
abbrev registersToOnboard : Rule (IdleDeed [registersForOnboarding]) where
  sources := [⟨"23.122", "4.9.3.1.3"⟩, ⟨"23.122", "4.9.3.1.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onboardingSnpnSelected
  demands x := x.done = true
  respected := { deed := registersForOnboarding, known := [onboardingSnpnSelected] }
  broken := { deed := registersForOnboarding, done := false, known := [onboardingSnpnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersToOnboard.watch : Watch registersToOnboard where read := occasions [registersForOnboarding]

/-- In automatic mode, if successful registration is achieved, the phone may indicate the selected SNPN to upper layers. -/
abbrev onboardingSnpnMayBeIndicated : Rule (IdleDeed [indicatesOnboardingSnpn]) where
  sources := [⟨"23.122", "4.9.3.1.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is lrAccepted ∧ (x.is registeredForOnboarding ∨ x.is registeringForOnboarding) ∧ x.is automaticOnboardingMode
  demands x := x.done = true
  respected := { deed := indicatesOnboardingSnpn, known := [registeredForOnboarding, automaticOnboardingMode, lrAccepted] }
  broken := { deed := indicatesOnboardingSnpn, done := false, known := [registeredForOnboarding, automaticOnboardingMode, lrAccepted] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingSnpnMayBeIndicated.watch : Watch onboardingSnpnMayBeIndicated where read := occasions [indicatesOnboardingSnpn]

/-- In automatic mode, if this registration is not successful, the phone can select another SNPN that indicates that onboarding is allowed and matches the onboarding SNPN selection information, if pre-configured, and attempt the registration on it; or perform SNPN selection not for onboarding services, by its SNPN selection mode. If there is no such SNPN, or an LR failure made registration on all of them unsuccessful, it can indicate no onboarding services to upper layers, enter limited service state and wait until a new such SNPN is available to repeat the procedure; or perform SNPN selection not for onboarding services. -/
abbrev afterFailedOnboarding : Rule (IdleDeed [triesOtherOnboardingSnpn, ordinarySnpnSelection, indicatesNoOnboarding, entersLimitedService, waitsForOnboardingSnpn]) where
  sources := [⟨"23.122", "4.9.3.1.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is automaticOnboardingMode ∧ (((x.deed = triesOtherOnboardingSnpn ∨ x.deed = ordinarySnpnSelection) ∧ x.is onboardingRegistrationFails ∧ x.is otherOnboardingSnpn) ∨ (¬ (x.deed = triesOtherOnboardingSnpn) ∧ x.is noOnboardingRegistration))
  demands x := x.done = true
  respected := { deed := triesOtherOnboardingSnpn, known := [automaticOnboardingMode, otherOnboardingSnpn, onboardingRegistrationFails] }
  broken := { deed := triesOtherOnboardingSnpn, done := false, known := [automaticOnboardingMode, otherOnboardingSnpn, onboardingRegistrationFails] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterFailedOnboarding.watch : Watch afterFailedOnboarding where read := occasions [triesOtherOnboardingSnpn, ordinarySnpnSelection, indicatesNoOnboarding, entersLimitedService, waitsForOnboardingSnpn]

/-- In manual mode, the phone indicates to upper layers one or more SNPNs which are available and indicate that onboarding is allowed, and for each of them whether it matches the onboarding SNPN selection information, if pre-configured. -/
abbrev onboardingSnpnsShown : Rule (IdleDeed [indicatesOnboardingSnpns, indicatesOnboardingMatch]) where
  sources := [⟨"23.122", "4.9.3.1.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is manualOnboardingRuns ∧ (x.deed = indicatesOnboardingMatch → x.is snpnShown ∧ x.is hasOnboardingInformation)
  demands x := x.done = true
  respected := { deed := indicatesOnboardingSnpns, known := [manualOnboardingRuns] }
  broken := { deed := indicatesOnboardingSnpns, done := false, known := [manualOnboardingRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingSnpnsShown.watch : Watch onboardingSnpnsShown where read := occasions [indicatesOnboardingSnpns, indicatesOnboardingMatch]

/-- These include the SNPNs of the lists of "permanently" and "temporarily forbidden SNPNs for onboarding services in SNPN". -/
abbrev forbiddenOnboardingShown : Rule (IdleDeed [hidesForbiddenOnboarding]) where
  sources := [⟨"23.122", "4.9.3.1.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is manualOnboardingRuns
  demands x := x.done = false
  respected := { deed := hidesForbiddenOnboarding, done := false, known := [manualOnboardingRuns] }
  broken := { deed := hidesForbiddenOnboarding, known := [manualOnboardingRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenOnboardingShown.watch : Watch forbiddenOnboardingShown where read := occasions [hidesForbiddenOnboarding]

def onboardingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, onboardingSnpnSelected), (.deed, registersForOnboarding)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, registeredForOnboarding), (.fact, automaticOnboardingMode), (.cause, lrAccepted), (.deed, indicatesOnboardingSnpn)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, automaticOnboardingMode), (.fact, otherOnboardingSnpn), (.cause, onboardingRegistrationFails), (.deed, triesOtherOnboardingSnpn)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, manualOnboardingRuns), (.deed, indicatesOnboardingSnpns)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, manualOnboardingRuns), (.omission, hidesForbiddenOnboarding)]

def onboardingSubject : Subject where
  title := "23.122: SNPN selection for onboarding services in SNPN"
  members := [⟨registersToOnboard.watch⟩, ⟨onboardingSnpnMayBeIndicated.watch⟩, ⟨afterFailedOnboarding.watch⟩, ⟨onboardingSnpnsShown.watch⟩,
    ⟨forbiddenOnboardingShown.watch⟩]
  scenario := onboardingScenario
  together := Or.inr (by decide +kernel)

/-! ## Localized services in SNPN, and the state "No SIM" -/

/-- The events of 4.9.3.3 for a phone in automatic SNPN selection mode that supports access to an SNPN providing access for localized services: this access is enabled or disabled; or, while it is enabled, the validity information of the selected SNPN, selected for these services, is no longer met, or that of an entry of the lists for them becomes met while the selected SNPN is not selected for them. -/
def localizedChange (known : List Act) : Bool :=
  let has := known.contains
  has localizedSwitched || (has localizedServicesEnabled && ((has localizedSnpn && has validityOfSelectedEnds) || (!has localizedSnpn && has localizedValidityMet)))
/-- The conditions of 4.9.4 under which there is effectively no selected SNPN. -/
def noSimState (known : List Act) : Bool :=
  let has := known.contains
  let nothingForPlmn := !has parametersOfPlmnSubscription || has withoutUsim
  if has supportsCredentialsHolder then ((has emptySubscriberList || has allEntriesRefused) && nothingForPlmn) || has allHolderSnpnsRefused else has emptySubscriberList || has allEntriesRefused

/-- For a phone in automatic SNPN selection mode that supports access to an SNPN providing access for localized services in SNPN: when this access is changed between disabled and enabled or, while it is enabled, when the validity information of the selected SNPN, selected for these services, is no longer met, or when that of an entry of the lists for them changes from not met to met while the selected SNPN is not selected for them, the phone may perform SNPN selection by 4.9.3.1.1 if it has no emergency PDU session and is not registered for emergency services, and otherwise after the emergency PDU session is released. -/
abbrev localizedSelection : Rule (IdleDeed [localizedNewSelection]) where
  sources := [⟨"23.122", "4.9.3.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsLocalizedServices ∧ x.is automaticMode ∧ ((localizedChange x.known = true ∧ ¬ x.is emergencyPduSession ∧ ¬ x.is registeredForEmergency) ∨ (x.is localizedChangeInEmergency ∧ x.is emergencySessionReleased))
  demands x := x.done = true
  respected := { deed := localizedNewSelection, known := [supportsLocalizedServices, automaticMode, localizedSwitched] }
  broken := { deed := localizedNewSelection, done := false, known := [supportsLocalizedServices, automaticMode, localizedSwitched] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedSelection.watch : Watch localizedSelection where read := occasions [localizedNewSelection]

/-- After such a change, a phone with an emergency PDU session, or registered for emergency services, does not perform this SNPN selection before the emergency PDU session is released. -/
abbrev noLocalizedSelectionBeforeRelease : Rule (IdleDeed [localizedNewSelection]) where
  sources := [⟨"23.122", "4.9.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsLocalizedServices ∧ x.is automaticMode ∧ localizedChange x.known = true ∧ (x.is emergencyPduSession ∨ x.is registeredForEmergency) ∧ ¬ x.is emergencySessionReleased
  demands x := x.done = false
  respected := { deed := localizedNewSelection, done := false, known := [supportsLocalizedServices, automaticMode, emergencyPduSession, localizedSwitched] }
  broken := { deed := localizedNewSelection, known := [supportsLocalizedServices, automaticMode, emergencyPduSession, localizedSwitched] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalizedSelectionBeforeRelease.watch : Watch noLocalizedSelectionBeforeRelease where read := occasions [localizedNewSelection]

/-- If it has an emergency PDU session or is registered for emergency services, and the validity information of the selected SNPN is no longer met, the phone performs a local release of all PDU sessions except the emergency PDU session. -/
abbrev sessionsReleasedInEmergency : Rule (IdleDeed [releasesOtherSessions]) where
  sources := [⟨"23.122", "4.9.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsLocalizedServices ∧ x.is automaticMode ∧ localizedChange x.known = true ∧ (x.is emergencyPduSession ∨ x.is registeredForEmergency) ∧ (x.is validityOfSelectedEnds ∨ x.is selectedNoLongerValid)
  demands x := x.done = true
  respected := { deed := releasesOtherSessions, known := [supportsLocalizedServices, automaticMode, localizedServicesEnabled, localizedSnpn, emergencyPduSession, validityOfSelectedEnds] }
  broken := { deed := releasesOtherSessions, done := false, known := [supportsLocalizedServices, automaticMode, localizedServicesEnabled, localizedSnpn, emergencyPduSession, validityOfSelectedEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsReleasedInEmergency.watch : Watch sessionsReleasedInEmergency where read := occasions [releasesOtherSessions]

/-- There is effectively no selected SNPN, the state "No SIM", for a phone that does not support access to an SNPN using credentials from a credentials holder, if the "list of subscriber data" is empty or if, for each entry whose SNPN or an equivalent one is available, authentication failed or "illegal ME" or "illegal UE" was received on it. For a phone that supports this access, the same holds if, in addition, it is not provisioned with SNPN selection parameters associated with the PLMN subscription or has no USIM; and it is also so if authentication failed, or one of these answers was received, in each available SNPN that supports this access and that it could select by its lists of preferred SNPNs or GINs, by those for localized services that are enabled and with validity information met, or as an SNPN of no list that allows registration attempts from phones not configured for it. Otherwise it is not in this state. -/
abbrev noSimStateReached : Rule (IdleDeed [takesNoSimState]) where
  sources := [⟨"23.122", "4.9.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode
  demands x := x.done = noSimState x.known
  respected := { deed := takesNoSimState, known := [snpnMode, emptySubscriberList] }
  broken := { deed := takesNoSimState, done := false, known := [snpnMode, emptySubscriberList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSimStateReached.watch : Watch noSimStateReached where read := occasions [takesNoSimState]

def localizedAndNoSimScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsLocalizedServices), (.fact, automaticMode), (.cause, localizedSwitched), (.deed, localizedNewSelection)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, supportsLocalizedServices), (.fact, automaticMode), (.fact, localizedServicesEnabled), (.fact, localizedSnpn), (.fact, emergencyPduSession), (.cause, validityOfSelectedEnds), (.deed, releasesOtherSessions)] ++
  story 14 "ue 3" [(.fact, isUe), (.fact, snpnMode), (.fact, emptySubscriberList), (.deed, takesNoSimState)] ++
  story 18 "ue 4" [(.fact, isUe), (.fact, supportsLocalizedServices), (.fact, automaticMode), (.fact, emergencyPduSession), (.cause, localizedSwitched), (.omission, localizedNewSelection)]

def localizedAndNoSimSubject : Subject where
  title := "23.122: localized services in SNPN and the state No SIM"
  members := [⟨localizedSelection.watch⟩, ⟨sessionsReleasedInEmergency.watch⟩, ⟨noSimStateReached.watch⟩, ⟨noLocalizedSelectionBeforeRelease.watch⟩]
  scenario := localizedAndNoSimScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
