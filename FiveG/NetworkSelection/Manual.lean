import FiveG.NetworkSelection.Events

/-! Manual selection of a PLMN: what is indicated to the user, the registration that follows, and when the phone leaves the choice of the user (23.122 3.1, 4.4.3.1.2, 4.9.3.1.2, 4.9.3.1.4). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Indications in manual mode -/

/-- The lists whose PLMNs are indicated to the user all the same. -/
def indicatedLists : List String := [forbiddenPlmns, forbiddenForGprs, unsupportedServices, plmnsAtPlace, nbIotNotAllowed, n1NotAllowed, noVoiceInSatelliteNgran, noVoiceInN1, satelliteEutranNotAllowed, satelliteNgranNotAllowed, eutranNotAllowed, noVoiceInEutran, restrictedTechnologies, lspPlmnsAtPlace]
/-- The lists that the phone ignores for the registration on the PLMN that the user selected. -/
def ignoredLists : List String := [laRoaming, taRoaming, ta5Roaming, laRegional, taRegional, ta5Regional, forbiddenForGprs, plmnsAtPlace, forbiddenPlmns, nbIotNotAllowed, n1NotAllowed, noVoiceInSatelliteNgran, noVoiceInN1, satelliteEutranNotAllowed, satelliteNgranNotAllowed, eutranNotAllowed, noVoiceInEutran, restrictedTechnologies, lspPlmnsAtPlace]
/-- The lists that it ignores for the registration on the SNPN that the user selected, and on the one selected for onboarding services in SNPN. -/
def ignoredForSnpn : List String := [ta5Roaming, ta5Regional, temporarySnpns, permanentSnpns, permanentLocalized, temporaryLocalized]
def ignoredForOnboarding : List String := [ta5Roaming, ta5Regional, temporaryOnboarding, permanentOnboarding]
def allIgnored : List String := ignoredLists ++ snpnForbiddenLists
/-- The lists that it ignores after a manual selection of a CSG in the registered PLMN; in another PLMN, also the "forbidden PLMNs". -/
def ignoredForCsg : List String := [laRoaming, taRoaming, laRegional, taRegional, forbiddenForGprs]

/-- In manual mode, the phone indicates to the user whether there are any PLMNs available, using all the access technologies that it supports. -/
abbrev availableIndicated : Rule (IdleDeed [indicatesAvailable]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is manualProcedureRuns
  demands x := x.done = true
  respected := { deed := indicatesAvailable, known := [manualProcedureRuns] }
  broken := { deed := indicatesAvailable, done := false, known := [manualProcedureRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableIndicated.watch : Watch availableIndicated where read := occasions [indicatesAvailable]

/-- This includes the PLMNs of the "forbidden PLMNs", the "forbidden PLMNs for GPRS service", those which only offer services not supported by the phone, and those of its lists of PLMNs not allowed at the present location and of PLMNs without a capability or with restrictions. -/
abbrev listedPlmnsIndicated : Rule (IdleDeed (indicatedLists.map indicatesDespite)) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is manualProcedureRuns ∧ x.is plmnAvailable
  demands x := x.done = true
  respected := { deed := indicatesDespite forbiddenPlmns, known := [manualProcedureRuns, plmnAvailable] }
  broken := { deed := indicatesDespite forbiddenPlmns, done := false, known := [manualProcedureRuns, plmnAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listedPlmnsIndicated.watch : Watch listedPlmnsIndicated where read := occasions (indicatedLists.map indicatesDespite)

/-- A phone which supports GSM COMPACT also indicates GSM COMPACT PLMNs. In GSM COMPACT, the non-support of voice services is indicated to the user. -/
abbrev compactIndicated : Rule (IdleDeed [indicatesCompact, indicatesNoVoice]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is compactPlmnAvailable ∧ (x.deed = indicatesCompact → x.is supportsCompact)
  demands x := x.done = true
  respected := { deed := indicatesCompact, known := [compactPlmnAvailable, supportsCompact] }
  broken := { deed := indicatesCompact, done := false, known := [compactPlmnAvailable, supportsCompact] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compactIndicated.watch : Watch compactIndicated where read := occasions [indicatesCompact, indicatesNoVoice]

/-- If the HPLMN provides on the SIM additional information on the available PLMNs, the phone indicates it to the user. -/
abbrev simInformationIndicated : Rule (IdleDeed [indicatesSimInformation]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is simInformationPresent
  demands x := x.done = true
  respected := { deed := indicatesSimInformation, known := [simInformationPresent] }
  broken := { deed := indicatesSimInformation, done := false, known := [simInformationPresent] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simInformationIndicated.watch : Watch simInformationIndicated where read := occasions [indicatesSimInformation]

/-- The HPLMN may provide such information on the SIM as free text, for example preferred partner, roaming agreement status or supported services. -/
abbrev simInformationMayBeGiven : Rule (IdleDeed [providesPlmnInformation]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["HPLMN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := providesPlmnInformation }
  broken := { deed := providesPlmnInformation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simInformationMayBeGiven.watch : Watch simInformationMayBeGiven where read := occasions [providesPlmnInformation]

/-- The phone may indicate whether the available PLMNs are present on the EHPLMN list, the Forbidden list, the User Controlled or the Operator Controlled PLMN list, or on none of them. -/
abbrev mayIndicateLists : Rule (IdleDeed [indicatesListOfPlmn]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is manualProcedureRuns
  demands x := x.done = true
  respected := { deed := indicatesListOfPlmn, known := [manualProcedureRuns] }
  broken := { deed := indicatesListOfPlmn, done := false, known := [manualProcedureRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateLists.watch : Watch mayIndicateLists where read := occasions [indicatesListOfPlmn]

/-- The phone may indicate to the user that PLMNs support disaster roaming services, if it supports MINT, MINT-EPS or both, is not registered via non-3GPP access connected to 5GCN, has no PDN connection via an ePDG connected to EPC, has detected that the registered PLMN is a UE determined PLMN with disaster condition, if only forbidden PLMNs are available or no allowable one can be selected in steps i) to v), and it receives the indication that some of them provide disaster roaming services to the phones of the registered PLMN. -/
abbrev mayIndicateDisasterRoaming : Rule (IdleDeed [indicatesDisasterRoaming]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.is supportsMint ∨ x.is supportsMintEps) ∧ ¬ x.is (registered .non) ∧ ¬ x.is hasEpdgConnection ∧ x.is registeredInDisaster ∧ x.is noNormalChoice ∧ x.is disasterRoamingOffered
  demands x := x.done = true
  respected := { deed := indicatesDisasterRoaming, known := [supportsMint, registeredInDisaster, noNormalChoice, disasterRoamingOffered] }
  broken := { deed := indicatesDisasterRoaming, done := false, known := [supportsMint, registeredInDisaster, noNormalChoice, disasterRoamingOffered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateDisasterRoaming.watch : Watch mayIndicateDisasterRoaming where read := occasions [indicatesDisasterRoaming]

/-- For each CAG-ID presented, a phone supporting CAG may indicate whether it is authorized based on the "Allowed CAG list"; for a PLMN presented without a list of CAG-IDs whose entry in the "CAG information list" says so, that it is only allowed to access the PLMN via CAG cells. -/
abbrev cagIndications : Rule (IdleDeed [indicatesCagAuthorized, indicatesCagOnly]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsCag ∧ ((x.deed = indicatesCagAuthorized ∧ x.is cagIdPresented) ∨ (x.deed = indicatesCagOnly ∧ x.is presentedWithoutCag ∧ x.is onlyViaCag))
  demands x := x.done = true
  respected := { deed := indicatesCagAuthorized, known := [supportsCag, cagIdPresented] }
  broken := { deed := indicatesCagAuthorized, done := false, known := [supportsCag, cagIdPresented] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagIndications.watch : Watch cagIndications where read := occasions [indicatesCagAuthorized, indicatesCagOnly]

/-- If NAS receives from AS a human-readable network name associated with a CAG-ID and a PLMN ID, it sends the name along with the CAG-ID and the PLMN ID to the upper layer. -/
abbrev nameOfCagSent : Rule (IdleDeed [sendsCagName]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is cagNameReceived
  demands x := x.done = true
  respected := { deed := sendsCagName, known := [cagNameReceived] }
  broken := { deed := sendsCagName, done := false, known := [cagNameReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nameOfCagSent.watch : Watch nameOfCagSent where read := occasions [sendsCagName]

def manualScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, manualProcedureRuns), (.deed, indicatesAvailable)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, plmnAvailable), (.cause, manualProcedureRuns), (.deed, indicatesDespite forbiddenPlmns)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, compactPlmnAvailable), (.fact, supportsCompact), (.deed, indicatesCompact)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, simInformationPresent), (.deed, indicatesSimInformation)] ++
  story 15 "ue 5" [(.fact, isUe), (.deed, providesPlmnInformation)] ++
  story 17 "ue 6" [(.fact, isUe), (.cause, manualProcedureRuns), (.deed, indicatesListOfPlmn)] ++
  story 20 "ue 7" [(.fact, isUe), (.fact, supportsMint), (.fact, registeredInDisaster), (.fact, noNormalChoice), (.fact, disasterRoamingOffered), (.deed, indicatesDisasterRoaming)] ++
  story 26 "ue 8" [(.fact, isUe), (.fact, supportsCag), (.fact, cagIdPresented), (.deed, indicatesCagAuthorized)] ++
  story 30 "ue 9" [(.fact, isUe), (.cause, cagNameReceived), (.deed, sendsCagName)]

def manualSubject : Subject where
  title := "23.122: indications in manual mode"
  members := [⟨availableIndicated.watch⟩, ⟨listedPlmnsIndicated.watch⟩, ⟨compactIndicated.watch⟩, ⟨simInformationIndicated.watch⟩,
    ⟨simInformationMayBeGiven.watch⟩, ⟨mayIndicateLists.watch⟩, ⟨mayIndicateDisasterRoaming.watch⟩, ⟨cagIndications.watch⟩,
    ⟨nameOfCagSent.watch⟩]
  scenario := manualScenario
  together := Or.inr (by decide +kernel)

/-! ## Registration after a manual selection -/

/-- In manual mode, the phone tries to obtain normal service on a VPLMN only when the user makes a manual selection. -/
abbrev serviceOnlyAfterSelection : Rule (IdleDeed [normalServiceOnVplmn]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is manualMode ∧ ¬ x.is registeredAvailable ∧ x.done = true
  demands x := x.is plmnSelectedByUser
  respected := { deed := normalServiceOnVplmn, known := [plmnSelectedByUser, manualMode] }
  broken := { deed := normalServiceOnVplmn, known := [manualMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceOnlyAfterSelection.watch : Watch serviceOnlyAfterSelection where read := occasions [normalServiceOnVplmn]

/-- Upon selection by the user, NAS provides AS with the selected PLMN ID and, if the user selected a CAG-ID too, with it; otherwise, for a phone supporting CAG, with an indication to select a non-CAG cell. -/
abbrev selectionGoesToAs : Rule (IdleDeed [providesSelectedPlmn, providesSelectedCag, indicatesNonCagCell]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["NAS", "MS", "UE"]
  applies x := x.is plmnSelectedByUser ∧ (x.deed = providesSelectedPlmn ∨ x.is supportsCag)
  demands x := x.done = (if x.deed = providesSelectedPlmn then true else if x.deed = providesSelectedCag then x.is cagSelectedByUser else !x.is cagSelectedByUser)
  respected := { deed := providesSelectedPlmn, known := [plmnSelectedByUser] }
  broken := { deed := providesSelectedPlmn, done := false, known := [plmnSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionGoesToAs.watch : Watch selectionGoesToAs where read := occasions [providesSelectedPlmn, providesSelectedCag, indicatesNonCagCell]

/-- The phone then initiates registration on this PLMN and, if the user selected a CAG-ID, on a cell which broadcasts it, using the access technology chosen by the user for this PLMN or, without such a choice, the highest priority one available for it if the associated access technologies have a priority order. If the user selects an SNPN, the phone initiates registration on this SNPN. -/
abbrev registersOnSelected : Rule (IdleDeed [registrationOnSelected, usesChosenTechnology, usesHighestTechnology]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is snpnChosenByUser ∧ x.deed = registrationOnSelected) ∨ x.is plmnSelectedByUser ∧ (x.deed = registrationOnSelected ∨ (x.deed = usesChosenTechnology ∧ x.is technologyChosenByUser) ∨ (x.deed = usesHighestTechnology ∧ ¬ x.is technologyChosenByUser ∧ x.is technologiesHaveOrder))
  demands x := x.done = true
  respected := { deed := registrationOnSelected, known := [plmnSelectedByUser] }
  broken := { deed := registrationOnSelected, done := false, known := [plmnSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnSelected.watch : Watch registersOnSelected where read := occasions [registrationOnSelected, usesChosenTechnology, usesHighestTechnology]

/-- For the registration that follows a selection by the user, the phone ignores the contents of its lists: after the selection of a PLMN, those of forbidden areas and PLMNs, of PLMNs not allowed at the present location, and of PLMNs without a capability or with restrictions; after the selection of a CSG that is in neither CSG list, in the registered PLMN, the forbidden areas of location and tracking areas and the "forbidden PLMNs for GPRS service"; after the selection of a CSG in another PLMN, these and the "forbidden PLMNs". After the selection of an SNPN, it ignores the 5GS forbidden tracking areas for roaming and for regional provision of service, and the temporarily and permanently forbidden SNPNs, those for localized services included; after that of an SNPN for onboarding services in SNPN, the same tracking areas and the temporarily and permanently forbidden SNPNs for onboarding services. -/
abbrev listsIgnored : Rule (IdleDeed (allIgnored.map ignoresList)) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.4.3.1.3.2"⟩, ⟨"23.122", "4.4.3.1.3.3"⟩, ⟨"23.122", "4.9.3.1.2"⟩, ⟨"23.122", "4.9.3.1.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is registeringOnUserPlmn ∧ x.deed ∈ ignoredLists.map ignoresList) ∨ (x.is registeringOnUserSnpn ∧ x.deed ∈ ignoredForSnpn.map ignoresList) ∨ (x.is registeringOnUserOnboardingSnpn ∧ x.deed ∈ ignoredForOnboarding.map ignoresList) ∨ (x.is registeringOnUserCsg ∧ x.deed ∈ ignoredForCsg.map ignoresList) ∨ (x.is registeringOnOtherCsg ∧ x.deed ∈ (forbiddenPlmns :: ignoredForCsg).map ignoresList)
  demands x := x.done = true
  respected := { deed := ignoresList forbiddenPlmns, known := [registeringOnUserPlmn] }
  broken := { deed := ignoresList forbiddenPlmns, done := false, known := [registeringOnUserPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsIgnored.watch : Watch listsIgnored where read := occasions (allIgnored.map ignoresList)

/-- For this registration, if NAS has indicated to select a non-CAG cell, the phone ignores the indication that it is only allowed to access 5GS via CAG cells for the selected PLMN; if it has indicated a CAG-ID that is not authorized, the phone considers it as authorized for this registration attempt. -/
abbrev cagRestrictionsLifted : Rule (IdleDeed [ignoresCagOnly, takesCagAsAuthorized]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is registeringOnUserPlmn ∧ ((x.deed = ignoresCagOnly ∧ x.is nonCagCellIndicated ∧ x.is onlyViaCag) ∨ (x.deed = takesCagAsAuthorized ∧ x.is cagSelectedByUser ∧ ¬ x.is selectedCagAuthorized))
  demands x := x.done = true
  respected := { deed := ignoresCagOnly, known := [registeringOnUserPlmn, nonCagCellIndicated, onlyViaCag] }
  broken := { deed := ignoresCagOnly, done := false, known := [registeringOnUserPlmn, nonCagCellIndicated, onlyViaCag] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagRestrictionsLifted.watch : Watch cagRestrictionsLifted where read := occasions [ignoresCagOnly, takesCagAsAuthorized]

/-- Manual network selection is not performed while the phone has or is establishing a PDU session for emergency services, a PDN connection or PDP context for emergency bearer services or a CS emergency call, is registered for emergency services, or has an ongoing emergency services fallback procedure. Manual SNPN selection is not performed while the phone has a PDU session for emergency services; the other cases concern PLMNs. -/
abbrev noManualSelectionInEmergency : Rule (IdleDeed [manualSelection]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is snpnMode ∧ x.is emergencyPduSession) ∨ (¬ x.is snpnMode ∧ (x.is emergencySessionOrCall ∨ x.is registeredForEmergency ∨ x.is emergencyFallbackRuns))
  demands x := x.done = false
  respected := { deed := manualSelection, done := false, known := [emergencySessionOrCall] }
  broken := { deed := manualSelection, known := [emergencySessionOrCall] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noManualSelectionInEmergency.watch : Watch noManualSelectionInEmergency where read := occasions [manualSelection]

/-- After selection of a PLMN and CAG-ID, if AS does not indicate that it found a cell of this PLMN which broadcasts this CAG-ID, the phone indicates to the user that it cannot find them. -/
abbrev cagNotFound : Rule (IdleDeed [indicatesCagNotFound]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectedCagNotFound
  demands x := x.done = true
  respected := { deed := indicatesCagNotFound, known := [selectedCagNotFound] }
  broken := { deed := indicatesCagNotFound, done := false, known := [selectedCagNotFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagNotFound.watch : Watch cagNotFound where read := occasions [indicatesCagNotFound]

/-- It may then attempt to camp on a suitable cell of the selected PLMN or on an acceptable cell. The suitable cell is a CAG cell broadcasting an authorized CAG-ID or, unless the phone is only allowed to access 5GS via CAG cells for this PLMN, a non-CAG cell. -/
abbrev campsAfterCagNotFound : Rule (IdleDeed [campsOnAuthorizedCagCell, campsOnNonCagCell, campsOnAcceptableCell]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is selectedCagNotFound ∧ (x.deed = campsOnNonCagCell → ¬ x.is onlyViaCag)
  demands x := x.done = true
  respected := { deed := campsOnAuthorizedCagCell, known := [selectedCagNotFound] }
  broken := { deed := campsOnAuthorizedCagCell, done := false, known := [selectedCagNotFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def campsAfterCagNotFound.watch : Watch campsAfterCagNotFound where read := occasions [campsOnAuthorizedCagCell, campsOnNonCagCell, campsOnAcceptableCell]

def manualSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, manualMode), (.cause, plmnSelectedByUser), (.deed, normalServiceOnVplmn)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, plmnSelectedByUser), (.deed, providesSelectedPlmn)] ++
  story 8 "ue 3" [(.fact, isUe), (.cause, plmnSelectedByUser), (.deed, registrationOnSelected)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, registeringOnUserPlmn), (.deed, ignoresList forbiddenPlmns)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, registeringOnUserPlmn), (.fact, nonCagCellIndicated), (.fact, onlyViaCag), (.deed, ignoresCagOnly)] ++
  story 19 "ue 6" [(.fact, isUe), (.fact, emergencySessionOrCall), (.omission, manualSelection)] ++
  story 22 "ue 7" [(.fact, isUe), (.cause, selectedCagNotFound), (.deed, indicatesCagNotFound)] ++
  story 25 "ue 8" [(.fact, isUe), (.cause, selectedCagNotFound), (.deed, campsOnAuthorizedCagCell)]

def manualSecondSubject : Subject where
  title := "23.122: registration after a manual selection"
  members := [⟨serviceOnlyAfterSelection.watch⟩, ⟨selectionGoesToAs.watch⟩, ⟨registersOnSelected.watch⟩, ⟨listsIgnored.watch⟩,
    ⟨cagRestrictionsLifted.watch⟩, ⟨noManualSelectionInEmergency.watch⟩, ⟨cagNotFound.watch⟩, ⟨campsAfterCagNotFound.watch⟩]
  scenario := manualSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## Leaving the PLMN that the user selected -/

/-- The cases in which a phone registered on a PLMN selected by the user registers automatically on a different one: an equivalent PLMN, which for disaster roaming offers it for the same PLMN; automatic mode selected by the user; an emergency call or an access to RLOS that cannot be made from limited service, an emergency call that cannot be completed from normal service; a disaster condition of the registered PLMN. -/
def mayLeaveUserPlmn (known : List Act) : Bool :=
  let has := known.contains
  (has newPlmnEquivalent && (!has registeredForDisasterRoaming || has sameDisasterInNewPlmn)) || has automaticModeAsked ||
  (has emergencyCallAsked && has inLimitedService && has emergencyNotPossibleHere) ||
  (!has snpnMode && ((has rlosAsked && has inLimitedService && has rlosNotPossibleHere) || (has emergencyCallAsked && has inNormalService && has imsEmergencyFails) ||
    ((has supportsMint || has supportsMintEps) && has disasterRoamingEnabled && !has equivalentAvailable && has registeredInDisaster)))

/-- Once registered on a PLMN selected by the user, the phone does not automatically register on a different one unless one of the cases of the text is met: a new PLMN equivalent to it (which, if the phone is registered for disaster roaming services, offers them for the same PLMN with disaster condition); automatic mode selected by the user; an emergency call, or an access to RLOS, that the network of a phone in limited service does not support or rejects; an IMS emergency call from normal service that cannot be completed successfully in the current combination; or a disaster condition of the registered PLMN, for a phone that supports MINT or MINT-EPS with disaster roaming enabled, without an available equivalent PLMN. Once registered on an SNPN selected by the user, it does not automatically register on a different one either, unless one of the first three cases, that of access to RLOS left aside, is met for SNPNs. -/
abbrev staysOnUserPlmn : Rule (IdleDeed [registrationOnOtherPlmn]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onUserSelected ∧ x.done = true
  demands x := mayLeaveUserPlmn x.known = true
  respected := { deed := registrationOnOtherPlmn, known := [automaticModeAsked, onUserSelected] }
  broken := { deed := registrationOnOtherPlmn, known := [onUserSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysOnUserPlmn.watch : Watch staysOnUserPlmn where read := occasions [registrationOnOtherPlmn]

/-- Once registered on a PLMN selected by the user, the phone may automatically register on a different one if it supports MINT, MINT-EPS or both, disaster roaming is enabled in it, no available PLMN is declared equivalent by the registered PLMN, and the registered PLMN is considered as the UE determined PLMN with disaster condition. -/
abbrev disasterLeavesUserPlmn : Rule (IdleDeed [registrationOnOtherPlmn]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is onUserSelected ∧ ¬ x.is snpnMode ∧ (x.is supportsMint ∨ x.is supportsMintEps) ∧ x.is disasterRoamingEnabled ∧ ¬ x.is equivalentAvailable ∧ x.is registeredInDisaster
  demands x := x.done = true
  respected := { deed := registrationOnOtherPlmn, known := [onUserSelected, supportsMint, disasterRoamingEnabled, registeredInDisaster] }
  broken := { deed := registrationOnOtherPlmn, done := false, known := [onUserSelected, supportsMint, disasterRoamingEnabled, registeredInDisaster] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterLeavesUserPlmn.watch : Watch disasterLeavesUserPlmn where read := occasions [registrationOnOtherPlmn]

/-- If the user does not select a PLMN, the selected PLMN is the one that was selected before the procedure started. If there was none or it is no longer available, the phone attempts to camp on any acceptable cell and enters the limited service state. The same holds for the SNPN. -/
abbrev withoutChoiceOfUser : Rule (IdleDeed [keepsPreviousPlmn, campsOnAnyAcceptable, entersLimitedService]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is userSelectsNothing
  demands x := x.done = (x.is previousPlmnAvailable == (x.deed == keepsPreviousPlmn))
  respected := { deed := keepsPreviousPlmn, known := [userSelectsNothing, previousPlmnAvailable] }
  broken := { deed := keepsPreviousPlmn, done := false, known := [userSelectsNothing, previousPlmnAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withoutChoiceOfUser.watch : Watch withoutChoiceOfUser where read := occasions [keepsPreviousPlmn, campsOnAnyAcceptable, entersLimitedService]

/-- Upon selection by the user of one of the PLMNs presented for access to RLOS, the phone initiates registration for access to RLOS on it. -/
abbrev registersForRlos : Rule (IdleDeed [registrationForRlos]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is rlosPlmnSelectedByUser
  demands x := x.done = true
  respected := { deed := registrationForRlos, known := [rlosPlmnSelectedByUser] }
  broken := { deed := registrationForRlos, done := false, known := [rlosPlmnSelectedByUser] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersForRlos.watch : Watch registersForRlos where read := occasions [registrationForRlos]

def manualThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, onUserSelected), (.cause, automaticModeAsked), (.deed, registrationOnOtherPlmn)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, onUserSelected), (.fact, supportsMint), (.fact, disasterRoamingEnabled), (.fact, registeredInDisaster), (.deed, registrationOnOtherPlmn)] ++
  story 11 "ue 3" [(.fact, isUe), (.fact, previousPlmnAvailable), (.cause, userSelectsNothing), (.deed, keepsPreviousPlmn)] ++
  story 15 "ue 4" [(.fact, isUe), (.cause, rlosPlmnSelectedByUser), (.deed, registrationForRlos)]

def manualThirdSubject : Subject where
  title := "23.122: leaving the PLMN that the user selected"
  members := [⟨staysOnUserPlmn.watch⟩, ⟨disasterLeavesUserPlmn.watch⟩, ⟨withoutChoiceOfUser.watch⟩, ⟨registersForRlos.watch⟩]
  scenario := manualThirdScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
