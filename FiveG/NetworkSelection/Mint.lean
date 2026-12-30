import FiveG.NetworkSelection.Reading

/-! Minimization of service interruption: what the network provides, what the ME stores from the USIM, the wait timers and the end of a disaster condition (23.122 3.8, 3.10). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- What 3.8 and 3.10.2 make the ME store from the USIM; 3.10.3 says the same of what serves in EPS. -/
def itemsFromUsim : List String := [cagInformation, disasterEnabledItem, disasterApplicability, disasterPlmnsOfHome, FiveG.Nas.roamingWaitRange, FiveG.Nas.waitRange, epsDisasterEnabledItem]
/-- Those of 3.10.2 that a USAT REFRESH command updates. -/
def refreshedItems : List String := [disasterEnabledItem, disasterApplicability, disasterPlmnsOfHome, FiveG.Nas.roamingWaitRange, FiveG.Nas.waitRange]
/-- What the network may provide in which procedure: the lists and the wait ranges in a successful registration or a configuration update; the return wait range also in a network initiated de-registration and in an unsuccessful registration or service request; the two indications in a UE parameters update. In EPS, all of it in a registration, a configuration update, an attach or a tracking area updating. -/
def provisionOpen (known : List Act) (item : String) : Bool :=
  let has := known.contains
  (has phoneSupportsMint && (((has duringSuccessfulRegistration || has duringConfigurationUpdate) && [disasterPlmnsOfHome, disasterPlmnsOfVplmn, FiveG.Nas.roamingWaitRange, FiveG.Nas.waitRange].contains item) ||
    ((has duringNetworkDeregistration || has duringFailedRegistration || has duringFailedService) && item == FiveG.Nas.waitRange) || (has duringParametersUpdate && [disasterEnabledItem, disasterApplicability].contains item))) ||
  (has phoneSupportsMintEps && (has duringSuccessfulRegistration || has duringConfigurationUpdate || has duringEpsMobility) && epsDisasterItems.contains item)

/-! ## What the network provides, and what the ME stores -/

/-- To a phone that supports MINT, the network may provide the disaster roaming wait range, the disaster return wait range and the "list of PLMN(s) to be used in disaster condition" in a successful registration procedure or a generic UE configuration update procedure; the disaster return wait range also in a network initiated de-registration, or an unsuccessful registration or service request procedure. The HPLMN may provide the indication of whether disaster roaming is enabled in the UE and the indication of applicability of the lists provided by a VPLMN in a UE parameters update procedure. To a phone that supports MINT-EPS, the network may provide its information for EPS in a registration, a generic UE configuration update, an attach or a tracking area updating procedure. -/
abbrev disasterInformationGiven : Rule (IdleDeed ((disasterItems ++ [epsDisasterEnabledItem]).map givesToPhone)) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .may
  actors := ["HPLMN", "network"]
  applies x := provisionOpen x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := givesToPhone disasterPlmnsOfHome, known := [phoneSupportsMint, duringSuccessfulRegistration] }
  broken := { deed := givesToPhone disasterPlmnsOfHome, done := false, known := [phoneSupportsMint, duringSuccessfulRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterInformationGiven.watch : Watch disasterInformationGiven where read := occasions ((disasterItems ++ [epsDisasterEnabledItem]).map givesToPhone)

/-- The phone may be pre-configured in the USIM with these two indications, the "list of PLMN(s) to be used in disaster condition" provided by the HPLMN, the disaster roaming wait range and the disaster return wait range. -/
abbrev disasterInformationInUsim : Rule (IdleDeed (refreshedItems.map isInUsim)) where
  sources := [⟨"23.122", "3.10.2"⟩]
  strength := .may
  actors := ["HPLMN", "network"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := isInUsim disasterPlmnsOfHome }
  broken := { deed := isInUsim disasterPlmnsOfHome, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterInformationInUsim.watch : Watch disasterInformationInUsim where read := occasions (refreshedItems.map isInUsim)

/-- What the network provides for disaster roaming is stored in the non-volatile memory of the ME. That a list keeps the identity of the PLMN that sent it is `disasterListKeepsItsProvider`. -/
abbrev disasterInformationStored : Rule (IdleDeed ((disasterItems ++ [epsDisasterEnabledItem]).map storesInMe)) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is disasterItemReceived ∧ ((x.is supportsMint ∧ x.deed ∈ disasterItems.map storesInMe) ∨ (x.is supportsMintEps ∧ x.deed ∈ epsDisasterItems.map storesInMe))
  demands x := x.done = true
  respected := { deed := storesInMe disasterPlmnsOfHome, known := [supportsMint, disasterItemReceived] }
  broken := { deed := storesInMe disasterPlmnsOfHome, done := false, known := [supportsMint, disasterItemReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterInformationStored.watch : Watch disasterInformationStored where read := occasions ((disasterItems ++ [epsDisasterEnabledItem]).map storesInMe)

/-- A phone that supports MINT and stores a "list of PLMN(s) to be used in disaster condition" received from the network, from the HPLMN or from a VPLMN, keeps with it the identity of the PLMN that sent it. -/
abbrev disasterListKeepsItsProvider : Rule (IdleDeed [storesProviderWith disasterPlmnsOfHome, storesProviderWith disasterPlmnsOfVplmn]) where
  sources := [⟨"23.122", "3.10.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is disasterItemReceived ∧ x.is supportsMint
  demands x := x.done = true
  respected := { deed := storesProviderWith disasterPlmnsOfVplmn, known := [supportsMint, disasterItemReceived] }
  broken := { deed := storesProviderWith disasterPlmnsOfVplmn, done := false, known := [supportsMint, disasterItemReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterListKeepsItsProvider.watch : Watch disasterListKeepsItsProvider where read := occasions [storesProviderWith disasterPlmnsOfHome, storesProviderWith disasterPlmnsOfVplmn]

/-- When a USIM is inserted that holds a "CAG information list", or one of the items of information about disaster roaming (the indication of whether it is enabled, that of applicability of the lists provided by a VPLMN, the list provided by the HPLMN, the disaster roaming wait range, the disaster return wait range), the phone stores it from the USIM into the non-volatile memory of the ME if none is stored there, or if the SUPI of the USIM does not match the one stored together with it; the items about disaster roaming together with the SUPI from the USIM. -/
abbrev storedAtInsertion : Rule (IdleDeed (itemsFromUsim.map storesFromUsim)) where
  sources := [⟨"23.122", "3.8"⟩, ⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is usimInsertion ∧ x.is itemInUsim ∧ (x.is itemNotInMe ∨ x.is supiDiffers)
  demands x := x.done = true
  respected := { deed := storesFromUsim cagInformation, known := [itemInUsim, itemNotInMe, usimInsertion] }
  broken := { deed := storesFromUsim cagInformation, done := false, known := [itemInUsim, itemNotInMe, usimInsertion] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedAtInsertion.watch : Watch storedAtInsertion where read := occasions (itemsFromUsim.map storesFromUsim)

/-- When the ME receives a USAT REFRESH command indicating that one of these items about disaster roaming has been updated in the USIM, the phone stores it from the USIM into the non-volatile memory of the ME together with the SUPI from the USIM. -/
abbrev storedAfterRefresh : Rule (IdleDeed (refreshedItems.map storesFromUsim)) where
  sources := [⟨"23.122", "3.10.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (usimUpdated x.deed.name)
  demands x := x.done = true
  respected := { deed := storesFromUsim disasterPlmnsOfHome, known := [usimUpdated disasterPlmnsOfHome] }
  broken := { deed := storesFromUsim disasterPlmnsOfHome, done := false, known := [usimUpdated disasterPlmnsOfHome] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedAfterRefresh.watch : Watch storedAfterRefresh where read := occasions (refreshedItems.map storesFromUsim)

/-- Without a stored indication that disaster roaming is enabled in the UE, or with one set to disabled, the phone does not perform disaster roaming; without one that disaster roaming in EPS is enabled, or with one set to disabled, it does not perform disaster roaming in EPS. -/
abbrev noDisasterRoamingWhenDisabled : Rule (IdleDeed [disasterRoaming, epsDisasterRoaming]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := (x.deed = disasterRoaming → x.is disasterRoamingEnabled) ∧ (x.deed = epsDisasterRoaming → x.is epsDisasterRoamingEnabled)
  respected := { deed := disasterRoaming, known := [disasterRoamingEnabled] }
  broken := { deed := disasterRoaming }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDisasterRoamingWhenDisabled.watch : Watch noDisasterRoamingWhenDisabled where read := occasions [disasterRoaming, epsDisasterRoaming]

/-- MINT is not applicable in SNPNs. -/
abbrev mintNotInSnpns : Rule (IdleDeed [mintUse]) where
  sources := [⟨"23.122", "3.10.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode
  demands x := x.done = false
  respected := { deed := mintUse, done := false, known := [snpnMode] }
  broken := { deed := mintUse, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mintNotInSnpns.watch : Watch mintNotInSnpns where read := occasions [mintUse]

/-- For a PLMN that provides disaster roaming services, the phone may attempt to access it on a CAG cell for these services if one of the CAG-IDs broadcast is authorized by the "Allowed CAG list" of the PLMN, and may access a CSG cell for them if its CSG identity is in the Allowed CSG list or the Operator CSG List. -/
abbrev closedCellsForDisaster : Rule (IdleDeed [accessOnCagForDisaster, accessOnCsgForDisaster]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.deed = accessOnCagForDisaster ∧ x.is cagCellOfDisasterPlmn) ∨ (x.deed = accessOnCsgForDisaster ∧ x.is csgCellOfDisasterPlmn)
  demands x := x.done = true
  respected := { deed := accessOnCagForDisaster, known := [cagCellOfDisasterPlmn] }
  broken := { deed := accessOnCagForDisaster, done := false, known := [cagCellOfDisasterPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def closedCellsForDisaster.watch : Watch closedCellsForDisaster where read := occasions [accessOnCagForDisaster, accessOnCsgForDisaster]

/-- A phone that supports MINT-EPS and is in 5G-only national roaming access to a VPLMN may obtain connectivity service in EPS from this VPLMN in the area where a disaster condition applies. -/
abbrev epsServiceForNationalRoaming : Rule (IdleDeed [epsServiceInDisaster]) where
  sources := [⟨"23.122", "3.10.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsMintEps ∧ x.is nationalRoaming ∧ x.is inDisasterArea
  demands x := x.done = true
  respected := { deed := epsServiceInDisaster, known := [supportsMintEps, nationalRoaming, inDisasterArea] }
  broken := { deed := epsServiceInDisaster, done := false, known := [supportsMintEps, nationalRoaming, inDisasterArea] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsServiceForNationalRoaming.watch : Watch epsServiceForNationalRoaming where read := occasions [epsServiceInDisaster]

def mintProvisionScenario : List Event :=
  story 1 "network 1" [(.fact, isUe), (.fact, phoneSupportsMint), (.fact, duringSuccessfulRegistration), (.deed, givesToPhone disasterPlmnsOfHome)] ++
  story 5 "network 2" [(.fact, isUe), (.deed, isInUsim disasterPlmnsOfHome)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, supportsMint), (.cause, disasterItemReceived), (.deed, storesInMe disasterPlmnsOfHome), (.deed, storesProviderWith disasterPlmnsOfHome)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, itemInUsim), (.fact, itemNotInMe), (.cause, usimInsertion), (.deed, storesFromUsim cagInformation)] ++
  story 16 "ue 5" [(.fact, isUe), (.cause, usimUpdated disasterPlmnsOfHome), (.deed, storesFromUsim disasterPlmnsOfHome)] ++
  story 19 "ue 6" [(.fact, isUe), (.fact, disasterRoamingEnabled), (.deed, disasterRoaming)] ++
  story 22 "ue 7" [(.fact, isUe), (.fact, snpnMode), (.omission, mintUse)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, cagCellOfDisasterPlmn), (.deed, accessOnCagForDisaster)] ++
  story 28 "ue 9" [(.fact, isUe), (.fact, supportsMintEps), (.fact, nationalRoaming), (.fact, inDisasterArea), (.deed, epsServiceInDisaster)]

def mintProvisionSubject : Subject where
  title := "23.122: information for disaster roaming"
  members := [⟨disasterInformationGiven.watch⟩, ⟨disasterInformationInUsim.watch⟩, ⟨disasterInformationStored.watch⟩, ⟨storedAtInsertion.watch⟩,
    ⟨storedAfterRefresh.watch⟩, ⟨noDisasterRoamingWhenDisabled.watch⟩, ⟨mintNotInSnpns.watch⟩, ⟨closedCellsForDisaster.watch⟩,
    ⟨epsServiceForNationalRoaming.watch⟩, ⟨disasterListKeepsItsProvider.watch⟩]
  scenario := mintProvisionScenario
  together := Or.inr (by decide +kernel)

/-! ## The wait timers and the end of a disaster condition -/

/-- Upon selecting a PLMN for disaster roaming, a phone with a stored disaster roaming wait range starts a timer drawn from it unless, in 5GS, it is configured with access identity 1, 2, 12, 13 or 14 valid in the selected PLMN. Upon determining that a disaster condition has ended and selecting the PLMN previously with this condition, a phone with a stored disaster return wait range provided by the PLMN of the disaster roaming services or by the selected PLMN starts a timer drawn from it unless it is configured with access identity 1, 2, or 11 to 15 valid in the selected PLMN or, after disaster roaming in EPS, is allowed to access the network with access class 11 to 15. -/
abbrev waitTimerStarted : Rule (IdleDeed [starts roamingWaitTimer, starts returnWaitTimer]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = starts roamingWaitTimer ∧ x.is disasterPlmnSelected ∧ x.is roamingRangeStored ∧ (x.is inEpsDisaster ∨ ¬ x.is identityForRoaming)) ∨ (x.deed = starts returnWaitTimer ∧ x.is returnPlmnSelected ∧ x.is returnRangeStored ∧ ((¬ x.is inEpsDisaster ∧ ¬ x.is identityForReturn) ∨ (x.is inEpsDisaster ∧ ¬ x.is allowedClass11To15)))
  demands x := x.done = true
  respected := { deed := starts roamingWaitTimer, known := [roamingRangeStored, disasterPlmnSelected] }
  broken := { deed := starts roamingWaitTimer, done := false, known := [roamingRangeStored, disasterPlmnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitTimerStarted.watch : Watch waitTimerStarted where read := occasions [starts roamingWaitTimer, starts returnWaitTimer]

/-- The access identities that set a phone apart keep it from waiting: in 5GS, a phone configured with access identity 1, 2, 12, 13 or 14 valid in the PLMN that it selects for disaster roaming does not start the timer of the disaster roaming wait range; one configured with access identity 1, 2 or 11 to 15 valid in the PLMN that it selects again after the disaster condition, or after disaster roaming in EPS one allowed to access the network with access class 11 to 15, does not start the timer of the disaster return wait range. -/
abbrev noWaitWithValidIdentity : Rule (IdleDeed [starts roamingWaitTimer, starts returnWaitTimer]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = starts roamingWaitTimer ∧ ¬ x.is inEpsDisaster ∧ x.is identityForRoaming) ∨ (x.deed = starts returnWaitTimer ∧ ((¬ x.is inEpsDisaster ∧ x.is identityForReturn) ∨ (x.is inEpsDisaster ∧ x.is allowedClass11To15)))
  demands x := x.done = false
  respected := { deed := starts roamingWaitTimer, done := false, known := [disasterPlmnSelected, roamingRangeStored, identityForRoaming] }
  broken := { deed := starts roamingWaitTimer, known := [disasterPlmnSelected, roamingRangeStored, identityForRoaming] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWaitWithValidIdentity.watch : Watch noWaitWithValidIdentity where read := occasions [starts roamingWaitTimer, starts returnWaitTimer]

/-- The timer is set to a random number within the wait range, between its minimum and its maximum wait time. -/
abbrev waitWithinRange : Rule WaitDraw where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.minimum ≤ x.drawn ∧ x.drawn ≤ x.maximum
  respected := { minimum := 10, maximum := 60, drawn := 30 }
  broken := { minimum := 10, maximum := 60, drawn := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitWithinRange.watch : Watch waitWithinRange where read := carried "sets the disaster wait timer to the random number"

/-- While the timer is running, the phone does not initiate registration in the selected PLMN except an initial registration for emergency services; for disaster roaming in EPS, neither attach nor tracking area updating except an attach for emergency services. -/
abbrev noRegistrationDuringWait : Rule (IdleDeed [waitedRegistration]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is roamingWaitRuns ∨ x.is returnWaitRuns) ∧ x.done = true
  demands x := x.is emergencyInitialRegistration ∨ (x.is inEpsDisaster ∧ x.is roamingWaitRuns ∧ x.is emergencyAttach)
  respected := { deed := waitedRegistration, known := [roamingWaitRuns, emergencyInitialRegistration] }
  broken := { deed := waitedRegistration, known := [roamingWaitRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRegistrationDuringWait.watch : Watch noRegistrationDuringWait where read := occasions [waitedRegistration]

/-- If the phone performs such a registration or attach for emergency services in the selected PLMN, it keeps the timer running. -/
abbrev waitGoesOnInEmergency : Rule (IdleDeed [stopsWaitTimer]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is roamingWaitRuns ∨ x.is returnWaitRuns) ∧ (x.is emergencyInitialRegistration ∨ (x.is inEpsDisaster ∧ x.is roamingWaitRuns ∧ x.is emergencyAttach))
  demands x := x.done = false
  respected := { deed := stopsWaitTimer, done := false, known := [roamingWaitRuns, emergencyInitialRegistration] }
  broken := { deed := stopsWaitTimer, known := [roamingWaitRuns, emergencyInitialRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitGoesOnInEmergency.watch : Watch waitGoesOnInEmergency where read := occasions [stopsWaitTimer]

/-- Upon expiration of the timer, or when no timer is started for the return, a phone without an emergency PDU session, or for the attach after the wait for disaster roaming in EPS without a PDN connection for emergency bearer services, may initiate the registration or attach if it is still camped on the selected PLMN. -/
abbrev registersAfterWait : Rule (IdleDeed [waitedRegistration]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.is waitExpires ∨ x.is returnWithoutWait) ∧ ¬ x.is emergencyConnectionThere ∧ x.is stillOnSelected
  demands x := x.done = true
  respected := { deed := waitedRegistration, known := [stillOnSelected, waitExpires] }
  broken := { deed := waitedRegistration, done := false, known := [stillOnSelected, waitExpires] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterWait.watch : Watch registersAfterWait where read := occasions [waitedRegistration]

/-- If it has such an emergency session or connection when the timer expires, it initiates the registration or attach after the release of this session or connection, if it is still camped on the selected PLMN. -/
abbrev registersAfterEmergency : Rule (IdleDeed [waitedRegistration]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is waitExpiredInEmergency ∧ (x.is emergencySessionReleased ∨ x.is emergencyPdnReleased) ∧ x.is stillOnSelected
  demands x := x.done = true
  respected := { deed := waitedRegistration, known := [waitExpiredInEmergency, stillOnSelected, emergencySessionReleased] }
  broken := { deed := waitedRegistration, done := false, known := [waitExpiredInEmergency, stillOnSelected, emergencySessionReleased] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterEmergency.watch : Watch registersAfterEmergency where read := occasions [waitedRegistration]

/-- The registration or attach that waits for the release of the emergency session or connection does not come before it: a phone whose timer expired during one does not initiate it while the session or connection is still there. -/
abbrev waitsForRelease : Rule (IdleDeed [waitedRegistration]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true ∧ x.is waitExpiredInEmergency
  demands x := x.is emergencySessionReleased ∨ x.is emergencyPdnReleased ∨ ¬ x.is emergencyConnectionThere
  respected := { deed := waitedRegistration, known := [waitExpires, waitExpiredInEmergency, stillOnSelected] }
  broken := { deed := waitedRegistration, known := [waitExpiredInEmergency, emergencyConnectionThere, stillOnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForRelease.watch : Watch waitsForRelease where read := occasions [waitedRegistration]

/-- What shows the end of the disaster condition. Common to 5GS and EPS: a registration over non-3GPP access, a PDN connection via an ePDG, a registration for normal services on an allowable PLMN, a cell of the selected PLMN without any sign of disaster roaming for a phone that is not registered for it, cause #11 or #13 for one that is. In 5GS, the change to a registration for normal services in an allowable PLMN; in EPS, a PLMN with service in 5GS found by a scan, or a change to N1 mode. -/
def disasterEnded (known : List Act) : Bool :=
  let has := known.contains
  let roaming := has registeredForDisasterRoaming || has attachedForDisasterRoaming
  has registeredElsewhereNon3gpp || has epdgConnected || (has registeredOnAllowable && !roaming) || (has cellWithoutDisaster && !roaming) ||
  (roaming && has mobilityOrServiceRequest && (has (isRejected plmnNotAllowed) || has (isRejected roamingNotAllowedInTa))) ||
  (!has inEpsDisaster && roaming && has onAllowablePlmn && has normalRegistrationResult) || (has inEpsDisaster && (has scanFindsPlmnIn5gs || has changeToN1))

/-- The phone determines that a disaster condition has ended if it has successfully registered over non-3GPP access on a PLMN, or established a PDN connection via an ePDG connected to EPC; if it has successfully registered with an allowable PLMN, except for disaster roaming services; if it is not registered for these services and the cell of the selected PLMN on which it camps (NG-RAN, or E-UTRAN for EPS) broadcasts neither the disaster related indication nor a list including the determined PLMN; if it is registered for them and receives cause #11 or #13 in a mobility registration update, a service request or a network initiated de-registration or, in EPS, a tracking area updating, a detach by the network or a service request; in 5GS, if a mobility registration update in an allowable PLMN leaves it registered for normal services; in EPS, if a periodic scan finds that a PLMN providing service in 5GS is available, or it successfully changes to N1 mode. Otherwise it does not. -/
abbrev disasterEndDetermined : Rule (IdleDeed [determinesDisasterEnd]) where
  sources := [⟨"23.122", "3.10.2"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = disasterEnded x.known
  respected := { deed := determinesDisasterEnd, known := [registeredElsewhereNon3gpp] }
  broken := { deed := determinesDisasterEnd, done := false, known := [registeredElsewhereNon3gpp] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterEndDetermined.watch : Watch disasterEndDetermined where read := occasions [determinesDisasterEnd]

def disasterWaitScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, roamingRangeStored), (.cause, disasterPlmnSelected), (.deed, starts roamingWaitTimer)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, roamingWaitRuns), (.fact, emergencyInitialRegistration), (.deed, waitedRegistration)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, roamingWaitRuns), (.fact, emergencyInitialRegistration), (.omission, stopsWaitTimer)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, stillOnSelected), (.cause, waitExpires), (.deed, waitedRegistration)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, waitExpiredInEmergency), (.fact, stillOnSelected), (.fact, emergencySessionReleased), (.deed, waitedRegistration)] ++
  story 22 "ue 6" [(.fact, isUe), (.cause, registeredElsewhereNon3gpp), (.deed, determinesDisasterEnd)] ++
  story 25 "ue 7" [(.deed, drawsWait { minimum := 10, maximum := 60, drawn := 30 })] ++
  story 9200 "ue 8" [(.fact, isUe), (.fact, roamingRangeStored), (.fact, identityForRoaming), (.cause, disasterPlmnSelected), (.omission, starts roamingWaitTimer)]

def disasterWaitSubject : Subject where
  title := "23.122: the wait timers and the end of a disaster condition"
  members := [⟨waitWithinRange.watch⟩, ⟨waitTimerStarted.watch⟩, ⟨noWaitWithValidIdentity.watch⟩, ⟨noRegistrationDuringWait.watch⟩, ⟨waitGoesOnInEmergency.watch⟩,
    ⟨registersAfterWait.watch⟩, ⟨registersAfterEmergency.watch⟩, ⟨waitsForRelease.watch⟩, ⟨disasterEndDetermined.watch⟩]
  scenario := disasterWaitScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
