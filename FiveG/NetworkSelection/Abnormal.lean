import FiveG.NetworkSelection.Events

/-! Location registration and emergency calls that fail, and the USAT REFRESH command of type "Steering of Roaming" (23.122 4.4.4, 4.4.6); registration without a selected SNPN (4.9.4). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Registration without a selected PLMN, emergency calls -/

/-- There is no SIM, authentication failed, or the answer was IMSI unknown in HLR, illegal ME or illegal MS: no PLMN is selected. In SNPN access operation mode: the state "No SIM" of 4.9.4. -/
def withoutSelectedPlmn (known : List Act) : Bool := (!known.contains snpnMode && (known.contains noSim || known.contains refusedForGood)) || (known.contains snpnMode && known.contains inNoSimState)
/-- The registrations for which the serving network is then taken as the selected one, and those that remain possible. -/
def withServingNetwork (known : List Act) : Bool := known.contains emergencyInitialRegistration || (!known.contains snpnMode && (known.contains emergencyAttach || known.contains rlosAttach))
def limitedRegistration (known : List Act) : Bool := withServingNetwork known || (known.contains snpnMode && known.contains registeringForOnboarding && known.contains hasDefaultCredentials)

/-- Without a SIM, after an authentication failure, or after the answers IMSI unknown in HLR, illegal ME or illegal MS, there is no selected PLMN: no further registration on any PLMN is attempted until the phone is switched off and on again or a SIM is inserted, except an initial registration for emergency services, GPRS attach or EPS attach for emergency bearer services, or EPS attach for access to RLOS. In the state "No SIM" of 4.9.4, there is no selected SNPN: no further registration on any SNPN is attempted until the phone is switched off and on again, the entry of the "list of subscriber data" is updated or the USIM is inserted, except an initial registration for emergency services and, for a phone configured with default UE credentials for primary authentication, the registration for onboarding services in SNPN. -/
abbrev noFurtherRegistration : Rule (IdleDeed [registrationAttempt]) where
  sources := [⟨"23.122", "4.4.4.1"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := withoutSelectedPlmn x.known = true
  demands x := x.done = true → limitedRegistration x.known = true
  respected := { deed := registrationAttempt, done := false, known := [noSim] }
  broken := { deed := registrationAttempt, known := [noSim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFurtherRegistration.watch : Watch noFurtherRegistration where read := occasions [registrationAttempt]

/-- In these cases, no PLMN selection information is used for the cell selection. In the state "No SIM" of 4.9.4, neither the "list of subscriber data" nor the PLMN subscription is used for it. -/
abbrev noSelectionInformation : Rule (IdleDeed [usesSelectionInformation]) where
  sources := [⟨"23.122", "4.4.4.1"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := withoutSelectedPlmn x.known = true
  demands x := x.done = false
  respected := { deed := usesSelectionInformation, done := false, known := [noSim] }
  broken := { deed := usesSelectionInformation, known := [noSim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSelectionInformation.watch : Watch noSelectionInformation where read := occasions [usesSelectionInformation]

/-- When the phone performs one of these exceptional procedures, the PLMN of the current serving cell is temporarily considered as the selected PLMN. The same holds in limited service state, for as long as the phone is attached for emergency bearer services or access to RLOS or registered for emergency services; and in the state "No SIM" of 4.9.4 for the SNPN of the serving cell, when the phone performs an initial registration for emergency services. -/
abbrev servingPlmnIsSelected : Rule (IdleDeed [takesServingAsSelected]) where
  sources := [⟨"23.122", "4.4.4.1"⟩, ⟨"23.122", "3.5"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (withoutSelectedPlmn x.known = true ∨ (x.is inLimitedService ∧ ¬ x.is snpnMode)) ∧ withServingNetwork x.known = true
  demands x := x.done = true
  respected := { deed := takesServingAsSelected, known := [noSim, emergencyAttach] }
  broken := { deed := takesServingAsSelected, done := false, known := [noSim, emergencyAttach] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingPlmnIsSelected.watch : Watch servingPlmnIsSelected where read := occasions [takesServingAsSelected]

/-- If no SIM is inserted, a multi mode phone that also supports 3GPP2 access technology may fall back to 3GPP2 mode. -/
abbrev fallsBackTo3gpp2 : Rule (IdleDeed [goesTo3gpp2]) where
  sources := [⟨"23.122", "4.4.4.1"⟩, ⟨"23.122", "4.5.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supports3gpp2 ∧ x.is noSim
  demands x := x.done = true
  respected := { deed := goesTo3gpp2, known := [supports3gpp2, noSim] }
  broken := { deed := goesTo3gpp2, done := false, known := [supports3gpp2, noSim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallsBackTo3gpp2.watch : Watch fallsBackTo3gpp2 where read := occasions [goesTo3gpp2]

/-- If the phone needs to make an IMS emergency call and determines that the attempt cannot be completed successfully in the PLMN/access technology combination, it adds the combination to the "PLMN/access technology combinations with emergency call failure". -/
abbrev failedEmergencyListed : Rule (IdleDeed [addsTo emergencyFailures]) where
  sources := [⟨"23.122", "4.4.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is emergencyAttemptFails
  demands x := x.done = true
  respected := { deed := addsTo emergencyFailures, known := [emergencyAttemptFails] }
  broken := { deed := addsTo emergencyFailures, done := false, known := [emergencyAttemptFails] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEmergencyListed.watch : Watch failedEmergencyListed where read := occasions [addsTo emergencyFailures]

/-- While it needs to make an emergency call, the phone finds a suitable or acceptable cell by excluding the cells of the combinations in this list. -/
abbrev failedEmergencyExcluded : Rule (IdleDeed [selectsCellForEmergency]) where
  sources := [⟨"23.122", "4.4.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is needsEmergencyCall ∧ x.is cellInEmergencyFailures
  demands x := x.done = false
  respected := { deed := selectsCellForEmergency, done := false, known := [needsEmergencyCall, cellInEmergencyFailures] }
  broken := { deed := selectsCellForEmergency, known := [needsEmergencyCall, cellInEmergencyFailures] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEmergencyExcluded.watch : Watch failedEmergencyExcluded where read := occasions [selectsCellForEmergency]

/-- The phone deletes all entries of this list if it detects that only cells of the combinations in it are available while it needs to make the call, or that the call is no longer needed or is terminated. -/
abbrev emergencyFailuresDeleted : Rule (IdleDeed [deletes emergencyFailures]) where
  sources := [⟨"23.122", "4.4.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is onlyFailedAvailable ∧ x.is needsEmergencyCall) ∨ x.is emergencyCallOver
  demands x := x.done = true
  respected := { deed := deletes emergencyFailures, known := [emergencyCallOver] }
  broken := { deed := deletes emergencyFailures, done := false, known := [emergencyCallOver] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyFailuresDeleted.watch : Watch emergencyFailuresDeleted where read := occasions [deletes emergencyFailures]

def abnormalScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, noSim), (.omission, registrationAttempt)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, noSim), (.omission, usesSelectionInformation)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, noSim), (.fact, emergencyAttach), (.deed, takesServingAsSelected)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, supports3gpp2), (.fact, noSim), (.deed, goesTo3gpp2)] ++
  story 15 "ue 5" [(.fact, isUe), (.cause, emergencyAttemptFails), (.deed, addsTo emergencyFailures)] ++
  story 18 "ue 6" [(.fact, isUe), (.fact, needsEmergencyCall), (.fact, cellInEmergencyFailures), (.omission, selectsCellForEmergency)] ++
  story 22 "ue 7" [(.fact, isUe), (.cause, emergencyCallOver), (.deed, deletes emergencyFailures)]

def abnormalSubject : Subject where
  title := "23.122: registration without a selected PLMN, emergency calls"
  members := [⟨noFurtherRegistration.watch⟩, ⟨noSelectionInformation.watch⟩, ⟨servingPlmnIsSelected.watch⟩, ⟨fallsBackTo3gpp2.watch⟩,
    ⟨failedEmergencyListed.watch⟩, ⟨failedEmergencyExcluded.watch⟩, ⟨emergencyFailuresDeleted.watch⟩]
  scenario := abnormalScenario
  together := Or.inr (by decide +kernel)

/-! ## Steering of roaming by USAT REFRESH -/

/-- On a USAT REFRESH command of type "Steering of Roaming", the phone replaces the highest priority entries of the Operator Controlled PLMN Selector stored in the ME with the list provided, if any, and the SOR-CMCI in the ME with the one provided, if any. So it does with a list of preferred PLMN/access technology combinations received in plain text over NAS, once the security check is successful, and with an SOR-CMCI so received if it is told to store it. For an SOR-CMCI without any rule, see `emptyCmciDeletes`. -/
abbrev refreshReplaces : Rule (IdleDeed [replacesOperatorEntries, replacesCmci]) where
  sources := [⟨"23.122", "4.4.6"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.1"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is steeringRefresh ∧ ((x.deed = replacesOperatorEntries ∧ x.is refreshHasList) ∨ (x.deed = replacesCmci ∧ x.is refreshHasCmci ∧ ¬ x.is cmciIsEmpty))) ∨
    (x.is steeringVerified ∧ ((x.deed = replacesOperatorEntries ∧ x.is (steeringHas preferredList)) ∨ (x.deed = replacesCmci ∧ x.is cmciReceived ∧ x.is cmciToBeStored ∧ ¬ x.is cmciIsEmpty)))
  demands x := x.done = true
  respected := { deed := replacesOperatorEntries, known := [steeringRefresh, refreshHasList] }
  broken := { deed := replacesOperatorEntries, done := false, known := [steeringRefresh, refreshHasList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refreshReplaces.watch : Watch refreshReplaces where read := occasions [replacesOperatorEntries, replacesCmci]

/-- It deletes the PLMNs of this list from the "forbidden PLMNs" and the "forbidden PLMNs for GPRS service", in the SIM and in the memory of the ME, and from the "PLMNs with associated access technology restrictions". So it does with the PLMNs of such a list received in plain text over NAS, once the security check is successful; the text then does not name the extension of the forbidden PLMNs in the memory of the ME. -/
abbrev refreshCleansLists : Rule (IdleDeed [removesFrom forbiddenPlmns, removesFrom forbiddenForGprs, removesFrom restrictedTechnologies, removesFrom forbiddenExtension]) where
  sources := [⟨"23.122", "4.4.6"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is presentInList ∧ ((x.is steeringRefresh ∧ x.is refreshHasList) ∨ (x.is steeringVerified ∧ x.is (steeringHas preferredList) ∧ x.deed ≠ removesFrom forbiddenExtension))
  demands x := x.done = true
  respected := { deed := removesFrom forbiddenPlmns, known := [steeringRefresh, refreshHasList, presentInList] }
  broken := { deed := removesFrom forbiddenPlmns, done := false, known := [steeringRefresh, refreshHasList, presentInList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refreshCleansLists.watch : Watch refreshCleansLists where read := occasions [removesFrom forbiddenPlmns, removesFrom forbiddenForGprs, removesFrom restrictedTechnologies, removesFrom forbiddenExtension]

/-- It takes the new information into account in subsequent attempts to access a higher priority PLMN, and attempts to obtain service on one as if timer T had expired. After a secured packet received over NAS, annex C only asks for the first of the two, and `steeredPhoneGoesOn` says when the attempt comes. -/
abbrev refreshActs : Rule (IdleDeed [usesSteeringInformation, periodicSearchNow]) where
  sources := [⟨"23.122", "4.4.6"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringRefresh ∧ (x.deed = usesSteeringInformation ∨ ¬ x.is refreshFromPacket)
  demands x := x.done = true
  respected := { deed := usesSteeringInformation, known := [steeringRefresh] }
  broken := { deed := usesSteeringInformation, done := false, known := [steeringRefresh] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refreshActs.watch : Watch refreshActs where read := occasions [usesSteeringInformation, periodicSearchNow]

/-- The network operator should avoid repeatedly using steering of roaming of a particular phone. -/
abbrev steeringNotRepeated : Rule (IdleDeed [repeatsSteering]) where
  sources := [⟨"23.122", "4.4.6"⟩]
  strength := .should
  actors := ["network operator"]
  applies x := x.is recentlySteered
  demands x := x.done = false
  respected := { deed := repeatsSteering, done := false, known := [recentlySteered] }
  broken := { deed := repeatsSteering, known := [recentlySteered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringNotRepeated.watch : Watch steeringNotRepeated where read := occasions [repeatsSteering]

def abnormalSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, refreshHasList), (.cause, steeringRefresh), (.deed, replacesOperatorEntries)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, refreshHasList), (.fact, presentInList), (.cause, steeringRefresh), (.deed, removesFrom forbiddenPlmns)] ++
  story 10 "ue 3" [(.fact, isUe), (.cause, steeringRefresh), (.deed, usesSteeringInformation)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, recentlySteered), (.omission, repeatsSteering)]

def abnormalSecondSubject : Subject where
  title := "23.122: steering of roaming by USAT REFRESH"
  members := [⟨refreshReplaces.watch⟩, ⟨refreshCleansLists.watch⟩, ⟨refreshActs.watch⟩, ⟨steeringNotRepeated.watch⟩]
  scenario := abnormalSecondScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
