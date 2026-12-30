import FiveG.Nas.General.Vocabulary

/-! Additions to the rules of NAS security and unified access control (24.501 4.4.2, 4.4.3.3, 4.4.4.1, 4.5.1, 4.5.3) -/
namespace FiveG.Nas

/-- The cases of `storesNotOtherwise`.
Differs: FiveG.Nas.storesOnlyWhenDeregisteredCases, the same forbidden storage at every other moment than leaving 5GMM-DEREGISTERED -/
def storesNotOtherwiseCases : List StepCase :=
  [([singleAccessOnly], [], [storesValid]),
   ([bothAccessCapable, samePlmnOverBoth], [], [storesBothValid])]

/-- The UE marks its stored native context valid only when it enters 5GMM-DEREGISTERED or aborts an initial registration: not at another change of state or end of procedure, in 5GMM-REGISTERED for one. -/
abbrev storesNotOtherwise : Rule (Step ueOtherMoment) where
  sources := [⟨"24.501", "4.4.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesNotOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(singleAccessOnly, true)], deed := storesValid, done := false }
  broken := { facts := [(singleAccessOnly, true)], deed := storesValid, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesNotOtherwise.watch : Watch storesNotOtherwise where read := fun es => onlyAbout (storesNotOtherwiseCases.flatMap (·.2.2)) (ueSteps ueOtherMoment .whole es)

def activatesNotBeforeAcceptCases : List StepCase :=
  [([samePlmnOnBoth, byS1Change], [connected .non], [activatesElsewhere]),
   ([samePlmnOnBoth, byHandover], [connected .non], [activatesElsewhere])]

/-- In 5GMM-IDLE mode over non-3GPP access, the new context of 3GPP access is activated for non-3GPP access when the REGISTRATION ACCEPT is sent or received, not before. -/
abbrev activatesNotBeforeAccept : Rule (Step beforeAcceptAfterNew) where
  sources := [⟨"24.501", "4.4.2.2"⟩, ⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase activatesNotBeforeAcceptCases
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (connected .non, false)], deed := activatesElsewhere, done := false }
  broken := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (connected .non, false)], deed := activatesElsewhere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activatesNotBeforeAccept.watch : Watch activatesNotBeforeAccept where read := fun es => onlyAbout (activatesNotBeforeAcceptCases.flatMap (·.2.2)) (ueSteps beforeAcceptAfterNew .whole es ++ networkSteps beforeAcceptAfterNew .whole es)

def noResecureUnverifiedCases : List StepCase :=
  [([fromS1Idle, nativeKsiGiven], [verifiedAtAmf], [deletes epsOfMme, repliesWithThatContext]),
   ([], [fromS1Idle, verifiedAtAmf], [repliesWithThatContext])]

/-- When the ngKSI or the MAC of the initial NAS message does not pass, the AMF keeps the EPS security context of the source MME and does not answer protected with the context the ngKSI names. -/
abbrev noResecureUnverified : Rule (Step getsInitialMessage) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noResecureUnverifiedCases
  demands x := x.done = false
  respected := { facts := [(fromS1Idle, true), (nativeKsiGiven, true), (verifiedAtAmf, false)], deed := deletes epsOfMme, done := false }
  broken := { facts := [(fromS1Idle, true), (nativeKsiGiven, true), (verifiedAtAmf, false)], deed := deletes epsOfMme, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noResecureUnverified.watch : Watch noResecureUnverified where read := fun es => onlyAbout (noResecureUnverifiedCases.flatMap (·.2.2)) (networkSteps getsInitialMessage .whole es)

def noEstimateAfterFailureCases : List StepCase :=
  [([integrityProtected, failsIntegrity], [], [storesEstimate])]

/-- A message that fails the integrity check does not update the stored NAS COUNT: only a successful one does. -/
abbrev noEstimateAfterFailure : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase noEstimateAfterFailureCases
  demands x := x.done = false
  respected := { facts := [(integrityProtected, true), (failsIntegrity, true)], deed := storesEstimate, done := false }
  broken := { facts := [(integrityProtected, true), (failsIntegrity, true)], deed := storesEstimate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEstimateAfterFailure.watch : Watch noEstimateAfterFailure where read := fun es => onlyAbout (noEstimateAfterFailureCases.flatMap (·.2.2)) (ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es)

def ueNullIntegrityOnlyForCases : List StepCase :=
  [([], [ueUnauthEmergency, actsForFnRg, actsForN5gc, actsForAun3], [takesNullContext])]

/-- The UE uses 5G-IA0 in its current context only as an unauthenticated UE allowed emergency services, as a W-AGF for an FN-RG or an N5GC device, or as a 5G-RG for an AUN3 device. -/
abbrev ueNullIntegrityOnlyFor : Rule (Step ueTakesContext) where
  sources := [⟨"24.501", "4.4.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNullIntegrityOnlyForCases
  demands x := x.done = false
  respected := { facts := [(ueUnauthEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := takesNullContext, done := false }
  broken := { facts := [(ueUnauthEmergency, false), (actsForFnRg, false), (actsForN5gc, false), (actsForAun3, false)], deed := takesNullContext, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNullIntegrityOnlyFor.watch : Watch ueNullIntegrityOnlyFor where read := fun es => onlyAbout (ueNullIntegrityOnlyForCases.flatMap (·.2.2)) (ueSteps ueTakesContext .whole es)

def identitiesForInactiveCases : List StepCase :=
  [([], [], [hasGivenIdentities])]

/-- So that lower layers can check barring of access attempts they find in 5GMM-CONNECTED mode with RRC inactive indication, the UE gives them the applicable access identities; when and how is its own choice. -/
abbrev identitiesForInactive : Rule (Step lowerFindAttempt) where
  sources := [⟨"24.501", "4.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identitiesForInactiveCases
  demands x := x.done = true
  respected := { facts := [], deed := hasGivenIdentities, done := true }
  broken := { facts := [], deed := hasGivenIdentities, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesForInactive.watch : Watch identitiesForInactive where read := fun es => onlyAbout (identitiesForInactiveCases.flatMap (·.2.2)) (ueSteps lowerFindAttempt .whole es)

def categoriesAtRegistrationCases : List StepCase :=
  [([acceptOfInitial], [], [categoriesAsInitial]),
   ([acceptOfUpdating], [], [categoriesAsUpdating])]

/-- The UE handles the operator-defined access category definitions for the RPLMN or RSNPN that a registration gives, or leaves out, as the clause of that registration says. -/
abbrev categoriesAtRegistration : Rule (Step getsRegistrationAccept) where
  sources := [⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase categoriesAtRegistrationCases
  demands x := x.done = true
  respected := { facts := [(acceptOfInitial, true)], deed := categoriesAsInitial, done := true }
  broken := { facts := [(acceptOfInitial, true)], deed := categoriesAsInitial, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def categoriesAtRegistration.watch : Watch categoriesAtRegistration where read := fun es => onlyAbout (categoriesAtRegistrationCases.flatMap (·.2.2)) (ueSteps getsRegistrationAccept .whole es)

end FiveG.Nas
