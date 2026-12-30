import FiveG.Nas.General.Additions
import FiveG.Nas.Story

/-! The subjects of additions to the rules of NAS security and unified access control (24.501 4.4.2, 4.4.3.3, 4.4.4.1, 4.5.1, 4.5.3) -/
namespace FiveG.Nas

def genAdditions0Scenario : List Event :=
  story 1000 "Add0r0c0" (know [isUe, singleAccessOnly] ++ on ueOtherMoment [] [storesValid] ++ ends)
  ++ story 1100 "Add0r0c1" (know [isUe, bothAccessCapable, samePlmnOverBoth] ++ on ueOtherMoment [] [storesBothValid] ++ ends)
  ++ story 1200 "Add0r1c0" (know [isUe, samePlmnOnBoth, byS1Change] ++ lack [connected .non] ++ on beforeAcceptAfterNew [] [activatesElsewhere] ++ ends)
  ++ story 1300 "Add0r1c1" (know [isUe, samePlmnOnBoth, byHandover] ++ lack [connected .non] ++ on beforeAcceptAfterNew [] [activatesElsewhere] ++ ends)
  ++ story 1400 "Add0r2c0" (know [isNetwork, fromS1Idle, nativeKsiGiven] ++ lack [verifiedAtAmf] ++ on getsInitialMessage [] [deletes epsOfMme] ++ ends)
  ++ story 1500 "Add0r2c1" (know [isNetwork] ++ lack [fromS1Idle, verifiedAtAmf] ++ on getsInitialMessage [] [repliesWithThatContext] ++ ends)
  ++ story 1600 "Add0r3c0" (know [isUe, integrityProtected, failsIntegrity] ++ on getsNasMessage [] [storesEstimate] ++ ends)
  ++ story 1700 "Add0r4c0" (know [isUe] ++ lack [ueUnauthEmergency, actsForFnRg, actsForN5gc, actsForAun3] ++ on ueTakesContext [] [takesNullContext] ++ ends)
  ++ story 1800 "Add0r5c0" (know [isUe] ++ on lowerFindAttempt [hasGivenIdentities] ++ ends)
  ++ story 1900 "Add0r6c0" (know [isUe, acceptOfInitial] ++ on getsRegistrationAccept [categoriesAsInitial] ++ ends)
  ++ story 2000 "Add0r6c1" (know [isUe, acceptOfUpdating] ++ on getsRegistrationAccept [categoriesAsUpdating] ++ ends)

def genAdditions0Subject : Subject where
  title := "Additions to the rules of NAS security and unified access control, part 1"
  members := [⟨storesNotOtherwise.watch⟩, ⟨activatesNotBeforeAccept.watch⟩, ⟨noResecureUnverified.watch⟩, ⟨noEstimateAfterFailure.watch⟩, ⟨ueNullIntegrityOnlyFor.watch⟩, ⟨identitiesForInactive.watch⟩, ⟨categoriesAtRegistration.watch⟩]
  scenario := genAdditions0Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
