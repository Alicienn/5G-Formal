import FiveG.Nas.General.NonPublic
import FiveG.Nas.Story

/-! The subjects of non-public networks (24.501 4.14) -/
namespace FiveG.Nas

def genNonPublic0Scenario : List Event :=
  story 1000 "Non0r0c0" (know [isUe, snpnEnabled] ++ on ueInSnpnMode [keepsSnpnForbiddenLists] ++ ends)
  ++ story 1100 "Non0r0c1" (know [isUe, snpnMode] ++ on ueInSnpnMode [selectsSnpnNotPlmn] ++ ends)
  ++ story 1200 "Non0r0c2" (know [isUe, registeredToSnpn] ++ on ueInSnpnMode [usesOnlySnpnPolicies] ++ ends)
  ++ story 1300 "Non0r0c3" (know [isUe, onboardingInitial] ++ on ueInSnpnMode [typeSnpnOnboarding] ++ ends)
  ++ story 1400 "Non0r0c4" (know [isUe, emergencyDialledNoSupport] ++ on ueInSnpnMode [deregistersLocallyForEmergency] ++ ends)
  ++ story 1500 "Non0r0c5" (know [isUe, snpnViaPlmn] ++ on ueInSnpnMode [snpnViaPlmnAsUntrusted] ++ ends)
  ++ story 1600 "Non0r0c6" (know [isUe, snpnMode, ecallOnlyUsim] ++ on ueInSnpnMode [ignoresEcallOnly] ++ ends)
  ++ story 1700 "Non0r1c0" (know [isUe] ++ lack [snpnEnabled] ++ on ueInSnpnMode [] [operatesSnpnMode] ++ ends)
  ++ story 1800 "Non0r1c1" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnS1Change] ++ ends)
  ++ story 1900 "Non0r1c2" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnUsesCag] ++ ends)
  ++ story 2000 "Non0r1c3" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnUsesCiot] ++ ends)
  ++ story 2100 "Non0r1c4" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnEmergencyFallback] ++ ends)
  ++ story 2200 "Non0r1c5" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnEcallIms] ++ ends)
  ++ story 2300 "Non0r1c6" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [snpnAtuc] ++ ends)
  ++ story 2400 "Non0r1c7" (know [isUe, snpnServicesViaPlmn] ++ on ueInSnpnMode [] [emergencyViaPlmnSnpn] ++ ends)
  ++ story 2500 "Non0r1c8" (know [isUe, snpnMode] ++ on ueInSnpnMode [] [movesSnpnPlmn] ++ ends)
  ++ story 2600 "Non0r2c0" (know [isUe, musimCapable] ++ on ueInSnpnMode [usesMusimProcedures] ++ ends)
  ++ story 2700 "Non0r3c0" (know [isNetwork, snpnMode] ++ on amfServesSnpn [onlyOwnTais] ++ ends)
  ++ story 2800 "Non0r3c1" (know [isNetwork, forOnboarding] ++ on amfServesSnpn [usesOnboardingSlice] ++ ends)
  ++ story 2900 "Non0r4c0" (know [isNetwork, forOnboarding] ++ on amfServesSnpn [] [nssaaForOnboarding] ++ ends)
  ++ story 3000 "Non0r4c1" (know [isNetwork, snpnMode] ++ on amfServesSnpn [] [usesPlmnOnlyCauses] ++ ends)
  ++ story 3100 "Non0r5c0" (know [isNetwork] ++ lack [snpnMode] ++ on amfOfPlmnRejects [] [usesSnpnOnlyCauses] ++ ends)
  ++ story 3200 "Non0r6c0" (know [isUe, noCagInMe, cagInUsim] ++ on ueGetsUsim [copiesCagFromUsim] ++ ends)
  ++ story 3300 "Non0r7c0" (know [isUe] ++ on ueGetsCagList [storesCagNonVolatile] ++ ends)

def genNonPublic0Subject : Subject where
  title := "Non-public networks, part 1"
  members := [⟨snpnUeDemands.watch⟩, ⟨notInSnpn.watch⟩, ⟨mayUseMusimInSnpn.watch⟩, ⟨snpnAmfDemands.watch⟩, ⟨snpnAmfLimits.watch⟩, ⟨plmnNoSnpnCauses.watch⟩, ⟨copiesCag.watch⟩, ⟨storesCag.watch⟩]
  scenario := genNonPublic0Scenario
  together := Or.inr (by decide +kernel)

def genNonPublic1Scenario : List Event :=
  story 1000 "Non1r0c0" (know [isUe] ++ on ueDeregistersWithCag [] [deletesCagList] ++ ends)
  ++ story 1100 "Non1r1c0" (know [isUe] ++ on ueCagEmergency [emergencyViaUnallowedCell] ++ ends)
  ++ story 1200 "Non1r2c0" (know [isNetwork] ++ on amfCagEmergency [actsAs5542Etc] ++ ends)
  ++ story 1300 "Non1r3c0" (know [isUe] ++ lack [cagOnlyIndication] ++ on ueCagExpires [leavesForCagSearch] ++ ends)
  ++ story 1400 "Non1r3c1" (know [isUe, cagOnlyIndication, someCagAllowed] ++ on ueCagExpires [leavesForCagSearch] ++ ends)
  ++ story 1500 "Non1r3c2" (know [isUe, cagOnlyIndication] ++ lack [someCagAllowed, hasEmergencySession] ++ on ueCagExpires [leavesForPlmnSearch] ++ ends)
  ++ story 1600 "Non1r3c3" (know [isUe, cagOnlyIndication, hasEmergencySession] ++ lack [someCagAllowed] ++ on ueCagExpires [keepsOnlyEmergency] ++ ends)

def genNonPublic1Subject : Subject where
  title := "Non-public networks, part 2"
  members := [⟨keepsCagWhenDeregistered.watch⟩, ⟨mayCagEmergency.watch⟩, ⟨amfCagEmergencyAs.watch⟩, ⟨leavesExpiredCag.watch⟩]
  scenario := genNonPublic1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
