import FiveG.Nas.Registration.UpdateRequest
import FiveG.Nas.Story

/-! The subjects of: what the UE puts in the REGISTRATION REQUEST of a registration for mobility and periodic registration update (24.501 5.5.1.3.2) -/
namespace FiveG.Nas

def updRequest0Scenario : List Event :=
  story 1000 "updRe0r0c0" (know [isUe, forUpdate, stopsMico] ++ lack [asksMico] ++ on fillsInitialUses [] [includesMico] ++ ends)
  ++ story 1100 "updRe0r1c0" (know [isUe, forUpdate, taiNotInList, keyNotForTai] ++ on fillsInitialRest [asksCipheringKeys] ++ ends)
  ++ story 1200 "updRe0r1c1" (know [isUe, forUpdate, t3512ExpiredIdle, keysExpireSoon] ++ on fillsInitialRest [asksCipheringKeys] ++ ends)
  ++ story 1300 "updRe0r2c0" (know [isUe, forUpdate, radioChangedIdle] ++ on fillsInitialRest [setsRcuBit] ++ ends)
  ++ story 1400 "updRe0r2c1" (know [isUe, forUpdate, radioChangedIdle, supportsRacs, hasNewConfigurationId] ++ lack [nbN1] ++ on fillsInitialRest [givesNewConfigurationId] ++ ends)
  ++ story 1500 "updRe0r3c0" (know [isUe, forUpdate, holdsValidGuti] ++ lack [mapsFrom4gNow, holdsTwoPlmnGutis] ++ on fillsInitialIdentity [givesValidGuti] ++ ends)
  ++ story 1600 "updRe0r3c1" (know [isUe, forUpdate, holdsValidGuti, snpnMode] ++ lack [mapsFrom4gNow] ++ on fillsInitialIdentity [givesValidGuti] ++ ends)
  ++ story 1700 "updRe0r3c2" (know [isUe, forUpdate, registersWithSnpn, gutiOfOtherSnpn] ++ lack [mapsFrom4gNow] ++ on fillsInitialIdentity [includesNidOfGuti] ++ ends)
  ++ story 1800 "updRe0r3c3" (know [isUe, forUpdate, holdsTwoPlmnGutis, oneGutiFromHere] ++ lack [mapsFrom4gNow, snpnMode] ++ on fillsInitialIdentity [givesGutiOfHere, addsOtherNativeGuti] ++ ends)
  ++ story 1900 "updRe0r3c4" (know [isUe, forUpdate, holdsTwoPlmnGutis] ++ lack [mapsFrom4gNow, snpnMode, oneGutiFromHere] ++ on fillsInitialIdentity [givesGutiOfThisAccess] ++ ends)
  ++ story 2000 "updRe0r4c0" (know [isUe, forUpdate, sessionSlicesHere] ++ lack [onlyPeriodic, nbNoSliceCase, registeredForOnboarding] ++ on fillsInitialSlices [requestsSessionSlices] ++ ends)
  ++ story 2100 "updRe0r4c1" (know [isUe, forUpdate, noApplicableSlices, sessionsToVisited] ++ lack [onlyPeriodic, nbNoSliceCase, registeredForOnboarding] ++ on fillsInitialSlices [mapsSessionSlices] ++ ends)
  ++ story 2200 "updRe0r5c0" (know [isUe, forUpdate] ++ on fillsInitialSlices [] [exceedsEightSlices] ++ ends)
  ++ story 2300 "updRe0r6c0" (know [isUe, forUpdate, withPending, wantsMoreSlices] ++ on fillsInitialSlices [requestsAdditionalSlices] ++ ends)
  ++ story 2400 "updRe0r7c0" (know [isUe, forUpdate, nssrgReleaseCase] ++ on fillsInitialSlices [releasesOutsideNssrg] ++ ends)

def updRequest0Subject : Subject where
  title := "The REGISTRATION REQUEST of the update, part 1"
  members := [⟨noMicoWhenStopping.watch⟩, ⟨shouldAskKeys.watch⟩, ⟨tellsRadioChange.watch⟩, ⟨givesGutiInUpdate.watch⟩, ⟨requestsWithSessions.watch⟩, ⟨atMostEightSlices.watch⟩, ⟨addsBeyondPending.watch⟩, ⟨releasesOutsideCommonNssrg.watch⟩]
  scenario := updRequest0Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
