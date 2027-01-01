import FiveG.Nas.Registration.UpdateAcceptedMore
import FiveG.Nas.Story

/-! The subjects of: The acceptance of the registration for mobility and periodic registration update, about slices, sessions, paging restriction and unavailability (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def updateAcceptedMore0Scenario : List Event :=
  story 1000 "updateAcceptedMore0r0c0" (know [isNetwork, forUpdate, saidEmmRegistered, hasN26Interface, hasPdnSlice] ++ on givesSlicesInAccept [allowsPdnSlices] ++ ends)
  ++ story 1100 "updateAcceptedMore0r1c0" (know [isNetwork, forUpdate, providesAltMapping] ++ on givesSlicesInAccept [putsAlternativeNssai, startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1200 "updateAcceptedMore0r1c1" (know [isNetwork, forUpdate, providesAltMapping, altMissingAllowed] ++ on givesSlicesInAccept [putsAlternativeNssai, startsT3550Here, entersCommonInitiated, putsAltInAllowed] ++ ends)
  ++ story 1300 "updateAcceptedMore0r1c2" (know [isNetwork, forUpdate, providesAltMapping, altMissingConfigured] ++ on givesSlicesInAccept [putsAlternativeNssai, startsT3550Here, entersCommonInitiated, putsAltInConfigured] ++ ends)
  ++ story 1400 "updateAcceptedMore0r1c3" (know [isNetwork, forUpdate, someReplacedBack] ++ lack [allReplacedBack] ++ on givesSlicesInAccept [putsAltWithoutBack, startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1500 "updateAcceptedMore0r1c4" (know [isNetwork, forUpdate, allReplacedBack] ++ on givesSlicesInAccept [putsEmptyAlt, startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1600 "updateAcceptedMore0r1c5" (know [isNetwork, forUpdate, replacedLeftAos] ++ on givesSlicesInAccept [putsAllowedWithoutReplaced, startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1700 "updateAcceptedMore0r2c0" (know [isNetwork, forUpdate, subscriptionHasNssrg, givesPendingNow, givesAllowedNow] ++ on givesSlicesInAccept [sharesNssrgWithPending] ++ ends)
  ++ story 1800 "updateAcceptedMore0r3c0" (know [isUe, forUpdate, acceptHas "IMS voice over PS session not supported"] ++ lack [sessionSaidGone] ++ on takesAcceptInterworking [] [releasesPersistent] ++ ends)
  ++ story 1900 "updateAcceptedMore0r3c1" (know [isUe, forUpdate, acceptHas "emergency services not supported", emergencyPlaneUp] ++ lack [sessionSaidGone] ++ on takesAcceptInterworking [] [dropsEmergencySessionLocally] ++ ends)

def updateAcceptedMore0Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update, about slices, sessions, paging restriction and unavailability (24.501 5.5.1.3.4), part 1"
  members := [⟨allowsActivePdnSlices.watch⟩, ⟨replacementInUpdate.watch⟩, ⟨pendingSharesNssrg.watch⟩, ⟨keepsSessionsWithoutSupport.watch⟩]
  scenario := updateAcceptedMore0Scenario
  together := Or.inr (by decide +kernel)

def updateAcceptedMore1Scenario : List Event :=
  story 1000 "updateAcceptedMore1r0c0" (know [isNetwork, forUpdate, servesMusim] ++ lack [askedRestriction] ++ on acceptsInitial [endsRestriction] ++ ends)
  ++ story 1100 "updateAcceptedMore1r0c1" (know [isNetwork, forUpdate, askedRestriction, canRestrictPaging, grantsPagingRestriction] ++ on acceptsInitial [saysRestrictionAccepted, storesRestrictionAsked] ++ ends)
  ++ story 1200 "updateAcceptedMore1r0c2" (know [isNetwork, forUpdate, askedRestriction, canRestrictPaging] ++ lack [grantsPagingRestriction] ++ on acceptsInitial [saysRestrictionRejected, discardsRestrictionAsked, endsRestriction] ++ ends)
  ++ story 1300 "updateAcceptedMore1r1c0" (know [isNetwork, forUpdate, servesMusim, askedConnectionRelease, canReleaseOnAsk] ++ on acceptsInitial [releasesAfterAskedUpdate] ++ ends)
  ++ story 1400 "updateAcceptedMore1r2c0" (know [isNetwork, forUpdate] ++ lack [registrationRequestHad "the Unavailability information IE"] ++ on acceptsInitial [forgetsUnavailability] ++ ends)
  ++ story 1500 "updateAcceptedMore1r3c0" (know [isNetwork, forUpdate] ++ lack [maOnOther] ++ on amfFindsMaPlaneGone [maReleasedWhole] ++ ends)
  ++ story 1600 "updateAcceptedMore1r3c1" (know [isNetwork, forUpdate, maOnOther] ++ on amfFindsMaPlaneGone [maPlaneReleasedHere] ++ ends)

def updateAcceptedMore1Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update, about slices, sessions, paging restriction and unavailability (24.501 5.5.1.3.4), part 2"
  members := [⟨settlesPagingRestriction.watch⟩, ⟨releasesForMusimAsk.watch⟩, ⟨forgetsOldUnavailability.watch⟩, ⟨amfDropsMaPlane.watch⟩]
  scenario := updateAcceptedMore1Scenario
  together := Or.inr (by decide +kernel)

def updateAcceptedMore2Scenario : List Event :=
  story 1000 "updateAcceptedMore2r0c0" (know [isUe, forUpdate] ++ lack [maOnOther, statusIgnoredAfterS1] ++ on ueFindsMaPlaneGone [maReleasedWhole] ++ ends)
  ++ story 1100 "updateAcceptedMore2r0c1" (know [isUe, forUpdate, maOnOther] ++ lack [statusIgnoredAfterS1] ++ on ueFindsMaPlaneGone [maPlaneReleasedHere] ++ ends)
  ++ story 1200 "updateAcceptedMore2r0c2" (know [isUe, forUpdate, maWithMbs] ++ lack [maOnOther, statusIgnoredAfterS1] ++ on ueFindsMaPlaneGone [maReleasedWhole, leavesMaMbs] ++ ends)
  ++ story 1300 "updateAcceptedMore2r0c3" (know [isUe, forUpdate, maWithMbs, maOnOther, over .gpp] ++ lack [statusIgnoredAfterS1] ++ on ueFindsMaPlaneGone [maPlaneReleasedHere, leavesMaMbs] ++ ends)
  ++ story 1400 "updateAcceptedMore2r1c0" (know [isUe, acceptHas "the result both accesses"] ++ lack [registeredOnOther] ++ on takesAcceptResult [holdsRegisteredHere] ++ ends)

def updateAcceptedMore2Subject : Subject where
  title := "The acceptance of the registration for mobility and periodic registration update, about slices, sessions, paging restriction and unavailability (24.501 5.5.1.3.4), part 3"
  members := [⟨ueDropsMaPlane.watch⟩, ⟨readsBothAsThisAccess.watch⟩]
  scenario := updateAcceptedMore2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
