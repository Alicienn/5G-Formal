import FiveG.Nas.Mobility.Identities
import FiveG.Nas.Story

/-! The subjects of permanent identifiers, temporary identities and registration areas (24.501 5.3.2, 5.3.3, 5.3.4). -/
namespace FiveG.Nas

def mmIdentities0Scenario : List Event :=
  story 1000 "D0r0c0u" (know [isUe, supiNotImsi] ++ on formsSupi [supiAsNai] ++ ends)
  ++ story 1100 "D0r0c0n" (know [isNetwork, supiNotImsi] ++ on formsSupi [supiAsNai] ++ ends)
  ++ story 1200 "D0r1c0u" (know [isUe, registeringForOnboarding] ++ on formsSupi [usesOnboardingSupi] ++ ends)
  ++ story 1300 "D0r1c1u" (know [isUe, registeredForOnboarding] ++ on formsSupi [usesOnboardingSupi] ++ ends)
  ++ story 1400 "D0r2c0u" (know [isUe] ++ on givesSupi [concealsSupi] ++ ends)
  ++ story 1500 "D0r2c1u" (know [isUe, supiNotImsi] ++ on givesSupi [suciAsNai] ++ ends)
  ++ story 1600 "D0r3c0u" (know [isUe, inInitialRegistration] ++ lack [hasValidGuti] ++ on fillsMessage [putsSuci] ++ ends)
  ++ story 1700 "D0r4c0u" (know [isUe, usingNullScheme] ++ on generatesSuci [unconcealedInSuci] ++ ends)
  ++ story 1800 "D0r5c0u" (know [isUe, noPublicKey] ++ lack [snpnMode] ++ on generatesSuci [usesNullScheme] ++ ends)
  ++ story 1900 "D0r5c6u" (know [isUe, snpnMode, emergencyAfterFailure] ++ lack [registeringForOnboarding, registeredForOnboarding] ++ on generatesSuci [usesNullScheme] ++ ends)
  ++ story 2000 "D0r5c11u" (know [isUe, snpnMode, registeredForOnboarding, nullInDefault] ++ on generatesSuci [usesNullScheme] ++ ends)
  ++ story 2100 "D0r6c0u" (know [isUe, usingNullScheme, snpnMode, anonymousForEntry] ++ lack [registeringForOnboarding, registeredForOnboarding, emergencyNeedsSuci, suciAskedInEmergency] ++ on generatesSuci [usesAnonymousSuci] ++ ends)
  ++ story 2200 "D0r6c1u" (know [isUe, usingNullScheme, snpnMode, anonymousForDefault, registeringForOnboarding] ++ lack [emergencyNeedsSuci, suciAskedInEmergency] ++ on generatesSuci [usesAnonymousSuci] ++ ends)
  ++ story 2300 "D0r6c2u" (know [isUe, usingNullScheme, snpnMode, anonymousForDefault, registeredForOnboarding] ++ lack [emergencyNeedsSuci, suciAskedInEmergency] ++ on generatesSuci [usesAnonymousSuci] ++ ends)
  ++ story 2400 "D0r7c0u" (know [isUe, wagfForFnRg] ++ on generatesSuci [usesNullScheme] ++ ends)
  ++ story 2500 "D0r7c1u" (know [isUe, wagfForN5gc] ++ on generatesSuci [usesNullScheme] ++ ends)

def mmIdentities0Subject : Subject where
  title := "5GMM: identities and registration areas, part 1"
  members := [⟨supiNotImsiIsNai.watch⟩, ⟨onboardingSupiUsed.watch⟩, ⟨supiConcealed.watch⟩, ⟨suciInInitialRegistration.watch⟩, ⟨nullSchemeLeavesSupi.watch⟩, ⟨nullSchemeWhenNeeded.watch⟩, ⟨anonymousSuci.watch⟩, ⟨wagfUsesNullScheme.watch⟩]
  scenario := mmIdentities0Scenario
  together := Or.inr (by decide +kernel)

def mmIdentities1Scenario : List Event :=
  story 1000 "D1r0c0u" (know [isUe, rgForAun3] ++ lack [suciFromAun3] ++ on generatesSuci [usesNullScheme] ++ ends)
  ++ story 1100 "D1r1c0u" (know [isUe, musimUe] ++ on givesPei [usesPeiOfSubscription] ++ ends)
  ++ story 1200 "D1r2c0u" (know [isUe, peiGivenWithSame] ++ on givesPei [keepsSamePei] ++ ends)
  ++ story 1300 "D1r3c0u" (know [isUe, peiGivenWithOther] ++ on givesPei [] [givesThatPei] ++ ends)
  ++ story 1400 "D1r4c0u" (know [isUe] ++ on givesPei [] [peiOfOtherFormat] ++ ends)
  ++ story 1500 "D1r5c0u" (know [isUe, supports3gppRat] ++ on peiRequested [hasImeiPei, givesImeiOrImeisv] ++ ends)
  ++ story 1600 "D1r6c0u" (know [isUe, onlyNon3gppNas] ++ on givesPei [usesEui64] ++ ends)
  ++ story 1700 "D1r7c0u" (know [isUe, inEmergencyRegistrationRequest] ++ lack [hasSupiForEmergency, gutiForEmergency] ++ on fillsMessage [putsPei] ++ ends)

def mmIdentities1Subject : Subject where
  title := "5GMM: identities and registration areas, part 2"
  members := [⟨rgUsesNullSchemeForAun3.watch⟩, ⟨peiPerSubscription.watch⟩, ⟨keepsPeiUntilDeregistered.watch⟩, ⟨peiNotShared.watch⟩, ⟨peiFormats.watch⟩, ⟨imeiForRadioUe.watch⟩, ⟨eui64ForNon3gppUe.watch⟩, ⟨peiInEmergencyRegistration.watch⟩]
  scenario := mmIdentities1Scenario
  together := Or.inr (by decide +kernel)

def mmIdentities2Scenario : List Event :=
  story 1000 "D2r0c0u" (know [isUe, wirelineOnlyRg] ++ on isManufactured [hasPermanentMac] ++ ends)
  ++ story 1100 "D2r0c1u" (know [isUe, isFnRg] ++ on isManufactured [hasPermanentMac] ++ ends)
  ++ story 1200 "D2r0c2u" (know [isUe, isCableRg] ++ on isManufactured [cableModemMac] ++ ends)
  ++ story 1300 "D2r1c0u" (know [isUe, is5gRg] ++ lack [hasImei, rgForAun3] ++ on givesPei [peiFromOwnMac] ++ ends)
  ++ story 1400 "D2r1c1u" (know [isUe, rgForAun3] ++ on givesPei [peiFromGivenMac] ++ ends)
  ++ story 1500 "D2r2c0u" (know [isUe, wagfForFnRg] ++ on givesPei [peiFromGivenMac] ++ ends)
  ++ story 1600 "D2r2c2u" (know [isUe, wagfForFnRg] ++ lack [macNotUsable] ++ on givesPei [macUnrestricted] ++ ends)
  ++ story 1700 "D2r2c3u" (know [isUe, wagfForN5gc] ++ on givesPei [peiFromGivenMac, macUnrestricted] ++ ends)
  ++ story 1800 "D2r3c0u" (know [isUe, wagfForN5gc] ++ on givesPei [macAsEui64] ++ ends)
  ++ story 1900 "D2r4c0u" (know [isUe, is5gRg, inEmergencyRegistrationRequest] ++ lack [hasImei, hasSupiForEmergency, gutiForEmergency] ++ on fillsMessage [putsMacPei] ++ ends)
  ++ story 2000 "D2r4c4u" (know [isUe, rgForAun3, inIdentityResponsePei] ++ on fillsMessage [putsMacPei] ++ ends)
  ++ story 2100 "D2r4c7u" (know [isUe, wagfForFnRg, inSecurityCompleteImeisv] ++ on fillsMessage [putsMacPei] ++ ends)
  ++ story 2200 "D2r5c0n" (know [isNetwork] ++ on wantsPei [initiates identificationProc] ++ ends)
  ++ story 2300 "D2r6c0u" (know [isUe, isTwifForN5cw] ++ on getsDecoratedNai [convertsNai, includesConvertedNai] ++ ends)
  ++ story 2400 "D2r7c0u" (know [isUe, samePlmnOnBoth] ++ on keepsGuti [oneGutiForBoth] ++ ends)
  ++ story 2500 "D2r7c0n" (know [isNetwork, samePlmnOnBoth] ++ on keepsGuti [oneGutiForBoth] ++ ends)

def mmIdentities2Subject : Subject where
  title := "5GMM: identities and registration areas, part 3"
  members := [⟨permanentMacOfRg.watch⟩, ⟨rgPeiFromMac.watch⟩, ⟨wagfPeiFromMac.watch⟩, ⟨wagfMayUseEui64.watch⟩, ⟨macPeiIncluded.watch⟩, ⟨amfMayAskPei.watch⟩, ⟨twifConvertsNai.watch⟩, ⟨oneGutiForSamePlmn.watch⟩]
  scenario := mmIdentities2Scenario
  together := Or.inr (by decide +kernel)

def mmIdentities3Scenario : List Event :=
  story 1000 "D3r0c0u" (know [isUe, differentPlmnsOnAccesses] ++ lack [samePlmnOnBoth] ++ on keepsGuti [gutiForEachAccess] ++ ends)
  ++ story 1100 "D3r1c0u" (know [isUe, samePlmnOnBoth] ++ on toDeleteGuti [] [deletes guti5g] ++ ends)
  ++ story 1200 "D3r2c0u" (know [isUe, inRegistrationRequest, hasValidGuti] ++ on fillsMessage [putsGuti] ++ ends)
  ++ story 1300 "D3r3c0n" (know [isNetwork, initialReg] ++ on acceptsRegistration [assignsNewGuti] ++ ends)
  ++ story 1400 "D3r3c1n" (know [isNetwork, mobilityReg] ++ on acceptsRegistration [assignsNewGuti] ++ ends)
  ++ story 1500 "D3r4c0n" (know [isNetwork, periodicReg] ++ on acceptsRegistration [assignsNewGuti] ++ ends)
  ++ story 1600 "D3r5c0n" (know [isNetwork] ++ on renewalMoment [initiates configurationUpdate] ++ ends)
  ++ story 1700 "D3r6c0u" (know [isUe] ++ on getsNewGuti [considersNewValid guti5g, considersOldInvalid guti5g, deletes suciItem] ++ ends)
  ++ story 1800 "D3r6c2u" (know [isUe, gutiFileInUsim] ++ on getsNewGuti [storesGutiInUsim] ++ ends)
  ++ story 1900 "D3r6c3u" (know [isUe] ++ lack [gutiFileInUsim] ++ on getsNewGuti [storesGutiInMe] ++ ends)
  ++ story 2000 "D3r7c0n" (know [isNetwork] ++ on getsAcknowledgement [considersOldInvalid guti5g] ++ ends)

def mmIdentities3Subject : Subject where
  title := "5GMM: identities and registration areas, part 4"
  members := [⟨twoGutisForTwoPlmns.watch⟩, ⟨gutiKeptForOtherAccess.watch⟩, ⟨gutiInRegistrationRequest.watch⟩, ⟨newGutiAtRegistration.watch⟩, ⟨shouldRenewAtPeriodic.watch⟩, ⟨mayRenewAnyTime.watch⟩, ⟨takesNewGuti.watch⟩, ⟨oldGutiInvalidOnAcknowledgement.watch⟩]
  scenario := mmIdentities3Scenario
  together := Or.inr (by decide +kernel)

def mmIdentities4Scenario : List Event :=
  story 1000 "D4r0c0n" (know [isNetwork] ++ on buildsTaiList [onlyApplicableTais, canSpanTechnologies] ++ ends)
  ++ story 1100 "D4r1c0n" (know [isNetwork] ++ on buildsTaiList [] [mixesNbN1] ++ ends)
  ++ story 1200 "D4r2c0n" (know [isNetwork, allocatesTaiList] ++ on buildsTaiList [givesNonEmptyList] ++ ends)
  ++ story 1300 "D4r3c0n" (know [isNetwork, updatingWithSameList] ++ on buildsTaiList [leavesOutSameList] ++ ends)
  ++ story 1400 "D4r4c0n" (know [isNetwork] ++ on reallocationMoment [reallocatesTaiList] ++ ends)
  ++ story 1500 "D4r5c0u" (know [isUe] ++ lack [newTaiListGiven, deletionCommanded, deregisteredSince] ++ on taiListMoment [] [invalidates taiList] ++ ends)
  ++ story 1600 "D4r6c0u" (know [isUe] ++ on becomesDeregistered [deletes taiList] ++ ends)
  ++ story 1700 "D4r7c0u" (know [isUe, inRegistrationRequest, lastTaiAvailable] ++ on fillsMessage [putsLastTai] ++ ends)

def mmIdentities4Subject : Subject where
  title := "5GMM: identities and registration areas, part 5"
  members := [⟨taiListOfTheAccess.watch⟩, ⟨noMixedNbN1List.watch⟩, ⟨taiListNotEmpty.watch⟩, ⟨mayLeaveOutSameList.watch⟩, ⟨mayReallocateTaiList.watch⟩, ⟨taiListStaysValid.watch⟩, ⟨taiListDeletedWhenDeregistered.watch⟩, ⟨lastTaiIncluded.watch⟩]
  scenario := mmIdentities4Scenario
  together := Or.inr (by decide +kernel)

def mmIdentities5Scenario : List Event :=
  story 1000 "D5r0c0u" (know [isUe, taiFileInUsim] ++ on storesLastTai [storesTaiInUsim] ++ ends)
  ++ story 1100 "D5r0c1u" (know [isUe] ++ lack [taiFileInUsim] ++ on storesLastTai [storesTaiInMe] ++ ends)

def mmIdentities5Subject : Subject where
  title := "5GMM: identities and registration areas, part 6"
  members := [⟨lastTaiStored.watch⟩]
  scenario := mmIdentities5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
