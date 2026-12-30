import FiveG.Nas.Registration.Request
import FiveG.Nas.Story

/-! The subjects of: what the REGISTRATION REQUEST of an initial registration carries, but for the capabilities (24.501 5.5.1.2.2) -/
namespace FiveG.Nas

def regRequest0Scenario : List Event :=
  story 1000 "Reque0p0r0c0" (know [isUe, mapsFrom4g] ++ lack [forUpdate, registeringForOnboarding] ++ on fillsInitialIdentity [givesMappedGuti, saysNotEmmRegistered, includesAttach] ++ ends)
  ++ story 1100 "Reque0p0r1c0" (know [isUe, mapsFrom4g, gutiFromSame] ++ lack [forUpdate, registeringForOnboarding] ++ on fillsInitialIdentity [addsGutiOfSame] ++ ends)
  ++ story 1200 "Reque0p0r1c1" (know [isUe, mapsFrom4g, gutiFromEquivalent] ++ lack [forUpdate, registeringForOnboarding, gutiFromSame] ++ on fillsInitialIdentity [addsGutiOfEquivalent] ++ ends)
  ++ story 1300 "Reque0p0r1c2" (know [isUe, mapsFrom4g, gutiFromOther] ++ lack [forUpdate, registeringForOnboarding, gutiFromSame, gutiFromEquivalent] ++ on fillsInitialIdentity [addsGutiOfOther] ++ ends)
  ++ story 1400 "Reque0p0r2c0" (know [isUe, mapsFrom4g, gutiFromSame] ++ lack [forUpdate] ++ on fillsInitialIdentity [] [addsGutiOfEquivalent, addsGutiOfOther] ++ ends)
  ++ story 1500 "Reque0p0r2c1" (know [isUe, mapsFrom4g, gutiFromEquivalent] ++ lack [forUpdate, gutiFromSame] ++ on fillsInitialIdentity [] [addsGutiOfOther] ++ ends)
  ++ story 1600 "Reque0p0r3c0" (know [isUe, gutiFromSame] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding] ++ on fillsInitialIdentity [givesGutiOfSame] ++ ends)
  ++ story 1700 "Reque0p0r3c1" (know [isUe, gutiFromEquivalent] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame] ++ on fillsInitialIdentity [givesGutiOfEquivalent] ++ ends)
  ++ story 1800 "Reque0p0r3c2" (know [isUe, gutiFromOther] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent] ++ on fillsInitialIdentity [givesGutiOfOther] ++ ends)
  ++ story 1900 "Reque0p0r3c3" (know [isUe, registersWithSnpn, gutiFromEquivalent] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame] ++ on fillsInitialIdentity [includesNidOfGuti] ++ ends)
  ++ story 2000 "Reque0p0r3c4" (know [isUe, registersWithSnpn, gutiFromOther] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent] ++ on fillsInitialIdentity [includesNidOfGuti] ++ ends)
  ++ story 2100 "Reque0p0r4c0" (know [isUe, plainSuciAvailable] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, gutiFromOther] ++ on fillsInitialIdentity [givesPlainSuci] ++ ends)
  ++ story 2200 "Reque0p0r4c1" (know [isUe, registersForEmergency] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, gutiFromOther, plainSuciAvailable] ++ on fillsInitialIdentity [givesPeiHere] ++ ends)
  ++ story 2300 "Reque0p0r4c2" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on fillsInitialIdentity [givesOnboardingSuci] ++ ends)
  ++ story 2400 "Reque0p0r5c0" (know [isUe, mapsFrom4g] ++ lack [forUpdate, registeringForOnboarding] ++ on fillsInitialIdentity [] [givesGutiOfSame, givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere] ++ ends)
  ++ story 2500 "Reque0p0r5c1" (know [isUe, gutiFromSame] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding] ++ on fillsInitialIdentity [] [givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere] ++ ends)
  ++ story 2600 "Reque0p0r5c2" (know [isUe, gutiFromEquivalent] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame] ++ on fillsInitialIdentity [] [givesGutiOfOther, givesPlainSuci, givesPeiHere] ++ ends)
  ++ story 2700 "Reque0p0r5c3" (know [isUe, gutiFromOther] ++ lack [forUpdate, mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent] ++ on fillsInitialIdentity [] [givesPlainSuci, givesPeiHere] ++ ends)
  ++ story 2800 "Reque0p0r5c4" (know [isUe, plainSuciAvailable] ++ lack [forUpdate] ++ on fillsInitialIdentity [] [givesPeiHere] ++ ends)
  ++ story 2900 "Reque0p0r5c5" (know [isUe] ++ lack [forUpdate, registersForEmergency] ++ on fillsInitialIdentity [] [givesPeiHere] ++ ends)
  ++ story 3000 "Reque0p0r5c6" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on fillsInitialIdentity [] [givesGutiOfSame, givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere] ++ ends)
  ++ story 3100 "Reque0p0r5c7" (know [isUe] ++ lack [forUpdate, registeringForOnboarding] ++ on fillsInitialIdentity [] [givesOnboardingSuci] ++ ends)
  ++ story 3200 "Reque0p0r6c0" (know [isUe, givesSuciNow] ++ lack [forUpdate, runsT3519] ++ on fillsInitialIdentity [startsT3519Storing] ++ ends)
  ++ story 3300 "Reque0p0r6c1" (know [isUe, givesSuciNow, runsT3519] ++ lack [forUpdate] ++ on fillsInitialIdentity [givesStoredSuci] ++ ends)
  ++ story 3400 "Reque0p0r7c0" (know [isUe, runsT3519] ++ lack [forUpdate] ++ on fillsInitialIdentity [] [startsT3519Storing] ++ ends)
  ++ story 3500 "Reque0p0r8c0" (know [isUe, registeredInEpsDual] ++ lack [forUpdate] ++ on fillsInitialIdentity [saysEmmRegistered] ++ ends)
  ++ story 3600 "Reque0p0r9c0" (know [isUe, lastTaiAvailable] ++ lack [forUpdate] ++ on fillsInitialIdentity [givesLastTai] ++ ends)

def regRequest0Subject : Subject where
  title := "The identity in the REGISTRATION REQUEST of an initial registration"
  members := [⟨mapsGutiFrom4g.watch⟩, ⟨addsRealGuti.watch⟩, ⟨additionalGutiInOrder.watch⟩, ⟨givesItsGuti.watch⟩, ⟨givesSuciOrPei.watch⟩, ⟨identityInOrder.watch⟩, ⟨suciSentOnce.watch⟩, ⟨noNewSuciWhileT3519.watch⟩, ⟨saysMovingFromEpc.watch⟩, ⟨lastTaiInRequest.watch⟩]
  scenario := regRequest0Scenario
  together := Or.inr (by decide +kernel)

def regRequest1Scenario : List Event :=
  story 1000 "Reque1p0r0c0" (know [isUe, smsOverNasWanted] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [saysSmsSupported] ++ ends)
  ++ story 1100 "Reque1p0r0c1" (know [isUe, updateTypeForOther] ++ lack [forUpdate, onlyPeriodic, smsOverNasWanted] ++ on fillsInitialUses [saysSmsNotSupported] ++ ends)
  ++ story 1200 "Reque1p0r1c0" (know [isUe, asksMico] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [includesMico] ++ ends)
  ++ story 1300 "Reque1p0r1c1" (know [isUe, asksMico, strictlyPeriodicTimer] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [saysStrictlyPeriodic] ++ ends)
  ++ story 1400 "Reque1p0r1c2" (know [isUe, wantsActiveTime] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [includesActiveTime] ++ ends)
  ++ story 1500 "Reque1p0r2c0" (know [isUe, includesT3324Now] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [asksT3512] ++ ends)
  ++ story 1600 "Reque1p0r3c0" (know [isUe] ++ lack [forUpdate, onlyPeriodic, includesT3324Now] ++ on fillsInitialUses [] [asksT3512] ++ ends)
  ++ story 1700 "Reque1p0r4c0" (know [isUe, needsOwnDrx] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [includesDrx] ++ ends)
  ++ story 1800 "Reque1p0r4c1" (know [isUe, nbN1, needsOwnDrxNb] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [includesDrxNb] ++ ends)
  ++ story 1900 "Reque1p0r4c2" (know [isUe, wantsEdrx] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [asksEdrx] ++ ends)
  ++ story 2000 "Reque1p0r5c0" (know [isUe, needsLadnNames] ++ lack [forUpdate, onlyPeriodic] ++ on fillsInitialUses [asksNamedLadns] ++ ends)
  ++ story 2100 "Reque1p0r5c1" (know [isUe, asksLadnAtAll] ++ lack [forUpdate, onlyPeriodic, needsLadnNames] ++ on fillsInitialUses [asksLadnWithoutName] ++ ends)

def regRequest1Subject : Subject where
  title := "What the UE asks to use in an initial registration"
  members := [⟨smsOverNasBit.watch⟩, ⟨micoInRequest.watch⟩, ⟨mayAskT3512.watch⟩, ⟨noT3512WithoutT3324.watch⟩, ⟨drxInRequest.watch⟩, ⟨ladnInRequest.watch⟩]
  scenario := regRequest1Scenario
  together := Or.inr (by decide +kernel)

def regRequest2Scenario : List Event :=
  story 1000 "Reque2p0r0c0" (know [isUe, hasNssaiHere] ++ lack [forUpdate, intendedAllPending, registeringForOnboarding] ++ on fillsInitialSlices [givesRequestedNssai] ++ ends)
  ++ story 1100 "Reque2p0r0c1" (know [isUe, hasNssaiHere, mappedProvided] ++ lack [forUpdate, intendedAllPending, registeringForOnboarding] ++ on fillsInitialSlices [givesMappedOfRequested] ++ ends)
  ++ story 1200 "Reque2p0r1c0" (know [isUe, hasNssaiHere] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsBeyondLists] ++ ends)
  ++ story 1300 "Reque2p0r2c0" (know [isUe, replacedStillConfigured, needsReplacedSlice] ++ lack [forUpdate] ++ on fillsInitialSlices [requestsReplacedSlice] ++ ends)
  ++ story 1400 "Reque2p0r3c0" (know [isUe, sliceOutOfTime] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsUntimelySlice] ++ ends)
  ++ story 1500 "Reque2p0r3c1" (know [isUe, sliceOutOfTimeElsewhere] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsUntimelySlice] ++ ends)
  ++ story 1600 "Reque2p0r4c0" (know [isUe, hasDefaultNssai] ++ lack [forUpdate, hasNssaiHere, intendedAllPending, registeringForOnboarding] ++ on fillsInitialSlices [requestsFromDefault, saysMadeFromDefault] ++ ends)
  ++ story 1700 "Reque2p0r5c0" (know [isUe] ++ lack [forUpdate, hasNssaiHere, hasDefaultNssai] ++ on fillsInitialSlices [] [givesRequestedNssai, requestsFromDefault] ++ ends)
  ++ story 1800 "Reque2p0r5c1" (know [isUe, intendedAllPending] ++ lack [forUpdate] ++ on fillsInitialSlices [] [givesRequestedNssai, requestsFromDefault] ++ ends)
  ++ story 1900 "Reque2p0r5c2" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on fillsInitialSlices [] [givesRequestedNssai, requestsFromDefault] ++ ends)
  ++ story 2000 "Reque2p0r6c0" (know [isUe, nssrgKnown] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsNoCommonNssrg] ++ ends)
  ++ story 2100 "Reque2p0r6c1" (know [isUe, allowedOnOther] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsApartFromOther] ++ ends)
  ++ story 2200 "Reque2p0r6c2" (know [isUe, registersOnOtherPlmnToo] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsApartAcross] ++ ends)
  ++ story 2300 "Reque2p0r6c3" (know [isUe, pendingStillWanted] ++ lack [forUpdate] ++ on fillsInitialSlices [] [requestsApartFromPending] ++ ends)
  ++ story 2400 "Reque2p0r7c0" (know [isUe, nssrgKnown, addedInS1NoNssrg] ++ lack [forUpdate] ++ on fillsInitialSlices [requestsUngroupedFromS1] ++ ends)
  ++ story 2500 "Reque2p0r8c0" (know [isUe, sliceIsRejected] ++ lack [forUpdate, sliceRejectedForArea] ++ on considersConfiguredSlice [] [requestsThisSlice] ++ ends)
  ++ story 2600 "Reque2p0r8c1" (know [isUe, sliceIsRejected] ++ lack [forUpdate, insideSliceArea] ++ on considersConfiguredSlice [] [requestsThisSlice] ++ ends)
  ++ story 2700 "Reque2p0r8c2" (know [isUe, slicePartlyRejected, taiRejectsSlice] ++ lack [forUpdate, insideSliceArea] ++ on considersConfiguredSlice [] [requestsThisSlice] ++ ends)
  ++ story 2800 "Reque2p0r9c0" (know [isUe, sliceRejectedForArea, insideSliceArea] ++ lack [forUpdate] ++ on considersConfiguredSlice [requestsThisSlice] ++ ends)
  ++ story 2900 "Reque2p0r9c1" (know [isUe, slicePartlyRejected, taiRejectsSlice, insideSliceArea] ++ lack [forUpdate, sliceIsRejected] ++ on considersConfiguredSlice [requestsThisSlice] ++ ends)

def regRequest2Subject : Subject where
  title := "The requested NSSAI of an initial registration"
  members := [⟨requestsItsSlices.watch⟩, ⟨requestsFromItsLists.watch⟩, ⟨requestsSliceToReplace.watch⟩, ⟨noUntimelySlice.watch⟩, ⟨requestsDefaultSlices.watch⟩, ⟨noNssaiToRequest.watch⟩, ⟨requestsWithCommonNssrg.watch⟩, ⟨mayRequestUngrouped.watch⟩, ⟨noRejectedSlice.watch⟩, ⟨mayRequestInsideArea.watch⟩]
  scenario := regRequest2Scenario
  together := Or.inr (by decide +kernel)

def regRequest3p0Scenario : List Event :=
  story 1000 "Reque3p0r0c0" (know [isUe, registersForEmergency] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [setsFollowOnPending] ++ ends)
  ++ story 1100 "Reque3p0r0c1" (know [isUe, needsProlongedSignalling] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [setsFollowOnPending] ++ ends)
  ++ story 1200 "Reque3p0r1c0" (know [isUe, supportsS1] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, eutraDisabled, forDisasterRoaming] ++ on fillsInitialRest [setsCapability "S1 mode", includesS1Capability] ++ ends)
  ++ story 1300 "Reque3p0r1c1" (know [isUe, supportsS1, supportsEpsUpip] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, eutraDisabled, forDisasterRoaming] ++ on fillsInitialRest [setsCapability "EPS-UPIP, in the S1 UE network capability IE"] ++ ends)
  ++ story 1400 "Reque3p0r1c2" (know [isUe, supportsS1, supportsHandoverAttach] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, eutraDisabled, forDisasterRoaming] ++ on fillsInitialRest [setsCapability "HO attach"] ++ ends)
  ++ story 1500 "Reque3p0r2c0" (know [isUe, supports5gSrvcc] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [setsCapability "5G-SRVCC from NG-RAN to UTRAN capability", includesClassmarkAndCodecs] ++ ends)
  ++ story 1600 "Reque3p0r3c0" (know [isUe, supportsRacs] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, nbN1] ++ on fillsInitialRest [setsCapability "RACS"] ++ ends)
  ++ story 1700 "Reque3p0r3c1" (know [isUe, supportsRacs, hasNetworkCapabilityId] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, nbN1] ++ on fillsInitialRest [givesNetworkCapabilityId] ++ ends)
  ++ story 1800 "Reque3p0r3c2" (know [isUe, supportsRacs, hasMakerCapabilityId] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, nbN1, hasNetworkCapabilityId] ++ on fillsInitialRest [givesMakerCapabilityId] ++ ends)
  ++ story 1900 "Reque3p0r4c0" (know [isUe, supportsRacs, hasNetworkCapabilityId] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, nbN1] ++ on fillsInitialRest [] [givesMakerCapabilityId] ++ ends)
  ++ story 2000 "Reque3p0r5c0" (know [isUe, hasPolicySections] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [includesStateIndication] ++ ends)
  ++ story 2100 "Reque3p0r5c1" (know [isUe, needsPolicyContainer] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, hasPolicySections] ++ on fillsInitialRest [includesStateIndication] ++ ends)
  ++ story 2200 "Reque3p0r6c0" (know [isUe, hasValidContext, needsNonCleartext] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [includesNasContainer] ++ ends)
  ++ story 2300 "Reque3p0r7c0" (know [isUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, hasValidContext] ++ on fillsInitialRest [] [includesNasContainer] ++ ends)
  ++ story 2400 "Reque3p0r7c1" (know [isUe, hasValidContext] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, needsNonCleartext] ++ on fillsInitialRest [] [includesNasContainer] ++ ends)
  ++ story 2500 "Reque3p0r8c0" (know [isUe, needsCipheringKeys] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [asksCipheringKeys] ++ ends)
  ++ story 2600 "Reque3p0r9c0" (know [isUe, saysWus] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, registersForEmergency] ++ on fillsInitialRest [putsWusProbability] ++ ends)
  ++ story 2700 "Reque3p0r9c1" (know [isUe, saysPeips] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [putsPeipsProbability] ++ ends)
  ++ story 2800 "Reque3p0r9c2" (know [isUe, saysLpWusps] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [givesLpWuspsProbability] ++ ends)
  ++ story 2900 "Reque3p0r10c0" (know [isUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, saysWus] ++ on fillsInitialRest [] [putsWusProbability] ++ ends)
  ++ story 3000 "Reque3p0r10c1" (know [isUe, registersForEmergency] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [] [putsWusProbability] ++ ends)
  ++ story 3100 "Reque3p0r10c2" (know [isUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, saysPeips] ++ on fillsInitialRest [] [putsPeipsProbability] ++ ends)
  ++ story 3200 "Reque3p0r10c3" (know [isUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, saysLpWusps] ++ on fillsInitialRest [] [givesLpWuspsProbability] ++ ends)
  ++ story 3300 "Reque3p0r11c0" (know [isUe, actsForN5gc] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [saysN5gc] ++ ends)
  ++ story 3400 "Reque3p0r12c0" (know [isUe, actsForAun3] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [saysAun3] ++ ends)
  ++ story 3500 "Reque3p0r13c0" (know [isUe, registersInitiallyForUas] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [putsUavId] ++ ends)
  ++ story 3600 "Reque3p0r13c1" (know [isUe, registersInitiallyForUas, ussAddressGiven] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [putsUssAddress] ++ ends)
  ++ story 3700 "Reque3p0r13c2" (know [isUe, registersInitiallyForUas, uasPayloadGiven] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialRest [givesUasPayload] ++ ends)

def regRequest3p0Subject : Subject where
  title := "The other elements of the REGISTRATION REQUEST of an initial registration, part 1"
  members := [⟨followOnWhenNeeded.watch⟩, ⟨s1ModeInRequest.watch⟩, ⟨srvccInRequest.watch⟩, ⟨racsInInitialRequest.watch⟩, ⟨networkIdFirst.watch⟩, ⟨policySectionsInRequest.watch⟩, ⟨containerByContext.watch⟩, ⟨noContainerInRequest.watch⟩, ⟨asksKeysWhenNeeded.watch⟩, ⟨mayGiveProbability.watch⟩, ⟨noProbabilityOtherwise.watch⟩, ⟨n5gcInRequest.watch⟩, ⟨aun3InRequest.watch⟩, ⟨uasInRequest.watch⟩]
  scenario := regRequest3p0Scenario
  together := Or.inr (by decide +kernel)

def regRequest3p1Scenario : List Event :=
  story 1000 "Reque3p1r0c0" (know [isUe, determinedDisasterPlmn, additionalGutiThere] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, additionalGutiFromIt] ++ on fillsInitialRest [givesDisasterPlmn] ++ ends)
  ++ story 1100 "Reque3p1r0c1" (know [isUe, determinedDisasterPlmn, disasterPlmnIsHome] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, additionalGutiThere, identityIsSuci, identityGutiFromIt] ++ on fillsInitialRest [givesDisasterPlmn] ++ ends)
  ++ story 1200 "Reque3p1r0c2" (know [isUe, determinedDisasterPlmn] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, disasterPlmnIsHome, additionalGutiThere, identityGutiFromIt] ++ on fillsInitialRest [givesDisasterPlmn] ++ ends)
  ++ story 3000 "Reque3p1r9c0" (know [isUe, forDisasterRoaming] ++ lack [forUpdate] ++ on fillsInitialRest [] [setsCapability "S1 mode", includesS1Capability] ++ ends)
  ++ story 3100 "Reque3p1r9c1" (know [isUe, eutraDisabled] ++ lack [forUpdate] ++ on fillsInitialRest [] [setsCapability "S1 mode", includesS1Capability] ++ ends)
  ++ story 3200 "Reque3p1r9c2" (know [isUe, nbN1] ++ lack [forUpdate] ++ on fillsInitialRest [] [setsCapability "RACS", givesNetworkCapabilityId, givesMakerCapabilityId] ++ ends)

def regRequest3p1Subject : Subject where
  title := "The other elements of the REGISTRATION REQUEST of an initial registration, part 2"
  members := [⟨disasterPlmnInRequest.watch⟩, ⟨s1AndRacsWithheld.watch⟩]
  scenario := regRequest3p1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
