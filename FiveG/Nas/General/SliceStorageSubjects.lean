import FiveG.Nas.General.SliceStorage
import FiveG.Nas.Story

/-! The subjects of how the UE stores NSSAIs and when it replaces or deletes them (24.501 4.6.2.2) -/
namespace FiveG.Nas

def genSliceStorage0Scenario : List Event :=
  story 1000 "Sli0r0c0" (know [isUe, holdsConfigured] ++ on ueKeepsSlicing [configuredNonVolatile] ++ ends)
  ++ story 1100 "Sli0r0c1" (know [isUe, holdsNssrg] ++ on ueKeepsSlicing [nssrgNonVolatile] ++ ends)
  ++ story 1200 "Sli0r0c2" (know [isUe, holdsNsag] ++ on ueKeepsSlicing [nsagInMe] ++ ends)
  ++ story 1300 "Sli0r0c3" (know [isUe, holdsTimeValidity] ++ on ueKeepsSlicing [timeValidityNonVolatile] ++ ends)
  ++ story 1400 "Sli0r0c4" (know [isUe, holdsLocationValidity] ++ on ueKeepsSlicing [locationValidityNonVolatile] ++ ends)
  ++ story 1500 "Sli0r0c5" (know [isUe, holdsOnDemand] ++ on ueKeepsSlicing [onDemandNonVolatile] ++ ends)
  ++ story 1600 "Sli0r1c0" (know [isUe, holdsAllowed] ++ on ueKeepsSlicing [allowedNonVolatile] ++ ends)
  ++ story 1700 "Sli0r1c1" (know [isUe, holdsPartAllowed] ++ on ueKeepsSlicing [partAllowedNonVolatile] ++ ends)
  ++ story 1800 "Sli0r2c0" (know [isUe] ++ on ueKeepsSlicing [] [overfillsList] ++ ends)
  ++ story 1900 "Sli0r2c1" (know [isUe] ++ on ueKeepsSlicing [] [duplicatesNetworkInList] ++ ends)
  ++ story 2000 "Sli0r3c0" (know [isUe] ++ on ueKeepsSlicing [associatesLists] ++ ends)
  ++ story 2100 "Sli0r4c0" (know [isUe] ++ on ueKeepsSlicing [mappedAvailableWhenKnown] ++ ends)
  ++ story 2200 "Sli0r5c0" (know [isUe] ++ on ueKeepsSlicing [stores32Nsag] ++ ends)
  ++ story 2300 "Sli0r6c0" (know [isUe] ++ on ueGetsConfigured [replacesConfigured] ++ ends)
  ++ story 2400 "Sli0r6c1" (know [isUe, t3526OfDeletedRuns] ++ on ueGetsConfigured [stopsT3526OfDeleted] ++ ends)
  ++ story 2500 "Sli0r6c2" (know [isUe, bareRegistrationCommandNoAllowed] ++ on ueGetsConfigured [deletesAllowedForConfigured] ++ ends)
  ++ story 2600 "Sli0r7c0" (know [isNetwork, givingConfigured] ++ lack [inImsiHome] ++ on nwSignalsSlices [givesMappedSlices] ++ ends)

def genSliceStorage0Subject : Subject where
  title := "How the UE stores NSSAIs and when it replaces or deletes them, part 1"
  members := [⟨keepsSlicingNonVolatile.watch⟩, ⟨keepsAllowedNonVolatile.watch⟩, ⟨listSizes.watch⟩, ⟨associatesStoredLists.watch⟩, ⟨mappedAvailability.watch⟩, ⟨nsagCapacity.watch⟩, ⟨takesNewConfigured.watch⟩, ⟨mayMapNewConfigured.watch⟩]
  scenario := genSliceStorage0Scenario
  together := Or.inr (by decide +kernel)

def genSliceStorage1Scenario : List Event :=
  story 1000 "Sli1r0c0" (know [isUe, configuredForThatPlmn, sliceNotConfigured] ++ lack [configuredFull] ++ on ueGetsEpsSlice [addsEpsSlice] ++ ends)
  ++ story 1100 "Sli1r1c0" (know [isUe, configuredFull] ++ on ueGetsEpsSlice [] [addsEpsSlice] ++ ends)
  ++ story 1200 "Sli1r2c0" (know [isUe] ++ on ueRegistersInOtherPlmn [keepsOtherConfigured] ++ ends)
  ++ story 1300 "Sli1r3c0" (know [isUe, nsagCame, over3gppSlices] ++ on ueGetsNsag [replacesNsag] ++ ends)
  ++ story 1400 "Sli1r3c1" (know [isUe, configuredWithoutNsag, over3gppSlices] ++ on ueGetsNsag [deletesNsag] ++ ends)
  ++ story 1500 "Sli1r3c2" (know [isUe] ++ on ueGetsNsag [dropsNsagOutsideConfigured] ++ ends)
  ++ story 1600 "Sli1r4c0" (know [isUe, nsagCame] ++ lack [over3gppSlices] ++ on ueGetsNsag [] [replacesNsag] ++ ends)
  ++ story 1700 "Sli1r4c1" (know [isUe, configuredWithoutNsag] ++ lack [over3gppSlices] ++ on ueGetsNsag [] [deletesNsag] ++ ends)
  ++ story 1800 "Sli1r5c0" (know [isUe] ++ on ueOffOrDeregistered [dropsNsag] ++ ends)
  ++ story 1900 "Sli1r6c0" (know [isUe, allowedSameAccess] ++ on ueGetsAllowedLists [endsStoredAllowed] ++ ends)
  ++ story 2000 "Sli1r6c1" (know [isUe, bareRegistrationCommand] ++ on ueGetsAllowedLists [endsStoredAllowed] ++ ends)
  ++ story 2100 "Sli1r6c2" (know [isUe, nssaaAcceptNoAllowed] ++ on ueGetsAllowedLists [endsStoredAllowed] ++ ends)
  ++ story 2200 "Sli1r6c3" (know [isUe, partAllowedVia3gpp] ++ on ueGetsAllowedLists [endsStoredAllowed] ++ ends)
  ++ story 2300 "Sli1r6c4" (know [isUe, partAllowedEmpty] ++ on ueGetsAllowedLists [deletesPartAllowed] ++ ends)
  ++ story 2400 "Sli1r6c5" (know [isUe, bareRegistrationCommand] ++ on ueGetsAllowedLists [deletesPartAllowed] ++ ends)
  ++ story 2500 "Sli1r6c6" (know [isUe, nssaaAcceptNoPartial] ++ on ueGetsAllowedLists [deletesPartAllowed] ++ ends)
  ++ story 2600 "Sli1r7c0" (know [isUe, newAllowed] ++ on ueGetsAllowedLists [replacesList] ++ ends)
  ++ story 2700 "Sli1r7c1" (know [isUe, newAllowed] ++ lack [mappedRejectedLeft] ++ on ueGetsAllowedLists [unrejectsNewList] ++ ends)
  ++ story 2800 "Sli1r7c2" (know [isUe, newAllowed] ++ lack [snpnMode, mappedOfNewList] ++ on ueGetsAllowedLists [unrejectsNssaaBySlice] ++ ends)
  ++ story 2900 "Sli1r7c3" (know [isUe, newAllowed, mappedOfNewList] ++ lack [snpnMode] ++ on ueGetsAllowedLists [unrejectsNssaaByMapped] ++ ends)
  ++ story 3000 "Sli1r7c4" (know [isUe, newAllowed, snpnMode] ++ lack [inNonSubscribedSnpn] ++ on ueGetsAllowedLists [unrejectsNssaaBySlice] ++ ends)
  ++ story 3100 "Sli1r7c5" (know [isUe, newAllowed, snpnMode, inNonSubscribedSnpn] ++ on ueGetsAllowedLists [unrejectsNssaaByMapped] ++ ends)
  ++ story 3200 "Sli1r7c6" (know [isUe, newPartAllowed] ++ on ueGetsAllowedLists [replacesList] ++ ends)
  ++ story 3300 "Sli1r7c7" (know [isUe, newPartAllowed] ++ lack [mappedRejectedLeft] ++ on ueGetsAllowedLists [unrejectsNewList] ++ ends)
  ++ story 3400 "Sli1r7c8" (know [isUe, newPartAllowed] ++ lack [snpnMode, mappedOfNewList] ++ on ueGetsAllowedLists [unrejectsNssaaBySlice] ++ ends)
  ++ story 3500 "Sli1r7c9" (know [isUe, newPartAllowed, mappedOfNewList] ++ lack [snpnMode] ++ on ueGetsAllowedLists [unrejectsNssaaByMapped] ++ ends)
  ++ story 3600 "Sli1r7c10" (know [isUe, newPartAllowed, snpnMode] ++ lack [inNonSubscribedSnpn] ++ on ueGetsAllowedLists [unrejectsNssaaBySlice] ++ ends)
  ++ story 3700 "Sli1r7c11" (know [isUe, newPartAllowed, snpnMode, inNonSubscribedSnpn] ++ on ueGetsAllowedLists [unrejectsNssaaByMapped] ++ ends)

def genSliceStorage1Subject : Subject where
  title := "How the UE stores NSSAIs and when it replaces or deletes them, part 2"
  members := [⟨mayAddEpsSlice.watch⟩, ⟨noEpsSliceWhenFull.watch⟩, ⟨mayKeepOtherConfigured.watch⟩, ⟨updatesNsag.watch⟩, ⟨keepsNsagOverNon3gpp.watch⟩, ⟨mayDropNsag.watch⟩, ⟨endsStoredLists.watch⟩, ⟨takesNewAllowedLists.watch⟩]
  scenario := genSliceStorage1Scenario
  together := Or.inr (by decide +kernel)

def genSliceStorage2Scenario : List Event :=
  story 1000 "Sli2r0c0" (know [isUe, newAllowed, mappedRejectedLeft] ++ on ueGetsAllowedLists [] [unrejectsNewList] ++ ends)
  ++ story 1100 "Sli2r0c1" (know [isUe, newPartAllowed, mappedRejectedLeft] ++ on ueGetsAllowedLists [] [unrejectsNewList] ++ ends)
  ++ story 1200 "Sli2r1c0" (know [isUe, alternativeWithMapping] ++ on ueGetsAllowedLists [replacesList] ++ ends)
  ++ story 1300 "Sli2r1c1" (know [isUe, alternativeWithoutMapping] ++ on ueGetsAllowedLists [deletesAlternative] ++ ends)
  ++ story 1400 "Sli2r2c0" (know [isUe, sliceInAlternative] ++ on ueDropsAllowedSlice [deletesAlternativeEntry] ++ ends)
  ++ story 1500 "Sli2r3c0" (know [isUe] ++ on ueGetsRejected [storesRejectedByCause] ++ ends)
  ++ story 1600 "Sli2r3c1" (know [isUe, rejectedMappedAbsent] ++ lack [snpnMode] ++ on ueGetsRejected [dropsRejectedFromAllowed] ++ ends)
  ++ story 1700 "Sli2r3c2" (know [isUe, rejectedMappedAbsent, snpnMode] ++ lack [inNonSubscribedSnpn] ++ on ueGetsRejected [dropsRejectedFromAllowed] ++ ends)
  ++ story 1800 "Sli2r3c3" (know [isUe, inExtendedOrPartialIe, allMappedRejected] ++ lack [rejectedMappedAbsent] ++ on ueGetsRejected [dropsRejectedFromAllowedByMapped] ++ ends)
  ++ story 1900 "Sli2r3c4" (know [isUe, inExtendedIe, allMappedRejected] ++ lack [rejectedMappedAbsent] ++ on ueGetsRejected [dropsFromPendingByMapped] ++ ends)
  ++ story 2000 "Sli2r4c0" (know [isUe, bareRegistrationCommand] ++ on ueGetsAllowedLists [deletesAllRejected] ++ ends)
  ++ story 2100 "Sli2r5c0" (know [isUe, failedNot62] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesRejectedPlmnAndNssaa] ++ ends)
  ++ story 2200 "Sli2r5c1" (know [isUe, registeredNewNetwork] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesRejectedPlmnAndNssaa] ++ ends)
  ++ story 2300 "Sli2r5c2" (know [isUe, failedInNewNetwork] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesRejectedPlmnAndNssaa] ++ ends)
  ++ story 2400 "Sli2r5c3" (know [isUe, tauAfterN1ToS1] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesRejectedPlmnAndNssaa] ++ ends)
  ++ story 2500 "Sli2r5c4" (know [isUe, deregisteredOnAccess] ++ on ueSliceScopeEnds [deletesRejectedRaAndPartial] ++ ends)
  ++ story 2600 "Sli2r5c5" (know [isUe, registeredNewArea] ++ on ueSliceScopeEnds [deletesRejectedRaAndPartial] ++ ends)
  ++ story 2700 "Sli2r5c6" (know [isUe, failedInNewArea] ++ on ueSliceScopeEnds [deletesRejectedRaAndPartial] ++ ends)
  ++ story 2800 "Sli2r5c7" (know [isUe, tauAfterN1ToS1] ++ on ueSliceScopeEnds [deletesRejectedRaAndPartial] ++ ends)
  ++ story 2900 "Sli2r5c8" (know [isUe, partRejectedEmpty] ++ on ueSliceScopeEnds [deletesRejectedRaAndPartial] ++ ends)
  ++ story 3000 "Sli2r5c9" (know [isUe, leftCurrentNetwork] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesPending] ++ ends)
  ++ story 3100 "Sli2r5c10" (know [isUe, registeredNewNonEquivalent] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesPending] ++ ends)
  ++ story 3200 "Sli2r5c11" (know [isUe, failedInNewNetwork] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesPending] ++ ends)
  ++ story 3300 "Sli2r5c12" (know [isUe, startedS1Single] ++ lack [stillRegisteredWithProvider] ++ on ueSliceScopeEnds [deletesPending] ++ ends)
  ++ story 3400 "Sli2r6c0" (know [isUe] ++ on ueGetsEpsBearerSlice [unrejectsEpsSlice] ++ ends)
  ++ story 3500 "Sli2r7c0" (know [isUe] ++ on ueGetsEpsBearerSlice [unrejectsEpsSliceFromMax] ++ ends)

def genSliceStorage2Subject : Subject where
  title := "How the UE stores NSSAIs and when it replaces or deletes them, part 3"
  members := [⟨keepsRejectedMappedLeft.watch⟩, ⟨takesNewAlternative.watch⟩, ⟨dropsAlternativeEntry.watch⟩, ⟨takesRejected.watch⟩, ⟨bareCommandDeletesRejected.watch⟩, ⟨endsRejectedAndPending.watch⟩, ⟨unrejectsEpsBearerSlice.watch⟩, ⟨mayUnrejectEpsBearerSlice.watch⟩]
  scenario := genSliceStorage2Scenario
  together := Or.inr (by decide +kernel)

def genSliceStorage3Scenario : List Event :=
  story 1000 "Sli3r0c0" (know [isUe, acceptHasPending] ++ on ueGetsPendingAnswer [replacesPending] ++ ends)
  ++ story 1100 "Sli3r0c1" (know [isUe] ++ lack [acceptHasPending, acceptSaysNssaa] ++ on ueGetsPendingAnswer [deletesStoredPending] ++ ends)
  ++ story 1200 "Sli3r1c0" (know [isUe] ++ on ueGetsSubscriptionChange [deletesOtherNetworksSlicing] ++ ends)
  ++ story 1300 "Sli3r2c0" (know [isUe] ++ on ueGetsSubscriptionChange [] [deletesDefaultConfigured] ++ ends)
  ++ story 1400 "Sli3r3c0" (know [isUe] ++ lack [snpnMode] ++ on ueGetsDefaultConfigured [replacesDefault] ++ ends)
  ++ story 1500 "Sli3r3c1" (know [isUe, snpnMode] ++ on ueGetsDefaultConfigured [replacesDefaultOfEntry] ++ ends)
  ++ story 1600 "Sli3r4c0" (know [isUe] ++ on ueGetsOnDemand [replacesOnDemand] ++ ends)
  ++ story 1700 "Sli3r5c0" (know [isUe, t3584Or3585Runs] ++ on ueLosesListedSlice [stopsSliceBackOff] ++ ends)

def genSliceStorage3Subject : Subject where
  title := "How the UE stores NSSAIs and when it replaces or deletes them, part 4"
  members := [⟨takesPending.watch⟩, ⟨takesSubscriptionChange.watch⟩, ⟨keepsDefaultOnSubscriptionChange.watch⟩, ⟨takesDefaultConfigured.watch⟩, ⟨takesOnDemand.watch⟩, ⟨stopsBackOffOfRemovedSlice.watch⟩]
  scenario := genSliceStorage3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
