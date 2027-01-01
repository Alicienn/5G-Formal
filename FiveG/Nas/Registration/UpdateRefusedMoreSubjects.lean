import FiveG.Nas.Registration.UpdateRefusedMore
import FiveG.Nas.Story

/-! The subjects of: What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def updateRefusedMore0Scenario : List Event :=
  story 1000 "updateRefusedMore0r0c0" (know [isUe, forUpdate, over .gpp, someCagAuthorized] ++ lack [cagCell] ++ on (registrationRejected [76]) [enters registeredLimited, performs cellSearchCag] ++ ends)
  ++ story 1100 "updateRefusedMore0r0c1" (know [isUe, forUpdate, over .gpp] ++ lack [cagCell, someCagAuthorized] ++ on (registrationRejected [76]) [enters registeredPlmnSearch, performs plmnSelectionCag] ++ ends)
  ++ story 1200 "updateRefusedMore0r0c2" (know [isUe, forUpdate, over .gpp, cagCell, hasUpdatedCagEntry] ++ lack [carries 0x75, carries 0x71, onlyViaCag] ++ on (registrationRejected [76]) [enters registeredLimited, performs cellSearchCag] ++ ends)
  ++ story 1300 "updateRefusedMore0r0c3" (know [isUe, forUpdate, over .gpp, cagCell, hasUpdatedCagEntry, someCagAuthorized] ++ lack [carries 0x75, carries 0x71] ++ on (registrationRejected [76]) [enters registeredLimited, performs cellSearchCag] ++ ends)
  ++ story 1400 "updateRefusedMore0r0c4" (know [isUe, forUpdate, over .gpp, cagCell] ++ lack [carries 0x75, carries 0x71, hasUpdatedCagEntry] ++ on (registrationRejected [76]) [enters registeredLimited, performs cellSearchCag] ++ ends)
  ++ story 1500 "updateRefusedMore0r0c5" (know [isUe, forUpdate, over .gpp, cagCell, hasUpdatedCagEntry, onlyViaCag] ++ lack [carries 0x75, carries 0x71, someCagAuthorized] ++ on (registrationRejected [76]) [enters registeredPlmnSearch, performs plmnSelectionCag] ++ ends)
  ++ story 1600 "updateRefusedMore0r1c0" (know [isUe, forUpdate, inHomePlmn] ++ on updateGivesCagList [updatesCag wholeList] ++ ends)
  ++ story 1700 "updateRefusedMore0r1c1" (know [isUe, forUpdate, cagListHasServingEntry] ++ lack [inHomePlmn] ++ on updateGivesCagList [updatesCag servingEntry] ++ ends)
  ++ story 1800 "updateRefusedMore0r1c2" (know [isUe, forUpdate] ++ lack [inHomePlmn, cagListHasServingEntry] ++ on updateGivesCagList [updatesCag servingEntryRemoved] ++ ends)
  ++ story 1900 "updateRefusedMore0r2c0" (know [isUe, forUpdate, hasAllowedNssai, someSliceNotRejected] ++ on (registrationRejected [62]) [performs staysInCell, performs cellReselection, performs updatesWithOtherSlices] ++ ends)
  ++ story 2000 "updateRefusedMore0r2c1" (know [isUe, forUpdate, hasConfiguredNssai, someSliceNotRejected] ++ on (registrationRejected [62]) [performs staysInCell, performs cellReselection, performs updatesWithOtherSlices] ++ ends)
  ++ story 2100 "updateRefusedMore0r2c2" (know [isUe, forUpdate, someDefaultNotRejected] ++ lack [hasAllowedNssai, hasConfiguredNssai] ++ on (registrationRejected [62]) [performs staysInCell, performs cellReselection, performs updatesWithDefaultSlices] ++ ends)
  ++ story 2200 "updateRefusedMore0r3c0" (know [isUe, forUpdate, integrityProtected, someRejectedInArea, rejectFromRaTai] ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode] ++ on (registrationRejected [62]) [storesAreaTaisRoaming, memorizesTaisForSlice, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2300 "updateRefusedMore0r3c1" (know [isUe, forUpdate, integrityProtected, someRejectedInArea] ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode, rejectFromRaTai] ++ on (registrationRejected [62]) [stores currentTaiRoaming, memorizesTaisForSlice, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2400 "updateRefusedMore0r3c2" (know [isUe, forUpdate, integrityProtected, someRejectedInArea, rejectFromRaTai, snpnMode] ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected] ++ on (registrationRejected [62]) [storesAreaTaisRoamingSnpn, memorizesTaisForSliceSnpn, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2500 "updateRefusedMore0r3c3" (know [isUe, forUpdate, integrityProtected, someRejectedInArea, snpnMode] ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, rejectFromRaTai] ++ on (registrationRejected [62]) [stores currentTaiRoamingSnpn, memorizesTaisForSliceSnpn, enters registeredLimited, performs cellSearch] ++ ends)

def updateRefusedMore0Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5), part 1"
  members := [⟨cagStateInUpdate.watch⟩, ⟨replacesCagListInUpdate.watch⟩, ⟨mayUpdateWithFreeSlices.watch⟩, ⟨noDefaultSlicesInAreaUpdate.watch⟩]
  scenario := updateRefusedMore0Scenario
  together := Or.inr (by decide +kernel)

def updateRefusedMore1Scenario : List Event :=
  story 1000 "updateRefusedMore1r0c0" (know [isUe, forUpdate, rejectedWhy 0] ++ on registrationRejectsSlice [storesRejected forPlmn] ++ ends)
  ++ story 1100 "updateRefusedMore1r0c1" (know [isUe, forUpdate, rejectedWhy 1] ++ on registrationRejectsSlice [storesRejected forArea] ++ ends)
  ++ story 1200 "updateRefusedMore1r0c2" (know [isUe, forUpdate, rejectedWhy 2] ++ on registrationRejectsSlice [storesRejected forNssaa] ++ ends)
  ++ story 1300 "updateRefusedMore1r0c3" (know [isUe, forUpdate, rejectedWhy 3] ++ lack [backOffZero] ++ on registrationRejectsSlice [storesRejected forMaximum] ++ ends)
  ++ story 1400 "updateRefusedMore1r1c0" (know [isUe, forUpdate, rejectedWhy 3, runs t3526] ++ on registrationRejectsSlice [stops t3526] ++ ends)
  ++ story 1500 "updateRefusedMore1r1c1" (know [isUe, forUpdate, rejectedWhy 3, backOffGiven] ++ lack [backOffZero, backOffDeactivated] ++ on registrationRejectsSlice [storesRejected forMaximum, startsAsReceived t3526] ++ ends)
  ++ story 1600 "updateRefusedMore1r1c2" (know [isUe, forUpdate, rejectedWhy 3] ++ lack [backOffGiven] ++ on registrationRejectsSlice [startsOwnValue t3526] ++ ends)
  ++ story 1700 "updateRefusedMore1r2c0" (know [isUe, forUpdate, rejectedWhy 3, backOffGiven, backOffZero] ++ on registrationRejectsSlice [] [storesRejected forMaximum, startsAsReceived t3526, startsOwnValue t3526] ++ ends)
  ++ story 1800 "updateRefusedMore1r2c1" (know [isUe, forUpdate, rejectedWhy 3, backOffGiven, backOffDeactivated] ++ on registrationRejectsSlice [] [startsAsReceived t3526, startsOwnValue t3526] ++ ends)
  ++ story 1900 "updateRefusedMore1r3c0" (know [isUe, forUpdate] ++ on updateT3526Expires [removesRejected forMaximum] ++ ends)

def updateRefusedMore1Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5), part 2"
  members := [⟨storesSliceRejectedInUpdate.watch⟩, ⟨timesSliceRejectedInUpdate.watch⟩, ⟨noTimerForSliceInUpdate.watch⟩, ⟨unrejectsSliceAfterUpdate.watch⟩]
  scenario := updateRefusedMore1Scenario
  together := Or.inr (by decide +kernel)

def updateRefusedMore2Scenario : List Event :=
  story 1000 "updateRefusedMore2r0c0" (know [isUe, forUpdate, rejectedWhy 0, inRejectingNetwork] ++ lack [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince] ++ on sliceRejectedAtUpdate [] [attemptsRejectedSlice] ++ ends)
  ++ story 1100 "updateRefusedMore2r0c1" (know [isUe, forUpdate, rejectedWhy 1, inRejectingArea, onRejectingAccess] ++ lack [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince] ++ on sliceRejectedAtUpdate [] [attemptsRejectedSlice] ++ ends)
  ++ story 1200 "updateRefusedMore2r0c2" (know [isUe, forUpdate, rejectedWhy 2, inRejectingNetwork] ++ lack [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince] ++ on sliceRejectedAtUpdate [] [attemptsRejectedSlice] ++ ends)
  ++ story 1300 "updateRefusedMore2r0c3" (know [isUe, forUpdate, rejectedWhy 3, inRejectingNetwork, onRejectingAccess] ++ lack [backOffZero, offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince] ++ on sliceRejectedAtUpdate [] [attemptsRejectedSlice] ++ ends)
  ++ story 1400 "updateRefusedMore2r1c0" (know [isUe, forUpdate, satelliteAccess, listedForRoaming, ofOwnPlmns] ++ lack [carries 0x63, alreadyForRoaming] ++ on rejectForbidsTai [stores taiForRoaming] ++ ends)
  ++ story 1500 "updateRefusedMore2r1c1" (know [isUe, forUpdate, satelliteAccess, listedForRegional, ofOwnPlmns] ++ lack [alreadyForRegional] ++ on rejectForbidsTai [stores taiForRegional] ++ ends)
  ++ story 1600 "updateRefusedMore2r1c2" (know [isUe, forUpdate, satelliteAccess, listedForRoaming] ++ lack [carries 0x63, ofOwnPlmns] ++ on rejectForbidsTai [ignores theTai] [stores taiForRoaming] ++ ends)
  ++ story 1700 "updateRefusedMore2r1c3" (know [isUe, forUpdate, satelliteAccess, listedForRegional] ++ lack [ofOwnPlmns] ++ on rejectForbidsTai [ignores theTai] [stores taiForRegional] ++ ends)
  ++ story 1800 "updateRefusedMore2r2c0" (know [isUe, forUpdate, satelliteAccess, listedForRoaming] ++ lack [ofOwnPlmns] ++ on rejectForbidsTai [] [stores taiForRoaming] ++ ends)
  ++ story 1900 "updateRefusedMore2r2c1" (know [isUe, forUpdate, satelliteAccess, listedForRegional] ++ lack [ofOwnPlmns] ++ on rejectForbidsTai [ignores theTai] [stores taiForRegional] ++ ends)
  ++ story 2000 "updateRefusedMore2r3c0" (know [isUe, forUpdate, singleRegistration] ++ on toS1AfterRefusedFallback [disablesN1 .gpp] ++ ends)

def updateRefusedMore2Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5), part 3"
  members := [⟨avoidsSliceRejectedInUpdate.watch⟩, ⟨takesTaisOfUpdateReject.watch⟩, ⟨leavesForeignTaisOfReject.watch⟩, ⟨disablesN1AfterFallback.watch⟩]
  scenario := updateRefusedMore2Scenario
  together := Or.inr (by decide +kernel)

def updateRefusedMore3Scenario : List Event :=
  story 1000 "updateRefusedMore3r0c0" (know [isUe, forUpdate, sharedNetwork, usesT3245] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [11]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1100 "updateRefusedMore3r0c1" (know [isUe, forUpdate, sharedNetwork, usesT3245] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [36]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1200 "updateRefusedMore3r0c2" (know [isUe, forUpdate, sharedNetwork, usesT3245] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [73]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1300 "updateRefusedMore3r0c3" (know [isUe, forUpdate, sharedNetwork, usesT3245, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [36]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1400 "updateRefusedMore3r0c4" (know [isUe, forUpdate, sharedNetwork, usesT3245, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [74]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1500 "updateRefusedMore3r0c5" (know [isUe, forUpdate, sharedNetwork, usesT3245, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [75]) [starts t3245, performs t3245Handling] ++ ends)
  ++ story 1600 "updateRefusedMore3r1c0" (know [isUe, forUpdate] ++ on afterUasReject [triesWithoutUas] ++ ends)
  ++ story 1700 "updateRefusedMore3r2c0" (know [isNetwork, forUpdate, disasterEndedHere] ++ on refusesInitial [givesReturnRangeInReject] ++ ends)

def updateRefusedMore3Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5), part 4"
  members := [⟨startsT3245InSharedNetwork.watch⟩, ⟨mayUpdateWithoutUas.watch⟩, ⟨mayGiveReturnRangeInReject.watch⟩]
  scenario := updateRefusedMore3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
