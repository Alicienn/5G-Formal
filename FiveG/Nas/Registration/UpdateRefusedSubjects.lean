import FiveG.Nas.Registration.UpdateRefused
import FiveG.Nas.Story

/-! The subjects of: What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def updRefused0Scenario : List Event :=
  story 1000 "updRe0r0c0" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [3]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi] ++ ends)
  ++ story 1100 "updRe0r0c1" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [6]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi] ++ ends)
  ++ story 1200 "updRe0r0c2" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [7]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi] ++ ends)
  ++ story 1300 "updRe0r0c3" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [9]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi] ++ ends)
  ++ story 1400 "updRe0r0c4" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [10]) [asTauReject emmState] ++ ends)
  ++ story 1500 "updRe0r0c5" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [11]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject tauCounter] ++ ends)
  ++ story 1600 "updRe0r0c6" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [12]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject tauCounter] ++ ends)
  ++ story 1700 "updRe0r0c7" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [13]) [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter, enters registeredPlmnSearch] ++ ends)
  ++ story 1800 "updRe0r0c8" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [15]) [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter] ++ ends)
  ++ story 1900 "updRe0r0c9" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [22]) [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter] ++ ends)
  ++ story 2000 "updRe0r0c10" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [31]) [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter] ++ ends)
  ++ story 2100 "updRe0r0c11" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ lack [snpnMode] ++ on (registrationRejected [36]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, asTauReject attachCounter] ++ ends)
  ++ story 2200 "updRe0r0c12" (know [isUe, forUpdate, over .gpp, singleRegistration] ++ on (registrationRejected [78]) [asTauReject emmState, asTauReject epsStatus, asTauReject tauCounter] ++ ends)
  ++ story 2300 "updRe0r0c13" (know [isUe, forUpdate, over .gpp, singleRegistration, inEmmRegistered] ++ on (registrationRejected [3]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, entersEmm emmDeregistered] ++ ends)
  ++ story 2400 "updRe0r0c14" (know [isUe, forUpdate, over .gpp, singleRegistration, inEmmRegistered] ++ on (registrationRejected [6]) [asTauReject emmState, asTauReject epsStatus, asTauReject guti4g, asTauReject epsLastTai, asTauReject epsTaiList, asTauReject eKsi, entersEmm emmDeregistered] ++ ends)
  ++ story 2500 "updRe0r1c0" (know [isUe, forUpdate, singleRegistration, requestFor .gpp] ++ on (registrationRejected [27]) [setsEpsStatus epsRoamingNotAllowed, resets tauCounter, entersEmm emmRegistered] ++ ends)
  ++ story 2600 "updRe0r1c1" (know [isUe, forUpdate, singleRegistration, over .gpp] ++ on (registrationRejected [76]) [setsEpsStatus epsRoamingNotAllowed, resets tauCounter, entersEmm emmRegistered] ++ ends)
  ++ story 2700 "updRe0r1c2" (know [isUe, forUpdate, singleRegistration, over .gpp] ++ on (registrationRejected [62]) [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered] ++ ends)
  ++ story 2800 "updRe0r1c3" (know [isUe, forUpdate, singleRegistration, over .gpp] ++ on (registrationRejected [79]) [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered] ++ ends)
  ++ story 2900 "updRe0r1c4" (know [isUe, forUpdate, singleRegistration, over .gpp] ++ on (registrationRejected [80]) [setsEpsStatus epsNotUpdated, resets tauCounter, entersEmm emmRegistered] ++ ends)
  ++ story 3000 "updRe0r2c0" (know [isUe, forUpdate, over .gpp] ++ on (registrationRejected [13]) [enters registeredPlmnSearch] ++ ends)
  ++ story 3100 "updRe0r2c1" (know [isUe, forUpdate, over .non] ++ on (registrationRejected [13]) [enters registeredLimited] ++ ends)
  ++ story 3200 "updRe0r2c2" (know [isUe, forUpdate] ++ lack [snpnMode, carries 0x1d, registeredInS1Mode] ++ on (registrationRejected [13]) [removesTaiFromList] ++ ends)
  ++ story 3300 "updRe0r2c3" (know [isUe, forUpdate, singleRegistration] ++ lack [snpnMode, carries 0x1d] ++ on (registrationRejected [13]) [removesTaiFromList] ++ ends)

def updRefused0Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 1"
  members := [⟨emmAsTauReject.watch⟩, ⟨epsAfterUpdateReject.watch⟩, ⟨roamingRefusedInUpdate.watch⟩]
  scenario := updRefused0Scenario
  together := Or.inr (by decide +kernel)

def updRefused1Scenario : List Event :=
  story 1000 "updRe1r0c0" (know [isUe, forUpdate] ++ on (registrationRejected [15]) [enters registeredLimited] ++ ends)
  ++ story 1100 "updRe1r0c1" (know [isUe, forUpdate] ++ lack [snpnMode, carries 0x1d, integrityProtected] ++ on (registrationRejected [15]) [enters registeredLimited, stores currentTaiRoaming, removesTaiFromList] ++ ends)
  ++ story 1200 "updRe1r0c2" (know [isUe, forUpdate] ++ lack [snpnMode, carries 0x1d, satelliteBarredCause, carries 0x63] ++ on (registrationRejected [15]) [enters registeredLimited, stores currentTaiRoaming, removesTaiFromList] ++ ends)
  ++ story 1300 "updRe1r0c3" (know [isUe, forUpdate, snpnMode] ++ on (registrationRejected [15]) [enters registeredLimited, removesTaiFromList] ++ ends)
  ++ story 1400 "updRe1r0c4" (know [isUe, forUpdate, updatesForEmergencyFallback] ++ on (registrationRejected [15]) [enters registeredLimited, selectsEutraForFallback] ++ ends)
  ++ story 1500 "updRe1r0c5" (know [isUe, forUpdate] ++ lack [updatesForEmergencyFallback] ++ on (registrationRejected [15]) [enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 1600 "updRe1r1c0" (know [isUe, forUpdate] ++ on (registrationRejected [22]) [aborts registrationProcedure, performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1700 "updRe1r1c1" (know [isUe, forUpdate] ++ lack [updatesForEmergencySession] ++ on (registrationRejected [22]) [aborts registrationProcedure, performs staysInCell, performs cellReselection, setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingUpdate] ++ ends)
  ++ story 1800 "updRe1r1c2" (know [isUe, forUpdate, forMmtelOrIms] ++ on (registrationRejected [22]) [aborts registrationProcedure, performs staysInCell, performs cellReselection, notifiesCongestion] ++ ends)
  ++ story 1900 "updRe1r2c0" (know [isUe, forUpdate] ++ on (registrationRejected [27]) [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, enters registeredLimited] ++ ends)
  ++ story 2000 "updRe1r3c0" (know [isUe, forUpdate] ++ on (registrationRejected [31]) [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, enters registeredLimited, disablesN1 .gpp] ++ ends)
  ++ story 2100 "updRe1r3c1" (know [isUe, forUpdate, eutraWasDisabled] ++ on (registrationRejected [31]) [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, enters registeredLimited, disablesN1 .gpp, enablesEutra] ++ ends)
  ++ story 2200 "updRe1r4c0" (know [isUe, forUpdate] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate] ++ ends)

def updRefused1Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 2"
  members := [⟨noCellInUpdate.watch⟩, ⟨congestionInUpdate.watch⟩, ⟨noN1InUpdate.watch⟩, ⟨redirectInUpdate.watch⟩, ⟨noSlicesInUpdate.watch⟩]
  scenario := updRefused1Scenario
  together := Or.inr (by decide +kernel)

def updRefused1bScenario : List Event :=
  story 2300 "updRe1r5c0" (know [isUe, forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, rejectFromRaTai] ++ lack [someSliceNotRejected, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, storesAreaTaisRoaming, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2400 "updRe1r5c1" (know [isUe, forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, rejectFromRaTai, snpnMode] ++ lack [someSliceNotRejected] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, storesAreaTaisRoamingSnpn, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2500 "updRe1r5c2" (know [isUe, forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea] ++ lack [someSliceNotRejected, rejectFromRaTai, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, stores currentTaiRoaming, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2600 "updRe1r5c3" (know [isUe, forUpdate, integrityProtected, hasAllowedNssai, someRejectedInArea, snpnMode] ++ lack [someSliceNotRejected, rejectFromRaTai] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, stores currentTaiRoamingSnpn, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2700 "updRe1r5c4" (know [isUe, forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, rejectFromRaTai] ++ lack [someSliceNotRejected, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, storesAreaTaisRoaming, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2800 "updRe1r5c5" (know [isUe, forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, rejectFromRaTai, snpnMode] ++ lack [someSliceNotRejected] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, storesAreaTaisRoamingSnpn, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 2900 "updRe1r5c6" (know [isUe, forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea] ++ lack [someSliceNotRejected, rejectFromRaTai, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, stores currentTaiRoaming, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 3000 "updRe1r5c7" (know [isUe, forUpdate, integrityProtected, hasConfiguredNssai, someRejectedInArea, snpnMode] ++ lack [someSliceNotRejected, rejectFromRaTai] ++ on (registrationRejected [62]) [aborts registrationProcedure, enters attemptingUpdate, stores currentTaiRoamingSnpn, enters registeredLimited, performs cellSearch] ++ ends)
  ++ story 3100 "updRe1r6c0" (know [isUe, forUpdate] ++ on (registrationRejected [79]) [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingUpdate] ++ ends)
  ++ story 3200 "updRe1r6c1" (know [isUe, forUpdate] ++ on (registrationRejected [80]) [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters registeredPlmnSearch, performs plmnSelection] ++ ends)
  ++ story 3300 "updRe1r6c2" (know [isUe, forUpdate, integrityProtected, countsForDisaster] ++ on (registrationRejected [80]) [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters registeredPlmnSearch, performs plmnSelection, maximizesDisasterCounter] ++ ends)
  ++ story 3400 "updRe1r6c3" (know [isUe, forUpdate, disasterTaiRemoved] ++ on (registrationRejected [80]) [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, enters registeredPlmnSearch, performs plmnSelection, putsTaiBack] ++ ends)

def updRefused1bSubject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 2, second half"
  members := [⟨noSlicesInAreaUpdate.watch⟩, ⟨servicesRefusedInUpdate.watch⟩]
  scenario := updRefused1bScenario
  together := Or.inr (by decide +kernel)

def updRefused2Scenario : List Event :=
  story 1000 "updRe2r0c0" (know [isUe, forUpdate] ++ on (registrationRejected [9]) [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered] ++ ends)
  ++ story 1100 "updRe2r0c1" (know [isUe, forUpdate, updatesForEmergencyFallback] ++ on (registrationRejected [9]) [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, selectsEutraForFallback] ++ ends)
  ++ story 1200 "updRe2r0c2" (know [isUe, forUpdate] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback] ++ on (registrationRejected [9]) [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, startsInitialAfterReject] ++ ends)
  ++ story 1300 "updRe2r1c0" (know [isUe, forUpdate] ++ on (registrationRejected [10]) [enters normalService, dropsMappedContexts] ++ ends)
  ++ story 1400 "updRe2r1c1" (know [isUe, forUpdate, updatesForEmergencyFallback] ++ on (registrationRejected [10]) [enters normalService, dropsMappedContexts, selectsEutraForFallback] ++ ends)
  ++ story 1500 "updRe2r1c2" (know [isUe, forUpdate] ++ lack [updatesForEmergencySession, updatesForEmergencyFallback] ++ on (registrationRejected [10]) [enters normalService, dropsMappedContexts, startsInitialAfterReject] ++ ends)
  ++ story 1600 "updRe2r2c0" (know [isUe, forUpdate, supportsMint, givenReturnRange] ++ on (registrationRejected [11]) [takesReturnRange] ++ ends)
  ++ story 1700 "updRe2r2c1" (know [isUe, forUpdate, supportsMint, givenReturnRange] ++ on (registrationRejected [13]) [takesReturnRange] ++ ends)
  ++ story 1800 "updRe2r3c0" (know [isUe, forUpdate, sharedNetwork] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [11]) [storesChosenPlmn] ++ ends)
  ++ story 1900 "updRe2r3c1" (know [isUe, forUpdate, sharedNetwork] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [36]) [storesChosenPlmn] ++ ends)
  ++ story 2000 "updRe2r3c2" (know [isUe, forUpdate, sharedNetwork] ++ lack [snpnMode, inConnectedMobility] ++ on (registrationRejected [73]) [storesChosenPlmn] ++ ends)
  ++ story 2100 "updRe2r3c3" (know [isUe, forUpdate, sharedNetwork] ++ lack [inConnectedMobility] ++ on (registrationRejected [12]) [storesConstructedTai] ++ ends)
  ++ story 2200 "updRe2r3c4" (know [isUe, forUpdate, sharedNetwork] ++ lack [inConnectedMobility] ++ on (registrationRejected [13]) [storesConstructedTai] ++ ends)
  ++ story 2300 "updRe2r3c5" (know [isUe, forUpdate, sharedNetwork] ++ lack [inConnectedMobility] ++ on (registrationRejected [15]) [storesConstructedTai] ++ ends)
  ++ story 2400 "updRe2r3c6" (know [isUe, forUpdate, sharedNetwork] ++ lack [inConnectedMobility] ++ on (registrationRejected [62]) [storesConstructedTai] ++ ends)
  ++ story 2500 "updRe2r3c7" (know [isUe, forUpdate, sharedNetwork, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [36]) [storesChosenSnpnForNow] ++ ends)
  ++ story 2600 "updRe2r3c8" (know [isUe, forUpdate, sharedNetwork, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [74]) [storesChosenSnpnForNow] ++ ends)
  ++ story 2700 "updRe2r3c9" (know [isUe, forUpdate, sharedNetwork, snpnMode] ++ lack [inConnectedMobility] ++ on (registrationRejected [75]) [storesChosenSnpnForGood] ++ ends)

def updRefused2Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 3"
  members := [⟨notDerivedInUpdate.watch⟩, ⟨implicitlyGoneInUpdate.watch⟩, ⟨takesReturnRangeOnReject.watch⟩, ⟨sharedNetworkLists.watch⟩]
  scenario := updRefused2Scenario
  together := Or.inr (by decide +kernel)

def updRefused3Scenario : List Event :=
  story 1000 "updRe3r0c0" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [11]) [skipsForbiddenLists] ++ ends)
  ++ story 1100 "updRe3r0c1" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [12]) [skipsForbiddenLists] ++ ends)
  ++ story 1200 "updRe3r0c2" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [13]) [skipsForbiddenLists] ++ ends)
  ++ story 1300 "updRe3r0c3" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [15]) [skipsForbiddenLists] ++ ends)
  ++ story 1400 "updRe3r0c4" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility, iabNode, over .gpp] ++ on (registrationRejected [36]) [skipsForbiddenLists] ++ ends)
  ++ story 1500 "updRe3r0c5" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [62]) [skipsForbiddenLists] ++ ends)
  ++ story 1600 "updRe3r0c6" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility] ++ on (registrationRejected [73]) [skipsForbiddenLists] ++ ends)
  ++ story 1700 "updRe3r0c7" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility, snpnCell] ++ on (registrationRejected [74]) [skipsForbiddenLists] ++ ends)
  ++ story 1800 "updRe3r0c8" (know [isUe, forUpdate, sharedNetwork, inConnectedMobility, snpnCell] ++ on (registrationRejected [75]) [skipsForbiddenLists] ++ ends)
  ++ story 1900 "updRe3r1c0" (know [isUe, forUpdate, updateStillNeeded] ++ on rejectBackOffOver [startsUpdateAgain] ++ ends)

def updRefused3Subject : Subject where
  title := "What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 4"
  members := [⟨mayKeepListsInConnected.watch⟩, ⟨updatesAfterCongestion.watch⟩]
  scenario := updRefused3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
