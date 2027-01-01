import FiveG.Nas.Registration.UpdateVocabulary

/-! What the UE does after the REGISTRATION REJECT of a registration for mobility and periodic registration update, about slices, CAG, forbidden TAIs and T3245 (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def cagStateInUpdateCases : List StepCase :=
  [([forUpdate, over .gpp, someCagAuthorized], [cagCell], [enters registeredLimited, performs cellSearchCag]),
   ([forUpdate, over .gpp], [cagCell, someCagAuthorized], [enters registeredPlmnSearch, performs plmnSelectionCag]),
   ([forUpdate, over .gpp, cagCell, hasUpdatedCagEntry], [carries 0x75, carries 0x71, onlyViaCag], [enters registeredLimited, performs cellSearchCag]),
   ([forUpdate, over .gpp, cagCell, hasUpdatedCagEntry, someCagAuthorized], [carries 0x75, carries 0x71], [enters registeredLimited, performs cellSearchCag]),
   ([forUpdate, over .gpp, cagCell], [carries 0x75, carries 0x71, hasUpdatedCagEntry], [enters registeredLimited, performs cellSearchCag]),
   ([forUpdate, over .gpp, cagCell, hasUpdatedCagEntry, onlyViaCag], [carries 0x75, carries 0x71, someCagAuthorized], [enters registeredPlmnSearch, performs plmnSelectionCag])]

/-- #76: from a non-CAG cell, if the allowed CAG list of the current PLMN authorizes one or more CAG-IDs, the UE enters 5GMM-REGISTERED.LIMITED-SERVICE and searches for a suitable cell; if it authorizes none, the UE enters 5GMM-REGISTERED.PLMN-SEARCH and selects a PLMN. From a CAG cell, without a CAG information list received, it does the first if its updated list has no entry for the current PLMN, does not limit it there to CAG cells, or still authorizes a CAG-ID; the second if it is limited to CAG cells and no CAG-ID is authorized. -/
abbrev cagStateInUpdate : Rule (Step (registrationRejected [76])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase cagStateInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (over .gpp, true), (someCagAuthorized, true), (cagCell, false)], deed := enters registeredLimited, done := true }
  broken := { facts := [(forUpdate, true), (over .gpp, true), (someCagAuthorized, true), (cagCell, false)], deed := enters registeredLimited, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagStateInUpdate.watch : Watch cagStateInUpdate where read := fun es => onlyAbout (cagStateInUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [76]) [76] es)

def replacesCagListInUpdateCases : List StepCase :=
  [([forUpdate, inHomePlmn], [], [updatesCag wholeList]),
   ([forUpdate, cagListHasServingEntry], [inHomePlmn], [updatesCag servingEntry]),
   ([forUpdate], [inHomePlmn, cagListHasServingEntry], [updatesCag servingEntryRemoved])]

/-- A CAG information list received in the answer to an update, in either of the two IEs for it, replaces the stored one in the HPLMN or an EHPLMN; in another PLMN, its entry for the serving VPLMN replaces the stored entry, which the UE removes if the list received has none. -/
abbrev replacesCagListInUpdate : Rule (Step updateGivesCagList) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesCagListInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (inHomePlmn, true)], deed := updatesCag wholeList, done := true }
  broken := { facts := [(forUpdate, true), (inHomePlmn, true)], deed := updatesCag wholeList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesCagListInUpdate.watch : Watch replacesCagListInUpdate where read := fun es => onlyAbout (replacesCagListInUpdateCases.flatMap (·.2.2)) (ueSteps updateGivesCagList .whole es)

def mayUpdateWithFreeSlicesCases : List StepCase :=
  [([forUpdate, hasAllowedNssai, someSliceNotRejected], [], [performs staysInCell, performs cellReselection, performs updatesWithOtherSlices]),
   ([forUpdate, hasConfiguredNssai, someSliceNotRejected], [], [performs staysInCell, performs cellReselection, performs updatesWithOtherSlices]),
   ([forUpdate, someDefaultNotRejected], [hasAllowedNssai, hasConfiguredNssai], [performs staysInCell, performs cellReselection, performs updatesWithDefaultSlices])]

/-- #62: if an S-NSSAI of the allowed or configured NSSAI is not rejected, the UE may stay in its cell, reselect cells as usual and start a registration for mobility and periodic registration update that asks for such S-NSSAIs; with neither of the two, if an S-NSSAI of the default configured NSSAI is not rejected, it may do the same with that default configured NSSAI. -/
abbrev mayUpdateWithFreeSlices : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase mayUpdateWithFreeSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (hasAllowedNssai, true), (someSliceNotRejected, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(forUpdate, true), (hasAllowedNssai, true), (someSliceNotRejected, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateWithFreeSlices.watch : Watch mayUpdateWithFreeSlices where read := fun es => onlyAbout (mayUpdateWithFreeSlicesCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def noDefaultSlicesInAreaUpdateCases : List StepCase :=
  [([forUpdate, integrityProtected, someRejectedInArea, rejectFromRaTai], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode], [storesAreaTaisRoaming, memorizesTaisForSlice, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, someRejectedInArea], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode, rejectFromRaTai], [stores currentTaiRoaming, memorizesTaisForSlice, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, someRejectedInArea, rejectFromRaTai, snpnMode], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected], [storesAreaTaisRoamingSnpn, memorizesTaisForSliceSnpn, enters registeredLimited, performs cellSearch]),
   ([forUpdate, integrityProtected, someRejectedInArea, snpnMode], [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, rejectFromRaTai], [stores currentTaiRoamingSnpn, memorizesTaisForSliceSnpn, enters registeredLimited, performs cellSearch])]

/-- #62, integrity protected, for a UE with neither allowed nor configured NSSAI, when all S-NSSAIs of its default configured NSSAI are rejected and some for the current registration area: the UE stores as forbidden for roaming the TAIs of the registration area if the message came from one of them, or else the current TAI, memorizes that it did so for this rejection cause, for the SNPN in SNPN access operation mode, enters 5GMM-REGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area. -/
abbrev noDefaultSlicesInAreaUpdate : Rule (Step (registrationRejected [62])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase noDefaultSlicesInAreaUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (integrityProtected, true), (someRejectedInArea, true), (rejectFromRaTai, true), (hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (snpnMode, false)], deed := storesAreaTaisRoaming, done := true }
  broken := { facts := [(forUpdate, true), (integrityProtected, true), (someRejectedInArea, true), (rejectFromRaTai, true), (hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (snpnMode, false)], deed := storesAreaTaisRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDefaultSlicesInAreaUpdate.watch : Watch noDefaultSlicesInAreaUpdate where read := fun es => onlyAbout (noDefaultSlicesInAreaUpdateCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [62]) [62] es)

def storesSliceRejectedInUpdateCases : List StepCase :=
  [([forUpdate, rejectedWhy 0], [], [storesRejected forPlmn]),
   ([forUpdate, rejectedWhy 1], [], [storesRejected forArea]),
   ([forUpdate, rejectedWhy 2], [], [storesRejected forNssaa]),
   ([forUpdate, rejectedWhy 3], [backOffZero], [storesRejected forMaximum])]

/-- For each S-NSSAI that the answer to an update rejects, the UE adds it to the rejected NSSAI of its rejection cause: for the current PLMN or SNPN, for the current registration area, for the failed or revoked NSSAA, or, unless the back-off timer value received with it is zero, for the maximum number of UEs reached. -/
abbrev storesSliceRejectedInUpdate : Rule (Step registrationRejectsSlice) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesSliceRejectedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (rejectedWhy 0, true)], deed := storesRejected forPlmn, done := true }
  broken := { facts := [(forUpdate, true), (rejectedWhy 0, true)], deed := storesRejected forPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSliceRejectedInUpdate.watch : Watch storesSliceRejectedInUpdate where read := fun es => onlyAbout (storesSliceRejectedInUpdateCases.flatMap (·.2.2)) (ueSteps registrationRejectsSlice .whole es)

def timesSliceRejectedInUpdateCases : List StepCase :=
  [([forUpdate, rejectedWhy 3, runs t3526], [], [stops t3526]),
   ([forUpdate, rejectedWhy 3, backOffGiven], [backOffZero, backOffDeactivated], [startsAsReceived t3526]),
   ([forUpdate, rejectedWhy 3], [backOffGiven], [startsOwnValue t3526])]

/-- For an S-NSSAI rejected for the maximum number of UEs reached, the UE stops T3526 of this S-NSSAI if it runs, and starts it with the back-off timer value received if this is neither zero nor deactivated, or with a value of its own if none came. -/
abbrev timesSliceRejectedInUpdate : Rule (Step registrationRejectsSlice) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase timesSliceRejectedInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (rejectedWhy 3, true), (runs t3526, true)], deed := stops t3526, done := true }
  broken := { facts := [(forUpdate, true), (rejectedWhy 3, true), (runs t3526, true)], deed := stops t3526, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timesSliceRejectedInUpdate.watch : Watch timesSliceRejectedInUpdate where read := fun es => onlyAbout (timesSliceRejectedInUpdateCases.flatMap (·.2.2)) (ueSteps registrationRejectsSlice .whole es)

def noTimerForSliceInUpdateCases : List StepCase :=
  [([forUpdate, rejectedWhy 3, backOffGiven, backOffZero], [], [storesRejected forMaximum, startsAsReceived t3526, startsOwnValue t3526]),
   ([forUpdate, rejectedWhy 3, backOffGiven, backOffDeactivated], [], [startsAsReceived t3526, startsOwnValue t3526])]

/-- With a back-off timer value of zero, the UE does not consider the S-NSSAI as rejected; with this value or deactivated, it does not start T3526. -/
abbrev noTimerForSliceInUpdate : Rule (Step registrationRejectsSlice) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTimerForSliceInUpdateCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (rejectedWhy 3, true), (backOffGiven, true), (backOffZero, true)], deed := storesRejected forMaximum, done := false }
  broken := { facts := [(forUpdate, true), (rejectedWhy 3, true), (backOffGiven, true), (backOffZero, true)], deed := storesRejected forMaximum, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTimerForSliceInUpdate.watch : Watch noTimerForSliceInUpdate where read := fun es => onlyAbout (noTimerForSliceInUpdateCases.flatMap (·.2.2)) (ueSteps registrationRejectsSlice .whole es)

def unrejectsSliceAfterUpdateCases : List StepCase :=
  [([forUpdate], [], [removesRejected forMaximum])]

/-- When T3526 of such an S-NSSAI expires, the UE removes it from the rejected NSSAI for the maximum number of UEs reached. -/
abbrev unrejectsSliceAfterUpdate : Rule (Step updateT3526Expires) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unrejectsSliceAfterUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := removesRejected forMaximum, done := true }
  broken := { facts := [(forUpdate, true)], deed := removesRejected forMaximum, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unrejectsSliceAfterUpdate.watch : Watch unrejectsSliceAfterUpdate where read := fun es => onlyAbout (unrejectsSliceAfterUpdateCases.flatMap (·.2.2)) (ueSteps updateT3526Expires .whole es)

def avoidsSliceRejectedInUpdateCases : List StepCase :=
  [([forUpdate, rejectedWhy 0, inRejectingNetwork], [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince], [attemptsRejectedSlice]),
   ([forUpdate, rejectedWhy 1, inRejectingArea, onRejectingAccess], [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince], [attemptsRejectedSlice]),
   ([forUpdate, rejectedWhy 2, inRejectingNetwork], [offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince], [attemptsRejectedSlice]),
   ([forUpdate, rejectedWhy 3, inRejectingNetwork, onRejectingAccess], [backOffZero, offSinceRejection, usimOutSinceRejection, entryNewSinceRejection, sliceTakenOutSince], [attemptsRejectedSlice])]

/-- The UE does not attempt to use an S-NSSAI rejected so: for the current PLMN or SNPN, or for the failed or revoked NSSAA, in this network over any access; for the registration area, in this area over the same access; for the maximum number of UEs, unless the back-off timer value was zero, in this network over the same access. This ends when the UE is switched off, the UICC with the USIM is removed, the entry of the SNPN in the list of subscriber data is updated, the S-NSSAI leaves the rejected NSSAI or, for the area, the UE leaves it. -/
abbrev avoidsSliceRejectedInUpdate : Rule (Step sliceRejectedAtUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase avoidsSliceRejectedInUpdateCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (rejectedWhy 0, true), (inRejectingNetwork, true), (offSinceRejection, false), (usimOutSinceRejection, false), (entryNewSinceRejection, false), (sliceTakenOutSince, false)], deed := attemptsRejectedSlice, done := false }
  broken := { facts := [(forUpdate, true), (rejectedWhy 0, true), (inRejectingNetwork, true), (offSinceRejection, false), (usimOutSinceRejection, false), (entryNewSinceRejection, false), (sliceTakenOutSince, false)], deed := attemptsRejectedSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def avoidsSliceRejectedInUpdate.watch : Watch avoidsSliceRejectedInUpdate where read := fun es => onlyAbout (avoidsSliceRejectedInUpdateCases.flatMap (·.2.2)) (ueSteps sliceRejectedAtUpdate .whole es)

def takesTaisOfUpdateRejectCases : List StepCase :=
  [([forUpdate, satelliteAccess, listedForRoaming, ofOwnPlmns], [carries 0x63, alreadyForRoaming], [stores taiForRoaming]),
   ([forUpdate, satelliteAccess, listedForRegional, ofOwnPlmns], [alreadyForRegional], [stores taiForRegional]),
   ([forUpdate, satelliteAccess, listedForRoaming], [carries 0x63, ofOwnPlmns], [ignores theTai]),
   ([forUpdate, satelliteAccess, listedForRegional], [ofOwnPlmns], [ignores theTai])]

/-- Whatever the cause, from a REGISTRATION REJECT via satellite NG-RAN, the UE stores the forbidden TAIs of the serving PLMN or of an equivalent one that are not yet in the list concerned, in the list for roaming, if the message has no Access technology utilization control IE, or in the one for regional provision of service; it ignores the TAIs of other PLMNs. -/
abbrev takesTaisOfUpdateReject : Rule (Step rejectForbidsTai) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesTaisOfUpdateRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, true), (carries 0x63, false), (alreadyForRoaming, false)], deed := stores taiForRoaming, done := true }
  broken := { facts := [(forUpdate, true), (satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, true), (carries 0x63, false), (alreadyForRoaming, false)], deed := stores taiForRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesTaisOfUpdateReject.watch : Watch takesTaisOfUpdateReject where read := fun es => onlyAbout (takesTaisOfUpdateRejectCases.flatMap (·.2.2)) (ueSteps rejectForbidsTai .whole es)

def leavesForeignTaisOfRejectCases : List StepCase :=
  [([forUpdate, satelliteAccess, listedForRoaming], [ofOwnPlmns], [stores taiForRoaming]),
   ([forUpdate, satelliteAccess, listedForRegional], [ofOwnPlmns], [stores taiForRegional])]

/-- It stores none of these TAIs of other PLMNs. -/
abbrev leavesForeignTaisOfReject : Rule (Step rejectForbidsTai) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesForeignTaisOfRejectCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, false)], deed := stores taiForRoaming, done := false }
  broken := { facts := [(forUpdate, true), (satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, false)], deed := stores taiForRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesForeignTaisOfReject.watch : Watch leavesForeignTaisOfReject where read := fun es => onlyAbout (leavesForeignTaisOfRejectCases.flatMap (·.2.2)) (ueSteps rejectForbidsTai .whole es)

def disablesN1AfterFallbackCases : List StepCase :=
  [([forUpdate, singleRegistration], [], [disablesN1 .gpp])]

/-- After an update for an emergency services fallback that was rejected with #9, #10 or #15, a UE in single-registration mode that has changed to S1 mode disables the N1 mode capability for 3GPP access. -/
abbrev disablesN1AfterFallback : Rule (Step toS1AfterRefusedFallback) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disablesN1AfterFallbackCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (singleRegistration, true)], deed := disablesN1 .gpp, done := true }
  broken := { facts := [(forUpdate, true), (singleRegistration, true)], deed := disablesN1 .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesN1AfterFallback.watch : Watch disablesN1AfterFallback where read := fun es => onlyAbout (disablesN1AfterFallbackCases.flatMap (·.2.2)) (ueSteps toS1AfterRefusedFallback .whole es)

def startsT3245InSharedNetworkCases : List StepCase :=
  [([forUpdate, sharedNetwork, usesT3245, causeIs 11], [snpnMode, inConnectedMobility], [starts t3245, performs t3245Handling]),
   ([forUpdate, sharedNetwork, usesT3245, causeIs 36], [snpnMode, inConnectedMobility], [starts t3245, performs t3245Handling]),
   ([forUpdate, sharedNetwork, usesT3245, causeIs 73], [snpnMode, inConnectedMobility], [starts t3245, performs t3245Handling]),
   ([forUpdate, sharedNetwork, usesT3245, snpnMode, causeIs 36], [inConnectedMobility], [starts t3245, performs t3245Handling]),
   ([forUpdate, sharedNetwork, usesT3245, snpnMode, causeIs 74], [inConnectedMobility], [starts t3245, performs t3245Handling]),
   ([forUpdate, sharedNetwork, usesT3245, snpnMode, causeIs 75], [inConnectedMobility], [starts t3245, performs t3245Handling])]

/-- In a shared network, a UE configured to use T3245 starts it and proceeds as 5.3.19A says when it stores the chosen PLMN identity as forbidden for #11, #36 or #73, or the chosen SNPN identity for #36, #74 or #75. -/
abbrev startsT3245InSharedNetwork : Rule (Step (registrationRejected [11, 36, 73, 74, 75])) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.treatedAsCause ∧ x.inCase startsT3245InSharedNetworkCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sharedNetwork, true), (usesT3245, true), (causeIs 11, true), (snpnMode, false), (inConnectedMobility, false)], deed := starts t3245, done := true }
  broken := { facts := [(forUpdate, true), (sharedNetwork, true), (usesT3245, true), (causeIs 11, true), (snpnMode, false), (inConnectedMobility, false)], deed := starts t3245, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3245InSharedNetwork.watch : Watch startsT3245InSharedNetwork where read := fun es => onlyAbout (startsT3245InSharedNetworkCases.flatMap (·.2.2)) (rejectedAs (registrationRejected [11, 36, 73, 74, 75]) [11, 36, 73, 74, 75] es)

def mayUpdateWithoutUasCases : List StepCase :=
  [([forUpdate], [], [triesWithoutUas])]

/-- After #79 at an update, the UE may attempt the registration procedure with the current PLMN again for services other than UAS services. -/
abbrev mayUpdateWithoutUas : Rule (Step afterUasReject) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUpdateWithoutUasCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := triesWithoutUas, done := true }
  broken := { facts := [(forUpdate, true)], deed := triesWithoutUas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateWithoutUas.watch : Watch mayUpdateWithoutUas where read := fun es => onlyAbout (mayUpdateWithoutUasCases.flatMap (·.2.2)) (ueSteps afterUasReject .whole es)

def mayGiveReturnRangeInRejectCases : List StepCase :=
  [([forUpdate, disasterEndedHere], [], [givesReturnRangeInReject])]

/-- Rejecting the update of a UE that supports MINT with #11 or #13 because the disaster condition no longer applies at its location, the network may give a disaster return wait range. -/
abbrev mayGiveReturnRangeInReject : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveReturnRangeInRejectCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (disasterEndedHere, true)], deed := givesReturnRangeInReject, done := true }
  broken := { facts := [(forUpdate, true), (disasterEndedHere, true)], deed := givesReturnRangeInReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveReturnRangeInReject.watch : Watch mayGiveReturnRangeInReject where read := fun es => onlyAbout (mayGiveReturnRangeInRejectCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

end FiveG.Nas
