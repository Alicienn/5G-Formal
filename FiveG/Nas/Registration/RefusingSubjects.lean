import FiveG.Nas.Registration.Refusing
import FiveG.Nas.Story

/-! The subjects of: how the network rejects an initial registration, and its abnormal cases (24.501 5.5.1.2.5, 5.5.1.2.8) -/
namespace FiveG.Nas

def regRefusing0Scenario : List Event :=
  story 1000 "Refus0p0r0c0" (know [isNetwork] ++ lack [forUpdate] ++ on refusesInitial [sendsRejectWithCause] ++ ends)
  ++ story 1100 "Refus0p0r1c0" (know [isNetwork, congestionControl] ++ lack [forUpdate, forLocalizedSnpn] ++ on refusesInitial [rejectsWith 22, givesT3346InReject] ++ ends)
  ++ story 1200 "Refus0p0r1c1" (know [isNetwork, inNbN1, barredByOperator] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 22, givesT3346InReject] ++ ends)
  ++ story 1300 "Refus0p0r1c2" (know [isNetwork, redirectsCiot] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 31] ++ ends)
  ++ story 1400 "Refus0p0r1c3" (know [isNetwork, refusesAllRequested, registrationRequestHad "the NSSAA bit", defaultsNotAllowed] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 62] ++ ends)
  ++ story 1500 "Refus0p0r1c4" (know [isNetwork, refusesAllRequested, registrationRequestHad "the NSSAA bit", nssaaLostForDefaults] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 62] ++ ends)
  ++ story 1600 "Refus0p0r1c5" (know [isNetwork, refusesAllRequested, defaultsNeedNssaa] ++ lack [forUpdate, registrationRequestHad "the NSSAA bit"] ++ on refusesInitial [rejectsWith 62] ++ ends)
  ++ story 1700 "Refus0p0r1c6" (know [isNetwork, authenticatedOverN2] ++ lack [forUpdate, homeAuthNotNeeded] ++ on refusesInitial [rejectsWith 72] ++ ends)
  ++ story 1800 "Refus0p0r1c7" (know [isNetwork, aun3NotAllowed] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 72] ++ ends)
  ++ story 1900 "Refus0p0r1c8" (know [isNetwork, refusesForCag, registrationRequestHad "the CAG bit"] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 76] ++ ends)
  ++ story 2000 "Refus0p0r1c9" (know [isNetwork, fromSatelliteCell, mayNotOperateHere] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 78] ++ ends)
  ++ story 2100 "Refus0p0r1c10" (know [isNetwork, satelliteLikePlmn, registrationRequestHad "the NonSATLSP bit", mayNotOperateHere] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 78] ++ ends)
  ++ story 2200 "Refus0p0r2c0" (know [isNetwork, congestionControl, forLocalizedSnpn] ++ lack [forUpdate] ++ on refusesInitial [rejectsWithOtherThan22] ++ ends)
  ++ story 2300 "Refus0p0r3c0" (know [isNetwork, congestionControl, forLocalizedSnpn, rejectsOtherwise] ++ lack [forUpdate, barredByOperator] ++ on refusesInitial [] [givesT3346InReject] ++ ends)
  ++ story 2400 "Refus0p0r4c0" (know [isNetwork, registrationRequestHad "the CAA-level UAV ID", noUasForUe] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 79] ++ ends)
  ++ story 2500 "Refus0p0r4c1" (know [isNetwork, disasterAsked, noDisasterForPlmn] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 80] ++ ends)
  ++ story 2600 "Refus0p0r5c0" (know [isNetwork, registrationRequestHad "support of the access technology utilization control", over .gpp, controlsTechnologies, exchangesSecurely] ++ lack [forUpdate] ++ on refusesInitial [protectsReject, rejectsWith 15, givesControlOfPlmn, restrictsThisTechnology] ++ ends)
  ++ story 2700 "Refus0p0r6c0" (know [isNetwork, over .non, n3iwfUnfit, registrationRequestHad "support of slice-based N3IWF selection"] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 81, givesSuitableN3iwf] ++ ends)
  ++ story 2800 "Refus0p0r6c1" (know [isNetwork, over .non, tngfUnfit, registrationRequestHad "support of slice-based TNGF selection"] ++ lack [forUpdate] ++ on refusesInitial [rejectsWith 82, givesSuitableTnan] ++ ends)
  ++ story 2900 "Refus0p0r7c0" (know [isNetwork, refusesForCag] ++ lack [forUpdate, registrationRequestHad "the CAG bit"] ++ on refusesInitial [rejectsWithOtherThan76] ++ ends)
  ++ story 3000 "Refus0p0r8c0" (know [isNetwork, refusesForCag] ++ lack [forUpdate, registrationRequestHad "the CAG bit"] ++ on refusesInitial [] [rejectsWith 76] ++ ends)
  ++ story 3100 "Refus0p0r9c0" (know [isNetwork, protocolErrorHere] ++ lack [forUpdate] ++ on refusesInitial [rejectsWithProtocolCause] ++ ends)
  ++ story 3200 "Refus0p0r9c1" (know [isNetwork, capabilitiesUnfit] ++ lack [forUpdate] ++ on refusesInitial [sendsRejectHere] ++ ends)

def regRefusing0Subject : Subject where
  title := "The 5GMM cause with which the network rejects an initial registration"
  members := [⟨rejectsInitialRequest.watch⟩, ⟨choosesRejectCause.watch⟩, ⟨mayRejectLocalized.watch⟩, ⟨noBackOffWithOtherCause.watch⟩, ⟨rejectsForServices.watch⟩, ⟨rejectsForUtilization.watch⟩, ⟨mayRejectForGateway.watch⟩, ⟨rejectsWithoutCag.watch⟩, ⟨noCagCauseWithoutCag.watch⟩, ⟨rejectsBadRequest.watch⟩]
  scenario := regRefusing0Scenario
  together := Or.inr (by decide +kernel)

def regRefusing1Scenario : List Event :=
  story 1000 "Refus1p0r0c0" (know [isNetwork, refusesForCag, registrationRequestHad "the CAG bit"] ++ on fillsReject [givesCagInReject] ++ ends)
  ++ story 1100 "Refus1p0r1c0" (know [isNetwork] ++ lack [registrationRequestHad "support of the extended CAG information list"] ++ on fillsReject [] [putsCagInExtended] ++ ends)
  ++ story 1200 "Refus1p0r2c0" (know [isNetwork, taisForbiddenRoaming] ++ on fillsReject [givesRoamingTais] ++ ends)
  ++ story 1300 "Refus1p0r2c1" (know [isNetwork, taisForbiddenRegional] ++ on fillsReject [givesRegionalTais] ++ ends)
  ++ story 1400 "Refus1p0r3c0" (know [isNetwork, causeIs 62] ++ on fillsRejectedSlices [rejectsAllRequested] ++ ends)
  ++ story 1500 "Refus1p0r3c1" (know [isNetwork, registrationRequestHad "the ER-NSSAI bit"] ++ on fillsRejectedSlices [usesExtendedRejected] ++ ends)
  ++ story 1600 "Refus1p0r3c2" (know [isNetwork] ++ lack [registrationRequestHad "the ER-NSSAI bit"] ++ on fillsRejectedSlices [usesPlainRejected] ++ ends)
  ++ story 1700 "Refus1p0r4c0" (know [isNetwork, registrationRequestHad "the ER-NSSAI bit", owesMapped] ++ on fillsRejectedSlices [givesMappedRejected] ++ ends)
  ++ story 1800 "Refus1p0r4c1" (know [isNetwork, registrationRequestHad "the ER-NSSAI bit", roomExhausted] ++ on fillsRejectedSlices [rejectsForMaximumHere] ++ ends)
  ++ story 1900 "Refus1p0r5c0" (know [isNetwork, registrationRequestHad "the ER-NSSAI bit", roomExhausted] ++ on fillsRejectedSlices [givesBackOffPerSlice] ++ ends)

def regRefusing1Subject : Subject where
  title := "What the network puts in the rejection of an initial registration"
  members := [⟨shouldGiveCagInReject.watch⟩, ⟨noExtendedCagUnsupported.watch⟩, ⟨givesForbiddenTaisInReject.watch⟩, ⟨fillsRejectedNssai.watch⟩, ⟨fillsExtendedRejected.watch⟩, ⟨mayGiveBackOffPerSlice.watch⟩]
  scenario := regRefusing1Scenario
  together := Or.inr (by decide +kernel)

def regRefusing2Scenario : List Event :=
  story 1000 "Refus2p0r0c0" (know [isNetwork] ++ lack [forUpdate] ++ on layerFailsAtAmf [abortsHereLocally, amfEntersRegistered] ++ ends)
  ++ story 1100 "Refus2p0r0c1" (know [isNetwork, gaveNewGuti] ++ lack [forUpdate, oldGutiFromOther, oldGutiInvalid] ++ on layerFailsAtAmf [holdsBothGutis] ++ ends)
  ++ story 1200 "Refus2p0r1c0" (know [isNetwork] ++ lack [forUpdate] ++ on layerFailsAtAmf [] [resendsAccept] ++ ends)
  ++ story 1300 "Refus2p0r2c0" (know [isNetwork] ++ lack [forUpdate, expiredFifth] ++ on t3550Expires [resendsAccept, restartsT3550Here] ++ ends)
  ++ story 1400 "Refus2p0r2c1" (know [isNetwork, expiredFifth] ++ lack [forUpdate] ++ on t3550Expires [abortsInitialAtAmf, amfEntersRegistered] ++ ends)
  ++ story 1500 "Refus2p0r2c2" (know [isNetwork, expiredFifth, gaveNewGuti] ++ lack [forUpdate, oldGutiFromOther, oldGutiInvalid] ++ on t3550Expires [holdsBothGutis] ++ ends)
  ++ story 1600 "Refus2p0r3c0" (know [isNetwork, expiredFifth] ++ lack [forUpdate] ++ on t3550Expires [] [resendsAccept, restartsT3550Here] ++ ends)
  ++ story 1700 "Refus2p0r3c1" (know [isNetwork] ++ lack [forUpdate, expiredFifth] ++ on t3550Expires [] [abortsInitialAtAmf] ++ ends)
  ++ story 1800 "Refus2p0r4c0" (know [isNetwork] ++ on oldGutiUsed [identifiesThenUpdates] ++ ends)
  ++ story 1900 "Refus2p0r5c0" (know [isNetwork, contentDiffers] ++ on requestAfterAccept [abortsInitialAtAmf, progressesNewInitial] ++ ends)
  ++ story 2000 "Refus2p0r5c1" (know [isNetwork] ++ lack [contentDiffers] ++ on requestAfterAccept [resendsAccept, restartsT3550Here] ++ ends)
  ++ story 2100 "Refus2p0r6c0" (know [isNetwork] ++ lack [contentDiffers] ++ on requestAfterAccept [] [countsT3550Again] ++ ends)
  ++ story 2200 "Refus2p0r7c0" (know [isNetwork, contentDiffers] ++ on requestBeforeAnswer [abortsInitialAtAmf, progressesNewInitial] ++ ends)
  ++ story 2300 "Refus2p0r7c1" (know [isNetwork] ++ lack [contentDiffers] ++ on requestBeforeAnswer [goesOnWithFirst, ignoresSecondRequest] ++ ends)
  ++ story 2400 "Refus2p0r8c0" (know [isNetwork] ++ on requestWhenRegistered [startsCommonHere] ++ ends)
  ++ story 2500 "Refus2p0r9c0" (know [isNetwork, ueGenuine] ++ on requestWhenRegistered [deletesContextHere, progressesNewInitial] ++ ends)
  ++ story 2600 "Refus2p0r10c0" (know [isNetwork] ++ lack [ueGenuine] ++ on requestWhenRegistered [] [deletesContextHere, changesContextHere] ++ ends)
  ++ story 2700 "Refus2p0r11c0" (know [isNetwork] ++ lack [forUpdate] ++ on updateBeforeComplete [stopsT3550There, holdsAllocatedGuti, progressesUpdate] ++ ends)
  ++ story 2800 "Refus2p0r12c0" (know [isNetwork] ++ lack [forUpdate] ++ on deregistersBeforeComplete [abortsInitialAtAmf, progressesDeregistration] ++ ends)

def regRefusing2Subject : Subject where
  title := "Abnormal cases of the initial registration in the AMF"
  members := [⟨endsOnLayerFailure.watch⟩, ⟨noAcceptAfterFailure.watch⟩, ⟨handlesT3550Expiry.watch⟩, ⟨stopsAtFifthExpiry.watch⟩, ⟨mayIdentifyOldGuti.watch⟩, ⟨handlesRequestAfterAccept.watch⟩, ⟨countsNoRetransmission.watch⟩, ⟨handlesSecondRequest.watch⟩, ⟨mayCheckRegisteredUe.watch⟩, ⟨handlesRegisteredUe.watch⟩, ⟨keepsContextOfOther.watch⟩, ⟨handlesUpdateBeforeComplete.watch⟩, ⟨handlesDeregistrationBeforeComplete.watch⟩]
  scenario := regRefusing2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
