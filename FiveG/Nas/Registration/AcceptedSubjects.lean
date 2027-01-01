import FiveG.Nas.Registration.Accepted
import FiveG.Nas.Story

/-! The subjects of: what the UE does with the REGISTRATION ACCEPT of an initial registration: states, counters, lists, acknowledgement, CAG and features (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regAccepted0Scenario : List Event :=
  story 1000 "Accep0p0r0c0" (know [isUe] ++ on takesInitialAccept [resetsAttemptsAtAccept, ueEntersRegistered, setsUpdatedStatus] ++ ends)
  ++ story 1100 "Accep0p0r0c1" (know [isUe, forUpdate] ++ on takesInitialAccept [resetsAttemptsAtAccept, ueEntersRegistered, setsUpdatedStatus, resetsServiceAttempts] ++ ends)
  ++ story 1200 "Accep0p0r1c0" (know [isUe] ++ lack [acceptFromSnpn, registeredForDisasterNow, forUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter] ++ ends)
  ++ story 1300 "Accep0p0r1c1" (know [isUe, forUpdate] ++ lack [acceptFromSnpn, disasterUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter] ++ ends)
  ++ story 1400 "Accep0p0r1c2" (know [isUe, over .gpp] ++ lack [acceptFromSnpn, registeredForDisasterNow, forUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter, resetsInvalidGprs, resetsInvalidNonGprs] ++ ends)
  ++ story 1500 "Accep0p0r1c3" (know [isUe, forUpdate, over .gpp] ++ lack [acceptFromSnpn, disasterUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter, resetsInvalidGprs, resetsInvalidNonGprs] ++ ends)
  ++ story 1600 "Accep0p0r1c4" (know [isUe, over .non] ++ lack [acceptFromSnpn, registeredForDisasterNow, forUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter, resetsInvalidNon3gpp] ++ ends)
  ++ story 1700 "Accep0p0r1c5" (know [isUe, forUpdate, over .non] ++ lack [acceptFromSnpn, disasterUpdate] ++ on takesAcceptCounters [resetsPlmnCounter, resetsPlmnN1Counter, resetsInvalidNon3gpp] ++ ends)
  ++ story 1800 "Accep0p0r1c6" (know [isUe, registeredForDisasterNow] ++ lack [acceptFromSnpn, forUpdate] ++ on takesAcceptCounters [resetsDisasterCounter] ++ ends)
  ++ story 1900 "Accep0p0r1c7" (know [isUe, forUpdate, disasterUpdate] ++ lack [acceptFromSnpn] ++ on takesAcceptCounters [resetsDisasterCounter] ++ ends)
  ++ story 2000 "Accep0p0r1c8" (know [isUe, acceptFromSnpn] ++ on takesAcceptCounters [resetsSnpnCounter] ++ ends)
  ++ story 2100 "Accep0p0r1c9" (know [isUe, acceptFromSnpn, over .gpp] ++ on takesAcceptCounters [resetsSnpnCounter, resetsInvalidEntry3gpp] ++ ends)
  ++ story 2200 "Accep0p0r1c10" (know [isUe, acceptFromSnpn, over .non] ++ on takesAcceptCounters [resetsSnpnCounter, resetsInvalidEntryNon3gpp] ++ ends)
  ++ story 2300 "Accep0p0r2c0" (know [isUe, acceptHas "the result 3GPP access"] ++ on takesAcceptResult [holdsRegistered3gpp] ++ ends)
  ++ story 2400 "Accep0p0r2c1" (know [isUe, acceptHas "the result 3GPP access", registeredOnOther, otherSameNetwork, over .gpp] ++ on takesAcceptResult [holdsRegistered3gpp, leavesNon3gpp] ++ ends)
  ++ story 2500 "Accep0p0r2c2" (know [isUe, acceptHas "the result non-3GPP access"] ++ on takesAcceptResult [holdsRegisteredNon3gpp] ++ ends)
  ++ story 2600 "Accep0p0r2c3" (know [isUe, acceptHas "the result non-3GPP access", registeredOnOther, otherSameNetwork, over .non] ++ on takesAcceptResult [holdsRegisteredNon3gpp, leaves3gpp] ++ ends)
  ++ story 2700 "Accep0p0r2c4" (know [isUe, acceptHas "the result both accesses", registeredOnOther] ++ on takesAcceptResult [holdsRegisteredBoth] ++ ends)
  ++ story 2800 "Accep0p0r3c0" (know [isUe, acceptHas "the result both accesses"] ++ lack [registeredOnOther] ++ on takesAcceptResult [] [holdsRegisteredBoth] ++ ends)
  ++ story 2900 "Accep0p0r4c0" (know [isUe, gotOnBothSame] ++ on takesAcceptResult [smsForBoth] ++ ends)

def regAccepted0Subject : Subject where
  title := "State and counters of the UE when its initial registration is accepted"
  members := [⟨entersRegisteredAtAccept.watch⟩, ⟨resetsCountersAtAccept.watch⟩, ⟨readsRegistrationResult.watch⟩, ⟨notRegisteredToBoth.watch⟩, ⟨smsAllowedForBoth.watch⟩]
  scenario := regAccepted0Scenario
  together := Or.inr (by decide +kernel)

def regAccepted1Scenario : List Event :=
  story 1000 "Accep1p0r0c0" (know [isUe, acceptHas "a TAI list"] ++ lack [forUpdate, acceptHas "all the PLMN as registration area"] ++ on takesAcceptLists [replacesTaiList] ++ ends)
  ++ story 1100 "Accep1p0r0c1" (know [isUe, acceptHas "all the PLMN as registration area"] ++ lack [forUpdate] ++ on takesAcceptLists [takesWholePlmn] ++ ends)
  ++ story 1200 "Accep1p0r0c2" (know [isUe, acceptHas "service area restrictions"] ++ lack [forUpdate] ++ on takesAcceptLists [followsServiceArea] ++ ends)
  ++ story 1300 "Accep1p0r1c0" (know [isUe, acceptHas "a list of equivalent PLMNs"] ++ lack [forUpdate, acceptFromSnpn] ++ on takesAcceptLists [takesEquivalentPlmns] ++ ends)
  ++ story 1400 "Accep1p0r1c1" (know [isUe, acceptHas "a list of equivalent PLMNs"] ++ lack [forUpdate, acceptFromSnpn, registersForEmergency, registeredForDisasterNow] ++ on takesAcceptLists [leavesOutForbiddenPlmns] ++ ends)
  ++ story 1500 "Accep1p0r1c2" (know [isUe] ++ lack [forUpdate, acceptFromSnpn, acceptHas "a list of equivalent PLMNs"] ++ on takesAcceptLists [deletesEquivalentPlmns] ++ ends)
  ++ story 1600 "Accep1p0r1c3" (know [isUe, acceptFromSnpn, acceptHas "a list of equivalent SNPNs"] ++ lack [forUpdate] ++ on takesAcceptLists [takesEquivalentSnpns] ++ ends)
  ++ story 1700 "Accep1p0r1c4" (know [isUe, acceptFromSnpn, acceptHas "a list of equivalent SNPNs"] ++ lack [forUpdate, registersForEmergency, registeringForOnboarding, localizedSnpn] ++ on takesAcceptLists [leavesOutForbiddenSnpns] ++ ends)
  ++ story 1800 "Accep1p0r1c5" (know [isUe, acceptFromSnpn, acceptHas "a list of equivalent SNPNs", localizedSnpn] ++ lack [forUpdate, registersForEmergency, registeringForOnboarding] ++ on takesAcceptLists [leavesOutForbiddenLocalized] ++ ends)
  ++ story 1900 "Accep1p0r1c6" (know [isUe, acceptFromSnpn] ++ lack [forUpdate, acceptHas "a list of equivalent SNPNs"] ++ on takesAcceptLists [deletesEquivalentSnpns] ++ ends)
  ++ story 2000 "Accep1p0r2c0" (know [isUe, plmnIsForbidden] ++ lack [forUpdate, acceptFromSnpn, registersForEmergency, registeredForDisasterNow] ++ on takesAcceptLists [unforbidsPlmn] ++ ends)
  ++ story 2100 "Accep1p0r2c1" (know [isUe, registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming", plmnIsForbidden] ++ lack [forUpdate] ++ on takesAcceptLists [unforbidsPlmn] ++ ends)
  ++ story 2200 "Accep1p0r3c0" (know [isUe, acceptHas "LADN information"] ++ lack [forUpdate] ++ on takesAcceptLists [storesLadnInfo] ++ ends)
  ++ story 2300 "Accep1p0r3c1" (know [isUe, acceptHas "extended LADN information"] ++ lack [forUpdate] ++ on takesAcceptLists [storesExtendedLadn] ++ ends)
  ++ story 2400 "Accep1p0r3c2" (know [isUe, askedLadnMissing] ++ lack [forUpdate] ++ on takesAcceptLists [holdsLadnAway] ++ ends)

def regAccepted1Subject : Subject where
  title := "Lists that the UE settles when its initial registration is accepted"
  members := [⟨takesAreaGiven.watch⟩, ⟨takesEquivalentNetworks.watch⟩, ⟨unforbidsAcceptingPlmn.watch⟩, ⟨takesLadn.watch⟩]
  scenario := regAccepted1Scenario
  together := Or.inr (by decide +kernel)

def regAccepted2Scenario : List Event :=
  story 1000 "Accep2p0r0c0" (know [isUe, acceptHas "a 5G-GUTI"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1100 "Accep2p0r0c1" (know [isUe, acceptHas "the network slicing subscription change"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1200 "Accep2p0r0c2" (know [isUe, acceptHas "a new configured NSSAI"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1300 "Accep2p0r0c3" (know [isUe, acceptHas "new NSSRG information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1400 "Accep2p0r0c4" (know [isUe, acceptHas "an alternative NSSAI"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1500 "Accep2p0r0c5" (know [isUe, acceptHas "new S-NSSAI location validity information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1600 "Accep2p0r0c6" (know [isUe, acceptHas "new S-NSSAI time validity information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1700 "Accep2p0r0c7" (know [isUe, acceptHas "an on-demand NSSAI"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1800 "Accep2p0r0c8" (know [isUe, acceptHas "an updated slice deregistration inactivity timer value"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 1900 "Accep2p0r0c9" (know [isUe, registrationRequestHad "the RCMAN bit", acceptHas "NSAG information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2000 "Accep2p0r0c10" (know [isUe, acceptHas "operator-defined access category definitions"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2100 "Accep2p0r0c11" (know [isUe, acceptHas "an extended emergency number list"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2200 "Accep2p0r0c12" (know [isUe, acceptHas "a CAG information list"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2300 "Accep2p0r0c13" (know [isUe, registrationRequestHad "the RCMAP bit", acceptHas "negotiated PEIPS assistance information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2400 "Accep2p0r0c14" (know [isUe, registrationRequestHad "support of LP-WUSPS assistance information", acceptHas "negotiated LP-WUSPS assistance information"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2500 "Accep2p0r0c15" (know [isUe, registrationRequestHad "support of LP-WUS disabling", acceptHas "an LP-WUS status"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2600 "Accep2p0r0c16" (know [isUe, acceptHas "a UE radio capability ID"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2700 "Accep2p0r0c17" (know [isUe, acceptHas "a UE radio capability ID deletion indication"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2800 "Accep2p0r0c18" (know [isUe, acceptHas "a truncated 5G-S-TMSI configuration"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 2900 "Accep2p0r0c19" (know [isUe, registrationRequestHad "the CAA-level UAV ID", acceptHas "a service-level-AA pending indication"] ++ on owesComplete [sendsInitialComplete] ++ ends)
  ++ story 3000 "Accep2p0r1c0" (know [isUe, acceptHas "a 5G-GUTI", runsT3519] ++ on takesInitialAccept [stopsT3519Now] ++ ends)
  ++ story 3100 "Accep2p0r1c1" (know [isUe, acceptHas "a 5G-GUTI"] ++ on takesInitialAccept [deletesStoredSuci] ++ ends)
  ++ story 3200 "Accep2p0r1c2" (know [isUe, acceptHas "a 5G-GUTI", over .non, gotOnBothSame] ++ on takesInitialAccept [givesGutiToLower] ++ ends)

def regAccepted2Subject : Subject where
  title := "The acknowledgement of the acceptance of an initial registration"
  members := [⟨acknowledgesAccept.watch⟩, ⟨takesNewGutiAtAccept.watch⟩]
  scenario := regAccepted2Scenario
  together := Or.inr (by decide +kernel)

def regAccepted3Scenario : List Event :=
  story 1000 "Accep3p0r0c0" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list"] ++ lack [forUpdate] ++ on takesAcceptCag [storesCagAsAnnexC] ++ ends)
  ++ story 1100 "Accep3p0r0c1" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell] ++ lack [forUpdate, cellCagAuthorized, onlyViaCag] ++ on takesAcceptCag [searchesCellForCag] ++ ends)
  ++ story 1200 "Accep3p0r0c2" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag, someCagAuthorized] ++ lack [forUpdate, cellCagAuthorized] ++ on takesAcceptCag [searchesCellForCag] ++ ends)
  ++ story 1300 "Accep3p0r0c3" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag] ++ lack [forUpdate, cellCagAuthorized, someCagAuthorized, registersForEmergency, movesEmergencySession] ++ on takesAcceptCag [selectsPlmnForCag] ++ ends)
  ++ story 1400 "Accep3p0r0c4" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag, someCagAuthorized] ++ lack [forUpdate, viaCagCell] ++ on takesAcceptCag [searchesCellForCag] ++ ends)
  ++ story 1500 "Accep3p0r0c5" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag] ++ lack [forUpdate, viaCagCell, someCagAuthorized, registersForEmergency, movesEmergencySession] ++ on takesAcceptCag [selectsPlmnForCag] ++ ends)
  ++ story 1600 "Accep3p0r0c6" (know [isUe, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", viaCagCell] ++ lack [forUpdate, entryForPlmn] ++ on takesAcceptCag [searchesCellForCag] ++ ends)

def regAccepted3Subject : Subject where
  title := "CAG information in the acceptance of an initial registration"
  members := [⟨movesForCag.watch⟩]
  scenario := regAccepted3Scenario
  together := Or.inr (by decide +kernel)

def regAccepted4Scenario : List Event :=
  story 1000 "Accep4p0r0c0" (know [isUe, acceptHas "a T3512 value"] ++ on takesAcceptTimers [usesT3512Given] ++ ends)
  ++ story 1100 "Accep4p0r0c1" (know [isUe, acceptHas "a T3324 value"] ++ on takesAcceptTimers [usesT3324Given] ++ ends)
  ++ story 1200 "Accep4p0r0c2" (know [isUe, acceptHas "a non-3GPP de-registration timer value"] ++ on takesAcceptTimers [usesNon3gppTimerGiven] ++ ends)
  ++ story 1300 "Accep4p0r1c0" (know [isUe, registrationRequestHad "support of service gap control", acceptHas "a T3447 value"] ++ on takesAcceptTimers [takesT3447Given] ++ ends)
  ++ story 1400 "Accep4p0r1c1" (know [isUe, registrationRequestHad "support of service gap control"] ++ lack [acceptHas "a T3447 value"] ++ on takesAcceptTimers [erasesT3447] ++ ends)
  ++ story 1500 "Accep4p0r1c2" (know [isUe, registrationRequestHad "support of service gap control", runsT3447Now] ++ lack [acceptHas "a T3447 value"] ++ on takesAcceptTimers [stopsT3447Here] ++ ends)
  ++ story 1600 "Accep4p0r2c0" (know [isUe, acceptHas "a T3448 value", t3448ToUse, runsT3448Now] ++ on takesAcceptTimers [stopsT3448Here] ++ ends)
  ++ story 1700 "Accep4p0r2c1" (know [isUe, acceptHas "a T3448 value", t3448ToUse] ++ on takesAcceptTimers [startsT3448Given] ++ ends)
  ++ story 1800 "Accep4p0r2c2" (know [isUe, acceptHas "a T3448 value", usesControlPlane] ++ lack [t3448ToUse] ++ on takesAcceptTimers [ignoresT3448] ++ ends)

def regAccepted4Subject : Subject where
  title := "Timers in the acceptance of an initial registration, at the UE"
  members := [⟨usesTimersGiven.watch⟩, ⟨takesServiceGap.watch⟩, ⟨takesT3448.watch⟩]
  scenario := regAccepted4Scenario
  together := Or.inr (by decide +kernel)

def regAccepted5Scenario : List Event :=
  story 1000 "Accep5p0r0c0" (know [isUe, registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a list of PLMNs to be used in disaster condition"] ++ lack [forUpdate] ++ on takesAcceptDisaster [replacesDisasterPlmns] ++ ends)
  ++ story 1100 "Accep5p0r0c1" (know [isUe, registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a disaster roaming wait range"] ++ lack [forUpdate] ++ on takesAcceptDisaster [takesRoamingRange] ++ ends)
  ++ story 1200 "Accep5p0r0c2" (know [isUe, registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a disaster return wait range"] ++ lack [forUpdate] ++ on takesAcceptDisaster [takesReturnRange] ++ ends)
  ++ story 1300 "Accep5p0r1c0" (know [isUe, registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a list of PLMNs to be used in disaster condition"] ++ lack [forUpdate] ++ on takesAcceptDisaster [storesDisasterPlmns] ++ ends)
  ++ story 1400 "Accep5p0r2c0" (know [isUe, registeredForDisasterNow, acceptHas "the result without additional information on disaster roaming"] ++ lack [forUpdate] ++ on takesAcceptDisaster [holdsDisasterRegistration] ++ ends)
  ++ story 1500 "Accep5p0r2c1" (know [isUe, registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming"] ++ lack [forUpdate] ++ on takesAcceptDisaster [holdsNormalRegistration] ++ ends)
  ++ story 1600 "Accep5p0r2c2" (know [isUe, registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming", supportsS1] ++ lack [forUpdate] ++ on takesAcceptDisaster [registersToSayS1] ++ ends)

def regAccepted5Subject : Subject where
  title := "Disaster roaming in the acceptance of an initial registration, at the UE"
  members := [⟨takesDisasterInformation.watch⟩, ⟨mayStoreDisasterList.watch⟩, ⟨readsDisasterResult.watch⟩]
  scenario := regAccepted5Scenario
  together := Or.inr (by decide +kernel)

def regAccepted6Scenario : List Event :=
  story 1000 "Accep6p0r0c0" (know [isUe, acceptHas "the paging indication for voice services bit"] ++ on takesAcceptFeatures [tellsVoicePaging] ++ ends)
  ++ story 1100 "Accep6p0r0c1" (know [isUe] ++ lack [acceptHas "the paging indication for voice services bit"] ++ on takesAcceptFeatures [tellsNoVoicePaging] ++ ends)
  ++ story 1200 "Accep6p0r0c2" (know [isUe, registrationRequestHad "support of LP-WUS disabling", acceptHas "an LP-WUS status"] ++ on takesAcceptFeatures [tellsLpWusStatus] ++ ends)
  ++ story 1300 "Accep6p0r0c3" (know [isUe, registrationRequestHad "support of LP-WUS disabling"] ++ lack [acceptHas "an LP-WUS status"] ++ on takesAcceptFeatures [tellsLpWusEnabled] ++ ends)
  ++ story 1400 "Accep6p0r0c4" (know [isUe, worksAsMbsr, acceptHas "an MBSR authorization"] ++ on takesAcceptFeatures [tellsMbsrStatus] ++ ends)
  ++ story 1500 "Accep6p0r1c0" (know [isUe, acceptHas "a truncated 5G-S-TMSI configuration"] ++ on takesAcceptFeatures [storesTruncation] ++ ends)
  ++ story 1600 "Accep6p0r1c1" (know [isUe, racsRequested, acceptHas "a UE radio capability ID"] ++ on takesAcceptFeatures [storesCapabilityId] ++ ends)
  ++ story 1700 "Accep6p0r1c2" (know [isUe, racsRequested, acceptHas "a UE radio capability ID deletion indication"] ++ on takesAcceptFeatures [deletesCapabilityIds, registersAfterIdDeletion] ++ ends)
  ++ story 1800 "Accep6p0r2c0" (know [isUe, acceptHas "a discontinuous coverage maximum time offset"] ++ on takesAcceptFeatures [replacesOffset] ++ ends)
  ++ story 1900 "Accep6p0r2c1" (know [isUe, acceptHas "an unavailability configuration"] ++ lack [storedCoverageUnknown] ++ on takesAcceptFeatures [readsDiscontinuous] ++ ends)
  ++ story 2000 "Accep6p0r2c2" (know [isUe, registrationRequestHad "support of the reconnection after a RAN timing synchronization status change", acceptHas "a reconnection request"] ++ on takesAcceptFeatures [followsReconnection] ++ ends)
  ++ story 2100 "Accep6p0r3c0" (know [isUe, acceptHas "an unavailability configuration", storedCoverageUnknown] ++ on takesAcceptFeatures [ignoresUnavailability] ++ ends)
  ++ story 2200 "Accep6p0r3c1" (know [isUe, acceptHas "an unavailability period duration"] ++ on takesAcceptFeatures [takesGivenDuration, keepsOwnDuration] ++ ends)
  ++ story 2300 "Accep6p0r3c2" (know [isUe, acceptHas "a start of the unavailability period"] ++ on takesAcceptFeatures [takesGivenStart, keepsOwnStart] ++ ends)
  ++ story 2400 "Accep6p0r4c0" (know [isUe, acceptHas "an access technology utilization control", over .gpp] ++ on takesAcceptFeatures [storesTechnologyControl] ++ ends)
  ++ story 2500 "Accep6p0r4c1" (know [isUe, registrationRequestHad "support of the access technology utilization control"] ++ lack [acceptHas "an access technology utilization control"] ++ on takesAcceptFeatures [deletesTechnologyControl] ++ ends)
  ++ story 2600 "Accep6p0r5c0" (know [isUe, registrationRequestHad "the CAA-level UAV ID"] ++ lack [acceptHas "a service-level-AA pending indication"] ++ on takesAcceptFeatures [holdsUuaaNotTriggered] ++ ends)
  ++ story 2700 "Accep6p0r6c0" (know [isUe, registrationRequestHad "the CAA-level UAV ID"] ++ lack [uuaaDone] ++ on waitsForUuaa [] [registersForUasAgain] ++ ends)
  ++ story 2800 "Accep6p0r6c1" (know [isUe, registrationRequestHad "the CAA-level UAV ID"] ++ lack [uuaaDoneWell] ++ on waitsForUuaa [] [opensUasSession] ++ ends)

def regAccepted6Subject : Subject where
  title := "Other features in the acceptance of an initial registration, at the UE"
  members := [⟨tellsLowerLayersAtAccept.watch⟩, ⟨takesIdentifiersAtAccept.watch⟩, ⟨takesCoverageInformation.watch⟩, ⟨mayChooseUnavailability.watch⟩, ⟨takesTechnologyControl.watch⟩, ⟨readsUasAnswer.watch⟩, ⟨waitsForUuaaEnd.watch⟩]
  scenario := regAccepted6Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
