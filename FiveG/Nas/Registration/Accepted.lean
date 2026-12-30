import FiveG.Nas.Registration.Vocabulary

/-! What the UE does with the REGISTRATION ACCEPT of an initial registration: states, counters, lists, acknowledgement, CAG and features (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def entersRegisteredAtAcceptCases : List StepCase :=
  [([], [], [resetsAttemptsAtAccept, ueEntersRegistered, setsUpdatedStatus]),
   ([forUpdate], [], [resetsServiceAttempts])]

/-- On the REGISTRATION ACCEPT, the UE resets the registration attempt counter, enters 5GMM-REGISTERED and sets the 5GS update status to 5U1 UPDATED. -/
abbrev entersRegisteredAtAccept : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase entersRegisteredAtAcceptCases
  demands x := x.done = true
  respected := { facts := [], deed := resetsAttemptsAtAccept, done := true }
  broken := { facts := [], deed := resetsAttemptsAtAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entersRegisteredAtAccept.watch : Watch entersRegisteredAtAccept where read := fun es => onlyAbout (entersRegisteredAtAcceptCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def resetsCountersAtAcceptCases : List StepCase :=
  [([], [acceptFromSnpn, registeredForDisasterNow, forUpdate], [resetsPlmnCounter, resetsPlmnN1Counter]),
   ([forUpdate], [acceptFromSnpn, disasterUpdate], [resetsPlmnCounter, resetsPlmnN1Counter]),
   ([over .gpp], [acceptFromSnpn, registeredForDisasterNow, forUpdate], [resetsInvalidGprs, resetsInvalidNonGprs]),
   ([forUpdate, over .gpp], [acceptFromSnpn, disasterUpdate], [resetsInvalidGprs, resetsInvalidNonGprs]),
   ([over .non], [acceptFromSnpn, registeredForDisasterNow, forUpdate], [resetsInvalidNon3gpp]),
   ([forUpdate, over .non], [acceptFromSnpn, disasterUpdate], [resetsInvalidNon3gpp]),
   ([registeredForDisasterNow], [acceptFromSnpn, forUpdate], [resetsDisasterCounter]),
   ([forUpdate, disasterUpdate], [acceptFromSnpn], [resetsDisasterCounter]),
   ([acceptFromSnpn], [], [resetsSnpnCounter]),
   ([acceptFromSnpn, over .gpp], [], [resetsInvalidEntry3gpp]),
   ([acceptFromSnpn, over .non], [], [resetsInvalidEntryNon3gpp])]

/-- From a PLMN, unless the registration is for disaster roaming, the UE resets for the access of the message the PLMN-specific attempt counter and the PLMN-specific N1 mode attempt counter, and the counters of the USIM considered invalid that belong to this access; for disaster roaming, the PLMN-specific attempt counter for the UE determined PLMN with disaster condition; from an SNPN, for the access of the message, the SNPN-specific attempt counter and the counter of the entry considered invalid. -/
abbrev resetsCountersAtAccept : Rule (Step takesAcceptCounters) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsCountersAtAcceptCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (acceptFromSnpn, false), (registeredForDisasterNow, false)], deed := resetsPlmnCounter, done := true }
  broken := { facts := [(forUpdate, false), (acceptFromSnpn, false), (registeredForDisasterNow, false)], deed := resetsPlmnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsCountersAtAccept.watch : Watch resetsCountersAtAccept where read := fun es => onlyAbout (resetsCountersAtAcceptCases.flatMap (·.2.2)) (ueSteps takesAcceptCounters .whole es)

def readsRegistrationResultCases : List StepCase :=
  [([acceptHas "the result 3GPP access"], [], [holdsRegistered3gpp]),
   ([acceptHas "the result 3GPP access", registeredOnOther, otherSameNetwork, over .gpp], [], [leavesNon3gpp]),
   ([acceptHas "the result non-3GPP access"], [], [holdsRegisteredNon3gpp]),
   ([acceptHas "the result non-3GPP access", registeredOnOther, otherSameNetwork, over .non], [], [leaves3gpp]),
   ([acceptHas "the result both accesses", registeredOnOther], [], [holdsRegisteredBoth]),
   ([acceptHas "the result both accesses"], [registeredOnOther], [holdsRegisteredHere])]

/-- The UE considers itself registered to the access or accesses that the registration result says. If it names one access while the UE is registered over the other one in the same PLMN or SNPN, the UE enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION with 5U2 NOT UPDATED over that other one. If it names both while the UE is not registered over the other access, the UE considers itself registered only to the access of the message. -/
abbrev readsRegistrationResult : Rule (Step takesAcceptResult) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase readsRegistrationResultCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "the result 3GPP access", true)], deed := holdsRegistered3gpp, done := true }
  broken := { facts := [(acceptHas "the result 3GPP access", true)], deed := holdsRegistered3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsRegistrationResult.watch : Watch readsRegistrationResult where read := fun es => onlyAbout (readsRegistrationResultCases.flatMap (·.2.2)) (ueSteps takesAcceptResult .whole es)

def notRegisteredToBothCases : List StepCase :=
  [([acceptHas "the result both accesses"], [registeredOnOther], [holdsRegisteredBoth])]

/-- If the result names both accesses while the UE is not registered over the other one, the UE does not consider itself registered to both. -/
abbrev notRegisteredToBoth : Rule (Step takesAcceptResult) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩, ⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notRegisteredToBothCases
  demands x := x.done = false
  respected := { facts := [(acceptHas "the result both accesses", true), (registeredOnOther, false)], deed := holdsRegisteredBoth, done := false }
  broken := { facts := [(acceptHas "the result both accesses", true), (registeredOnOther, false)], deed := holdsRegisteredBoth, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notRegisteredToBoth.watch : Watch notRegisteredToBoth where read := fun es => onlyAbout (notRegisteredToBothCases.flatMap (·.2.2)) (ueSteps takesAcceptResult .whole es)

def smsAllowedForBothCases : List StepCase :=
  [([gotOnBothSame], [], [smsForBoth])]

/-- If the UE is also registered over the other access to the same PLMN, the SMS allowed value of the REGISTRATION ACCEPT applies to both accesses. -/
abbrev smsAllowedForBoth : Rule (Step takesAcceptResult) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smsAllowedForBothCases
  demands x := x.done = true
  respected := { facts := [(gotOnBothSame, true)], deed := smsForBoth, done := true }
  broken := { facts := [(gotOnBothSame, true)], deed := smsForBoth, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsAllowedForBoth.watch : Watch smsAllowedForBoth where read := fun es => onlyAbout (smsAllowedForBothCases.flatMap (·.2.2)) (ueSteps takesAcceptResult .whole es)

def takesAreaGivenCases : List StepCase :=
  [([acceptHas "a TAI list"], [acceptHas "all the PLMN as registration area"], [replacesTaiList]),
   ([acceptHas "all the PLMN as registration area"], [], [takesWholePlmn]),
   ([acceptHas "service area restrictions"], [], [followsServiceArea])]

/-- The UE replaces its TAI list with the one received or, told that all the PLMN is the registration area, treats all TAIs of the current PLMN as this area and deletes its old list. It follows the service area restrictions received. -/
abbrev takesAreaGiven : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesAreaGivenCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a TAI list", true), (acceptHas "all the PLMN as registration area", false)], deed := replacesTaiList, done := true }
  broken := { facts := [(acceptHas "a TAI list", true), (acceptHas "all the PLMN as registration area", false)], deed := replacesTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesAreaGiven.watch : Watch takesAreaGiven where read := fun es => onlyAbout (takesAreaGivenCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def takesEquivalentNetworksCases : List StepCase :=
  [([acceptHas "a list of equivalent PLMNs"], [acceptFromSnpn], [takesEquivalentPlmns]),
   ([acceptHas "a list of equivalent PLMNs"], [acceptFromSnpn, registersForEmergency, registeredForDisasterNow, forUpdate], [leavesOutForbiddenPlmns]),
   ([forUpdate, acceptHas "a list of equivalent PLMNs"], [acceptFromSnpn, hasEmergencySession, disasterUpdate], [leavesOutForbiddenPlmns]),
   ([], [acceptFromSnpn, acceptHas "a list of equivalent PLMNs"], [deletesEquivalentPlmns]),
   ([acceptFromSnpn, acceptHas "a list of equivalent SNPNs"], [], [takesEquivalentSnpns]),
   ([acceptFromSnpn, acceptHas "a list of equivalent SNPNs"], [registersForEmergency, registeringForOnboarding, localizedSnpn, forUpdate], [leavesOutForbiddenSnpns]),
   ([forUpdate, acceptFromSnpn, acceptHas "a list of equivalent SNPNs"], [hasEmergencySession, registeredForOnboarding, localizedSnpn], [leavesOutForbiddenSnpns]),
   ([acceptFromSnpn, acceptHas "a list of equivalent SNPNs", localizedSnpn], [registersForEmergency, registeringForOnboarding, forUpdate], [leavesOutForbiddenLocalized]),
   ([forUpdate, acceptFromSnpn, acceptHas "a list of equivalent SNPNs", localizedSnpn], [hasEmergencySession, registeredForOnboarding], [leavesOutForbiddenLocalized]),
   ([acceptFromSnpn], [acceptHas "a list of equivalent SNPNs"], [deletesEquivalentSnpns])]

/-- At each REGISTRATION ACCEPT, the UE replaces its list of equivalent PLMNs, or SNPNs, with the one received and the registered network added, or deletes it if none came. It removes forbidden PLMNs, unless the registration is for emergency or disaster roaming services; and forbidden SNPNs, of the lists for localized services in an SNPN selected for them, unless it is for emergency services or onboarding services in SNPN. -/
abbrev takesEquivalentNetworks : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesEquivalentNetworksCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a list of equivalent PLMNs", true), (acceptFromSnpn, false)], deed := takesEquivalentPlmns, done := true }
  broken := { facts := [(acceptHas "a list of equivalent PLMNs", true), (acceptFromSnpn, false)], deed := takesEquivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesEquivalentNetworks.watch : Watch takesEquivalentNetworks where read := fun es => onlyAbout (takesEquivalentNetworksCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def unforbidsAcceptingPlmnCases : List StepCase :=
  [([plmnIsForbidden], [acceptFromSnpn, registersForEmergency, registeredForDisasterNow, forUpdate], [unforbidsPlmn]),
   ([forUpdate, plmnIsForbidden], [acceptFromSnpn, registeredForEmergency, disasterUpdate], [unforbidsPlmn]),
   ([registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming", plmnIsForbidden], [forUpdate], [unforbidsPlmn]),
   ([forUpdate, disasterUpdate, acceptHas "the result that it is not for disaster roaming", plmnIsForbidden], [], [unforbidsPlmn])]

/-- If the registered PLMN is in the forbidden PLMN list, the UE deletes it there, unless the registration is for emergency services or the UE is registered for disaster roaming services; it does so too if a request for disaster roaming was accepted as a registration not for disaster roaming. -/
abbrev unforbidsAcceptingPlmn : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unforbidsAcceptingPlmnCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (plmnIsForbidden, true), (acceptFromSnpn, false), (registersForEmergency, false), (registeredForDisasterNow, false)], deed := unforbidsPlmn, done := true }
  broken := { facts := [(forUpdate, false), (plmnIsForbidden, true), (acceptFromSnpn, false), (registersForEmergency, false), (registeredForDisasterNow, false)], deed := unforbidsPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unforbidsAcceptingPlmn.watch : Watch unforbidsAcceptingPlmn where read := fun es => onlyAbout (unforbidsAcceptingPlmnCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def takesLadnCases : List StepCase :=
  [([acceptHas "LADN information"], [], [storesLadnInfo]),
   ([acceptHas "extended LADN information"], [], [storesExtendedLadn]),
   ([askedLadnMissing], [], [holdsLadnAway])]

/-- The UE stores the LADN and extended LADN information received, and considers the LADN DNNs that it asked for and that neither has as not available in the current registration area. -/
abbrev takesLadn : Rule (Step takesAcceptLists) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesLadnCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "LADN information", true)], deed := storesLadnInfo, done := true }
  broken := { facts := [(acceptHas "LADN information", true)], deed := storesLadnInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesLadn.watch : Watch takesLadn where read := fun es => onlyAbout (takesLadnCases.flatMap (·.2.2)) (ueSteps takesAcceptLists .whole es)

def acknowledgesAcceptCases : List StepCase :=
  [([acceptHas "a 5G-GUTI"], [], [sendsInitialComplete]),
   ([acceptHas "the network slicing subscription change"], [], [sendsInitialComplete]),
   ([acceptHas "a new configured NSSAI"], [], [sendsInitialComplete]),
   ([acceptHas "new NSSRG information"], [], [sendsInitialComplete]),
   ([acceptHas "an alternative NSSAI"], [], [sendsInitialComplete]),
   ([acceptHas "new S-NSSAI location validity information"], [], [sendsInitialComplete]),
   ([acceptHas "new S-NSSAI time validity information"], [], [sendsInitialComplete]),
   ([acceptHas "an on-demand NSSAI"], [], [sendsInitialComplete]),
   ([acceptHas "an updated slice deregistration inactivity timer value"], [], [sendsInitialComplete]),
   ([registrationRequestHad "the RCMAN bit", acceptHas "NSAG information"], [], [sendsInitialComplete]),
   ([acceptHas "operator-defined access category definitions"], [], [sendsInitialComplete]),
   ([acceptHas "an extended emergency number list"], [], [sendsInitialComplete]),
   ([acceptHas "a CAG information list"], [], [sendsInitialComplete]),
   ([registrationRequestHad "the RCMAP bit", acceptHas "negotiated PEIPS assistance information"], [], [sendsInitialComplete]),
   ([registrationRequestHad "support of LP-WUSPS assistance information", acceptHas "negotiated LP-WUSPS assistance information"], [], [sendsInitialComplete]),
   ([registrationRequestHad "support of LP-WUS disabling", acceptHas "an LP-WUS status"], [], [sendsInitialComplete]),
   ([acceptHas "a UE radio capability ID"], [], [sendsInitialComplete]),
   ([acceptHas "a UE radio capability ID deletion indication"], [], [sendsInitialComplete]),
   ([acceptHas "a truncated 5G-S-TMSI configuration"], [], [sendsInitialComplete]),
   ([registrationRequestHad "the CAA-level UAV ID", acceptHas "a service-level-AA pending indication"], [], [sendsInitialComplete])]

/-- The UE answers with REGISTRATION COMPLETE when the REGISTRATION ACCEPT has something that it has to acknowledge: a 5G-GUTI, slicing information, operator-defined access categories, emergency numbers, CAG information, assistance information, LP-WUS status, radio capability ID or its deletion, truncated 5G-S-TMSI configuration; the NSAG information and PEIPS assistance information if it said that it acknowledges them; and the service-level-AA pending indication if it gave its CAA-level UAV ID. -/
abbrev acknowledgesAccept : Rule (Step owesComplete) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acknowledgesAcceptCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a 5G-GUTI", true)], deed := sendsInitialComplete, done := true }
  broken := { facts := [(acceptHas "a 5G-GUTI", true)], deed := sendsInitialComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesAccept.watch : Watch acknowledgesAccept where read := fun es => onlyAbout (acknowledgesAcceptCases.flatMap (·.2.2)) (ueSteps owesComplete .whole es)

def takesNewGutiAtAcceptCases : List StepCase :=
  [([acceptHas "a 5G-GUTI", runsT3519], [], [stopsT3519Now]),
   ([acceptHas "a 5G-GUTI"], [], [deletesStoredSuci]),
   ([acceptHas "a 5G-GUTI", over .non, gotOnBothSame], [], [givesGutiToLower])]

/-- With a 5G-GUTI in the REGISTRATION ACCEPT, the UE stops T3519 if it runs and deletes any stored SUCI; if the message came over non-3GPP access and the UE is in 5GMM-REGISTERED over both accesses in the same PLMN, it gives the 5G-GUTI to the lower layer of 3GPP access. -/
abbrev takesNewGutiAtAccept : Rule (Step takesInitialAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNewGutiAtAcceptCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a 5G-GUTI", true), (runsT3519, true)], deed := stopsT3519Now, done := true }
  broken := { facts := [(acceptHas "a 5G-GUTI", true), (runsT3519, true)], deed := stopsT3519Now, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewGutiAtAccept.watch : Watch takesNewGutiAtAccept where read := fun es => onlyAbout (takesNewGutiAtAcceptCases.flatMap (·.2.2)) (ueSteps takesInitialAccept .whole es)

def movesForCagCases : List StepCase :=
  [([registrationRequestHad "the CAG bit", acceptHas "a CAG information list"], [], [storesCagAsAnnexC]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell], [cellCagAuthorized, onlyViaCag], [searchesCellForCag]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag, someCagAuthorized], [cellCagAuthorized], [searchesCellForCag]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag], [cellCagAuthorized, someCagAuthorized, registersForEmergency, movesEmergencySession, forUpdate], [selectsPlmnForCag]),
   ([forUpdate, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag], [cellCagAuthorized, someCagAuthorized, hasEmergencySession], [selectsPlmnForCag]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag, someCagAuthorized], [viaCagCell], [searchesCellForCag]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag], [viaCagCell, someCagAuthorized, registersForEmergency, movesEmergencySession, forUpdate], [selectsPlmnForCag]),
   ([forUpdate, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag], [viaCagCell, someCagAuthorized, hasEmergencySession], [selectsPlmnForCag]),
   ([registrationRequestHad "the CAG bit", acceptHas "a CAG information list", viaCagCell], [entryForPlmn], [searchesCellForCag]),
   ([forUpdate, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, viaCagCell, onlyViaCag, hasEmergencySession], [cellCagAuthorized, someCagAuthorized], [releasesNonEmergencyCag]),
   ([forUpdate, registrationRequestHad "the CAG bit", acceptHas "a CAG information list", entryForPlmn, onlyViaCag, hasEmergencySession], [viaCagCell, someCagAuthorized], [releasesNonEmergencyCag])]

/-- A UE that set the CAG bit stores the CAG information list received as annex C says. If this does not let it stay in its cell, it searches for a suitable cell in 5GMM-REGISTERED.LIMITED-SERVICE: in a CAG cell without entry for the registered PLMN, or whose CAG-IDs are not authorized when the UE is not limited to CAG cells or some CAG-ID is authorized; in a non-CAG cell, when the UE is limited to CAG cells and some CAG-ID is authorized. If it is limited to CAG cells and no CAG-ID is authorized, it selects a PLMN in 5GMM-REGISTERED.PLMN-SEARCH, unless it registers for emergency services or to hand over an emergency PDU session. -/
abbrev movesForCag : Rule (Step takesAcceptCag) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase movesForCagCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "the CAG bit", true), (acceptHas "a CAG information list", true)], deed := storesCagAsAnnexC, done := true }
  broken := { facts := [(registrationRequestHad "the CAG bit", true), (acceptHas "a CAG information list", true)], deed := storesCagAsAnnexC, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movesForCag.watch : Watch movesForCag where read := fun es => onlyAbout (movesForCagCases.flatMap (·.2.2)) (ueSteps takesAcceptCag .whole es)

def usesTimersGivenCases : List StepCase :=
  [([acceptHas "a T3512 value"], [], [usesT3512Given]),
   ([acceptHas "a T3324 value"], [], [usesT3324Given]),
   ([acceptHas "a non-3GPP de-registration timer value"], [], [usesNon3gppTimerGiven])]

/-- The UE uses the T3512, T3324 and non-3GPP de-registration timer values received. -/
abbrev usesTimersGiven : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesTimersGivenCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a T3512 value", true)], deed := usesT3512Given, done := true }
  broken := { facts := [(acceptHas "a T3512 value", true)], deed := usesT3512Given, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesTimersGiven.watch : Watch usesTimersGiven where read := fun es => onlyAbout (usesTimersGivenCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def takesServiceGapCases : List StepCase :=
  [([registrationRequestHad "support of service gap control", acceptHas "a T3447 value"], [], [takesT3447Given]),
   ([registrationRequestHad "support of service gap control"], [acceptHas "a T3447 value"], [erasesT3447]),
   ([registrationRequestHad "support of service gap control", runsT3447Now], [acceptHas "a T3447 value"], [stopsT3447Here])]

/-- A UE that indicated support for service gap control stores the T3447 value received in place of the former one and uses it at the next start; if none came, it erases the stored one and stops T3447 if it runs. -/
abbrev takesServiceGap : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesServiceGapCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "support of service gap control", true), (acceptHas "a T3447 value", true)], deed := takesT3447Given, done := true }
  broken := { facts := [(registrationRequestHad "support of service gap control", true), (acceptHas "a T3447 value", true)], deed := takesT3447Given, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesServiceGap.watch : Watch takesServiceGap where read := fun es => onlyAbout (takesServiceGapCases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def takesT3448Cases : List StepCase :=
  [([acceptHas "a T3448 value", t3448ToUse, runsT3448Now], [], [stopsT3448Here]),
   ([acceptHas "a T3448 value", t3448ToUse], [], [startsT3448Given]),
   ([acceptHas "a T3448 value", usesControlPlane], [t3448ToUse], [ignoresT3448])]

/-- With a T3448 value that is neither zero nor deactivated, the UE stops T3448 if it runs and starts it with this value. With zero or deactivated, a UE that uses 5GS services with control plane CIoT 5GS optimization goes on as if it had not come. -/
abbrev takesT3448 : Rule (Step takesAcceptTimers) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesT3448Cases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a T3448 value", true), (t3448ToUse, true), (runsT3448Now, true)], deed := stopsT3448Here, done := true }
  broken := { facts := [(acceptHas "a T3448 value", true), (t3448ToUse, true), (runsT3448Now, true)], deed := stopsT3448Here, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesT3448.watch : Watch takesT3448 where read := fun es => onlyAbout (takesT3448Cases.flatMap (·.2.2)) (ueSteps takesAcceptTimers .whole es)

def takesDisasterInformationCases : List StepCase :=
  [([registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a list of PLMNs to be used in disaster condition"], [], [replacesDisasterPlmns]),
   ([registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a disaster roaming wait range"], [], [takesRoamingRange]),
   ([registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a disaster return wait range"], [], [takesReturnRange])]

/-- A UE that supports MINT, MINT-EPS or both deletes its stored list of PLMNs to be used in disaster condition when a new one comes, and replaces its disaster roaming and return wait ranges with those that come. -/
abbrev takesDisasterInformation : Rule (Step takesAcceptDisaster) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesDisasterInformationCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "support of MINT or MINT-EPS", true), (acceptHas "a list of PLMNs to be used in disaster condition", true)], deed := replacesDisasterPlmns, done := true }
  broken := { facts := [(registrationRequestHad "support of MINT or MINT-EPS", true), (acceptHas "a list of PLMNs to be used in disaster condition", true)], deed := replacesDisasterPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesDisasterInformation.watch : Watch takesDisasterInformation where read := fun es => onlyAbout (takesDisasterInformationCases.flatMap (·.2.2)) (ueSteps takesAcceptDisaster .whole es)

def mayStoreDisasterListCases : List StepCase :=
  [([registrationRequestHad "support of MINT or MINT-EPS", acceptHas "a list of PLMNs to be used in disaster condition"], [], [storesDisasterPlmns])]

/-- A UE that supports MINT, MINT-EPS or both may store the list of PLMNs to be used in disaster condition received. -/
abbrev mayStoreDisasterList : Rule (Step takesAcceptDisaster) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStoreDisasterListCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "support of MINT or MINT-EPS", true), (acceptHas "a list of PLMNs to be used in disaster condition", true)], deed := storesDisasterPlmns, done := true }
  broken := { facts := [(registrationRequestHad "support of MINT or MINT-EPS", true), (acceptHas "a list of PLMNs to be used in disaster condition", true)], deed := storesDisasterPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreDisasterList.watch : Watch mayStoreDisasterList where read := fun es => onlyAbout (mayStoreDisasterListCases.flatMap (·.2.2)) (ueSteps takesAcceptDisaster .whole es)

def readsDisasterResultCases : List StepCase :=
  [([registeredForDisasterNow, acceptHas "the result without additional information on disaster roaming"], [forUpdate], [holdsDisasterRegistration]),
   ([forUpdate, disasterUpdate, acceptHas "the result without additional information on disaster roaming"], [], [holdsDisasterRegistration]),
   ([registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming"], [forUpdate], [holdsNormalRegistration]),
   ([forUpdate, disasterUpdate, acceptHas "the result that it is not for disaster roaming"], [], [holdsNormalRegistration]),
   ([registeredForDisasterNow, acceptHas "the result that it is not for disaster roaming", supportsS1], [forUpdate], [registersToSayS1]),
   ([forUpdate, disasterUpdate, acceptHas "the result that it is not for disaster roaming", supportsS1], [], [registersToSayS1])]

/-- After a request for disaster roaming, the UE considers itself registered for disaster roaming services if the result has no additional information, or for normal service if it says that the registration is not for disaster roaming; in this case, supporting S1 mode, it initiates a registration for mobility and periodic registration update to say so. -/
abbrev readsDisasterResult : Rule (Step takesAcceptDisaster) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase readsDisasterResultCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (registeredForDisasterNow, true), (acceptHas "the result without additional information on disaster roaming", true)], deed := holdsDisasterRegistration, done := true }
  broken := { facts := [(forUpdate, false), (registeredForDisasterNow, true), (acceptHas "the result without additional information on disaster roaming", true)], deed := holdsDisasterRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsDisasterResult.watch : Watch readsDisasterResult where read := fun es => onlyAbout (readsDisasterResultCases.flatMap (·.2.2)) (ueSteps takesAcceptDisaster .whole es)

def tellsLowerLayersAtAcceptCases : List StepCase :=
  [([acceptHas "the paging indication for voice services bit"], [], [tellsVoicePaging]),
   ([], [acceptHas "the paging indication for voice services bit"], [tellsNoVoicePaging]),
   ([registrationRequestHad "support of LP-WUS disabling", acceptHas "an LP-WUS status"], [], [tellsLpWusStatus]),
   ([registrationRequestHad "support of LP-WUS disabling"], [acceptHas "an LP-WUS status"], [tellsLpWusEnabled]),
   ([worksAsMbsr, acceptHas "an MBSR authorization"], [], [tellsMbsrStatus])]

/-- A UE that supports LP-WUS disabling tells the lower layers the LP-WUS status received, or that LP-WUS is enabled if none came. It tells them whether the paging indication for voice services is supported, as the bit received says and otherwise not. Operating as MBSR, it tells them the MBSR authorization received. -/
abbrev tellsLowerLayersAtAccept : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsLowerLayersAtAcceptCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "the paging indication for voice services bit", true)], deed := tellsVoicePaging, done := true }
  broken := { facts := [(acceptHas "the paging indication for voice services bit", true)], deed := tellsVoicePaging, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsLowerLayersAtAccept.watch : Watch tellsLowerLayersAtAccept where read := fun es => onlyAbout (tellsLowerLayersAtAcceptCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def takesIdentifiersAtAcceptCases : List StepCase :=
  [([acceptHas "a truncated 5G-S-TMSI configuration"], [], [storesTruncation]),
   ([racsRequested, acceptHas "a UE radio capability ID"], [], [storesCapabilityId]),
   ([racsRequested, acceptHas "a UE radio capability ID deletion indication"], [], [deletesCapabilityIds, registersAfterIdDeletion])]

/-- The UE stores the truncated 5G-S-TMSI configuration received. Out of NB-N1 mode, having set the RACS bit, it stores the UE radio capability ID received or, asked to delete those that the network assigned, deletes them and registers again for mobility and periodic update after the completion. -/
abbrev takesIdentifiersAtAccept : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesIdentifiersAtAcceptCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a truncated 5G-S-TMSI configuration", true)], deed := storesTruncation, done := true }
  broken := { facts := [(acceptHas "a truncated 5G-S-TMSI configuration", true)], deed := storesTruncation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesIdentifiersAtAccept.watch : Watch takesIdentifiersAtAccept where read := fun es => onlyAbout (takesIdentifiersAtAcceptCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def takesCoverageInformationCases : List StepCase :=
  [([acceptHas "a discontinuous coverage maximum time offset"], [], [replacesOffset]),
   ([acceptHas "an unavailability configuration"], [storedCoverageUnknown], [readsDiscontinuous]),
   ([registrationRequestHad "support of the reconnection after a RAN timing synchronization status change", acceptHas "a reconnection request"], [], [followsReconnection])]

/-- The UE replaces the discontinuous coverage maximum time offset with the latest one received for the same satellite access technology and PLMN; it takes an Unavailability configuration IE as about unavailability due to discontinuous coverage, if it implements this type; a UE that supports it follows a request for reconnection. -/
abbrev takesCoverageInformation : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesCoverageInformationCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a discontinuous coverage maximum time offset", true)], deed := replacesOffset, done := true }
  broken := { facts := [(acceptHas "a discontinuous coverage maximum time offset", true)], deed := replacesOffset, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesCoverageInformation.watch : Watch takesCoverageInformation where read := fun es => onlyAbout (takesCoverageInformationCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def mayChooseUnavailabilityCases : List StepCase :=
  [([acceptHas "an unavailability configuration", storedCoverageUnknown], [], [ignoresUnavailability]),
   ([acceptHas "an unavailability period duration"], [], [takesGivenDuration, keepsOwnDuration]),
   ([acceptHas "a start of the unavailability period"], [], [takesGivenStart, keepsOwnStart])]

/-- A UE that does not implement the unavailability due to discontinuous coverage may ignore the Unavailability configuration IE. Given a duration or a start of the unavailability period, the UE may use it instead of its own, or its own. -/
abbrev mayChooseUnavailability : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayChooseUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "an unavailability configuration", true), (storedCoverageUnknown, true)], deed := ignoresUnavailability, done := true }
  broken := { facts := [(acceptHas "an unavailability configuration", true), (storedCoverageUnknown, true)], deed := ignoresUnavailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChooseUnavailability.watch : Watch mayChooseUnavailability where read := fun es => onlyAbout (mayChooseUnavailabilityCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def takesTechnologyControlCases : List StepCase :=
  [([acceptHas "an access technology utilization control", over .gpp], [], [storesTechnologyControl]),
   ([registrationRequestHad "support of the access technology utilization control"], [acceptHas "an access technology utilization control"], [deletesTechnologyControl])]

/-- The UE stores the access technology utilization control received over 3GPP access with the current PLMN; having indicated its support, it deletes what it has for the current PLMN if none came. -/
abbrev takesTechnologyControl : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesTechnologyControlCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "an access technology utilization control", true), (over .gpp, true)], deed := storesTechnologyControl, done := true }
  broken := { facts := [(acceptHas "an access technology utilization control", true), (over .gpp, true)], deed := storesTechnologyControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesTechnologyControl.watch : Watch takesTechnologyControl where read := fun es => onlyAbout (takesTechnologyControlCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def readsUasAnswerCases : List StepCase :=
  [([registrationRequestHad "the CAA-level UAV ID"], [acceptHas "a service-level-AA pending indication"], [holdsUuaaNotTriggered])]

/-- A UE that gave its CAA-level UAV ID and gets no service-level-AA pending indication considers that the UUAA-MM procedure is not triggered. -/
abbrev readsUasAnswer : Rule (Step takesAcceptFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase readsUasAnswerCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (acceptHas "a service-level-AA pending indication", false)], deed := holdsUuaaNotTriggered, done := true }
  broken := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (acceptHas "a service-level-AA pending indication", false)], deed := holdsUuaaNotTriggered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsUasAnswer.watch : Watch readsUasAnswer where read := fun es => onlyAbout (readsUasAnswerCases.flatMap (·.2.2)) (ueSteps takesAcceptFeatures .whole es)

def waitsForUuaaEndCases : List StepCase :=
  [([registrationRequestHad "the CAA-level UAV ID"], [uuaaDone], [registersForUasAgain]),
   ([registrationRequestHad "the CAA-level UAV ID"], [uuaaDoneWell], [opensUasSession])]

/-- A UE that gave its CAA-level UAV ID and got the service-level-AA pending indication attempts neither another registration for UAS services until the UUAA-MM procedure is completed, nor a PDU session for USS or C2 communication until it is completed successfully. -/
abbrev waitsForUuaaEnd : Rule (Step waitsForUuaa) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsForUuaaEndCases
  demands x := x.done = false
  respected := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (uuaaDone, false)], deed := registersForUasAgain, done := false }
  broken := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (uuaaDone, false)], deed := registersForUasAgain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForUuaaEnd.watch : Watch waitsForUuaaEnd where read := fun es => onlyAbout (waitsForUuaaEndCases.flatMap (·.2.2)) (ueSteps waitsForUuaa .whole es)

end FiveG.Nas
