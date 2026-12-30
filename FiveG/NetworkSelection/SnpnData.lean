import FiveG.NetworkSelection.Reading

/-! What the ME holds for SNPNs: the "list of subscriber data", the parameters of the PLMN subscription, and the lists of forbidden SNPNs and areas (23.122 3.2, 4.9.3.0). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## The "list of subscriber data" -/

def localizedItem : List String := [localizedParameters]
/-- What the USIM holds instead of the entry when the subscribed SNPN uses EAP-AKA' or 5G AKA. -/
def heldByUsim : List String := [subscriberIdentifier, snpnCredentials, routingIndicator, protectionScheme]
/-- The options of an entry, and what the phone then supports. -/
def entryOptions : List (String × List Act) :=
  [(mskIndication, [supportsCredentialsHolder]), (routingIndicator, []), (protectionScheme, []), (accessControlConfiguration, []), (urspRules, []), (defaultNssai, []), (selectionParameters, [supportsCredentialsHolder]),
   (localizedParameters, [supportsCredentialsHolder, supportsLocalizedServices]), (steeringExpected, [supportsCredentialsHolder]), (warningsSubscribed, []), (warningsOthers, [])]
/-- Those of the PLMN subscription. -/
def subscriptionOptions : List (String × List Act) := [(selectionParameters, []), (localizedParameters, [supportsLocalizedServices]), (urspRules, []), (steeringExpected, [])]
def allEntryItems : List String := [subscriberIdentifier, snpnCredentials, homeKeyAndIdentifier, subscribedIdentity] ++ entryOptions.map (·.1)
/-- The entry cannot hold this item: the USIM does, or the phone lacks the support that the item needs. The indication to use MSK is part of the credentials. -/
def entryExcludes (known : List Act) (item : String) : Bool := (known.contains akaForSubscribed && (mskIndication :: heldByUsim).contains item) || !((entryOptions.lookup item).getD []).all known.contains

/-- Each entry of the "list of subscriber data" consists of the SNPN identity of the subscribed SNPN and, except when this SNPN uses EAP-AKA' or 5G AKA, of a subscriber identifier in the form of a SUPI of the format "network specific identifier" or "IMSI", and of credentials. If it has a protection scheme identifier that is not set to "null-scheme", it also contains the home network public key and its identifier. -/
abbrev entryHoldsWhatItMust : Rule (IdleDeed (allEntryItems.map entryHolds)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = entryHolds subscribedIdentity ∨ (¬ x.is akaForSubscribed ∧ (x.deed = entryHolds subscriberIdentifier ∨ x.deed = entryHolds snpnCredentials ∨ (x.deed = entryHolds homeKeyAndIdentifier ∧ x.is schemeNotNull)))
  demands x := x.done = true
  respected := { deed := entryHolds subscribedIdentity }
  broken := { deed := entryHolds subscribedIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryHoldsWhatItMust.watch : Watch entryHoldsWhatItMust where read := occasions (allEntryItems.map entryHolds)

/-- When the subscribed SNPN uses EAP-AKA' or 5G AKA, the entry holds no subscriber identifier, credentials, routing indicator nor protection scheme identifier. An indication to use MSK, SNPN selection parameters, and an indication to expect the steering of roaming information are only there if the phone supports access to an SNPN using credentials from a credentials holder; the parameters for localized services only if it also supports access to an SNPN providing access for them. -/
abbrev entryHoldsNothingElse : Rule (IdleDeed (allEntryItems.map entryHolds)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := entryExcludes x.known x.deed.name = true
  demands x := x.done = false
  respected := { deed := entryHolds snpnCredentials, done := false, known := [akaForSubscribed] }
  broken := { deed := entryHolds snpnCredentials, known := [akaForSubscribed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryHoldsNothingElse.watch : Watch entryHoldsNothingElse where read := occasions (allEntryItems.map entryHolds)

/-- As options, an entry holds: a routing indicator and the protection scheme identifier, except when the subscribed SNPN uses EAP-AKA' or 5G AKA; the unified access control configuration with the access identities; sets of URSP rules; the default configured NSSAI; the indications of whether to ignore warning messages in the subscribed and in non-subscribed SNPNs; and, if the phone supports access to an SNPN using credentials from a credentials holder, the indication to use MSK, the SNPN selection parameters, with those for localized services if it supports access to an SNPN providing access for them, and the indication to expect the steering of roaming information. -/
abbrev entryOptionsAllowed : Rule (IdleDeed (allEntryItems.map entryHolds)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (entryOptions.lookup x.deed.name).isSome = true ∧ entryExcludes x.known x.deed.name = false
  demands x := x.done = true
  respected := { deed := entryHolds defaultNssai }
  broken := { deed := entryHolds defaultNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryOptionsAllowed.watch : Watch entryOptionsAllowed where read := occasions (allEntryItems.map entryHolds)

/-- If the phone has a USIM with a PLMN subscription, the ME may be configured, for this subscription, with the SNPN selection parameters, with those for localized services if it supports access to an SNPN providing access for them, with sets of URSP rules, and with an indication to expect the steering of roaming information. -/
abbrev optionsOfPlmnSubscription : Rule (IdleDeed (subscriptionOptions.map fun r => forSubscriptionHolds r.1)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is hasPlmnSubscription ∧ ((subscriptionOptions.lookup x.deed.name).getD []).all x.is = true
  demands x := x.done = true
  respected := { deed := forSubscriptionHolds selectionParameters, known := [hasPlmnSubscription] }
  broken := { deed := forSubscriptionHolds selectionParameters, done := false, known := [hasPlmnSubscription] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOfPlmnSubscription.watch : Watch optionsOfPlmnSubscription where read := occasions (subscriptionOptions.map fun r => forSubscriptionHolds r.1)

/-- An entry of a list of preferred SNPNs or GINs for access for localized services in SNPN contains an SNPN identity or a GIN, and validity information, which consists of time validity information with one or more time periods and, as an option, location validity information with one or more location information. Location assistance information is optional. -/
abbrev localizedEntryHolds : Rule LocalizedEntry where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.named = true ∧ (x.periods.any fun n => decide (1 ≤ n)) = true ∧ (x.places.all fun n => decide (1 ≤ n)) = true
  respected := { periods := some 1 }
  broken := { places := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedEntryHolds.watch : Watch localizedEntryHolds where read := carried "holds the entry for localized services in SNPN"

/-- Validity information is met if at least one time period matches the current time of the phone and, when location validity information is available, at least one location information matches its current location. Otherwise it is not met. -/
abbrev validityIsMet : Rule ValidityReading where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.met = ((x.periods.any fun p => decide (p.1 ≤ x.now) && decide (x.now ≤ p.2)) && x.places.all (·.any x.here.contains))
  respected := { periods := [(10, 20)], now := 15, places := some [1, 2], here := [2], met := true }
  broken := { periods := [(10, 20)], now := 15, places := some [1, 2], here := [3], met := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityIsMet.watch : Watch validityIsMet where read := carried "decides whether the validity information is met"

/-- Access identity 11 or 15, if configured, is applicable only in the subscribed SNPN; 12, 13 or 14 also, if the MCC of the subscribed SNPN is not 999, in the non-subscribed SNPNs of the same country; 1 or 2 also in an SNPN equivalent to the subscribed one. -/
abbrev accessIdentitiesApply : Rule (IdleDeed ([1, 2, 11, 12, 13, 14, 15].map appliesAccessIdentity)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ ¬ x.is plmnSubscriptionSelected ∧ x.done = true
  demands x := x.is inSubscribedSnpn ∨ (x.is sameCountryAsSubscribed ∧ ¬ x.is subscribedMcc999 ∧ x.deed ∉ [11, 15].map appliesAccessIdentity) ∨ (x.is equivalentToSubscribed ∧ x.deed ∈ [1, 2].map appliesAccessIdentity)
  respected := { deed := appliesAccessIdentity 12, known := [snpnMode, sameCountryAsSubscribed] }
  broken := { deed := appliesAccessIdentity 11, known := [snpnMode, sameCountryAsSubscribed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessIdentitiesApply.watch : Watch accessIdentitiesApply where read := occasions ([1, 2, 11, 12, 13, 14, 15].map appliesAccessIdentity)

/-- A phone that supports onboarding services in SNPN is pre-configured with default UE credentials for primary authentication. -/
abbrev onboardingCredentialsHeld : Rule (IdleDeed [holdsDefaultCredentials]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsOnboarding
  demands x := x.done = true
  respected := { deed := holdsDefaultCredentials, known := [supportsOnboarding] }
  broken := { deed := holdsDefaultCredentials, done := false, known := [supportsOnboarding] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingCredentialsHeld.watch : Watch onboardingCredentialsHeld where read := occasions [holdsDefaultCredentials]

/-- It may be pre-configured with onboarding SNPN selection information. -/
abbrev onboardingInformationHeld : Rule (IdleDeed [holdsOnboardingInformation]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is supportsOnboarding
  demands x := x.done = true
  respected := { deed := holdsOnboardingInformation, known := [supportsOnboarding] }
  broken := { deed := holdsOnboardingInformation, done := false, known := [supportsOnboarding] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingInformationHeld.watch : Watch onboardingInformationHeld where read := occasions [holdsOnboardingInformation]

def subscriberDataScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, entryHolds subscribedIdentity)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, akaForSubscribed), (.omission, entryHolds snpnCredentials)] ++
  story 6 "ue 3" [(.fact, isUe), (.deed, entryHolds defaultNssai)] ++
  story 8 "ue 4" [(.fact, isUe), (.fact, hasPlmnSubscription), (.deed, forSubscriptionHolds selectionParameters)] ++
  story 11 "ue 5" [(.fact, isUe), (.fact, snpnMode), (.fact, sameCountryAsSubscribed), (.deed, appliesAccessIdentity 12)] ++
  story 15 "ue 6" [(.fact, isUe), (.fact, supportsOnboarding), (.deed, holdsDefaultCredentials)] ++
  story 18 "ue 7" [(.fact, isUe), (.fact, supportsOnboarding), (.deed, holdsOnboardingInformation)] ++
  story 21 "ue 8" [(.deed, holdsLocalizedEntry { periods := some 1 })] ++
  story 22 "ue 9" [(.deed, decidesValidity { periods := [(10, 20)], now := 15, met := true })]

def subscriberDataSubject : Subject where
  title := "23.122: list of subscriber data"
  members := [⟨localizedEntryHolds.watch⟩, ⟨validityIsMet.watch⟩, ⟨entryHoldsWhatItMust.watch⟩, ⟨entryHoldsNothingElse.watch⟩,
    ⟨entryOptionsAllowed.watch⟩, ⟨optionsOfPlmnSubscription.watch⟩, ⟨accessIdentitiesApply.watch⟩, ⟨onboardingCredentialsHeld.watch⟩,
    ⟨onboardingInformationHeld.watch⟩]
  scenario := subscriberDataScenario
  together := Or.inr (by decide +kernel)

/-! ## Lists of forbidden SNPNs -/

/-- The list that is concerned, of the temporarily or of the permanently forbidden SNPNs: the one for onboarding services when the phone is registered, or registers, for them; the one for localized services when the SNPN is selected for these; else the ordinary one, of the selected entry or subscription. -/
def concernedList (known : List Act) (permanent : Bool) : String :=
  if known.contains registeredForOnboarding || known.contains registeringForOnboarding then (if permanent then permanentOnboarding else temporaryOnboarding)
  else if known.contains localizedSnpn then (if permanent then permanentLocalized else temporaryLocalized) else if permanent then permanentSnpns else temporarySnpns
def permanentLists : List String := [permanentSnpns, permanentLocalized, permanentOnboarding]
/-- The answers that make an SNPN permanently forbidden: #75 and, in an onboarding SNPN only, #3, #6 and #7. -/
def permanentCause (known : List Act) : Bool := known.contains (isRejected cause75) || ((known.contains registeredForOnboarding || known.contains registeringForOnboarding) && [illegalUe, illegalMe, fiveGsNotAllowed].any fun c => known.contains (isRejected c))
/-- What removes an SNPN from its list. -/
def snpnReleased (known : List Act) (permanent : Bool) : Bool :=
  let has := known.contains
  (has lrAccepted && has attemptInManual) || (has usesT3245 && has (expires t3245)) || (!has usesT3245 && has (expires t3247) && has snpnCounterBelowMaximum) ||
  (has subscriberEntriesUpdated && (has entryIdentifiesSnpn || has entryIsSelected)) || (has uiccRemoved && (has akaInSnpn || has plmnSubscriptionSelected)) ||
  (!permanent && (has (expires snpnForbiddenTimer) || has isOff))

/-- The phone maintains a list of "temporarily forbidden SNPNs" and one of "permanently forbidden SNPNs". If it supports access to an SNPN providing access for localized services in SNPN, it maintains those for access for localized services too; if it supports onboarding services in SNPN, those for onboarding services. -/
abbrev snpnListsKept : Rule (IdleDeed (snpnForbiddenLists.map maintains)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed ∈ [maintains temporaryLocalized, maintains permanentLocalized] → x.is supportsLocalizedServices) ∧ (x.deed ∈ [maintains temporaryOnboarding, maintains permanentOnboarding] → x.is supportsOnboarding) ∧ x.is enabledForSnpn
  demands x := x.done = true
  respected := { deed := maintains temporarySnpns, known := [enabledForSnpn] }
  broken := { deed := maintains temporarySnpns, done := false, known := [enabledForSnpn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnListsKept.watch : Watch snpnListsKept where read := occasions (snpnForbiddenLists.map maintains)

/-- When an LR request to an SNPN is answered with cause #74, the phone adds the SNPN to a list of temporarily forbidden SNPNs; when it is answered with cause #75 or, in an onboarding SNPN only, #3, #6 or #7, to a list of permanently forbidden SNPNs. The list is the one for onboarding services if the phone is registered or registers for them, the one for localized services if the SNPN is selected for them, and otherwise the one of the selected entry of the "list of subscriber data" or PLMN subscription, if the phone supports access to an SNPN using credentials from a credentials holder or equivalent SNPNs. -/
abbrev snpnForbidden : Rule (IdleDeed (snpnForbiddenLists.map addsTo)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ ((x.deed ∈ permanentLists.map addsTo ∧ permanentCause x.known = true) ∨ (x.deed ∉ permanentLists.map addsTo ∧ x.is (isRejected cause74)))
  demands x := x.done = (x.deed == addsTo (concernedList x.known (permanentLists.contains x.deed.name)))
  respected := { deed := addsTo temporarySnpns, known := [snpnMode, isRejected cause74] }
  broken := { deed := addsTo temporarySnpns, done := false, known := [snpnMode, isRejected cause74] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForbidden.watch : Watch snpnForbidden where read := occasions (snpnForbiddenLists.map addsTo)

/-- With cause #74, the phone starts an implementation specific timer not shorter than 60 minutes if the message is integrity-protected, or if the value of the SNPN-specific attempt counter for the SNPN is equal to the implementation specific maximum. -/
abbrev snpnTimerStarts : Rule (IdleDeed [starts snpnForbiddenTimer]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is (isRejected cause74)
  demands x := x.done = (x.is integrityProtected || x.is counterAtMaximum)
  respected := { deed := starts snpnForbiddenTimer, known := [snpnMode, integrityProtected, isRejected cause74] }
  broken := { deed := starts snpnForbiddenTimer, done := false, known := [snpnMode, integrityProtected, isRejected cause74] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnTimerStarts.watch : Watch snpnTimerStarts where read := occasions [starts snpnForbiddenTimer]

/-- The phone removes an SNPN from the list concerned: after a successful LR following a subsequent manual selection of the SNPN; if it is configured to use T3245, when this timer expires; if not, when T3247 expires while the SNPN-specific attempt counter is less than the maximum; when the entry of the "list of subscriber data" that identifies the SNPN as subscribed SNPN, or the selected entry, is updated; when the USIM is removed, if EAP-AKA' or 5G AKA was performed in the selected SNPN or the PLMN subscription is selected. From a list of temporarily forbidden SNPNs, also when the timer not shorter than 60 minutes expires and when the phone is switched off. -/
abbrev snpnReleasedFromList : Rule (IdleDeed (snpnForbiddenLists.map removesFrom)) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is presentInList ∧ x.deed = removesFrom (concernedList x.known (permanentLists.contains x.deed.name)) ∧ snpnReleased x.known (permanentLists.contains x.deed.name) = true
  demands x := x.done = true
  respected := { deed := removesFrom permanentSnpns, known := [presentInList, usesT3245, expires t3245] }
  broken := { deed := removesFrom permanentSnpns, done := false, known := [presentInList, usesT3245, expires t3245] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnReleasedFromList.watch : Watch snpnReleasedFromList where read := occasions (snpnForbiddenLists.map removesFrom)

/-- If an SNPN is removed from a list of temporarily forbidden SNPNs, the phone stops this timer, if running. -/
abbrev snpnTimerStops : Rule (IdleDeed [stops snpnForbiddenTimer]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is leftTemporaryList ∧ x.is timerAlreadyRuns
  demands x := x.done = true
  respected := { deed := stops snpnForbiddenTimer, known := [timerAlreadyRuns, leftTemporaryList] }
  broken := { deed := stops snpnForbiddenTimer, done := false, known := [timerAlreadyRuns, leftTemporaryList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnTimerStops.watch : Watch snpnTimerStops where read := occasions [stops snpnForbiddenTimer]

def snpnListsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, enabledForSnpn), (.deed, maintains temporarySnpns)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, snpnMode), (.cause, isRejected cause74), (.deed, addsTo temporarySnpns)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, snpnMode), (.fact, integrityProtected), (.cause, isRejected cause74), (.deed, starts snpnForbiddenTimer)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, presentInList), (.fact, usesT3245), (.cause, expires t3245), (.deed, removesFrom permanentSnpns)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, timerAlreadyRuns), (.cause, leftTemporaryList), (.deed, stops snpnForbiddenTimer)]

def snpnListsSubject : Subject where
  title := "23.122: lists of forbidden SNPNs"
  members := [⟨snpnListsKept.watch⟩, ⟨snpnForbidden.watch⟩, ⟨snpnTimerStarts.watch⟩, ⟨snpnReleasedFromList.watch⟩,
    ⟨snpnTimerStops.watch⟩]
  scenario := snpnListsScenario
  together := Or.inr (by decide +kernel)

/-! ## Lists per SNPN and per subscription -/

def taLists5gs : List String := [ta5Regional, ta5Roaming]
/-- The lists that exist once per entry of the "list of subscriber data" and per PLMN subscription, with what the phone supports, one or the other, for the first and for the second. -/
def listsPerSubscription : List (String × List Act × List Act) :=
  ([temporarySnpns, permanentSnpns] ++ taLists5gs).map (fun l => (l, [supportsCredentialsHolder, supportsEquivalentSnpns], [supportsCredentialsHolder])) ++ [temporaryLocalized, permanentLocalized].map fun l => (l, [supportsLocalizedServices], [supportsLocalizedServices])

/-- A phone that supports access to an SNPN using credentials from a credentials holder, or equivalent SNPNs, maintains one list of "temporarily" and one of "permanently forbidden SNPNs", and its lists of 5GS forbidden tracking areas for roaming and for regional provision of service, per entry of the "list of subscriber data"; one that supports the former also per the PLMN subscription. One that supports access to an SNPN providing access for localized services in SNPN maintains the two lists for these services per entry and per the PLMN subscription. -/
abbrev oneListPerSubscription : Rule (IdleDeed (listsPerSubscription.flatMap fun r => [maintainsOnePer perEntry r.1, maintainsOnePer perPlmnSubscription r.1])) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is enabledForSnpn ∧ (listsPerSubscription.any fun r => (x.deed == maintainsOnePer perEntry r.1 && r.2.1.any x.is) || (x.deed == maintainsOnePer perPlmnSubscription r.1 && r.2.2.any x.is)) = true
  demands x := x.done = true
  respected := { deed := maintainsOnePer perEntry temporarySnpns, known := [enabledForSnpn, supportsEquivalentSnpns] }
  broken := { deed := maintainsOnePer perEntry temporarySnpns, done := false, known := [enabledForSnpn, supportsEquivalentSnpns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneListPerSubscription.watch : Watch oneListPerSubscription where read := occasions (listsPerSubscription.flatMap fun r => [maintainsOnePer perEntry r.1, maintainsOnePer perPlmnSubscription r.1])

/-- If it supports one or both of the former, the phone should maintain, per entry of the "list of subscriber data" or per the PLMN subscription, one list of the SNPNs where N1 mode was disabled because IMS voice was not available and the usage setting was "voice centric". -/
abbrev oneVoiceListPerSubscription : Rule (IdleDeed [maintainsOnePer perEntry noVoiceSnpns, maintainsOnePer perPlmnSubscription noVoiceSnpns]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ (x.deed = maintainsOnePer perPlmnSubscription noVoiceSnpns → x.is hasPlmnSubscription)
  demands x := x.done = true
  respected := { deed := maintainsOnePer perEntry noVoiceSnpns, known := [supportsEquivalentSnpns] }
  broken := { deed := maintainsOnePer perEntry noVoiceSnpns, done := false, known := [supportsEquivalentSnpns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneVoiceListPerSubscription.watch : Watch oneVoiceListPerSubscription where read := occasions [maintainsOnePer perEntry noVoiceSnpns, maintainsOnePer perPlmnSubscription noVoiceSnpns]

/-- In SNPN access operation mode, the phone maintains one or more lists of "5GS forbidden tracking areas for roaming" and "for regional provision of service", each associated with an SNPN. -/
abbrev oneAreaListPerSnpn : Rule (IdleDeed (taLists5gs.map (maintainsOnePer perSnpn))) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode
  demands x := x.done = true
  respected := { deed := maintainsOnePer perSnpn ta5Regional, known := [snpnMode] }
  broken := { deed := maintainsOnePer perSnpn ta5Regional, done := false, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAreaListPerSnpn.watch : Watch oneAreaListPerSnpn where read := occasions (taLists5gs.map (maintainsOnePer perSnpn))

/-- The phone uses the lists of 5GS forbidden tracking areas associated with the selected SNPN. If it supports access to an SNPN using credentials from a credentials holder, or equivalent SNPNs, it uses these, those of forbidden SNPNs and that of the SNPNs without voice in N1 mode that are associated with the selected PLMN subscription or the selected entry of the "list of subscriber data"; if it supports access to an SNPN providing access for localized services, also the two lists of forbidden SNPNs for these. -/
abbrev listOfSelectionUsed : Rule (IdleDeed ((taLists5gs ++ [temporarySnpns, permanentSnpns, temporaryLocalized, permanentLocalized, noVoiceSnpns]).map usesListOfSelected)) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ (x.deed ∈ taLists5gs.map usesListOfSelected ∨ (x.deed ∈ [temporaryLocalized, permanentLocalized].map usesListOfSelected ∧ x.is supportsLocalizedServices) ∨ (x.deed ∈ [temporarySnpns, permanentSnpns, noVoiceSnpns].map usesListOfSelected ∧ (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns)))
  demands x := x.done = true
  respected := { deed := usesListOfSelected ta5Regional, known := [snpnMode] }
  broken := { deed := usesListOfSelected ta5Regional, done := false, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listOfSelectionUsed.watch : Watch listOfSelectionUsed where read := occasions ((taLists5gs ++ [temporarySnpns, permanentSnpns, temporaryLocalized, permanentLocalized, noVoiceSnpns]).map usesListOfSelected)

/-- If the phone selects a new SNPN, it keeps the lists of 5GS forbidden tracking areas associated with the previously selected SNPN, and entry or PLMN subscription. If the number of lists to be kept is higher than supported, it deletes the oldest stored one. -/
abbrev areaListsKept : Rule (IdleDeed (taLists5gs.flatMap fun l => [deletesListOfPrevious l, deletesOldest l])) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newSnpnSelected ∧ (x.deed ∈ taLists5gs.map deletesOldest → x.is tooManyLists) ∧ (x.deed ∈ taLists5gs.map deletesListOfPrevious → ¬ x.is tooManyLists)
  demands x := x.done = taLists5gs.any fun l => x.deed == deletesOldest l
  respected := { deed := deletesListOfPrevious ta5Regional, done := false, known := [newSnpnSelected] }
  broken := { deed := deletesListOfPrevious ta5Regional, known := [newSnpnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaListsKept.watch : Watch areaListsKept where read := occasions (taLists5gs.flatMap fun l => [deletesListOfPrevious l, deletesOldest l])

/-- The phone deletes all the lists of 5GS forbidden tracking areas of its SNPNs when it is switched off, and those for roaming also periodically. -/
abbrev areaListsDeleted : Rule (IdleDeed (taLists5gs.map deletesAllOf)) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ (x.is isOff ∨ (x.is forbiddenAreaPeriod ∧ x.deed = deletesAllOf ta5Roaming))
  demands x := x.done = true
  respected := { deed := deletesAllOf ta5Regional, known := [snpnMode, isOff] }
  broken := { deed := deletesAllOf ta5Regional, done := false, known := [snpnMode, isOff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaListsDeleted.watch : Watch areaListsDeleted where read := occasions (taLists5gs.map deletesAllOf)

/-- It deletes the lists of 5GS forbidden tracking areas associated with an SNPN when the entry of the "list of subscriber data" that identifies the SNPN as subscribed SNPN is updated; when the USIM is removed, if EAP-AKA' or 5G AKA was performed in the selected SNPN; and, if it supports access to an SNPN using credentials from a credentials holder or equivalent SNPNs, those associated with an entry that is updated, and those associated with the PLMN subscription when the USIM is removed. -/
abbrev areaListOfSnpnDeleted : Rule (IdleDeed (taLists5gs.map deletesListOf)) where
  sources := [⟨"23.122", "3.2"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is subscriberEntriesUpdated ∧ x.is snpnOfEntryUpdated) ∨ (x.is uiccRemoved ∧ x.is akaInSnpn) ∨ ((x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ ((x.is subscriberEntriesUpdated ∧ x.is listOfUpdatedEntry) ∨ (x.is uiccRemoved ∧ x.is listOfPlmnSubscription)))
  demands x := x.done = true
  respected := { deed := deletesListOf ta5Regional, known := [snpnOfEntryUpdated, subscriberEntriesUpdated] }
  broken := { deed := deletesListOf ta5Regional, done := false, known := [snpnOfEntryUpdated, subscriberEntriesUpdated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaListOfSnpnDeleted.watch : Watch areaListOfSnpnDeleted where read := occasions (taLists5gs.map deletesListOf)

/-- A phone that supports equivalent SNPNs stores up to one list of them per entry of the "list of subscriber data" or, if it supports access to an SNPN using credentials from a credentials holder, per the PLMN subscription. -/
abbrev equivalentSnpnsStored : Rule (IdleDeed [maintainsOnePer perEntry equivalentSnpns, maintainsOnePer perPlmnSubscription equivalentSnpns]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supportsEquivalentSnpns ∧ (x.deed = maintainsOnePer perPlmnSubscription equivalentSnpns → x.is supportsCredentialsHolder)
  demands x := x.done = true
  respected := { deed := maintainsOnePer perEntry equivalentSnpns, known := [supportsEquivalentSnpns] }
  broken := { deed := maintainsOnePer perEntry equivalentSnpns, done := false, known := [supportsEquivalentSnpns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentSnpnsStored.watch : Watch equivalentSnpnsStored where read := occasions [maintainsOnePer perEntry equivalentSnpns, maintainsOnePer perPlmnSubscription equivalentSnpns]

/-- It deletes the list of equivalent SNPNs when it de-registers while registered for emergency services. -/
abbrev equivalentSnpnsDeletedAfterEmergency : Rule (IdleDeed [deletes equivalentSnpns]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode ∧ x.is deregisteredNow ∧ x.is registeredForEmergency
  demands x := x.done = true
  respected := { deed := deletes equivalentSnpns, known := [snpnMode, registeredForEmergency, deregisteredNow] }
  broken := { deed := deletes equivalentSnpns, done := false, known := [snpnMode, registeredForEmergency, deregisteredNow] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentSnpnsDeletedAfterEmergency.watch : Watch equivalentSnpnsDeletedAfterEmergency where read := occasions [deletes equivalentSnpns]

/-- When the phone reselects to a cell of a shared network that is suitable for several of the SNPN identities broadcast, AS indicates these SNPN identities to NAS. -/
abbrev sharedCellIndicated : Rule (IdleDeed [indicatesSnpnsOfCell]) where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.is snpnMode ∧ x.is sharedCellReselected
  demands x := x.done = true
  respected := { deed := indicatesSnpnsOfCell, known := [snpnMode, sharedCellReselected] }
  broken := { deed := indicatesSnpnsOfCell, done := false, known := [snpnMode, sharedCellReselected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedCellIndicated.watch : Watch sharedCellIndicated where read := occasions [indicatesSnpnsOfCell]

def listsOfSnpnsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, enabledForSnpn), (.fact, supportsEquivalentSnpns), (.deed, maintainsOnePer perEntry temporarySnpns)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, supportsEquivalentSnpns), (.deed, maintainsOnePer perEntry noVoiceSnpns)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, snpnMode), (.deed, maintainsOnePer perSnpn ta5Regional)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, snpnMode), (.deed, usesListOfSelected ta5Regional)] ++
  story 14 "ue 5" [(.fact, isUe), (.cause, newSnpnSelected), (.omission, deletesListOfPrevious ta5Regional)] ++
  story 17 "ue 6" [(.fact, isUe), (.fact, snpnMode), (.cause, isOff), (.deed, deletesAllOf ta5Regional)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, snpnOfEntryUpdated), (.cause, subscriberEntriesUpdated), (.deed, deletesListOf ta5Regional)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, supportsEquivalentSnpns), (.deed, maintainsOnePer perEntry equivalentSnpns)] ++
  story 28 "ue 9" [(.fact, isUe), (.fact, snpnMode), (.fact, registeredForEmergency), (.cause, deregisteredNow), (.deed, deletes equivalentSnpns)] ++
  story 33 "network 10" [(.fact, isUe), (.fact, snpnMode), (.cause, sharedCellReselected), (.deed, indicatesSnpnsOfCell)]

def listsOfSnpnsSubject : Subject where
  title := "23.122: lists per SNPN and per subscription"
  members := [⟨oneListPerSubscription.watch⟩, ⟨oneVoiceListPerSubscription.watch⟩, ⟨oneAreaListPerSnpn.watch⟩, ⟨listOfSelectionUsed.watch⟩,
    ⟨areaListsKept.watch⟩, ⟨areaListsDeleted.watch⟩, ⟨areaListOfSnpnDeleted.watch⟩, ⟨equivalentSnpnsStored.watch⟩,
    ⟨equivalentSnpnsDeletedAfterEmergency.watch⟩, ⟨sharedCellIndicated.watch⟩]
  scenario := listsOfSnpnsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
