import FiveG.Nas.Mobility.Vocabulary

/-! Local emergency numbers, lists of 5GS forbidden tracking areas and forbidden PLMN lists (24.501 5.3.12, 5.3.12A, 5.3.13, 5.3.13A). -/
namespace FiveG.Nas

def mayGiveEmergencyListsCases : List StepCase :=
  [([acceptsInPlmn], [], [putsEmergencyList, putsExtendedList]),
   ([acceptsInSnpn], [], [putsExtendedList])]

/-- In a PLMN the network may send a local emergency numbers list, an extended one or both in the REGISTRATION ACCEPT; in an SNPN, an extended one. -/
abbrev mayGiveEmergencyLists : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveEmergencyListsCases
  demands x := x.done = true
  respected := { facts := [(acceptsInPlmn, true)], deed := putsEmergencyList, done := true }
  broken := { facts := [(acceptsInPlmn, true)], deed := putsEmergencyList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveEmergencyLists.watch : Watch mayGiveEmergencyLists where read := fun es => onlyAbout (mayGiveEmergencyListsCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def snpnExtendedOnlyPlmnCases : List StepCase :=
  [([acceptsInSnpn, puttingExtendedList], [], [eenlvOnlyPlmn])]

/-- In an SNPN, the network sets the EENLV field to valid only in the PLMN that sends the list. -/
abbrev snpnExtendedOnlyPlmn : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase snpnExtendedOnlyPlmnCases
  demands x := x.done = true
  respected := { facts := [(acceptsInSnpn, true), (puttingExtendedList, true)], deed := eenlvOnlyPlmn, done := true }
  broken := { facts := [(acceptsInSnpn, true), (puttingExtendedList, true)], deed := eenlvOnlyPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnExtendedOnlyPlmn.watch : Watch snpnExtendedOnlyPlmn where read := fun es => onlyAbout (snpnExtendedOnlyPlmnCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def storesEmergencyListsCases : List StepCase :=
  [([hasEmergencyListIe], [viaNon3gppAccept], [replacesLocalList, givesListsUp]),
   ([hasExtendedListIe], [viaNon3gppAccept], [replacesExtendedList, givesListsUp])]

/-- Except via non-3GPP access, the UE stores each list received in place of the stored one, and provides the lists received to the upper layers. -/
abbrev storesEmergencyLists : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesEmergencyListsCases
  demands x := x.done = true
  respected := { facts := [(hasEmergencyListIe, true), (viaNon3gppAccept, false)], deed := replacesLocalList, done := true }
  broken := { facts := [(hasEmergencyListIe, true), (viaNon3gppAccept, false)], deed := replacesLocalList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesEmergencyLists.watch : Watch storesEmergencyLists where read := fun es => onlyAbout (storesEmergencyListsCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def emergencyListValidityCases : List StepCase :=
  [([hasEmergencyListIe], [viaNon3gppAccept], [localInCountry]),
   ([hasExtendedListIe, inSnpnNow], [viaNon3gppAccept], [extendedOnlyInSnpn]),
   ([hasExtendedListIe, eenlvCountry], [viaNon3gppAccept, inSnpnNow], [extendedInCountry]),
   ([hasExtendedListIe], [viaNon3gppAccept, inSnpnNow, eenlvCountry], [extendedInPlmn])]

/-- The UE considers the local list valid only in PLMNs of the country of the PLMN that sent it; the extended list, in an SNPN only in that SNPN, otherwise only in the country or only in the PLMN that sent it as the EENLV field says. -/
abbrev emergencyListValidity : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyListValidityCases
  demands x := x.done = true
  respected := { facts := [(hasEmergencyListIe, true), (viaNon3gppAccept, false)], deed := localInCountry, done := true }
  broken := { facts := [(hasEmergencyListIe, true), (viaNon3gppAccept, false)], deed := localInCountry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyListValidity.watch : Watch emergencyListValidity where read := fun es => onlyAbout (emergencyListValidityCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def keepsListsWhenAbsentCases : List StepCase :=
  [([], [viaNon3gppAccept, hasEmergencyListIe, otherCountryRegistered], [keepsStoredLists]),
   ([], [viaNon3gppAccept, hasExtendedListIe, networkChanged], [keepsStoredLists]),
   ([networkChanged], [viaNon3gppAccept, hasExtendedListIe, lastEenlvOnlyPlmn, otherCountryRegistered], [keepsStoredLists]),
   ([networkChanged, lastEenlvOnlyPlmn], [viaNon3gppAccept, hasExtendedListIe], [deletes extendedList])]

/-- Without the Emergency number list IE, the UE keeps its stored local list unless it registered in a PLMN of another country; without the extended list, it keeps the stored one if the registered network did not change, or if it changed and the last EENLV field said valid in the country, unless it registered in another country; if it changed and the last EENLV field said valid only in the PLMN, it deletes it. -/
abbrev keepsListsWhenAbsent : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsListsWhenAbsentCases
  demands x := x.done = true
  respected := { facts := [(viaNon3gppAccept, false), (hasEmergencyListIe, false), (otherCountryRegistered, false)], deed := keepsStoredLists, done := true }
  broken := { facts := [(viaNon3gppAccept, false), (hasEmergencyListIe, false), (otherCountryRegistered, false)], deed := keepsStoredLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsListsWhenAbsent.watch : Watch keepsListsWhenAbsent where read := fun es => onlyAbout (keepsListsWhenAbsentCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def dropsListsAtSwitchOffCases : List StepCase :=
  [([], [], [deletes localList, deletes extendedList])]

/-- The UE deletes both lists at switch off or removal of the USIM. -/
abbrev dropsListsAtSwitchOff : Rule (Step switchOffOrUsimRemoval) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsListsAtSwitchOffCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes localList, done := true }
  broken := { facts := [], deed := deletes localList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsListsAtSwitchOff.watch : Watch dropsListsAtSwitchOff where read := fun es => onlyAbout (dropsListsAtSwitchOffCases.flatMap (·.2.2)) (ueSteps switchOffOrUsimRemoval .whole es)

def storesTenAndTwentyNumbersCases : List StepCase :=
  [([], [], [storesTenAndTwenty])]

/-- The UE is able to store up to ten entries in the local list and up to twenty in the extended list. -/
abbrev storesTenAndTwentyNumbers : Rule (Step storesEntries) where
  sources := [⟨"24.501", "5.3.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesTenAndTwentyNumbersCases
  demands x := x.done = true
  respected := { facts := [], deed := storesTenAndTwenty, done := true }
  broken := { facts := [], deed := storesTenAndTwenty, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capacity does not show in one exchange"
def storesTenAndTwentyNumbers.watch : Watch storesTenAndTwentyNumbers where read := fun es => onlyAbout (storesTenAndTwentyNumbersCases.flatMap (·.2.2)) (ueSteps storesEntries .whole es)

def ignoresNon3gppListsCases : List StepCase :=
  [([viaNon3gppAccept], [countryKnown, storedViaNon3gpp, notRegisteredOver3gpp], [keepsStoredLists]),
   ([viaNon3gppAccept, countryKnown], [not3gppInCountry, storedViaNon3gpp, notRegisteredOver3gpp], [keepsStoredLists])]

/-- Via non-3GPP access, the UE ignores the presence or absence of the lists in the REGISTRATION ACCEPT and keeps those stored, unless a case of 5.3.12A.2 applies. -/
abbrev ignoresNon3gppLists : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresNon3gppListsCases
  demands x := x.done = true
  respected := { facts := [(viaNon3gppAccept, true), (countryKnown, false), (storedViaNon3gpp, false), (notRegisteredOver3gpp, false)], deed := keepsStoredLists, done := true }
  broken := { facts := [(viaNon3gppAccept, true), (countryKnown, false), (storedViaNon3gpp, false), (notRegisteredOver3gpp, false)], deed := keepsStoredLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresNon3gppLists.watch : Watch ignoresNon3gppLists where read := fun es => onlyAbout (ignoresNon3gppListsCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def storesNon3gppListsInCountryCases : List StepCase :=
  [([viaNon3gppAccept, countryKnown, not3gppInCountry, mccOfCountry], [], [storesNon3gppLists]),
   ([viaNon3gppAccept, hasEmergencyListIe, storedViaNon3gpp], [], [replacesLocalList]),
   ([viaNon3gppAccept, hasExtendedListIe, storedViaNon3gpp], [], [replacesExtendedList])]

/-- Via non-3GPP access, a UE that can tell the current country and has not been registered nor attached via 3GPP access there since switch on or USIM removal stores the lists given by a network whose MCC matches the country; it replaces stored lists also received via non-3GPP access. -/
abbrev storesNon3gppListsInCountry : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesNon3gppListsInCountryCases
  demands x := x.done = true
  respected := { facts := [(viaNon3gppAccept, true), (countryKnown, true), (not3gppInCountry, true), (mccOfCountry, true)], deed := storesNon3gppLists, done := true }
  broken := { facts := [(viaNon3gppAccept, true), (countryKnown, true), (not3gppInCountry, true), (mccOfCountry, true)], deed := storesNon3gppLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesNon3gppListsInCountry.watch : Watch storesNon3gppListsInCountry where read := fun es => onlyAbout (storesNon3gppListsInCountryCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def replacesPlmnOnlyListCases : List StepCase :=
  [([viaNon3gppAccept, hasExtendedListIe, notRegisteredOver3gpp, otherPlmnThanStored, storedEenlvOnlyPlmn], [], [replacesExtendedList]),
   ([viaNon3gppAccept, notRegisteredOver3gpp, otherPlmnThanStored, storedEenlvOnlyPlmn], [hasExtendedListIe], [deletes extendedList]),
   ([viaNon3gppAccept, notRegisteredOver3gpp, countryKnown, otherCountryKnown], [hasExtendedListIe], [deletes extendedList])]

/-- Via non-3GPP access, not registered nor attached over 3GPP access, the UE replaces its stored extended list by the one of a REGISTRATION ACCEPT of another PLMN when the stored EENLV field said valid only in the PLMN; without extended list, it discards the stored one in that case, or when it can tell the country and registered in a PLMN of another country than that of the list. -/
abbrev replacesPlmnOnlyList : Rule (Step getsEmergencyLists) where
  sources := [⟨"24.501", "5.3.12A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesPlmnOnlyListCases
  demands x := x.done = true
  respected := { facts := [(viaNon3gppAccept, true), (hasExtendedListIe, true), (notRegisteredOver3gpp, true), (otherPlmnThanStored, true), (storedEenlvOnlyPlmn, true)], deed := replacesExtendedList, done := true }
  broken := { facts := [(viaNon3gppAccept, true), (hasExtendedListIe, true), (notRegisteredOver3gpp, true), (otherPlmnThanStored, true), (storedEenlvOnlyPlmn, true)], deed := replacesExtendedList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesPlmnOnlyList.watch : Watch replacesPlmnOnlyList where read := fun es => onlyAbout (replacesPlmnOnlyListCases.flatMap (·.2.2)) (ueSteps getsEmergencyLists .whole es)

def keepsForbiddenTaListsCases : List StepCase :=
  [([], [snpnMode], [keepsBothLists, perAccessLists]),
   ([snpnMode], [], [perSnpnLists, perAccessLists]),
   ([snpnMode, supportsHolderOrEquivalents], [], [perSubscriptionLists])]

/-- The UE keeps a list of 5GS forbidden tracking areas for roaming and one for regional provision of service, apart for 3GPP access and wireline access; in SNPN access operation mode, per SNPN, and per entry of the list of subscriber data or PLMN subscription when it supports access with credentials from a credentials holder or equivalent SNPNs. -/
abbrev keepsForbiddenTaLists : Rule (Step keepsForbiddenLists) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsForbiddenTaListsCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := keepsBothLists, done := true }
  broken := { facts := [(snpnMode, false)], deed := keepsBothLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "how lists are kept shows only through later choices"
def keepsForbiddenTaLists.watch : Watch keepsForbiddenTaLists where read := fun es => onlyAbout (keepsForbiddenTaListsCases.flatMap (·.2.2)) (ueSteps keepsForbiddenLists .whole es)

def erasesForbiddenTaListsCases : List StepCase :=
  [([], [], [erasesForbidden]),
   ([via3gpp], [], [erasesForbidden, selectsCellAgain])]

/-- The UE erases these lists at switch off, at removal of the UICC, when the entry of the list of subscriber data of the current SNPN, or the one of the lists, is updated, and periodically every 12 to 24 hours; over 3GPP access it then performs cell selection. -/
abbrev erasesForbiddenTaLists : Rule (Step erasesForbiddenTrigger) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase erasesForbiddenTaListsCases
  demands x := x.done = true
  respected := { facts := [], deed := erasesForbidden, done := true }
  broken := { facts := [], deed := erasesForbidden, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def erasesForbiddenTaLists.watch : Watch erasesForbiddenTaLists where read := fun es => onlyAbout (erasesForbiddenTaListsCases.flatMap (·.2.2)) (ueSteps erasesForbiddenTrigger .whole es)

def allowedTaLeavesForbiddenCases : List StepCase :=
  [([], [snpnMode, registeredForEmergency], [removesFromForbidden]),
   ([snpnMode], [registeredForEmergency], [removesForSelectedSnpn])]

/-- A tracking area received in the TAI list or the list of allowed tracking areas of a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND leaves both lists; in SNPN access operation mode, those of the selected SNPN and of the selected entry or PLMN subscription. Not for a UE registered for emergency services. -/
abbrev allowedTaLeavesForbidden : Rule (Step getsTaAllowed) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowedTaLeavesForbiddenCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (registeredForEmergency, false)], deed := removesFromForbidden, done := true }
  broken := { facts := [(snpnMode, false), (registeredForEmergency, false)], deed := removesFromForbidden, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedTaLeavesForbidden.watch : Watch allowedTaLeavesForbidden where read := fun es => onlyAbout (allowedTaLeavesForbiddenCases.flatMap (·.2.2)) (ueSteps getsTaAllowed .whole es)

def validityMetLeavesForbiddenCases : List StepCase :=
  [([localizedEnabled], [registeredForEmergency], [removesValidityTas])]

/-- With access for localized services in SNPN enabled, when the validity information of an SNPN or a GIN of the credentials holder lists for localized services becomes met, the UE removes the tracking areas of its location validity information from both lists, unless it is registered for emergency services. -/
abbrev validityMetLeavesForbidden : Rule (Step localizedValidityBecomesMet) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase validityMetLeavesForbiddenCases
  demands x := x.done = true
  respected := { facts := [(localizedEnabled, true), (registeredForEmergency, false)], deed := removesValidityTas, done := true }
  broken := { facts := [(localizedEnabled, true), (registeredForEmergency, false)], deed := removesValidityTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityMetLeavesForbidden.watch : Watch validityMetLeavesForbidden where read := fun es => onlyAbout (validityMetLeavesForbiddenCases.flatMap (·.2.2)) (ueSteps localizedValidityBecomesMet .whole es)

def emergencyKeepsForbiddenCases : List StepCase :=
  [([registeredForEmergency], [], [removesFromForbidden, removesForSelectedSnpn])]

/-- A UE registered for emergency services removes no tracking area from these lists. -/
abbrev emergencyKeepsForbidden : Rule (Step getsTaAllowed) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyKeepsForbiddenCases
  demands x := x.done = false
  respected := { facts := [(registeredForEmergency, true)], deed := removesFromForbidden, done := false }
  broken := { facts := [(registeredForEmergency, true)], deed := removesFromForbidden, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyKeepsForbidden.watch : Watch emergencyKeepsForbidden where read := fun es => onlyAbout (emergencyKeepsForbiddenCases.flatMap (·.2.2)) (ueSteps getsTaAllowed .whole es)

def emergencyKeepsForbiddenOnValidityCases : List StepCase :=
  [([registeredForEmergency], [], [removesValidityTas])]

/-- Nor when validity information becomes met. -/
abbrev emergencyKeepsForbiddenOnValidity : Rule (Step localizedValidityBecomesMet) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyKeepsForbiddenOnValidityCases
  demands x := x.done = false
  respected := { facts := [(registeredForEmergency, true)], deed := removesValidityTas, done := false }
  broken := { facts := [(registeredForEmergency, true)], deed := removesValidityTas, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyKeepsForbiddenOnValidity.watch : Watch emergencyKeepsForbiddenOnValidity where read := fun es => onlyAbout (emergencyKeepsForbiddenOnValidityCases.flatMap (·.2.2)) (ueSteps localizedValidityBecomesMet .whole es)

def updatesForbiddenOnCauseCases : List StepCase :=
  [([over3gppN1], [], [updatesSuitableList]),
   ([overWirelineNode, cause12or13], [], [updatesSuitableList])]

/-- In N1 mode over 3GPP access, a REGISTRATION REJECT, SERVICE REJECT or DEREGISTRATION REQUEST with #12, #13, #15 or #62 makes the UE update the suitable list; over wireline access, with #12 or #13, the 5G-RG or the W-AGF does so. -/
abbrev updatesForbiddenOnCause : Rule (Step getsForbiddingCause) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE", "5G-RG", "W-AGF"]
  applies x := x.inCase updatesForbiddenOnCauseCases
  demands x := x.done = true
  respected := { facts := [(over3gppN1, true)], deed := updatesSuitableList, done := true }
  broken := { facts := [(over3gppN1, true)], deed := updatesSuitableList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesForbiddenOnCause.watch : Watch updatesForbiddenOnCause where read := fun es => onlyAbout (updatesForbiddenOnCauseCases.flatMap (·.2.2)) (ueSteps getsForbiddingCause .whole es)

def storesOwnForbiddenTaisCases : List StepCase :=
  [([over3gppN1], [], [addsOwnTais])]

/-- In N1 mode over 3GPP access, given an IE of 5GS forbidden tracking areas, the UE updates the suitable list with the TAIs of the serving or an equivalent PLMN and ignores the others. -/
abbrev storesOwnForbiddenTais : Rule (Step getsForbiddenTaiIe) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesOwnForbiddenTaisCases
  demands x := x.done = true
  respected := { facts := [(over3gppN1, true)], deed := addsOwnTais, done := true }
  broken := { facts := [(over3gppN1, true)], deed := addsOwnTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesOwnForbiddenTais.watch : Watch storesOwnForbiddenTais where read := fun es => onlyAbout (storesOwnForbiddenTaisCases.flatMap (·.2.2)) (ueSteps getsForbiddenTaiIe .whole es)

def ignoresOtherForbiddenTaisCases : List StepCase :=
  [([over3gppN1], [], [addsOtherTais])]

/-- It ignores the TAIs of other PLMNs. -/
abbrev ignoresOtherForbiddenTais : Rule (Step getsForbiddenTaiIe) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresOtherForbiddenTaisCases
  demands x := x.done = false
  respected := { facts := [(over3gppN1, true)], deed := addsOtherTais, done := false }
  broken := { facts := [(over3gppN1, true)], deed := addsOtherTais, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresOtherForbiddenTais.watch : Watch ignoresOtherForbiddenTais where read := fun es => onlyAbout (ignoresOtherForbiddenTaisCases.flatMap (·.2.2)) (ueSteps getsForbiddenTaiIe .whole es)

def mayLeaveForbiddenOnEpsBearerCases : List StepCase :=
  [([], [], [removesFromRoaming])]

/-- Given an ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST with S-NSSAI and PLMN ID in its protocol configuration options, the UE may remove the corresponding tracking area from the list of 5GS forbidden tracking areas for roaming. -/
abbrev mayLeaveForbiddenOnEpsBearer : Rule (Step getsEpsBearerWithSlice) where
  sources := [⟨"24.501", "5.3.13"⟩, ⟨"24.301", "6.5.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveForbiddenOnEpsBearerCases
  demands x := x.done = true
  respected := { facts := [], deed := removesFromRoaming, done := true }
  broken := { facts := [], deed := removesFromRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveForbiddenOnEpsBearer.watch : Watch mayLeaveForbiddenOnEpsBearer where read := fun es => onlyAbout (mayLeaveForbiddenOnEpsBearerCases.flatMap (·.2.2)) (ueSteps getsEpsBearerWithSlice .whole es)

def forbiddenListsFullCases : List StepCase :=
  [([], [], [holds40]),
   ([listFull], [], [deletesOldestEntry])]

/-- Each list holds 40 or more TAIs; when it is full, inserting a new entry deletes the oldest. -/
abbrev forbiddenListsFull : Rule (Step insertsForbiddenTa) where
  sources := [⟨"24.501", "5.3.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forbiddenListsFullCases
  demands x := x.done = true
  respected := { facts := [], deed := holds40, done := true }
  broken := { facts := [], deed := holds40, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenListsFull.watch : Watch forbiddenListsFull where read := fun es => onlyAbout (forbiddenListsFullCases.flatMap (·.2.2)) (ueSteps insertsForbiddenTa .whole es)

def forbiddenPlmnListsPerAccessCases : List StepCase :=
  [([], [], [usesSharedForbiddenList, usesNon3gppForbiddenList])]

/-- In N1 mode, the UE keeps two forbidden PLMN lists apart: for 3GPP access, the list of forbidden PLMNs of 23.122, and the list of forbidden PLMNs for GPRS service, shared with the other mobility management sublayers in any registration mode; for non-3GPP access, the list of 24.502. -/
abbrev forbiddenPlmnListsPerAccess : Rule (Step forbiddenPlmnLists) where
  sources := [⟨"24.501", "5.3.13A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forbiddenPlmnListsPerAccessCases
  demands x := x.done = true
  respected := { facts := [], deed := usesSharedForbiddenList, done := true }
  broken := { facts := [], deed := usesSharedForbiddenList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "how lists are kept shows only through later choices"
def forbiddenPlmnListsPerAccess.watch : Watch forbiddenPlmnListsPerAccess where read := fun es => onlyAbout (forbiddenPlmnListsPerAccessCases.flatMap (·.2.2)) (ueSteps forbiddenPlmnLists .whole es)

def forbiddenPlmnsKeptInSnpnModeCases : List StepCase :=
  [([], [], [dropsForbiddenPlmns])]

/-- The forbidden PLMN lists are kept across activation and deactivation of SNPN access operation mode. -/
abbrev forbiddenPlmnsKeptInSnpnMode : Rule (Step snpnModeToggled) where
  sources := [⟨"24.501", "5.3.13A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forbiddenPlmnsKeptInSnpnModeCases
  demands x := x.done = false
  respected := { facts := [], deed := dropsForbiddenPlmns, done := false }
  broken := { facts := [], deed := dropsForbiddenPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenPlmnsKeptInSnpnMode.watch : Watch forbiddenPlmnsKeptInSnpnMode where read := fun es => onlyAbout (forbiddenPlmnsKeptInSnpnModeCases.flatMap (·.2.2)) (ueSteps snpnModeToggled .whole es)

end FiveG.Nas
