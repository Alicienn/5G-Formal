import FiveG.Nas.General.Vocabulary

/-! How the UE stores NSSAIs and when it replaces or deletes them (24.501 4.6.2.2) -/
namespace FiveG.Nas

def keepsSlicingNonVolatileCases : List StepCase :=
  [([holdsConfigured], [], [configuredNonVolatile]),
   ([holdsNssrg], [], [nssrgNonVolatile]),
   ([holdsNsag], [], [nsagInMe]),
   ([holdsTimeValidity], [], [timeValidityNonVolatile]),
   ([holdsLocationValidity], [], [locationValidityNonVolatile]),
   ([holdsOnDemand], [], [onDemandNonVolatile])]

/-- The UE keeps the configured NSSAI and, with it, the NSSRG information, the S-NSSAI time and location validity information and the on-demand NSSAI in non-volatile memory of the ME; the NSAG information in the ME. -/
abbrev keepsSlicingNonVolatile : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsSlicingNonVolatileCases
  demands x := x.done = true
  respected := { facts := [(holdsConfigured, true)], deed := configuredNonVolatile, done := true }
  broken := { facts := [(holdsConfigured, true)], deed := configuredNonVolatile, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "where the ME keeps data does not show in signalling"
def keepsSlicingNonVolatile.watch : Watch keepsSlicingNonVolatile where read := fun es => onlyAbout (keepsSlicingNonVolatileCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def keepsAllowedNonVolatileCases : List StepCase :=
  [([holdsAllowed], [], [allowedNonVolatile]),
   ([holdsPartAllowed], [], [partAllowedNonVolatile])]

/-- The UE should keep the allowed and partially allowed NSSAI in non-volatile memory of the ME. -/
abbrev keepsAllowedNonVolatile : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase keepsAllowedNonVolatileCases
  demands x := x.done = true
  respected := { facts := [(holdsAllowed, true)], deed := allowedNonVolatile, done := true }
  broken := { facts := [(holdsAllowed, true)], deed := allowedNonVolatile, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "where the ME keeps data does not show in signalling"
def keepsAllowedNonVolatile.watch : Watch keepsAllowedNonVolatile where read := fun es => onlyAbout (keepsAllowedNonVolatileCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def listSizesCases : List StepCase :=
  [([], [], [overfillsList]),
   ([], [], [duplicatesNetworkInList])]

/-- No stored list exceeds its size: 16 S-NSSAIs in a configured (default too) or pending NSSAI, 8 in an allowed NSSAI, 8 pairs in an alternative NSSAI, 7 in a partially allowed NSSAI, 8 in the allowed and partially allowed together; no PLMN or SNPN identity appears twice in the list of configured, pending, or of one kind of rejected NSSAIs. -/
abbrev listSizes : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listSizesCases
  demands x := x.done = false
  respected := { facts := [], deed := overfillsList, done := false }
  broken := { facts := [], deed := overfillsList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what the UE stores does not show in signalling"
def listSizes.watch : Watch listSizes where read := fun es => onlyAbout (listSizesCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def associatesStoredListsCases : List StepCase :=
  [([], [], [associatesLists])]

/-- Each stored NSSAI but the default configured one is associated with its PLMN or SNPN identity and, for a UE supporting credentials holders or equivalent SNPNs, the selected entry of the list of subscriber data or PLMN subscription; the allowed and alternative NSSAI also with an access type, the partially allowed and partially rejected with 3GPP access, the rejected for the registration area with its tracking areas, the one for the maximum number of UEs with its access type. -/
abbrev associatesStoredLists : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase associatesStoredListsCases
  demands x := x.done = true
  respected := { facts := [], deed := associatesLists, done := true }
  broken := { facts := [], deed := associatesLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what the UE stores does not show in signalling"
def associatesStoredLists.watch : Watch associatesStoredLists where read := fun es => onlyAbout (associatesStoredListsCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def mappedAvailabilityCases : List StepCase :=
  [([], [], [mappedAvailableWhenKnown])]

/-- The UE considers mapped S-NSSAIs available when they came from the network or were set locally. -/
abbrev mappedAvailability : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedAvailabilityCases
  demands x := x.done = true
  respected := { facts := [], deed := mappedAvailableWhenKnown, done := true }
  broken := { facts := [], deed := mappedAvailableWhenKnown, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what the UE considers does not show in signalling"
def mappedAvailability.watch : Watch mappedAvailability where read := fun es => onlyAbout (mappedAvailabilityCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def nsagCapacityCases : List StepCase :=
  [([], [], [stores32Nsag])]

/-- The UE can store 32 NSAG entries for the registered PLMN or SNPN, and TAI lists for four of them. -/
abbrev nsagCapacity : Rule (Step ueKeepsSlicing) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nsagCapacityCases
  demands x := x.done = true
  respected := { facts := [], deed := stores32Nsag, done := true }
  broken := { facts := [], deed := stores32Nsag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capacity does not show in one exchange"
def nsagCapacity.watch : Watch nsagCapacity where read := fun es => onlyAbout (nsagCapacityCases.flatMap (·.2.2)) (ueSteps ueKeepsSlicing .whole es)

def takesNewConfiguredCases : List StepCase :=
  [([], [], [replacesConfigured, replacesConfiguredMapped, deletesRejectedLists, prunesPending]),
   ([t3526OfDeletedRuns], [], [stopsT3526OfDeleted]),
   ([bareRegistrationCommandNoAllowed], [], [deletesAllowedForConfigured])]

/-- With a new configured NSSAI for a PLMN or SNPN, the UE replaces the stored one and its mapped S-NSSAIs, deletes the rejected and partially rejected NSSAI with the mapped rejected S-NSSAIs, stopping T3526 of those for the maximum number of UEs, and drops from the pending NSSAI what the new configured NSSAI does not hold; when it came in a CONFIGURATION UPDATE COMMAND asking for registration without a new allowed NSSAI, the UE deletes the allowed and partially allowed NSSAI with their mapped S-NSSAIs too. -/
abbrev takesNewConfigured : Rule (Step ueGetsConfigured) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNewConfiguredCases
  demands x := x.done = true
  respected := { facts := [], deed := replacesConfigured, done := true }
  broken := { facts := [], deed := replacesConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewConfigured.watch : Watch takesNewConfigured where read := fun es => onlyAbout (takesNewConfiguredCases.flatMap (·.2.2)) (ueSteps ueGetsConfigured .whole es)

def mayMapNewConfiguredCases : List StepCase :=
  [([givingConfigured], [inImsiHome], [givesMappedSlices])]

/-- The network may give the mapped S-NSSAIs of a new configured NSSAI, which the UE stores, unless 4.6.1 forbids mapped S-NSSAIs. -/
abbrev mayMapNewConfigured : Rule (Step nwSignalsSlices) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayMapNewConfiguredCases
  demands x := x.done = true
  respected := { facts := [(givingConfigured, true), (inImsiHome, false)], deed := givesMappedSlices, done := true }
  broken := { facts := [(givingConfigured, true), (inImsiHome, false)], deed := givesMappedSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayMapNewConfigured.watch : Watch mayMapNewConfigured where read := fun es => onlyAbout (mayMapNewConfiguredCases.flatMap (·.2.2)) (networkSteps nwSignalsSlices .whole es)

def mayAddEpsSliceCases : List StepCase :=
  [([configuredForThatPlmn, sliceNotConfigured], [configuredFull], [addsEpsSlice])]

/-- A UE with a configured NSSAI for the PLMN of the PLMN ID may store the S-NSSAI got in EPS or via ePDG in it, if not yet there and if fewer than 16 are there. -/
abbrev mayAddEpsSlice : Rule (Step ueGetsEpsSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAddEpsSliceCases
  demands x := x.done = true
  respected := { facts := [(configuredForThatPlmn, true), (sliceNotConfigured, true), (configuredFull, false)], deed := addsEpsSlice, done := true }
  broken := { facts := [(configuredForThatPlmn, true), (sliceNotConfigured, true), (configuredFull, false)], deed := addsEpsSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAddEpsSlice.watch : Watch mayAddEpsSlice where read := fun es => onlyAbout (mayAddEpsSliceCases.flatMap (·.2.2)) (ueSteps ueGetsEpsSlice .whole es)

def noEpsSliceWhenFullCases : List StepCase :=
  [([configuredFull], [], [addsEpsSlice])]

/-- Not when that configured NSSAI already holds 16 S-NSSAIs. -/
abbrev noEpsSliceWhenFull : Rule (Step ueGetsEpsSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEpsSliceWhenFullCases
  demands x := x.done = false
  respected := { facts := [(configuredFull, true)], deed := addsEpsSlice, done := false }
  broken := { facts := [(configuredFull, true)], deed := addsEpsSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEpsSliceWhenFull.watch : Watch noEpsSliceWhenFull where read := fun es => onlyAbout (noEpsSliceWhenFullCases.flatMap (·.2.2)) (ueSteps ueGetsEpsSlice .whole es)

def mayKeepOtherConfiguredCases : List StepCase :=
  [([], [], [keepsOtherConfigured])]

/-- The UE may keep the configured NSSAI of a PLMN and its mapped S-NSSAIs when it registers in another PLMN. -/
abbrev mayKeepOtherConfigured : Rule (Step ueRegistersInOtherPlmn) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayKeepOtherConfiguredCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsOtherConfigured, done := true }
  broken := { facts := [], deed := keepsOtherConfigured, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayKeepOtherConfigured.watch : Watch mayKeepOtherConfigured where read := fun es => onlyAbout (mayKeepOtherConfiguredCases.flatMap (·.2.2)) (ueSteps ueRegistersInOtherPlmn .whole es)

def updatesNsagCases : List StepCase :=
  [([nsagCame, over3gppSlices], [], [replacesNsag]),
   ([configuredWithoutNsag, over3gppSlices], [], [deletesNsag]),
   ([], [], [dropsNsagOutsideConfigured])]

/-- New NSAG information over 3GPP access replaces the stored one of the registered PLMN or SNPN and its equivalents; a new configured NSSAI without NSAG information over 3GPP access deletes it; the UE removes from it every S-NSSAI outside the configured NSSAI. -/
abbrev updatesNsag : Rule (Step ueGetsNsag) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesNsagCases
  demands x := x.done = true
  respected := { facts := [(nsagCame, true), (over3gppSlices, true)], deed := replacesNsag, done := true }
  broken := { facts := [(nsagCame, true), (over3gppSlices, true)], deed := replacesNsag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesNsag.watch : Watch updatesNsag where read := fun es => onlyAbout (updatesNsagCases.flatMap (·.2.2)) (ueSteps ueGetsNsag .whole es)

def keepsNsagOverNon3gppCases : List StepCase :=
  [([nsagCame], [over3gppSlices], [replacesNsag]),
   ([configuredWithoutNsag], [over3gppSlices], [deletesNsag])]

/-- What comes over non-3GPP access does not end the stored NSAG information. -/
abbrev keepsNsagOverNon3gpp : Rule (Step ueGetsNsag) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsNsagOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(nsagCame, true), (over3gppSlices, false)], deed := replacesNsag, done := false }
  broken := { facts := [(nsagCame, true), (over3gppSlices, false)], deed := replacesNsag, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsNsagOverNon3gpp.watch : Watch keepsNsagOverNon3gpp where read := fun es => onlyAbout (keepsNsagOverNon3gppCases.flatMap (·.2.2)) (ueSteps ueGetsNsag .whole es)

def mayDropNsagCases : List StepCase :=
  [([], [], [dropsNsag])]

/-- The UE need not keep the NSAG information when switched off or deregistered from the registered PLMN or SNPN. -/
abbrev mayDropNsag : Rule (Step ueOffOrDeregistered) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropNsagCases
  demands x := x.done = true
  respected := { facts := [], deed := dropsNsag, done := true }
  broken := { facts := [], deed := dropsNsag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropNsag.watch : Watch mayDropNsag where read := fun es => onlyAbout (mayDropNsagCases.flatMap (·.2.2)) (ueSteps ueOffOrDeregistered .whole es)

def endsStoredListsCases : List StepCase :=
  [([allowedSameAccess], [], [endsStoredAllowed]),
   ([bareRegistrationCommand], [], [endsStoredAllowed]),
   ([nssaaAcceptNoAllowed], [], [endsStoredAllowed]),
   ([partAllowedVia3gpp], [], [endsStoredAllowed]),
   ([partAllowedEmpty], [], [deletesPartAllowed]),
   ([bareRegistrationCommand], [], [deletesPartAllowed]),
   ([nssaaAcceptNoPartial], [], [deletesPartAllowed])]

/-- The stored allowed NSSAI and its mapped S-NSSAIs last until a new allowed NSSAI for the same access, a CONFIGURATION UPDATE COMMAND asking only for registration, a REGISTRATION ACCEPT saying NSSAA is to be performed with a pending NSSAI and no new allowed NSSAI, or a new partially allowed NSSAI via 3GPP access; the stored partially allowed NSSAI is deleted on an empty new one, on such a CONFIGURATION UPDATE COMMAND, or on such a REGISTRATION ACCEPT without new partially allowed NSSAI. -/
abbrev endsStoredLists : Rule (Step ueGetsAllowedLists) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsStoredListsCases
  demands x := x.done = true
  respected := { facts := [(allowedSameAccess, true)], deed := endsStoredAllowed, done := true }
  broken := { facts := [(allowedSameAccess, true)], deed := endsStoredAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsStoredLists.watch : Watch endsStoredLists where read := fun es => onlyAbout (endsStoredListsCases.flatMap (·.2.2)) (ueSteps ueGetsAllowedLists .whole es)

def takesNewAllowedListsCases : List StepCase :=
  [([newAllowed], [], [replacesList, replacesListMapped]),
   ([newAllowed], [mappedRejectedLeft], [unrejectsNewList]),
   ([newAllowed], [snpnMode, mappedOfNewList], [unrejectsNssaaBySlice, unpendsBySlice]),
   ([newAllowed, mappedOfNewList], [snpnMode], [unrejectsNssaaByMapped, unrejectsMappedLists, unpendsByMapped]),
   ([newAllowed, snpnMode], [inNonSubscribedSnpn], [unrejectsNssaaBySlice, unpendsBySlice]),
   ([newAllowed, snpnMode, inNonSubscribedSnpn], [], [unrejectsNssaaByMapped, unrejectsMappedLists, unpendsByMapped]),
   ([newPartAllowed], [], [replacesList, replacesListMapped]),
   ([newPartAllowed], [mappedRejectedLeft], [unrejectsNewList]),
   ([newPartAllowed], [snpnMode, mappedOfNewList], [unrejectsNssaaBySlice, unpendsBySlice]),
   ([newPartAllowed, mappedOfNewList], [snpnMode], [unrejectsNssaaByMapped, unrejectsMappedLists, unpendsByMapped]),
   ([newPartAllowed, snpnMode], [inNonSubscribedSnpn], [unrejectsNssaaBySlice, unpendsBySlice]),
   ([newPartAllowed, snpnMode, inNonSubscribedSnpn], [], [unrejectsNssaaByMapped, unrejectsMappedLists, unpendsByMapped])]

/-- A new allowed, or non-empty partially allowed, NSSAI replaces the stored one of the PLMN and its equivalents in the registration area or of the SNPN, with its mapped S-NSSAIs; its S-NSSAIs leave the rejected NSSAIs for the PLMN or SNPN, the registration area, the maximum number of UEs and the partially rejected NSSAI, unless their mapped rejected S-NSSAIs are not all in the new mapped ones; they leave the rejected NSSAI for the failed or revoked NSSAA and the pending NSSAI, by their own values without mapped S-NSSAIs or in a subscribed SNPN, else by their mapped ones, which also leave the stored mapped rejected S-NSSAIs. -/
abbrev takesNewAllowedLists : Rule (Step ueGetsAllowedLists) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNewAllowedListsCases
  demands x := x.done = true
  respected := { facts := [(newAllowed, true)], deed := replacesList, done := true }
  broken := { facts := [(newAllowed, true)], deed := replacesList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewAllowedLists.watch : Watch takesNewAllowedLists where read := fun es => onlyAbout (takesNewAllowedListsCases.flatMap (·.2.2)) (ueSteps ueGetsAllowedLists .whole es)

def keepsRejectedMappedLeftCases : List StepCase :=
  [([newAllowed, mappedRejectedLeft], [], [unrejectsNewList]),
   ([newPartAllowed, mappedRejectedLeft], [], [unrejectsNewList])]

/-- A rejected S-NSSAI whose mapped rejected S-NSSAIs are not all in the new mapped ones stays rejected. -/
abbrev keepsRejectedMappedLeft : Rule (Step ueGetsAllowedLists) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsRejectedMappedLeftCases
  demands x := x.done = false
  respected := { facts := [(newAllowed, true), (mappedRejectedLeft, true)], deed := unrejectsNewList, done := false }
  broken := { facts := [(newAllowed, true), (mappedRejectedLeft, true)], deed := unrejectsNewList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsRejectedMappedLeft.watch : Watch keepsRejectedMappedLeft where read := fun es => onlyAbout (keepsRejectedMappedLeftCases.flatMap (·.2.2)) (ueSteps ueGetsAllowedLists .whole es)

def takesNewAlternativeCases : List StepCase :=
  [([alternativeWithMapping], [], [replacesList, replacesListMapped]),
   ([alternativeWithoutMapping], [], [deletesAlternative])]

/-- A new alternative NSSAI with mapping information replaces the stored one of the PLMN and its equivalents or of the SNPN for the access, with its mapped S-NSSAIs; one without mapping information deletes it. -/
abbrev takesNewAlternative : Rule (Step ueGetsAllowedLists) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNewAlternativeCases
  demands x := x.done = true
  respected := { facts := [(alternativeWithMapping, true)], deed := replacesList, done := true }
  broken := { facts := [(alternativeWithMapping, true)], deed := replacesList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewAlternative.watch : Watch takesNewAlternative where read := fun es => onlyAbout (takesNewAlternativeCases.flatMap (·.2.2)) (ueSteps ueGetsAllowedLists .whole es)

def dropsAlternativeEntryCases : List StepCase :=
  [([sliceInAlternative], [], [deletesAlternativeEntry])]

/-- When the UE removes locally from the allowed NSSAI a replaced or an alternative S-NSSAI, at expiry of its slice deregistration inactivity timer or because its time validity says it is not available, it deletes its entry of the alternative NSSAI. -/
abbrev dropsAlternativeEntry : Rule (Step ueDropsAllowedSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩, ⟨"24.501", "4.6.2.8"⟩, ⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsAlternativeEntryCases
  demands x := x.done = true
  respected := { facts := [(sliceInAlternative, true)], deed := deletesAlternativeEntry, done := true }
  broken := { facts := [(sliceInAlternative, true)], deed := deletesAlternativeEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsAlternativeEntry.watch : Watch dropsAlternativeEntry where read := fun es => onlyAbout (dropsAlternativeEntryCases.flatMap (·.2.2)) (ueSteps ueDropsAllowedSlice .whole es)

def takesRejectedCases : List StepCase :=
  [([], [], [storesRejectedByCause, dropsFromMappedAllowed, dropsFromMappedPending]),
   ([rejectedMappedAbsent], [snpnMode], [dropsRejectedFromAllowed, dropsRejectedFromPending]),
   ([rejectedMappedAbsent, snpnMode], [inNonSubscribedSnpn], [dropsRejectedFromAllowed, dropsRejectedFromPending]),
   ([inExtendedOrPartialIe, allMappedRejected], [rejectedMappedAbsent], [dropsRejectedFromAllowedByMapped]),
   ([inExtendedIe, allMappedRejected], [rejectedMappedAbsent], [dropsFromPendingByMapped])]

/-- With rejected or partially rejected S-NSSAIs, the UE stores them and their mapped S-NSSAIs by cause and removes what they reject from the stored mapped S-NSSAIs of the allowed, partially allowed and pending NSSAI; received without mapped S-NSSAIs, outside SNPN access operation mode or in the subscribed SNPN, they leave the allowed, partially allowed and pending NSSAI; received with mapped S-NSSAIs in the Extended or Partially rejected NSSAI IE, a stored S-NSSAI whose mapped S-NSSAIs are all there leaves the allowed or partially allowed NSSAI, and, for the Extended rejected NSSAI IE, the pending NSSAI. -/
abbrev takesRejected : Rule (Step ueGetsRejected) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesRejectedCases
  demands x := x.done = true
  respected := { facts := [], deed := storesRejectedByCause, done := true }
  broken := { facts := [], deed := storesRejectedByCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesRejected.watch : Watch takesRejected where read := fun es => onlyAbout (takesRejectedCases.flatMap (·.2.2)) (ueSteps ueGetsRejected .whole es)

def bareCommandDeletesRejectedCases : List StepCase :=
  [([bareRegistrationCommand], [], [deletesAllRejected])]

/-- A CONFIGURATION UPDATE COMMAND asking for registration with no other parameter makes the UE delete the stored rejected and partially rejected NSSAI. -/
abbrev bareCommandDeletesRejected : Rule (Step ueGetsAllowedLists) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bareCommandDeletesRejectedCases
  demands x := x.done = true
  respected := { facts := [(bareRegistrationCommand, true)], deed := deletesAllRejected, done := true }
  broken := { facts := [(bareRegistrationCommand, true)], deed := deletesAllRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bareCommandDeletesRejected.watch : Watch bareCommandDeletesRejected where read := fun es => onlyAbout (bareCommandDeletesRejectedCases.flatMap (·.2.2)) (ueSteps ueGetsAllowedLists .whole es)

def endsRejectedAndPendingCases : List StepCase :=
  [([failedNot62], [stillRegisteredWithProvider], [deletesRejectedPlmnAndNssaa]),
   ([registeredNewNetwork], [stillRegisteredWithProvider], [deletesRejectedPlmnAndNssaa]),
   ([failedInNewNetwork], [stillRegisteredWithProvider], [deletesRejectedPlmnAndNssaa]),
   ([tauAfterN1ToS1], [stillRegisteredWithProvider], [deletesRejectedPlmnAndNssaa]),
   ([deregisteredOnAccess], [], [deletesRejectedRaAndPartial]),
   ([registeredNewArea], [], [deletesRejectedRaAndPartial]),
   ([failedInNewArea], [], [deletesRejectedRaAndPartial]),
   ([tauAfterN1ToS1], [], [deletesRejectedRaAndPartial]),
   ([partRejectedEmpty], [], [deletesRejectedRaAndPartial]),
   ([leftCurrentNetwork], [stillRegisteredWithProvider], [deletesPending]),
   ([registeredNewNonEquivalent], [stillRegisteredWithProvider], [deletesPending]),
   ([failedInNewNetwork], [stillRegisteredWithProvider], [deletesPending]),
   ([startedS1Single], [stillRegisteredWithProvider], [deletesPending])]

/-- The rejected NSSAI for the current PLMN or SNPN and for the failed or revoked NSSAA are deleted after an unsuccessful registration for a cause other than #62, a registration with a new network, an unsuccessful one there, or a change to S1 mode with a completed tracking area update; the rejected NSSAI for the registration area of an access and the partially rejected NSSAI after a de-registration over the access, a registration in a new registration area, an unsuccessful one there, such a change to S1 mode, or an empty new partially rejected NSSAI; the pending NSSAI after leaving the current network, registering with a new non-equivalent PLMN or SNPN, failing there, or an attach or tracking area update in S1 mode in single-registration mode. Rejected for the PLMN, NSSAA and pending lists stay while the UE is still registered with the network that gave them over another access. -/
abbrev endsRejectedAndPending : Rule (Step ueSliceScopeEnds) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsRejectedAndPendingCases
  demands x := x.done = true
  respected := { facts := [(failedNot62, true), (stillRegisteredWithProvider, false)], deed := deletesRejectedPlmnAndNssaa, done := true }
  broken := { facts := [(failedNot62, true), (stillRegisteredWithProvider, false)], deed := deletesRejectedPlmnAndNssaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsRejectedAndPending.watch : Watch endsRejectedAndPending where read := fun es => onlyAbout (endsRejectedAndPendingCases.flatMap (·.2.2)) (ueSteps ueSliceScopeEnds .whole es)

def unrejectsEpsBearerSliceCases : List StepCase :=
  [([], [], [unrejectsEpsSlice])]

/-- An ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST with an S-NSSAI and PLMN ID makes the UE remove that S-NSSAI from the rejected NSSAI for the current PLMN. -/
abbrev unrejectsEpsBearerSlice : Rule (Step ueGetsEpsBearerSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unrejectsEpsBearerSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := unrejectsEpsSlice, done := true }
  broken := { facts := [], deed := unrejectsEpsSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unrejectsEpsBearerSlice.watch : Watch unrejectsEpsBearerSlice where read := fun es => onlyAbout (unrejectsEpsBearerSliceCases.flatMap (·.2.2)) (ueSteps ueGetsEpsBearerSlice .whole es)

def mayUnrejectEpsBearerSliceCases : List StepCase :=
  [([], [], [unrejectsEpsSliceFromMax])]

/-- It may also remove it from the rejected NSSAI for the maximum number of UEs on every access and stop its T3526. -/
abbrev mayUnrejectEpsBearerSlice : Rule (Step ueGetsEpsBearerSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUnrejectEpsBearerSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := unrejectsEpsSliceFromMax, done := true }
  broken := { facts := [], deed := unrejectsEpsSliceFromMax, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUnrejectEpsBearerSlice.watch : Watch mayUnrejectEpsBearerSlice where read := fun es => onlyAbout (mayUnrejectEpsBearerSliceCases.flatMap (·.2.2)) (ueSteps ueGetsEpsBearerSlice .whole es)

def takesPendingCases : List StepCase :=
  [([acceptHasPending], [], [replacesPending]),
   ([], [acceptHasPending, acceptSaysNssaa], [deletesStoredPending])]

/-- A pending NSSAI in the REGISTRATION ACCEPT replaces the stored one of the PLMN or SNPN, and of each equivalent PLMN of the registration area; without one and without the indication that NSSAA is to be performed, the stored pending NSSAI is deleted. -/
abbrev takesPending : Rule (Step ueGetsPendingAnswer) where
  sources := [⟨"24.501", "4.6.2.2"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesPendingCases
  demands x := x.done = true
  respected := { facts := [(acceptHasPending, true)], deed := replacesPending, done := true }
  broken := { facts := [(acceptHasPending, true)], deed := replacesPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesPending.watch : Watch takesPending where read := fun es => onlyAbout (takesPendingCases.flatMap (·.2.2)) (ueSteps ueGetsPendingAnswer .whole es)

def takesSubscriptionChangeCases : List StepCase :=
  [([], [], [deletesOtherNetworksSlicing, deletesRejectedStopsT3526, updatesCurrentSlicing])]

/-- When the network slicing subscription changed, the UE deletes the slicing information of the other PLMNs and SNPNs and the stored rejected NSSAI, stopping T3526 of the deleted ones, and updates the information of the current network received. -/
abbrev takesSubscriptionChange : Rule (Step ueGetsSubscriptionChange) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesSubscriptionChangeCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesOtherNetworksSlicing, done := true }
  broken := { facts := [], deed := deletesOtherNetworksSlicing, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesSubscriptionChange.watch : Watch takesSubscriptionChange where read := fun es => onlyAbout (takesSubscriptionChangeCases.flatMap (·.2.2)) (ueSteps ueGetsSubscriptionChange .whole es)

def keepsDefaultOnSubscriptionChangeCases : List StepCase :=
  [([], [], [deletesDefaultConfigured])]

/-- It keeps the default configured NSSAI. -/
abbrev keepsDefaultOnSubscriptionChange : Rule (Step ueGetsSubscriptionChange) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsDefaultOnSubscriptionChangeCases
  demands x := x.done = false
  respected := { facts := [], deed := deletesDefaultConfigured, done := false }
  broken := { facts := [], deed := deletesDefaultConfigured, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsDefaultOnSubscriptionChange.watch : Watch keepsDefaultOnSubscriptionChange where read := fun es => onlyAbout (keepsDefaultOnSubscriptionChangeCases.flatMap (·.2.2)) (ueSteps ueGetsSubscriptionChange .whole es)

def takesDefaultConfiguredCases : List StepCase :=
  [([], [snpnMode], [replacesDefault]),
   ([snpnMode], [], [replacesDefaultOfEntry])]

/-- A new default configured NSSAI in a DL NAS TRANSPORT replaces the stored one; in an SNPN, the one of the selected entry of the list of subscriber data or of the PLMN subscription. -/
abbrev takesDefaultConfigured : Rule (Step ueGetsDefaultConfigured) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesDefaultConfiguredCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := replacesDefault, done := true }
  broken := { facts := [(snpnMode, false)], deed := replacesDefault, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesDefaultConfigured.watch : Watch takesDefaultConfigured where read := fun es => onlyAbout (takesDefaultConfiguredCases.flatMap (·.2.2)) (ueSteps ueGetsDefaultConfigured .whole es)

def takesOnDemandCases : List StepCase :=
  [([], [], [replacesOnDemand])]

/-- An on-demand NSSAI in a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND replaces the stored one of the serving PLMN. -/
abbrev takesOnDemand : Rule (Step ueGetsOnDemand) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesOnDemandCases
  demands x := x.done = true
  respected := { facts := [], deed := replacesOnDemand, done := true }
  broken := { facts := [], deed := replacesOnDemand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesOnDemand.watch : Watch takesOnDemand where read := fun es => onlyAbout (takesOnDemandCases.flatMap (·.2.2)) (ueSteps ueGetsOnDemand .whole es)

def stopsBackOffOfRemovedSliceCases : List StepCase :=
  [([t3584Or3585Runs], [], [stopsSliceBackOff])]

/-- When an S-NSSAI leaves the allowed, partially allowed or configured NSSAI by a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND, the UE stops T3584 and T3585 for it, for every PLMN or equivalent SNPN where they run. -/
abbrev stopsBackOffOfRemovedSlice : Rule (Step ueLosesListedSlice) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsBackOffOfRemovedSliceCases
  demands x := x.done = true
  respected := { facts := [(t3584Or3585Runs, true)], deed := stopsSliceBackOff, done := true }
  broken := { facts := [(t3584Or3585Runs, true)], deed := stopsSliceBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsBackOffOfRemovedSlice.watch : Watch stopsBackOffOfRemovedSlice where read := fun es => onlyAbout (stopsBackOffOfRemovedSliceCases.flatMap (·.2.2)) (ueSteps ueLosesListedSlice .whole es)

end FiveG.Nas
