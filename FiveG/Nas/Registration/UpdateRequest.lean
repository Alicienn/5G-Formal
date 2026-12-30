import FiveG.Nas.Registration.Vocabulary

/-! what the UE puts in the REGISTRATION REQUEST of a registration for mobility and periodic registration update (24.501 5.5.1.3.2) -/
namespace FiveG.Nas

def noMicoWhenStoppingCases : List StepCase :=
  [([forUpdate, stopsMico], [asksMico], [includesMico])]

/-- A UE that needs to stop the use of MICO mode does not include the MICO indication IE. -/
abbrev noMicoWhenStopping : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noMicoWhenStoppingCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (stopsMico, true), (asksMico, false)], deed := includesMico, done := false }
  broken := { facts := [(forUpdate, true), (stopsMico, true), (asksMico, false)], deed := includesMico, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMicoWhenStopping.watch : Watch noMicoWhenStopping where read := fun es => onlyAbout (noMicoWhenStoppingCases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def shouldAskKeysCases : List StepCase :=
  [([forUpdate, taiNotInList, keyNotForTai], [], [asksCipheringKeys]),
   ([forUpdate, t3512ExpiredIdle, keysExpireSoon], [], [asksCipheringKeys])]

/-- For case a), a UE whose ciphering keys do not apply in the current TAI, and for case b), one whose keys expire before T3512 would, should ask for ciphering keys in the Additional information requested IE. -/
abbrev shouldAskKeys : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldAskKeysCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (taiNotInList, true), (keyNotForTai, true)], deed := asksCipheringKeys, done := true }
  broken := { facts := [(forUpdate, true), (taiNotInList, true), (keyNotForTai, true)], deed := asksCipheringKeys, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldAskKeys.watch : Watch shouldAskKeys where read := fun es => onlyAbout (shouldAskKeysCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def tellsRadioChangeCases : List StepCase :=
  [([forUpdate, radioChangedIdle], [], [setsRcuBit]),
   ([forUpdate, radioChangedIdle, supportsRacs, hasNewConfigurationId], [nbN1], [givesNewConfigurationId])]

/-- For case n), the UE says in the NG-RAN-RCU bit that its radio capability must be updated; outside NB-N1 mode, a UE supporting RACS with an applicable ID for its new radio configuration includes it. -/
abbrev tellsRadioChange : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsRadioChangeCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (radioChangedIdle, true)], deed := setsRcuBit, done := true }
  broken := { facts := [(forUpdate, true), (radioChangedIdle, true)], deed := setsRcuBit, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsRadioChange.watch : Watch tellsRadioChange where read := fun es => onlyAbout (tellsRadioChangeCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def givesGutiInUpdateCases : List StepCase :=
  [([forUpdate, holdsValidGuti], [mapsFrom4gNow, holdsTwoPlmnGutis], [givesValidGuti]),
   ([forUpdate, holdsValidGuti, snpnMode], [mapsFrom4gNow], [givesValidGuti]),
   ([forUpdate, registersWithSnpn, gutiOfOtherSnpn], [mapsFrom4gNow], [includesNidOfGuti]),
   ([forUpdate, holdsTwoPlmnGutis, oneGutiFromHere], [mapsFrom4gNow, snpnMode], [givesGutiOfHere, addsOtherNativeGuti]),
   ([forUpdate, holdsTwoPlmnGutis], [mapsFrom4gNow, snpnMode, oneGutiFromHere], [givesGutiOfThisAccess])]

/-- Out of case a), the UE gives its valid 5G-GUTI, with the NID of the SNPN that assigned it when this is another SNPN than the one of the registration. Outside SNPN access operation mode, with two valid native 5G-GUTIs of PLMNs, it gives the one of the PLMN of the registration and the other one in the Additional GUTI IE; when neither is of this PLMN, the one assigned over the access of the registration. -/
abbrev givesGutiInUpdate : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesGutiInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (holdsValidGuti, true), (mapsFrom4gNow, false), (holdsTwoPlmnGutis, false)], deed := givesValidGuti, done := true }
  broken := { facts := [(forUpdate, true), (holdsValidGuti, true), (mapsFrom4gNow, false), (holdsTwoPlmnGutis, false)], deed := givesValidGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesGutiInUpdate.watch : Watch givesGutiInUpdate where read := fun es => onlyAbout (givesGutiInUpdateCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def requestsWithSessionsCases : List StepCase :=
  [([forUpdate, sessionSlicesHere], [onlyPeriodic, nbNoSliceCase, registeredForOnboarding], [requestsSessionSlices]),
   ([forUpdate, noApplicableSlices, sessionsToVisited], [onlyPeriodic, nbNoSliceCase, registeredForOnboarding], [mapsSessionSlices])]

/-- The Requested NSSAI IE also has the S-NSSAIs applicable here, with their mapped ones, of each active PDU session and of each PDN connection moved from S1 mode; without such S-NSSAIs, moving to a visited PLMN, the UE gives their HPLMN S-NSSAIs in the Requested mapped NSSAI IE. -/
abbrev requestsWithSessions : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsWithSessionsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (sessionSlicesHere, true), (onlyPeriodic, false), (nbNoSliceCase, false), (registeredForOnboarding, false)], deed := requestsSessionSlices, done := true }
  broken := { facts := [(forUpdate, true), (sessionSlicesHere, true), (onlyPeriodic, false), (nbNoSliceCase, false), (registeredForOnboarding, false)], deed := requestsSessionSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsWithSessions.watch : Watch requestsWithSessions where read := fun es => onlyAbout (requestsWithSessionsCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def atMostEightSlicesCases : List StepCase :=
  [([forUpdate], [], [exceedsEightSlices])]

/-- The Requested NSSAI IE and the Requested mapped NSSAI IE have at most eight S-NSSAI values together. -/
abbrev atMostEightSlices : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase atMostEightSlicesCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true)], deed := exceedsEightSlices, done := false }
  broken := { facts := [(forUpdate, true)], deed := exceedsEightSlices, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostEightSlices.watch : Watch atMostEightSlices where read := fun es => onlyAbout (atMostEightSlicesCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def addsBeyondPendingCases : List StepCase :=
  [([forUpdate, withPending, wantsMoreSlices], [], [requestsAdditionalSlices])]

/-- A UE that stores a pending NSSAI and intends to register over the same access to more S-NSSAIs requests these. -/
abbrev addsBeyondPending : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase addsBeyondPendingCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (withPending, true), (wantsMoreSlices, true)], deed := requestsAdditionalSlices, done := true }
  broken := { facts := [(forUpdate, true), (withPending, true), (wantsMoreSlices, true)], deed := requestsAdditionalSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addsBeyondPending.watch : Watch addsBeyondPending where read := fun es => onlyAbout (addsBeyondPendingCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def releasesOutsideCommonNssrgCases : List StepCase :=
  [([forUpdate, nssrgReleaseCase], [], [releasesOutsideNssrg])]

/-- Registered with NSSRG information over the other access to the current PLMN and coming to it from another PLMN over the current access, the UE releases locally its PDU sessions and PDN connections whose S-NSSAIs share no NSSRG value of the current PLMN. -/
abbrev releasesOutsideCommonNssrg : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesOutsideCommonNssrgCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (nssrgReleaseCase, true)], deed := releasesOutsideNssrg, done := true }
  broken := { facts := [(forUpdate, true), (nssrgReleaseCase, true)], deed := releasesOutsideNssrg, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOutsideCommonNssrg.watch : Watch releasesOutsideCommonNssrg where read := fun es => onlyAbout (releasesOutsideCommonNssrgCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

end FiveG.Nas
