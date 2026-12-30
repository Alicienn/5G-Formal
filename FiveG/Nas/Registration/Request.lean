import FiveG.Nas.Registration.Vocabulary

/-! What the REGISTRATION REQUEST of an initial registration carries, but for the capabilities (24.501 5.5.1.2.2) -/
namespace FiveG.Nas

def mapsGutiFrom4gCases : List StepCase :=
  [([mapsFrom4g], [registeringForOnboarding, forUpdate], [givesMappedGuti, saysNotEmmRegistered, includesAttach]),
   ([forUpdate, mapsFrom4gNow], [], [givesMappedGuti])]

/-- First choice: a UE that was registered in S1 mode before EMM-DEREGISTERED, was told that interworking without N26 is not supported, and has an EPS security context and a valid native 4G-GUTI gives a 5G-GUTI mapped from this 4G-GUTI, a UE status IE saying that it is not in EMM-REGISTERED, and an ATTACH REQUEST in the EPS NAS message container IE. -/
abbrev mapsGutiFrom4g : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mapsGutiFrom4gCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (mapsFrom4g, true), (registeringForOnboarding, false)], deed := givesMappedGuti, done := true }
  broken := { facts := [(forUpdate, false), (mapsFrom4g, true), (registeringForOnboarding, false)], deed := givesMappedGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsGutiFrom4g.watch : Watch mapsGutiFrom4g where read := fun es => onlyAbout (mapsGutiFrom4gCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def addsRealGutiCases : List StepCase :=
  [([mapsFrom4g, gutiFromSame], [registeringForOnboarding, forUpdate], [addsGutiOfSame]),
   ([mapsFrom4g, gutiFromEquivalent], [registeringForOnboarding, gutiFromSame, forUpdate], [addsGutiOfEquivalent]),
   ([mapsFrom4g, gutiFromOther], [registeringForOnboarding, gutiFromSame, gutiFromEquivalent, forUpdate], [addsGutiOfOther]),
   ([forUpdate, mapsFrom4gNow, gutiFromSame], [], [addsGutiOfSame]),
   ([forUpdate, mapsFrom4gNow, gutiFromEquivalent], [gutiFromSame], [addsGutiOfEquivalent]),
   ([forUpdate, mapsFrom4gNow, gutiFromOther], [gutiFromSame, gutiFromEquivalent], [addsGutiOfOther])]

/-- In that case, a UE that also holds a valid 5G-GUTI gives it in the Additional GUTI IE: the one of the same PLMN if there is one, else that of an equivalent PLMN, else that of any other PLMN. -/
abbrev addsRealGuti : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase addsRealGutiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (mapsFrom4g, true), (gutiFromSame, true), (registeringForOnboarding, false)], deed := addsGutiOfSame, done := true }
  broken := { facts := [(forUpdate, false), (mapsFrom4g, true), (gutiFromSame, true), (registeringForOnboarding, false)], deed := addsGutiOfSame, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addsRealGuti.watch : Watch addsRealGuti where read := fun es => onlyAbout (addsRealGutiCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def additionalGutiInOrderCases : List StepCase :=
  [([mapsFrom4g, gutiFromSame], [forUpdate], [addsGutiOfEquivalent, addsGutiOfOther]),
   ([mapsFrom4g, gutiFromEquivalent], [gutiFromSame, forUpdate], [addsGutiOfOther]),
   ([forUpdate, mapsFrom4gNow, gutiFromSame], [], [addsGutiOfEquivalent, addsGutiOfOther]),
   ([forUpdate, mapsFrom4gNow, gutiFromEquivalent], [gutiFromSame], [addsGutiOfOther])]

/-- The order counts: the UE gives in the Additional GUTI IE no 5G-GUTI of a later choice when it holds one of an earlier choice. -/
abbrev additionalGutiInOrder : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase additionalGutiInOrderCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (mapsFrom4g, true), (gutiFromSame, true)], deed := addsGutiOfEquivalent, done := false }
  broken := { facts := [(forUpdate, false), (mapsFrom4g, true), (gutiFromSame, true)], deed := addsGutiOfEquivalent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalGutiInOrder.watch : Watch additionalGutiInOrder where read := fun es => onlyAbout (additionalGutiInOrderCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def givesItsGutiCases : List StepCase :=
  [([gutiFromSame], [mapsFrom4g, registeringForOnboarding, forUpdate], [givesGutiOfSame]),
   ([gutiFromEquivalent], [mapsFrom4g, registeringForOnboarding, gutiFromSame, forUpdate], [givesGutiOfEquivalent]),
   ([gutiFromOther], [mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, forUpdate], [givesGutiOfOther]),
   ([registersWithSnpn, gutiFromEquivalent], [mapsFrom4g, registeringForOnboarding, gutiFromSame, forUpdate], [includesNidOfGuti]),
   ([registersWithSnpn, gutiFromOther], [mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, forUpdate], [includesNidOfGuti])]

/-- Next choices, for a UE that does not register for onboarding services in SNPN: its valid 5G-GUTI, assigned over either access, of the PLMN or SNPN of the registration; without one, that of an equivalent PLMN, or of an equivalent SNPN with a globally unique identity; without one, that of any other such network. For an SNPN, in the last two cases, the NID of the SNPN that assigned it goes in the NID IE. -/
abbrev givesItsGuti : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesItsGutiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (gutiFromSame, true), (mapsFrom4g, false), (registeringForOnboarding, false)], deed := givesGutiOfSame, done := true }
  broken := { facts := [(forUpdate, false), (gutiFromSame, true), (mapsFrom4g, false), (registeringForOnboarding, false)], deed := givesGutiOfSame, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesItsGuti.watch : Watch givesItsGuti where read := fun es => onlyAbout (givesItsGutiCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def givesSuciOrPeiCases : List StepCase :=
  [([plainSuciAvailable], [mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, gutiFromOther, forUpdate], [givesPlainSuci]),
   ([registersForEmergency], [mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, gutiFromOther, plainSuciAvailable, forUpdate], [givesPeiHere]),
   ([registeringForOnboarding], [forUpdate], [givesOnboardingSuci])]

/-- Last choices: without any of these, the UE gives its SUCI other than an onboarding one, if available and if it does not register for onboarding services in SNPN; with neither a valid 5G-GUTI nor such a SUCI, a UE that registers for emergency services gives its PEI. A UE that registers for onboarding services in SNPN gives an onboarding SUCI. -/
abbrev givesSuciOrPei : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesSuciOrPeiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (plainSuciAvailable, true), (mapsFrom4g, false), (registeringForOnboarding, false), (gutiFromSame, false), (gutiFromEquivalent, false), (gutiFromOther, false)], deed := givesPlainSuci, done := true }
  broken := { facts := [(forUpdate, false), (plainSuciAvailable, true), (mapsFrom4g, false), (registeringForOnboarding, false), (gutiFromSame, false), (gutiFromEquivalent, false), (gutiFromOther, false)], deed := givesPlainSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSuciOrPei.watch : Watch givesSuciOrPei where read := fun es => onlyAbout (givesSuciOrPeiCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def identityInOrderCases : List StepCase :=
  [([mapsFrom4g], [registeringForOnboarding, forUpdate], [givesGutiOfSame, givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere]),
   ([gutiFromSame], [mapsFrom4g, registeringForOnboarding, forUpdate], [givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere]),
   ([gutiFromEquivalent], [mapsFrom4g, registeringForOnboarding, gutiFromSame, forUpdate], [givesGutiOfOther, givesPlainSuci, givesPeiHere]),
   ([gutiFromOther], [mapsFrom4g, registeringForOnboarding, gutiFromSame, gutiFromEquivalent, forUpdate], [givesPlainSuci, givesPeiHere]),
   ([plainSuciAvailable], [forUpdate], [givesPeiHere]),
   ([], [registersForEmergency, forUpdate], [givesPeiHere]),
   ([registeringForOnboarding], [forUpdate], [givesGutiOfSame, givesGutiOfEquivalent, givesGutiOfOther, givesPlainSuci, givesPeiHere]),
   ([], [registeringForOnboarding, forUpdate], [givesOnboardingSuci])]

/-- The order counts: the UE gives in the 5GS mobile identity IE no identity of a later choice when one of an earlier choice applies, and for onboarding services in SNPN none but the onboarding SUCI, which serves for nothing else. -/
abbrev identityInOrder : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identityInOrderCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (mapsFrom4g, true), (registeringForOnboarding, false)], deed := givesGutiOfSame, done := false }
  broken := { facts := [(forUpdate, false), (mapsFrom4g, true), (registeringForOnboarding, false)], deed := givesGutiOfSame, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityInOrder.watch : Watch identityInOrder where read := fun es => onlyAbout (identityInOrderCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def suciSentOnceCases : List StepCase :=
  [([givesSuciNow], [runsT3519, forUpdate], [startsT3519Storing]),
   ([givesSuciNow, runsT3519], [forUpdate], [givesStoredSuci])]

/-- When the UE gives a SUCI and T3519 does not run, it starts T3519 and stores the SUCI sent; while T3519 runs, it gives the stored SUCI. -/
abbrev suciSentOnce : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suciSentOnceCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (givesSuciNow, true), (runsT3519, false)], deed := startsT3519Storing, done := true }
  broken := { facts := [(forUpdate, false), (givesSuciNow, true), (runsT3519, false)], deed := startsT3519Storing, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciSentOnce.watch : Watch suciSentOnce where read := fun es => onlyAbout (suciSentOnceCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def noNewSuciWhileT3519Cases : List StepCase :=
  [([runsT3519], [forUpdate], [startsT3519Storing])]

/-- While T3519 runs, the UE does not start it again with another SUCI. -/
abbrev noNewSuciWhileT3519 : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noNewSuciWhileT3519Cases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (runsT3519, true)], deed := startsT3519Storing, done := false }
  broken := { facts := [(forUpdate, false), (runsT3519, true)], deed := startsT3519Storing, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewSuciWhileT3519.watch : Watch noNewSuciWhileT3519 where read := fun es => onlyAbout (noNewSuciWhileT3519Cases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def saysMovingFromEpcCases : List StepCase :=
  [([registeredInEpsDual], [forUpdate], [saysEmmRegistered]),
   ([forUpdate, singleRegistration, afterS1Change], [], [saysEmmRegistered])]

/-- In dual-registration mode and in EMM-REGISTERED, the UE says so in the UE status IE. -/
abbrev saysMovingFromEpc : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase saysMovingFromEpcCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (registeredInEpsDual, true)], deed := saysEmmRegistered, done := true }
  broken := { facts := [(forUpdate, false), (registeredInEpsDual, true)], deed := saysEmmRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def saysMovingFromEpc.watch : Watch saysMovingFromEpc where read := fun es => onlyAbout (saysMovingFromEpcCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def lastTaiInRequestCases : List StepCase :=
  [([lastTaiAvailable], [], [givesLastTai])]

/-- The UE includes the last visited registered TAI if it has one. -/
abbrev lastTaiInRequest : Rule (Step fillsInitialIdentity) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lastTaiInRequestCases
  demands x := x.done = true
  respected := { facts := [(lastTaiAvailable, true)], deed := givesLastTai, done := true }
  broken := { facts := [(lastTaiAvailable, true)], deed := givesLastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastTaiInRequest.watch : Watch lastTaiInRequest where read := fun es => onlyAbout (lastTaiInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialIdentity .whole es)

def smsOverNasBitCases : List StepCase :=
  [([smsOverNasWanted], [], [saysSmsSupported]),
   ([updateTypeForOther], [smsOverNasWanted, forUpdate], [saysSmsNotSupported]),
   ([forUpdate, updateTypeForOther, lastAskedSms], [smsChangeTold], [saysSmsSupported]),
   ([forUpdate, updateTypeForOther], [lastAskedSms, smsChangeTold], [saysSmsNotSupported]),
   ([forUpdate, smsNoLongerNeeded], [], [includesUpdateType, saysSmsNotSupported])]

/-- A UE that requests SMS over NAS sets the SMS requested bit of the 5GS update type IE to supported; one that includes this IE for another reason, and does not need to register for SMS over NAS, sets it to not supported. -/
abbrev smsOverNasBit : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smsOverNasBitCases
  demands x := x.done = true
  respected := { facts := [(smsOverNasWanted, true)], deed := saysSmsSupported, done := true }
  broken := { facts := [(smsOverNasWanted, true)], deed := saysSmsSupported, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsOverNasBit.watch : Watch smsOverNasBit where read := fun es => onlyAbout (smsOverNasBitCases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def micoInRequestCases : List StepCase :=
  [([asksMico], [], [includesMico]),
   ([asksMico, strictlyPeriodicTimer], [], [saysStrictlyPeriodic]),
   ([wantsActiveTime], [], [includesActiveTime])]

/-- A UE that supports MICO mode and requests it includes the MICO indication IE, with the strictly periodic registration timer indication set if it supports this timer. A UE that requests an active time value puts it in the T3324 IE. -/
abbrev micoInRequest : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoInRequestCases
  demands x := x.done = true
  respected := { facts := [(asksMico, true)], deed := includesMico, done := true }
  broken := { facts := [(asksMico, true)], deed := includesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoInRequest.watch : Watch micoInRequest where read := fun es => onlyAbout (micoInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def mayAskT3512Cases : List StepCase :=
  [([includesT3324Now], [], [asksT3512])]

/-- A UE that includes the T3324 IE may also request a T3512 value by the Requested T3512 IE. -/
abbrev mayAskT3512 : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskT3512Cases
  demands x := x.done = true
  respected := { facts := [(includesT3324Now, true)], deed := asksT3512, done := true }
  broken := { facts := [(includesT3324Now, true)], deed := asksT3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskT3512.watch : Watch mayAskT3512 where read := fun es => onlyAbout (mayAskT3512Cases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def noT3512WithoutT3324Cases : List StepCase :=
  [([], [includesT3324Now], [asksT3512])]

/-- Without the T3324 IE, the UE does not include the Requested T3512 IE. -/
abbrev noT3512WithoutT3324 : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noT3512WithoutT3324Cases
  demands x := x.done = false
  respected := { facts := [(includesT3324Now, false)], deed := asksT3512, done := false }
  broken := { facts := [(includesT3324Now, false)], deed := asksT3512, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3512WithoutT3324.watch : Watch noT3512WithoutT3324 where read := fun es => onlyAbout (noT3512WithoutT3324Cases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def drxInRequestCases : List StepCase :=
  [([needsOwnDrx], [onlyPeriodic], [includesDrx]),
   ([nbN1, needsOwnDrxNb], [onlyPeriodic], [includesDrxNb]),
   ([wantsEdrx], [], [asksEdrx]),
   ([forUpdate, changesOwnDrx], [onlyPeriodic], [includesDrx]),
   ([forUpdate, nbN1, changesOwnDrxNb], [onlyPeriodic], [includesDrxNb])]

/-- The UE includes the Requested DRX parameters IE if it needs UE specific DRX parameters; in NB-N1 mode, the Requested NB-N1 mode DRX parameters IE if it needs those of this mode; and the Requested extended DRX parameters IE if it supports eDRX and requests it. -/
abbrev drxInRequest : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase drxInRequestCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (needsOwnDrx, true)], deed := includesDrx, done := true }
  broken := { facts := [(onlyPeriodic, false), (needsOwnDrx, true)], deed := includesDrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxInRequest.watch : Watch drxInRequest where read := fun es => onlyAbout (drxInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def ladnInRequestCases : List StepCase :=
  [([needsLadnNames], [onlyPeriodic], [asksNamedLadns]),
   ([asksLadnAtAll], [needsLadnNames, onlyPeriodic], [asksLadnWithoutName])]

/-- A UE that wants LADN information includes the LADN indication IE: with a value for each LADN DNN of interest, or with none to ask for LADN information in general. -/
abbrev ladnInRequest : Rule (Step fillsInitialUses) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ladnInRequestCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (needsLadnNames, true)], deed := asksNamedLadns, done := true }
  broken := { facts := [(onlyPeriodic, false), (needsLadnNames, true)], deed := asksNamedLadns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnInRequest.watch : Watch ladnInRequest where read := fun es => onlyAbout (ladnInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialUses .whole es)

def requestsItsSlicesCases : List StepCase :=
  [([hasNssaiHere], [intendedAllPending, registeringForOnboarding, forUpdate], [givesRequestedNssai]),
   ([hasNssaiHere, mappedProvided], [intendedAllPending, registeringForOnboarding, forUpdate], [givesMappedOfRequested]),
   ([forUpdate, hasNssaiHere, nbN1, changesSlices], [onlyPeriodic, disasterUpdate, intendedAllPending, nbNoSliceCase, registeredForOnboarding], [givesRequestedNssai]),
   ([forUpdate, hasNssaiHere, nbN1, enteredNewRa], [onlyPeriodic, disasterUpdate, intendedAllPending, nbNoSliceCase, registeredForOnboarding], [givesRequestedNssai]),
   ([forUpdate, hasNssaiHere], [onlyPeriodic, disasterUpdate, intendedAllPending, nbN1, registeredForOnboarding], [givesRequestedNssai]),
   ([forUpdate, hasNssaiHere, mappedProvided, nbN1, changesSlices], [onlyPeriodic, disasterUpdate, intendedAllPending, nbNoSliceCase, registeredForOnboarding], [givesMappedOfRequested]),
   ([forUpdate, hasNssaiHere, mappedProvided, nbN1, enteredNewRa], [onlyPeriodic, disasterUpdate, intendedAllPending, nbNoSliceCase, registeredForOnboarding], [givesMappedOfRequested]),
   ([forUpdate, hasNssaiHere, mappedProvided], [onlyPeriodic, disasterUpdate, intendedAllPending, nbN1, registeredForOnboarding], [givesMappedOfRequested]),
   ([forUpdate, hplmnSlicesOnly], [onlyPeriodic, disasterUpdate, registeredForOnboarding, nbNoSliceCase], [givesHplmnInMapped])]

/-- A UE with an allowed, partially allowed or configured NSSAI for the current PLMN or SNPN includes the requested NSSAI with the S-NSSAIs of the slices with which it intends to register, and their mapped S-NSSAIs if the network gave some. Left out: onboarding services in SNPN, and intended slices that are all pending. -/
abbrev requestsItsSlices : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsItsSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (hasNssaiHere, true), (intendedAllPending, false), (registeringForOnboarding, false)], deed := givesRequestedNssai, done := true }
  broken := { facts := [(forUpdate, false), (hasNssaiHere, true), (intendedAllPending, false), (registeringForOnboarding, false)], deed := givesRequestedNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsItsSlices.watch : Watch requestsItsSlices where read := fun es => onlyAbout (requestsItsSlicesCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def requestsFromItsListsCases : List StepCase :=
  [([hasNssaiHere], [forUpdate], [requestsBeyondLists]),
   ([forUpdate, hasNssaiHere], [hasSessionsToTransfer], [requestsBeyondLists])]

/-- With an allowed, partially allowed or configured NSSAI for the current PLMN or SNPN, the UE forms the requested NSSAI from them, whole or in part: it requests no S-NSSAI that is in none of them. -/
abbrev requestsFromItsLists : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsFromItsListsCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (hasNssaiHere, true)], deed := requestsBeyondLists, done := false }
  broken := { facts := [(forUpdate, false), (hasNssaiHere, true)], deed := requestsBeyondLists, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsFromItsLists.watch : Watch requestsFromItsLists where read := fun es => onlyAbout (requestsFromItsListsCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def requestsSliceToReplaceCases : List StepCase :=
  [([replacedStillConfigured, needsReplacedSlice], [forUpdate], [requestsReplacedSlice]),
   ([forUpdate, replacedStillConfigured, needsReplacedSlice], [], [requestsReplacedInEither])]

/-- If the configured NSSAI has both the S-NSSAI to be replaced and its alternative, and the UE needs to request the first, it puts this one in the requested NSSAI. -/
abbrev requestsSliceToReplace : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsSliceToReplaceCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (replacedStillConfigured, true), (needsReplacedSlice, true)], deed := requestsReplacedSlice, done := true }
  broken := { facts := [(forUpdate, false), (replacedStillConfigured, true), (needsReplacedSlice, true)], deed := requestsReplacedSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsSliceToReplace.watch : Watch requestsSliceToReplace where read := fun es => onlyAbout (requestsSliceToReplaceCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def noUntimelySliceCases : List StepCase :=
  [([sliceOutOfTime], [], [requestsUntimelySlice]),
   ([sliceOutOfTimeElsewhere], [], [requestsUntimelySlice])]

/-- The UE does not request an S-NSSAI that its time validity information says is not available, be it the information of this access, if the UE supports it, or that of the other access in the same PLMN. -/
abbrev noUntimelySlice : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUntimelySliceCases
  demands x := x.done = false
  respected := { facts := [(sliceOutOfTime, true)], deed := requestsUntimelySlice, done := false }
  broken := { facts := [(sliceOutOfTime, true)], deed := requestsUntimelySlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUntimelySlice.watch : Watch noUntimelySlice where read := fun es => onlyAbout (noUntimelySliceCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def requestsDefaultSlicesCases : List StepCase :=
  [([hasDefaultNssai], [hasNssaiHere, intendedAllPending, registeringForOnboarding, forUpdate], [requestsFromDefault, saysMadeFromDefault]),
   ([forUpdate, hasDefaultNssai], [hasNssaiHere, sessionSlicesHere, intendedAllPending, registeredForOnboarding, onlyPeriodic, nbNoSliceCase], [requestsFromDefault, saysMadeFromDefault])]

/-- Without any allowed, partially allowed or configured NSSAI for the current PLMN or SNPN, a UE with a default configured NSSAI requests S-NSSAIs from it and says so in the Network slicing indication IE. Left out: onboarding services in SNPN, and intended slices that are all pending. -/
abbrev requestsDefaultSlices : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsDefaultSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (hasDefaultNssai, true), (hasNssaiHere, false), (intendedAllPending, false), (registeringForOnboarding, false)], deed := requestsFromDefault, done := true }
  broken := { facts := [(forUpdate, false), (hasDefaultNssai, true), (hasNssaiHere, false), (intendedAllPending, false), (registeringForOnboarding, false)], deed := requestsFromDefault, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsDefaultSlices.watch : Watch requestsDefaultSlices where read := fun es => onlyAbout (requestsDefaultSlicesCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def noNssaiToRequestCases : List StepCase :=
  [([], [hasNssaiHere, hasDefaultNssai, forUpdate], [givesRequestedNssai, requestsFromDefault]),
   ([intendedAllPending], [], [givesRequestedNssai, requestsFromDefault]),
   ([registeringForOnboarding], [forUpdate], [givesRequestedNssai, requestsFromDefault]),
   ([forUpdate], [hasNssaiHere, sessionSlicesHere, hasDefaultNssai], [givesRequestedNssai, requestsFromDefault, givesRequestedMapped]),
   ([forUpdate, registeredForOnboarding], [], [givesRequestedNssai, requestsFromDefault]),
   ([forUpdate, onlyPeriodic], [], [givesRequestedNssai, requestsFromDefault]),
   ([forUpdate, nbN1, nbNoSliceCase], [onlyPeriodic, disasterUpdate], [givesRequestedNssai, requestsFromDefault])]

/-- The UE includes no requested NSSAI if it has none of these NSSAIs, if the slices with which it intends to register are all in the pending NSSAI, or if it registers for onboarding services in SNPN. -/
abbrev noNssaiToRequest : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noNssaiToRequestCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (hasNssaiHere, false), (hasDefaultNssai, false)], deed := givesRequestedNssai, done := false }
  broken := { facts := [(forUpdate, false), (hasNssaiHere, false), (hasDefaultNssai, false)], deed := givesRequestedNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNssaiToRequest.watch : Watch noNssaiToRequest where read := fun es => onlyAbout (noNssaiToRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def requestsWithCommonNssrgCases : List StepCase :=
  [([nssrgKnown], [], [requestsNoCommonNssrg]),
   ([allowedOnOther], [], [requestsApartFromOther]),
   ([registersOnOtherPlmnToo], [], [requestsApartAcross]),
   ([pendingStillWanted], [], [requestsApartFromPending])]

/-- With NSSRG information, the S-NSSAIs taken from the configured NSSAI have at least one NSSRG value in common. They also share one with all those of the allowed NSSAI of the other access, where the UE is registered; with those requested over the other access in a different PLMN at the same time; and with the pending NSSAI that the UE still wants to use. -/
abbrev requestsWithCommonNssrg : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsWithCommonNssrgCases
  demands x := x.done = false
  respected := { facts := [(nssrgKnown, true)], deed := requestsNoCommonNssrg, done := false }
  broken := { facts := [(nssrgKnown, true)], deed := requestsNoCommonNssrg, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsWithCommonNssrg.watch : Watch requestsWithCommonNssrg where read := fun es => onlyAbout (requestsWithCommonNssrgCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def mayRequestUngroupedCases : List StepCase :=
  [([nssrgKnown, addedInS1NoNssrg], [], [requestsUngroupedFromS1])]

/-- The UE may also request the S-NSSAIs that were added to the configured NSSAI in S1 mode and have no NSSRG information. -/
abbrev mayRequestUngrouped : Rule (Step fillsInitialSlices) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestUngroupedCases
  demands x := x.done = true
  respected := { facts := [(nssrgKnown, true), (addedInS1NoNssrg, true)], deed := requestsUngroupedFromS1, done := true }
  broken := { facts := [(nssrgKnown, true), (addedInS1NoNssrg, true)], deed := requestsUngroupedFromS1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestUngrouped.watch : Watch mayRequestUngrouped where read := fun es => onlyAbout (mayRequestUngroupedCases.flatMap (·.2.2)) (ueSteps fillsInitialSlices .whole es)

def noRejectedSliceCases : List StepCase :=
  [([sliceIsRejected], [sliceRejectedForArea], [requestsThisSlice]),
   ([sliceIsRejected], [insideSliceArea], [requestsThisSlice]),
   ([slicePartlyRejected, taiRejectsSlice], [insideSliceArea, forUpdate], [requestsThisSlice]),
   ([forUpdate, partialSliceMove, slicePartlyRejected, taiRejectsSlice], [insideSliceArea], [requestsThisSlice])]

/-- Taken from the configured NSSAI, an S-NSSAI that is rejected, or associated with a rejected one, is not requested; nor is one of the partially rejected NSSAI in a tracking area where it is rejected. The exceptions, inside the NS-AoS, are those of the next rule. -/
abbrev noRejectedSlice : Rule (Step considersConfiguredSlice) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRejectedSliceCases
  demands x := x.done = false
  respected := { facts := [(sliceIsRejected, true), (sliceRejectedForArea, false)], deed := requestsThisSlice, done := false }
  broken := { facts := [(sliceIsRejected, true), (sliceRejectedForArea, false)], deed := requestsThisSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRejectedSlice.watch : Watch noRejectedSlice where read := fun es => onlyAbout (noRejectedSliceCases.flatMap (·.2.2)) (ueSteps considersConfiguredSlice .whole es)

def mayRequestInsideAreaCases : List StepCase :=
  [([sliceRejectedForArea, insideSliceArea], [], [requestsThisSlice]),
   ([slicePartlyRejected, taiRejectsSlice, insideSliceArea], [sliceIsRejected, forUpdate], [requestsThisSlice]),
   ([forUpdate, partialSliceMove, slicePartlyRejected, taiRejectsSlice, insideSliceArea], [sliceIsRejected], [requestsThisSlice])]

/-- Inside its NS-AoS, the UE may request an S-NSSAI that was rejected as not available in the current registration area, or one of the partially rejected NSSAI in a tracking area where it is rejected. -/
abbrev mayRequestInsideArea : Rule (Step considersConfiguredSlice) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestInsideAreaCases
  demands x := x.done = true
  respected := { facts := [(sliceRejectedForArea, true), (insideSliceArea, true)], deed := requestsThisSlice, done := true }
  broken := { facts := [(sliceRejectedForArea, true), (insideSliceArea, true)], deed := requestsThisSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestInsideArea.watch : Watch mayRequestInsideArea where read := fun es => onlyAbout (mayRequestInsideAreaCases.flatMap (·.2.2)) (ueSteps considersConfiguredSlice .whole es)

def followOnWhenNeededCases : List StepCase :=
  [([registersForEmergency], [], [setsFollowOnPending]),
   ([needsProlongedSignalling], [], [setsFollowOnPending]),
   ([forUpdate, updatesForEmergencySession], [], [setsFollowOnPending]),
   ([forUpdate, updatesForEmergencyFallback], [], [setsFollowOnPending])]

/-- The UE sets Follow-on request pending when it registers for emergency services or needs to prolong the signalling connection after the registration. -/
abbrev followOnWhenNeeded : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase followOnWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(registersForEmergency, true)], deed := setsFollowOnPending, done := true }
  broken := { facts := [(registersForEmergency, true)], deed := setsFollowOnPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followOnWhenNeeded.watch : Watch followOnWhenNeeded where read := fun es => onlyAbout (followOnWhenNeededCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def s1ModeInRequestCases : List StepCase :=
  [([supportsS1], [eutraDisabled, forDisasterRoaming, forUpdate], [setsCapability "S1 mode", includesS1Capability]),
   ([supportsS1, supportsEpsUpip], [eutraDisabled, forDisasterRoaming, forUpdate], [setsCapability "EPS-UPIP, in the S1 UE network capability IE"]),
   ([supportsS1, supportsHandoverAttach], [eutraDisabled, forDisasterRoaming, forUpdate], [setsCapability "HO attach"]),
   ([forUpdate, disasterEmergencyRequest, supportsS1], [eutraDisabled], [setsCapability "S1 mode", includesS1Capability]),
   ([forUpdate, supportsS1], [onlyPeriodic, disasterUpdate, registeredForDisasterRoaming, eutraDisabled], [setsCapability "S1 mode", includesS1Capability]),
   ([forUpdate, supportsS1, supportsEpsUpip], [onlyPeriodic, disasterUpdate, registeredForDisasterRoaming, eutraDisabled], [setsCapability "EPS-UPIP, in the S1 UE network capability IE"]),
   ([forUpdate, supportsS1, supportsHandoverAttach], [onlyPeriodic, disasterUpdate, registeredForDisasterRoaming, eutraDisabled], [setsCapability "HO attach"])]

/-- A UE that supports S1 mode, has not disabled its E-UTRA capability and does not register for disaster roaming sets the S1 mode bit and includes the S1 UE network capability IE; there it sets the EPS-UPIP bit if it supports it; and it sets the HO attach bit if it can move a PDU session to S1 mode by an attach with request type handover. -/
abbrev s1ModeInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase s1ModeInRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (supportsS1, true), (eutraDisabled, false), (forDisasterRoaming, false)], deed := setsCapability "S1 mode", done := true }
  broken := { facts := [(forUpdate, false), (supportsS1, true), (eutraDisabled, false), (forDisasterRoaming, false)], deed := setsCapability "S1 mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1ModeInRequest.watch : Watch s1ModeInRequest where read := fun es => onlyAbout (s1ModeInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def srvccInRequestCases : List StepCase :=
  [([supports5gSrvcc], [onlyPeriodic], [setsCapability "5G-SRVCC from NG-RAN to UTRAN capability", includesClassmarkAndCodecs])]

/-- A UE that supports 5G-SRVCC from NG-RAN to UTRAN sets the bit for it and includes the Mobile station classmark 2 IE and the Supported codecs IE. -/
abbrev srvccInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase srvccInRequestCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supports5gSrvcc, true)], deed := setsCapability "5G-SRVCC from NG-RAN to UTRAN capability", done := true }
  broken := { facts := [(onlyPeriodic, false), (supports5gSrvcc, true)], deed := setsCapability "5G-SRVCC from NG-RAN to UTRAN capability", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srvccInRequest.watch : Watch srvccInRequest where read := fun es => onlyAbout (srvccInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def racsInInitialRequestCases : List StepCase :=
  [([supportsRacs], [nbN1, onlyPeriodic], [setsCapability "RACS"]),
   ([supportsRacs, hasNetworkCapabilityId], [nbN1, forUpdate], [givesNetworkCapabilityId]),
   ([supportsRacs, hasMakerCapabilityId], [nbN1, hasNetworkCapabilityId, forUpdate], [givesMakerCapabilityId]),
   ([forUpdate, racsUpdateCase, supportsRacs, hasNetworkCapabilityId], [nbN1], [givesNetworkCapabilityId]),
   ([forUpdate, racsUpdateCase, supportsRacs, hasMakerCapabilityId], [nbN1, hasNetworkCapabilityId], [givesMakerCapabilityId])]

/-- Outside NB-N1 mode, a UE that supports RACS sets the RACS bit and gives its applicable UE radio capability ID: the one that the network assigned or, without it, the one that the manufacturer assigned. -/
abbrev racsInInitialRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase racsInInitialRequestCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supportsRacs, true), (nbN1, false)], deed := setsCapability "RACS", done := true }
  broken := { facts := [(onlyPeriodic, false), (supportsRacs, true), (nbN1, false)], deed := setsCapability "RACS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def racsInInitialRequest.watch : Watch racsInInitialRequest where read := fun es => onlyAbout (racsInInitialRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def networkIdFirstCases : List StepCase :=
  [([supportsRacs, hasNetworkCapabilityId], [nbN1, forUpdate], [givesMakerCapabilityId]),
   ([forUpdate, racsUpdateCase, supportsRacs, hasNetworkCapabilityId], [nbN1], [givesMakerCapabilityId])]

/-- The ID that the manufacturer assigned is not given when there is an applicable one that the network assigned. -/
abbrev networkIdFirst : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase networkIdFirstCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (supportsRacs, true), (hasNetworkCapabilityId, true), (nbN1, false)], deed := givesMakerCapabilityId, done := false }
  broken := { facts := [(forUpdate, false), (supportsRacs, true), (hasNetworkCapabilityId, true), (nbN1, false)], deed := givesMakerCapabilityId, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIdFirst.watch : Watch networkIdFirst where read := fun es => onlyAbout (networkIdFirstCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def policySectionsInRequestCases : List StepCase :=
  [([hasPolicySections], [forUpdate], [includesStateIndication]),
   ([needsPolicyContainer], [hasPolicySections, forUpdate], [includesStateIndication]),
   ([forUpdate, singleRegistration, afterS1Change, hasPlmnPolicySections], [], [includesStateIndication]),
   ([forUpdate, singleRegistration, afterS1Change, needsPolicyContainer], [hasPlmnPolicySections], [includesStateIndication])]

/-- A UE that stores UE policy sections whose UPSI names the HPLMN, the selected PLMN or the selected SNPN includes a UE STATE INDICATION as UE policy container; so does a UE without them that needs to send a UE policy container. -/
abbrev policySectionsInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase policySectionsInRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (hasPolicySections, true)], deed := includesStateIndication, done := true }
  broken := { facts := [(forUpdate, false), (hasPolicySections, true)], deed := includesStateIndication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policySectionsInRequest.watch : Watch policySectionsInRequest where read := fun es => onlyAbout (policySectionsInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def containerByContextCases : List StepCase :=
  [([hasValidContext, needsNonCleartext], [forUpdate], [includesNasContainer]),
   ([forUpdate, fromIdleNow, hasValidContext, needsNonCleartext], [], [includesNasContainer]),
   ([forUpdate, fromS1Idle, hasValidContext, needsNonCleartext], [], [includesNasContainer]),
   ([forUpdate, changeInConnected, needsNonCleartext], [], [includesNasContainer, ciphersWithMapped])]

/-- With a valid 5G NAS security context, a UE that needs to send non-cleartext IEs includes the NAS message container IE as 4.4.6 says. -/
abbrev containerByContext : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase containerByContextCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (hasValidContext, true), (needsNonCleartext, true)], deed := includesNasContainer, done := true }
  broken := { facts := [(forUpdate, false), (hasValidContext, true), (needsNonCleartext, true)], deed := includesNasContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerByContext.watch : Watch containerByContext where read := fun es => onlyAbout (containerByContextCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def noContainerInRequestCases : List StepCase :=
  [([], [hasValidContext, forUpdate], [includesNasContainer]),
   ([hasValidContext], [needsNonCleartext, forUpdate], [includesNasContainer]),
   ([forUpdate, fromS1Idle], [hasValidContext, changeInConnected], [includesNasContainer]),
   ([forUpdate, fromIdleNow, hasValidContext], [needsNonCleartext], [includesNasContainer]),
   ([forUpdate, fromS1Idle, hasValidContext], [needsNonCleartext], [includesNasContainer]),
   ([forUpdate, changeInConnected], [needsNonCleartext], [includesNasContainer])]

/-- Without a valid 5G NAS security context, or without non-cleartext IEs to send, the UE does not include the NAS message container IE. -/
abbrev noContainerInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noContainerInRequestCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (hasValidContext, false)], deed := includesNasContainer, done := false }
  broken := { facts := [(forUpdate, false), (hasValidContext, false)], deed := includesNasContainer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noContainerInRequest.watch : Watch noContainerInRequest where read := fun es => onlyAbout (noContainerInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def asksKeysWhenNeededCases : List StepCase :=
  [([needsCipheringKeys], [onlyPeriodic], [asksCipheringKeys])]

/-- A UE that supports ciphered broadcast assistance data and needs new ciphering keys asks for them in the Additional information requested IE. -/
abbrev asksKeysWhenNeeded : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksKeysWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (needsCipheringKeys, true)], deed := asksCipheringKeys, done := true }
  broken := { facts := [(onlyPeriodic, false), (needsCipheringKeys, true)], deed := asksCipheringKeys, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksKeysWhenNeeded.watch : Watch asksKeysWhenNeeded where read := fun es => onlyAbout (asksKeysWhenNeededCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def mayGiveProbabilityCases : List StepCase :=
  [([saysWus], [registersForEmergency, forUpdate], [putsWusProbability]),
   ([saysPeips], [], [putsPeipsProbability]),
   ([saysLpWusps], [], [givesLpWuspsProbability]),
   ([forUpdate, saysWus], [hasEmergencySession], [putsWusProbability])]

/-- A UE that set the bit for the assistance may give its UE paging probability information for it: for WUS assistance, unless it registers for emergency services; for PEIPS assistance; for LP-WUSPS assistance. -/
abbrev mayGiveProbability : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveProbabilityCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (saysWus, true), (registersForEmergency, false)], deed := putsWusProbability, done := true }
  broken := { facts := [(forUpdate, false), (saysWus, true), (registersForEmergency, false)], deed := putsWusProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveProbability.watch : Watch mayGiveProbability where read := fun es => onlyAbout (mayGiveProbabilityCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def noProbabilityOtherwiseCases : List StepCase :=
  [([], [saysWus], [putsWusProbability]),
   ([registersForEmergency], [forUpdate], [putsWusProbability]),
   ([], [saysPeips], [putsPeipsProbability]),
   ([], [saysLpWusps], [givesLpWuspsProbability]),
   ([forUpdate, hasEmergencySession], [], [putsWusProbability])]

/-- Without the bit for the assistance, the UE does not give its paging probability for it; nor for WUS assistance when it registers for emergency services. -/
abbrev noProbabilityOtherwise : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noProbabilityOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(saysWus, false)], deed := putsWusProbability, done := false }
  broken := { facts := [(saysWus, false)], deed := putsWusProbability, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noProbabilityOtherwise.watch : Watch noProbabilityOtherwise where read := fun es => onlyAbout (noProbabilityOtherwiseCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def n5gcInRequestCases : List StepCase :=
  [([actsForN5gc], [forUpdate], [saysN5gc])]

/-- The W-AGF that registers on behalf of an N5GC device says so in the N5GC indication IE. -/
abbrev n5gcInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase n5gcInRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (actsForN5gc, true)], deed := saysN5gc, done := true }
  broken := { facts := [(forUpdate, false), (actsForN5gc, true)], deed := saysN5gc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n5gcInRequest.watch : Watch n5gcInRequest where read := fun es => onlyAbout (n5gcInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def aun3InRequestCases : List StepCase :=
  [([actsForAun3], [forUpdate], [saysAun3])]

/-- The 5G-RG that registers on behalf of an AUN3 device says so in the AUN3 indication IE. -/
abbrev aun3InRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase aun3InRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (actsForAun3, true)], deed := saysAun3, done := true }
  broken := { facts := [(forUpdate, false), (actsForAun3, true)], deed := saysAun3, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aun3InRequest.watch : Watch aun3InRequest where read := fun es => onlyAbout (aun3InRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def uasInRequestCases : List StepCase :=
  [([registersInitiallyForUas], [], [putsUavId]),
   ([registersInitiallyForUas, ussAddressGiven], [], [putsUssAddress]),
   ([registersInitiallyForUas, uasPayloadGiven], [], [givesUasPayload]),
   ([forUpdate, needsUasRegistration], [], [putsUavId]),
   ([forUpdate, needsUasRegistration, ussAddressGiven], [], [putsUssAddress]),
   ([forUpdate, needsUasRegistration, uasPayloadGiven], [], [givesUasPayload])]

/-- A UE that registers initially for UAS services, or starts a registration update because it must register for them (case zf of 5.5.1.3.2, whatever other case holds), gives its CAA-level UAV ID as service-level device ID, and the USS address and the service-level-AA payload with its type if the upper layers gave them. -/
abbrev uasInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uasInRequestCases
  demands x := x.done = true
  respected := { facts := [(registersInitiallyForUas, true)], deed := putsUavId, done := true }
  broken := { facts := [(registersInitiallyForUas, true)], deed := putsUavId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uasInRequest.watch : Watch uasInRequest where read := fun es => onlyAbout (uasInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def disasterPlmnInRequestCases : List StepCase :=
  [([determinedDisasterPlmn, additionalGutiThere], [additionalGutiFromIt], [givesDisasterPlmn]),
   ([determinedDisasterPlmn, disasterPlmnIsHome], [additionalGutiThere, identityIsSuci, identityGutiFromIt], [givesDisasterPlmn]),
   ([determinedDisasterPlmn], [disasterPlmnIsHome, additionalGutiThere, identityGutiFromIt], [givesDisasterPlmn]),
   ([forUpdate, disasterUpdate, disasterPlmnKnown, additionalGutiThere], [additionalGutiFromIt], [givesDisasterPlmn]),
   ([forUpdate, disasterUpdate, disasterPlmnKnown, disasterPlmnIsHome], [additionalGutiThere, identityIsSuci, identityGutiFromIt], [givesDisasterPlmn]),
   ([forUpdate, disasterUpdate, disasterPlmnKnown], [disasterPlmnIsHome, additionalGutiThere, identityGutiFromIt], [givesDisasterPlmn])]

/-- Registering for disaster roaming services, a UE that determined the PLMN with disaster condition names it in the IE for it when its identities do not show it: the Additional GUTI IE is there without a valid 5G-GUTI of that PLMN; or it is absent and the 5GS mobile identity IE has no such 5G-GUTI and, if that PLMN is the HPLMN, no SUCI either. -/
abbrev disasterPlmnInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disasterPlmnInRequestCases
  demands x := x.done = true
  respected := { facts := [(determinedDisasterPlmn, true), (additionalGutiThere, true), (additionalGutiFromIt, false)], deed := givesDisasterPlmn, done := true }
  broken := { facts := [(determinedDisasterPlmn, true), (additionalGutiThere, true), (additionalGutiFromIt, false)], deed := givesDisasterPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterPlmnInRequest.watch : Watch disasterPlmnInRequest where read := fun es => onlyAbout (disasterPlmnInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def s1AndRacsWithheldCases : List StepCase :=
  [([forDisasterRoaming], [forUpdate], [setsCapability "S1 mode", includesS1Capability]),
   ([eutraDisabled], [forUpdate], [setsCapability "S1 mode", includesS1Capability]),
   ([nbN1], [forUpdate], [setsCapability "RACS", givesNetworkCapabilityId, givesMakerCapabilityId])]

/-- In the REGISTRATION REQUEST of an initial registration, the UE neither sets the S1 mode bit nor includes the S1 UE network capability IE when it registers for disaster roaming or has disabled its E-UTRA capability; in NB-N1 mode, it neither sets the RACS bit nor gives a UE radio capability ID. -/
abbrev s1AndRacsWithheld : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase s1AndRacsWithheldCases
  demands x := x.done = false
  respected := { facts := [(forDisasterRoaming, true), (forUpdate, false)], deed := setsCapability "S1 mode", done := false }
  broken := { facts := [(forDisasterRoaming, true), (forUpdate, false)], deed := setsCapability "S1 mode", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1AndRacsWithheld.watch : Watch s1AndRacsWithheld where read := fun es => onlyAbout (s1AndRacsWithheldCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

end FiveG.Nas
