import FiveG.Nas.Registration.Vocabulary

/-! How the AMF completes the acceptance of an initial registration: T3550, SMS over NAS, feature bits, DRX, disaster roaming (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def startsT3550WithContentCases : List StepCase :=
  [([acceptHas "a 5G-GUTI"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a SOR transparent container"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "operator-defined access category definitions"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "an extended emergency number list"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a CAG information list"], [], [startsT3550Here, entersCommonInitiated]),
   ([registrationRequestHad "the RCMAP bit", acceptHas "negotiated PEIPS assistance information"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "negotiated LP-WUSPS assistance information"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "an LP-WUS status"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a UE radio capability ID"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a UE radio capability ID deletion indication"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a truncated 5G-S-TMSI configuration"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "a service-level-AA pending indication"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "an on-demand NSSAI"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "new NSSRG information"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "new S-NSSAI time validity information"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "new S-NSSAI location validity information"], [], [startsT3550Here, entersCommonInitiated]),
   ([registrationRequestHad "the RCMAN bit", acceptHas "NSAG information"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "an alternative NSSAI"], [], [startsT3550Here, entersCommonInitiated]),
   ([acceptHas "the network slicing subscription change"], [], [startsT3550Here, entersCommonInitiated])]

/-- The AMF starts T3550 and enters 5GMM-COMMON-PROCEDURE-INITIATED when the REGISTRATION ACCEPT has something that the UE has to acknowledge, as the clause lists it; for the PEIPS assistance information and the NSAG information, only if the UE said that it acknowledges them. -/
abbrev startsT3550WithContent : Rule (Step sendsAcceptNow) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase startsT3550WithContentCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a 5G-GUTI", true)], deed := startsT3550Here, done := true }
  broken := { facts := [(acceptHas "a 5G-GUTI", true)], deed := startsT3550Here, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3550WithContent.watch : Watch startsT3550WithContent where read := fun es => onlyAbout (startsT3550WithContentCases.flatMap (·.2.2)) (networkSteps sendsAcceptNow .whole es)

def takesCompletionCases : List StepCase :=
  [([], [], [stopsT3550Here, amfEntersRegistered]),
   ([acceptHas "a 5G-GUTI"], [], [holdsGutiValid]),
   ([acceptHas "negotiated PEIPS assistance information"], [], [holdsPeipsValid]),
   ([acceptHas "negotiated LP-WUSPS assistance information"], [], [holdsLpWuspsValid]),
   ([acceptHas "a UE radio capability ID"], [], [holdsCapabilityIdValid]),
   ([acceptHas "an LP-WUS status"], [], [holdsLpWusStatusValid]),
   ([acceptHas "the LP-WUS status disabled"], [], [storesLpWusOff]),
   ([acceptHas "the LP-WUS status enabled"], [], [deletesLpWusOff])]

/-- On REGISTRATION COMPLETE, the AMF stops T3550, changes to 5GMM-REGISTERED and considers as valid the 5G-GUTI, PEIPS and LP-WUSPS assistance information, UE radio capability ID and LP-WUS status that it sent; it stores "LP-WUS disabled" in the 5GMM context, or deletes it when the status is enabled. -/
abbrev takesCompletion : Rule (Step getsInitialComplete) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase takesCompletionCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsT3550Here, done := true }
  broken := { facts := [], deed := stopsT3550Here, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesCompletion.watch : Watch takesCompletion where read := fun es => onlyAbout (takesCompletionCases.flatMap (·.2.2)) (networkSteps getsInitialComplete .whole es)

def keepsConnectionForUeCases : List StepCase :=
  [([registrationRequestHad "Follow-on request pending"], [], [releasesAtOnce]),
   ([downlinkSignallingDue], [], [releasesAtOnce])]

/-- The AMF does not release the NAS signalling connection at once after the registration if the UE set Follow-on request pending or the network has downlink signalling pending. -/
abbrev keepsConnectionForUe : Rule (Step initialCompletedAtAmf) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsConnectionForUeCases
  demands x := x.done = false
  respected := { facts := [(registrationRequestHad "Follow-on request pending", true)], deed := releasesAtOnce, done := false }
  broken := { facts := [(registrationRequestHad "Follow-on request pending", true)], deed := releasesAtOnce, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsConnectionForUe.watch : Watch keepsConnectionForUe where read := fun es => onlyAbout (keepsConnectionForUeCases.flatMap (·.2.2)) (networkSteps initialCompletedAtAmf .whole es)

def shouldKeepForPc5Cases : List StepCase :=
  [([mayUseV2xPc5], [], [releasesAtOnce]),
   ([mayUseA2xPc5], [], [releasesAtOnce]),
   ([mayUseProse], [], [releasesAtOnce])]

/-- The AMF should not release the NAS signalling connection at once after the registration if the UE is authorized to use V2X or A2X communication over PC5 or 5G ProSe services. -/
abbrev shouldKeepForPc5 : Rule (Step initialCompletedAtAmf) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldKeepForPc5Cases
  demands x := x.done = false
  respected := { facts := [(mayUseV2xPc5, true)], deed := releasesAtOnce, done := false }
  broken := { facts := [(mayUseV2xPc5, true)], deed := releasesAtOnce, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldKeepForPc5.watch : Watch shouldKeepForPc5 where read := fun es => onlyAbout (shouldKeepForPc5Cases.flatMap (·.2.2)) (networkSteps initialCompletedAtAmf .whole es)

def mayTimeOnboardingCases : List StepCase :=
  [([onboardingAsked], [forUpdate], [startsOnboardingTimer]),
   ([forUpdate, registeredForOnboarding], [], [startsOnboardingTimer]),
   ([onlyConfiguresSnpn], [], [startsOnboardingTimer])]

/-- After a registration for onboarding services in SNPN, or of a UE whose subscription only allows the configuration of SNPN subscription parameters in PLMN via the user plane, the AMF may start a timer of its own for onboarding services. -/
abbrev mayTimeOnboarding : Rule (Step initialCompletedAtAmf) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayTimeOnboardingCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (onboardingAsked, true)], deed := startsOnboardingTimer, done := true }
  broken := { facts := [(forUpdate, false), (onboardingAsked, true)], deed := startsOnboardingTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTimeOnboarding.watch : Watch mayTimeOnboarding where read := fun es => onlyAbout (mayTimeOnboardingCases.flatMap (·.2.2)) (networkSteps initialCompletedAtAmf .whole es)

def settlesSmsAllowedCases : List StepCase :=
  [([registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated], [forUpdate], [sendsAcceptAfterSmsf, keepsSmsfOfUe]),
   ([registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated, allowsSmsNas], [forUpdate], [saysSmsAllowed])]

/-- If the UE asked for SMS over NAS and an SMSF was selected, the AMF sends the REGISTRATION ACCEPT once the SMSF has confirmed the activation; it then says that SMS over NAS is allowed, if the network allows it, stores the SMSF address and the value of the bit, and considers the UE available for SMS over NAS. -/
abbrev settlesSmsAllowed : Rule (Step settlesSmsHere) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase settlesSmsAllowedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (registrationRequestHad "SMS over NAS supported", true), (smsfSelected, true), (smsfActivated, true)], deed := sendsAcceptAfterSmsf, done := true }
  broken := { facts := [(forUpdate, false), (registrationRequestHad "SMS over NAS supported", true), (smsfSelected, true), (smsfActivated, true)], deed := sendsAcceptAfterSmsf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesSmsAllowed.watch : Watch settlesSmsAllowed where read := fun es => onlyAbout (settlesSmsAllowedCases.flatMap (·.2.2)) (networkSteps settlesSmsHere .whole es)

def settlesSmsRefusedCases : List StepCase :=
  [([], [smsfSelected, forUpdate], [saysSmsNotAllowed]),
   ([], [smsfActivated, forUpdate], [saysSmsNotAllowed]),
   ([], [allowsSmsNas, forUpdate], [saysSmsNotAllowed]),
   ([], [registrationRequestHad "SMS over NAS supported"], [saysSmsNotAllowed])]

/-- The AMF says that SMS over NAS is not allowed if the selection of an SMSF or the activation failed, if it does not allow it, or if the UE did not ask for it, with or without the 5GS update type IE. -/
abbrev settlesSmsRefused : Rule (Step settlesSmsHere) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase settlesSmsRefusedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (smsfSelected, false)], deed := saysSmsNotAllowed, done := true }
  broken := { facts := [(forUpdate, false), (smsfSelected, false)], deed := saysSmsNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesSmsRefused.watch : Watch settlesSmsRefused where read := fun es => onlyAbout (settlesSmsRefusedCases.flatMap (·.2.2)) (networkSteps settlesSmsHere .whole es)

def noAcceptBeforeSmsfCases : List StepCase :=
  [([registrationRequestHad "SMS over NAS supported", smsfSelected], [forUpdate], [sendsAcceptBeforeSmsf])]

/-- If an SMSF was selected for a UE that asked for SMS over NAS, the AMF does not send the REGISTRATION ACCEPT before the SMSF has answered. -/
abbrev noAcceptBeforeSmsf : Rule (Step settlesSmsHere) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noAcceptBeforeSmsfCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (registrationRequestHad "SMS over NAS supported", true), (smsfSelected, true)], deed := sendsAcceptBeforeSmsf, done := false }
  broken := { facts := [(forUpdate, false), (registrationRequestHad "SMS over NAS supported", true), (smsfSelected, true)], deed := sendsAcceptBeforeSmsf, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAcceptBeforeSmsf.watch : Watch noAcceptBeforeSmsf where read := fun es => onlyAbout (noAcceptBeforeSmsfCases.flatMap (·.2.2)) (networkSteps settlesSmsHere .whole es)

def givesRegistrationResultCases : List StepCase :=
  [([], [], [includesResult])]

/-- The REGISTRATION ACCEPT has the 5GS registration result IE. -/
abbrev givesRegistrationResult : Rule (Step sendsAcceptNow) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesRegistrationResultCases
  demands x := x.done = true
  respected := { facts := [], deed := includesResult, done := true }
  broken := { facts := [], deed := includesResult, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRegistrationResult.watch : Watch givesRegistrationResult where read := fun es => onlyAbout (givesRegistrationResultCases.flatMap (·.2.2)) (networkSteps sendsAcceptNow .whole es)

def tellsInterworkingCases : List StepCase :=
  [([registrationRequestHad "S1 mode supported", worksWithEps, hasN26Interface], [], [saysNoInterworkingWithoutN26]),
   ([registrationRequestHad "S1 mode supported", worksWithEps], [hasN26Interface], [saysInterworkingWithoutN26])]

/-- For a UE that indicated S1 mode, an AMF that supports interworking with EPS says that interworking without N26 is not supported if it supports N26, that it is supported otherwise. -/
abbrev tellsInterworking : Rule (Step setsNetworkFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase tellsInterworkingCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "S1 mode supported", true), (worksWithEps, true), (hasN26Interface, true)], deed := saysNoInterworkingWithoutN26, done := true }
  broken := { facts := [(registrationRequestHad "S1 mode supported", true), (worksWithEps, true), (hasN26Interface, true)], deed := saysNoInterworkingWithoutN26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsInterworking.watch : Watch tellsInterworking where read := fun es => onlyAbout (tellsInterworkingCases.flatMap (·.2.2)) (networkSteps setsNetworkFeatures .whole es)

def tellsFallbackCases : List StepCase :=
  [([fallbackInNrCells, fallbackInEutraCells], [], [saysFallbackBoth]),
   ([fallbackInNrCells], [fallbackInEutraCells], [saysFallbackNr]),
   ([fallbackInEutraCells], [fallbackInNrCells], [saysFallbackEutra]),
   ([], [fallbackInNrCells, fallbackInEutraCells], [saysNoFallback])]

/-- The EMF bit says for which cells connected to 5GCN, NR, E-UTRA, both or none, the network supports the emergency services fallback procedure. -/
abbrev tellsFallback : Rule (Step setsNetworkFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase tellsFallbackCases
  demands x := x.done = true
  respected := { facts := [(fallbackInNrCells, true), (fallbackInEutraCells, true)], deed := saysFallbackBoth, done := true }
  broken := { facts := [(fallbackInNrCells, true), (fallbackInEutraCells, true)], deed := saysFallbackBoth, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsFallback.watch : Watch tellsFallback where read := fun es => onlyAbout (tellsFallbackCases.flatMap (·.2.2)) (networkSteps setsNetworkFeatures .whole es)

def tellsAccessIdentitiesCases : List StepCase :=
  [([mpsForUe], [], [saysIdentity1Valid]),
   ([mcsForUe], [], [saysIdentity2Valid])]

/-- The AMF tells that access identity 1 or 2 is valid in the network and its equivalents by the MPS and the MCS indicator bit, as operator policy and the priority information of the subscription say. -/
abbrev tellsAccessIdentities : Rule (Step setsNetworkFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase tellsAccessIdentitiesCases
  demands x := x.done = true
  respected := { facts := [(mpsForUe, true)], deed := saysIdentity1Valid, done := true }
  broken := { facts := [(mpsForUe, true)], deed := saysIdentity1Valid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsAccessIdentities.watch : Watch tellsAccessIdentities where read := fun es => onlyAbout (tellsAccessIdentitiesCases.flatMap (·.2.2)) (networkSteps setsNetworkFeatures .whole es)

def tellsNetworkFeaturesCases : List StepCase :=
  [([], [], [saysWhatNetworkSupports])]

/-- In the 5GS network feature support IE, the network informs the UE of its support of specific features. -/
abbrev tellsNetworkFeatures : Rule (Step setsNetworkFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase tellsNetworkFeaturesCases
  demands x := x.done = true
  respected := { facts := [], deed := saysWhatNetworkSupports, done := true }
  broken := { facts := [], deed := saysWhatNetworkSupports, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsNetworkFeatures.watch : Watch tellsNetworkFeatures where read := fun es => onlyAbout (tellsNetworkFeaturesCases.flatMap (·.2.2)) (networkSteps setsNetworkFeatures .whole es)

def acceptsUeFeaturesCases : List StepCase :=
  [([registrationRequestHad "support of the N1 NAS signalling connection release", grantsRelease], [], [setsCapability "N1 NAS signalling connection release"]),
   ([registrationRequestHad "support of the paging indication for voice services", grantsVoicePaging], [], [setsCapability "paging indication for voice services"]),
   ([registrationRequestHad "support of the reject paging request", grantsPagingReject], [], [setsCapability "reject paging request"]),
   ([registrationRequestHad "support of the paging restriction", grantsPagingRestriction, registrationRequestHad "support of the N1 NAS signalling connection release", grantsRelease], [], [setsCapability "paging restriction"]),
   ([registrationRequestHad "support of the paging restriction", grantsPagingRestriction, registrationRequestHad "support of the reject paging request", grantsPagingReject], [], [setsCapability "paging restriction"]),
   ([registrationRequestHad "support of ranging and sidelink positioning", grantsRanging], [], [setsCapability "ranging and sidelink positioning support"])]

/-- The AMF sets the bit of a feature that the UE indicated and the network accepts: N1 NAS signalling connection release, paging indication for voice services, reject paging request, ranging and sidelink positioning; and the paging restriction, if it sets the bit of the first or the third of them too. -/
abbrev acceptsUeFeatures : Rule (Step setsNetworkFeatures) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase acceptsUeFeaturesCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "support of the N1 NAS signalling connection release", true), (grantsRelease, true)], deed := setsCapability "N1 NAS signalling connection release", done := true }
  broken := { facts := [(registrationRequestHad "support of the N1 NAS signalling connection release", true), (grantsRelease, true)], deed := setsCapability "N1 NAS signalling connection release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsUeFeatures.watch : Watch acceptsUeFeatures where read := fun es => onlyAbout (acceptsUeFeaturesCases.flatMap (·.2.2)) (networkSteps setsNetworkFeatures .whole es)

def answersDrxCases : List StepCase :=
  [([registrationRequestHad "requested DRX parameters"], [], [givesNegotiatedDrx]),
   ([registrationRequestHad "requested NB-N1 mode DRX parameters"], [], [givesNegotiatedDrxNb]),
   ([registrationRequestHad "requested extended DRX parameters", grantsEdrx], [], [putsNegotiatedEdrx])]

/-- The AMF answers requested DRX parameters, for NB-N1 mode too, with the negotiated ones, which replace those stored and which it uses; and requested extended DRX parameters with negotiated ones if it supports and accepts eDRX. -/
abbrev answersDrx : Rule (Step givesDrxInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersDrxCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "requested DRX parameters", true)], deed := givesNegotiatedDrx, done := true }
  broken := { facts := [(registrationRequestHad "requested DRX parameters", true)], deed := givesNegotiatedDrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersDrx.watch : Watch answersDrx where read := fun es => onlyAbout (answersDrxCases.flatMap (·.2.2)) (networkSteps givesDrxInAccept .whole es)

def noEdrxUnaskedCases : List StepCase :=
  [([], [registrationRequestHad "requested extended DRX parameters"], [putsNegotiatedEdrx]),
   ([], [grantsEdrx], [putsNegotiatedEdrx])]

/-- The AMF gives no negotiated extended DRX parameters without a request for them, nor if it does not support or accept eDRX. -/
abbrev noEdrxUnasked : Rule (Step givesDrxInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noEdrxUnaskedCases
  demands x := x.done = false
  respected := { facts := [(registrationRequestHad "requested extended DRX parameters", false)], deed := putsNegotiatedEdrx, done := false }
  broken := { facts := [(registrationRequestHad "requested extended DRX parameters", false)], deed := putsNegotiatedEdrx, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEdrxUnasked.watch : Watch noEdrxUnasked where read := fun es => onlyAbout (noEdrxUnaskedCases.flatMap (·.2.2)) (networkSteps givesDrxInAccept .whole es)

def mayBaseDrxCases : List StepCase :=
  [([registrationRequestHad "requested DRX parameters"], [], [basesDrxOnRequest]),
   ([registrationRequestHad "requested NB-N1 mode DRX parameters"], [], [basesDrxNbOnRequest]),
   ([registrationRequestHad "requested extended DRX parameters", grantsEdrx], [], [basesEdrxOnRequest])]

/-- The AMF may set each from what the UE requested, from operator policy and, for extended DRX, also from information of NG-RAN and the subscription. -/
abbrev mayBaseDrx : Rule (Step givesDrxInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayBaseDrxCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "requested DRX parameters", true)], deed := basesDrxOnRequest, done := true }
  broken := { facts := [(registrationRequestHad "requested DRX parameters", true)], deed := basesDrxOnRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBaseDrx.watch : Watch mayBaseDrx where read := fun es => onlyAbout (mayBaseDrxCases.flatMap (·.2.2)) (networkSteps givesDrxInAccept .whole es)

def givesPoliciesCases : List StepCase :=
  [([policyWantsMode], [], [givesInclusionMode]),
   ([registrationRequestHad "a request for ciphering keys", keysForUe], [], [givesCipheringKeys]),
   ([registrationRequestHad "support of the access technology utilization control", over .gpp, controlsTechnologies], [], [givesTechnologyControl])]

/-- The AMF includes the NSSAI inclusion mode if operator policy requires it; the ciphering keys for ciphered broadcast assistance data that the UE requests, if it has valid ones for the subscription and tracking area; and the access technology utilization control for a UE that indicated its support over 3GPP access, if the network decides to apply it. -/
abbrev givesPolicies : Rule (Step givesPoliciesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPoliciesCases
  demands x := x.done = true
  respected := { facts := [(policyWantsMode, true)], deed := givesInclusionMode, done := true }
  broken := { facts := [(policyWantsMode, true)], deed := givesInclusionMode, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPolicies.watch : Watch givesPolicies where read := fun es => onlyAbout (givesPoliciesCases.flatMap (·.2.2)) (networkSteps givesPoliciesInAccept .whole es)

def keepsOwnTechnologyCases : List StepCase :=
  [([], [], [restrictsOwnTechnology])]

/-- The access technology utilization control does not restrict the access technology of the NG-RAN cell on which the request came. -/
abbrev keepsOwnTechnology : Rule (Step givesPoliciesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keepsOwnTechnologyCases
  demands x := x.done = false
  respected := { facts := [], deed := restrictsOwnTechnology, done := false }
  broken := { facts := [], deed := restrictsOwnTechnology, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOwnTechnology.watch : Watch keepsOwnTechnology where read := fun es => onlyAbout (keepsOwnTechnologyCases.flatMap (·.2.2)) (networkSteps givesPoliciesInAccept .whole es)

def mayGivePoliciesCases : List StepCase :=
  [([], [], [givesCategoryDefinitions]),
   ([discontinuousOverSatellite], [], [givesCoverageOffset]),
   ([registrationRequestHad "support of the high priority access exemption policy"], [], [saysHighPriorityExemption])]

/-- The AMF may include operator-defined access category definitions; for a UE that supports discontinuous coverage and is registered over satellite NG-RAN access, the discontinuous coverage maximum time offset; for a UE that supports the operator policy for high priority access exemptions, the HPASE bit. -/
abbrev mayGivePolicies : Rule (Step givesPoliciesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGivePoliciesCases
  demands x := x.done = true
  respected := { facts := [], deed := givesCategoryDefinitions, done := true }
  broken := { facts := [], deed := givesCategoryDefinitions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePolicies.watch : Watch mayGivePolicies where read := fun es => onlyAbout (mayGivePoliciesCases.flatMap (·.2.2)) (networkSteps givesPoliciesInAccept .whole es)

def findsDisasterPlmnCases : List StepCase :=
  [([registrationRequestHad "a UE determined PLMN with disaster condition"], [], [takesNamedDisasterPlmn]),
   ([registrationRequestHad "an additional GUTI", plmnOfAdditionalHere], [registrationRequestHad "a UE determined PLMN with disaster condition"], [takesPlmnOfAdditionalGuti]),
   ([plmnOfGutiHere], [registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"], [takesPlmnOfGuti]),
   ([plmnOfSuciHere], [registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"], [takesPlmnOfSuci]),
   ([broadcastsDisaster, registrationRequestHad "an additional GUTI", plmnOfAdditionalAbroad], [registrationRequestHad "a UE determined PLMN with disaster condition"], [takesPlmnByAgreement]),
   ([broadcastsDisaster, plmnOfIdentityAbroad], [registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"], [takesPlmnByAgreement])]

/-- In an initial registration for disaster roaming, the AMF takes as PLMN with disaster condition the one that the UE determined and gave; else that of the 5G-GUTI in the Additional GUTI IE, or without this IE that of the 5G-GUTI or SUCI in the 5GS mobile identity IE, if it is of its own country; else, if NG-RAN broadcasts the disaster roaming indication, the one that follows from the agreement between operators. -/
abbrev findsDisasterPlmn : Rule (Step handlesDisasterRequest) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase findsDisasterPlmnCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "a UE determined PLMN with disaster condition", true)], deed := takesNamedDisasterPlmn, done := true }
  broken := { facts := [(registrationRequestHad "a UE determined PLMN with disaster condition", true)], deed := takesNamedDisasterPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def findsDisasterPlmn.watch : Watch findsDisasterPlmn where read := fun es => onlyAbout (findsDisasterPlmnCases.flatMap (·.2.2)) (networkSteps handlesDisasterRequest .whole es)

def tellsDisasterResultCases : List StepCase :=
  [([disasterHolds, mayRoamInDisaster], [], [saysDisasterGranted]),
   ([normalServicePossible], [], [saysNormalInstead])]

/-- The AMF gives no additional information in the disaster roaming registration result if a disaster condition applies to this PLMN and the UE is allowed for disaster roaming services; it says that the registration is accepted as one not for disaster roaming if the UE can be registered for normal service. -/
abbrev tellsDisasterResult : Rule (Step handlesDisasterRequest) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase tellsDisasterResultCases
  demands x := x.done = true
  respected := { facts := [(disasterHolds, true), (mayRoamInDisaster, true)], deed := saysDisasterGranted, done := true }
  broken := { facts := [(disasterHolds, true), (mayRoamInDisaster, true)], deed := saysDisasterGranted, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsDisasterResult.watch : Watch tellsDisasterResult where read := fun es => onlyAbout (tellsDisasterResultCases.flatMap (·.2.2)) (networkSteps handlesDisasterRequest .whole es)

def noPolicyUnaskedCases : List StepCase :=
  [([], [discontinuousOverSatellite, forUpdate], [givesCoverageOffset]),
   ([], [registrationRequestHad "support of the high priority access exemption policy", forUpdate], [saysHighPriorityExemption])]

/-- At an initial registration, the AMF does not include the discontinuous coverage maximum time offset unless the UE supports discontinuous coverage and is registered over satellite NG-RAN access, and does not set the HPASE bit unless the UE supports the operator policy for high priority access exemptions. -/
abbrev noPolicyUnasked : Rule (Step givesPoliciesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noPolicyUnaskedCases
  demands x := x.done = false
  respected := { facts := [(discontinuousOverSatellite, false), (forUpdate, false)], deed := givesCoverageOffset, done := false }
  broken := { facts := [(discontinuousOverSatellite, false), (forUpdate, false)], deed := givesCoverageOffset, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPolicyUnasked.watch : Watch noPolicyUnasked where read := fun es => onlyAbout (noPolicyUnaskedCases.flatMap (·.2.2)) (networkSteps givesPoliciesInAccept .whole es)

end FiveG.Nas
