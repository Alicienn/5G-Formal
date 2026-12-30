import FiveG.Nas.Mobility.Vocabulary

/-! Permanent identifiers, temporary identities and registration areas (24.501 5.3.2, 5.3.3, 5.3.4). -/
namespace FiveG.Nas

def supiNotImsiIsNaiCases : List StepCase :=
  [([supiNotImsi], [], [supiAsNai])]

/-- A SUPI that contains a network specific identifier, a GCI or a GLI has the form of an NAI. -/
abbrev supiNotImsiIsNai : Rule (Step formsSupi) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase supiNotImsiIsNaiCases
  demands x := x.done = true
  respected := { facts := [(supiNotImsi, true)], deed := supiAsNai, done := true }
  broken := { facts := [(supiNotImsi, true)], deed := supiAsNai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiNotImsiIsNai.watch : Watch supiNotImsiIsNai where read := fun es => onlyAbout (supiNotImsiIsNaiCases.flatMap (·.2.2)) (ueSteps formsSupi .whole es ++ networkSteps formsSupi .whole es)

def onboardingSupiUsedCases : List StepCase :=
  [([registeringForOnboarding], [], [usesOnboardingSupi]),
   ([registeredForOnboarding], [], [usesOnboardingSupi])]

/-- A UE that performs initial registration for onboarding services in SNPN, or is registered for them, uses as SUPI the onboarding SUPI derived from its default UE credentials for primary authentication. -/
abbrev onboardingSupiUsed : Rule (Step formsSupi) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onboardingSupiUsedCases
  demands x := x.done = true
  respected := { facts := [(registeringForOnboarding, true)], deed := usesOnboardingSupi, done := true }
  broken := { facts := [(registeringForOnboarding, true)], deed := usesOnboardingSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingSupiUsed.watch : Watch onboardingSupiUsed where read := fun es => onlyAbout (onboardingSupiUsedCases.flatMap (·.2.2)) (ueSteps formsSupi .whole es)

def supiConcealedCases : List StepCase :=
  [([], [], [concealsSupi]),
   ([supiNotImsi], [], [suciAsNai])]

/-- The UE gives the SUPI to the network concealed, as a SUCI; when the SUPI contains a network specific identifier, a GCI or a GLI, the SUCI has the form of an NAI. -/
abbrev supiConcealed : Rule (Step givesSupi) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supiConcealedCases
  demands x := x.done = true
  respected := { facts := [], deed := concealsSupi, done := true }
  broken := { facts := [], deed := concealsSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiConcealed.watch : Watch supiConcealed where read := fun es => onlyAbout (supiConcealedCases.flatMap (·.2.2)) (ueSteps givesSupi .whole es)

def suciInInitialRegistrationCases : List StepCase :=
  [([inInitialRegistration], [hasValidGuti], [putsSuci])]

/-- A UE supporting N1 mode includes a SUCI in the REGISTRATION REQUEST of an initial registration when it has no valid 5G-GUTI. -/
abbrev suciInInitialRegistration : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suciInInitialRegistrationCases
  demands x := x.done = true
  respected := { facts := [(inInitialRegistration, true), (hasValidGuti, false)], deed := putsSuci, done := true }
  broken := { facts := [(inInitialRegistration, true), (hasValidGuti, false)], deed := putsSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciInInitialRegistration.watch : Watch suciInInitialRegistration where read := fun es => onlyAbout (suciInInitialRegistrationCases.flatMap (·.2.2)) (ueSteps fillsMessage .whole es)

def nullSchemeLeavesSupiCases : List StepCase :=
  [([usingNullScheme], [], [unconcealedInSuci])]

/-- A SUCI generated with the null-scheme contains the SUPI unconcealed. -/
abbrev nullSchemeLeavesSupi : Rule (Step generatesSuci) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullSchemeLeavesSupiCases
  demands x := x.done = true
  respected := { facts := [(usingNullScheme, true)], deed := unconcealedInSuci, done := true }
  broken := { facts := [(usingNullScheme, true)], deed := unconcealedInSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeLeavesSupi.watch : Watch nullSchemeLeavesSupi where read := fun es => onlyAbout (nullSchemeLeavesSupiCases.flatMap (·.2.2)) (ueSteps generatesSuci .whole es)

def nullSchemeWhenNeededCases : List StepCase :=
  [([noPublicKey], [snpnMode], [usesNullScheme]),
   ([nullConfigured], [snpnMode], [usesNullScheme]),
   ([emergencyAfterFailure], [snpnMode], [usesNullScheme]),
   ([suciAskedInEmergency], [snpnMode], [usesNullScheme]),
   ([snpnMode, noPublicKey], [registeringForOnboarding, registeredForOnboarding], [usesNullScheme]),
   ([snpnMode, nullConfigured], [registeringForOnboarding, registeredForOnboarding], [usesNullScheme]),
   ([snpnMode, emergencyAfterFailure], [registeringForOnboarding, registeredForOnboarding], [usesNullScheme]),
   ([snpnMode, suciAskedInEmergency], [registeringForOnboarding, registeredForOnboarding], [usesNullScheme]),
   ([snpnMode, registeringForOnboarding, noDefaultKey], [], [usesNullScheme]),
   ([snpnMode, registeringForOnboarding, nullInDefault], [], [usesNullScheme]),
   ([snpnMode, registeredForOnboarding, noDefaultKey], [], [usesNullScheme]),
   ([snpnMode, registeredForOnboarding, nullInDefault], [], [usesNullScheme])]

/-- Out of SNPN access operation mode, or in it but not registering nor registered for onboarding services, the UE uses the null-scheme when the home network has provisioned no public key, when it configured the null-scheme, for an emergency registration or the de-registration before it after a failed authentication or a rejection with #3, #6 or #7 without a valid 5G-GUTI for the selected PLMN, and when the SUCI is asked during such an emergency registration or de-registration. Registering or registered for onboarding services in SNPN, it uses the null-scheme when its default UE credentials have no public key or configure the null-scheme. -/
abbrev nullSchemeWhenNeeded : Rule (Step generatesSuci) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullSchemeWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(noPublicKey, true), (snpnMode, false)], deed := usesNullScheme, done := true }
  broken := { facts := [(noPublicKey, true), (snpnMode, false)], deed := usesNullScheme, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeWhenNeeded.watch : Watch nullSchemeWhenNeeded where read := fun es => onlyAbout (nullSchemeWhenNeededCases.flatMap (·.2.2)) (ueSteps generatesSuci .whole es)

def anonymousSuciCases : List StepCase :=
  [([usingNullScheme, snpnMode, anonymousForEntry], [registeringForOnboarding, registeredForOnboarding, emergencyNeedsSuci, suciAskedInEmergency], [usesAnonymousSuci]),
   ([usingNullScheme, snpnMode, anonymousForDefault, registeringForOnboarding], [emergencyNeedsSuci, suciAskedInEmergency], [usesAnonymousSuci]),
   ([usingNullScheme, snpnMode, anonymousForDefault, registeredForOnboarding], [emergencyNeedsSuci, suciAskedInEmergency], [usesAnonymousSuci])]

/-- A UE in SNPN access operation mode that uses the null-scheme uses anonymous SUCI when it is configured to do so, for the selected entry of the list of subscriber data if it is not registering nor registered for onboarding services, or for the default UE credentials if it is, unless it is about to register for emergency services or to de-register before such a registration completed, or is asked for the SUCI during them. -/
abbrev anonymousSuci : Rule (Step generatesSuci) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase anonymousSuciCases
  demands x := x.done = true
  respected := { facts := [(usingNullScheme, true), (snpnMode, true), (anonymousForEntry, true), (registeringForOnboarding, false), (registeredForOnboarding, false), (emergencyNeedsSuci, false), (suciAskedInEmergency, false)], deed := usesAnonymousSuci, done := true }
  broken := { facts := [(usingNullScheme, true), (snpnMode, true), (anonymousForEntry, true), (registeringForOnboarding, false), (registeredForOnboarding, false), (emergencyNeedsSuci, false), (suciAskedInEmergency, false)], deed := usesAnonymousSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anonymousSuci.watch : Watch anonymousSuci where read := fun es => onlyAbout (anonymousSuciCases.flatMap (·.2.2)) (ueSteps generatesSuci .whole es)

def wagfUsesNullSchemeCases : List StepCase :=
  [([wagfForFnRg], [], [usesNullScheme]),
   ([wagfForN5gc], [], [usesNullScheme])]

/-- The W-AGF acting on behalf of an FN-RG, or of an N5GC device, uses the null-scheme to generate a SUCI. -/
abbrev wagfUsesNullScheme : Rule (Step generatesSuci) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfUsesNullSchemeCases
  demands x := x.done = true
  respected := { facts := [(wagfForFnRg, true)], deed := usesNullScheme, done := true }
  broken := { facts := [(wagfForFnRg, true)], deed := usesNullScheme, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfUsesNullScheme.watch : Watch wagfUsesNullScheme where read := fun es => onlyAbout (wagfUsesNullSchemeCases.flatMap (·.2.2)) (ueSteps generatesSuci .whole es)

def rgUsesNullSchemeForAun3Cases : List StepCase :=
  [([rgForAun3], [suciFromAun3], [usesNullScheme])]

/-- The 5G-RG acting on behalf of an AUN3 device that has not obtained a SUCI from the device uses the null-scheme to generate a SUCI for it. -/
abbrev rgUsesNullSchemeForAun3 : Rule (Step generatesSuci) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgUsesNullSchemeForAun3Cases
  demands x := x.done = true
  respected := { facts := [(rgForAun3, true), (suciFromAun3, false)], deed := usesNullScheme, done := true }
  broken := { facts := [(rgForAun3, true), (suciFromAun3, false)], deed := usesNullScheme, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgUsesNullSchemeForAun3.watch : Watch rgUsesNullSchemeForAun3 where read := fun es => onlyAbout (rgUsesNullSchemeForAun3Cases.flatMap (·.2.2)) (ueSteps generatesSuci .whole es)

def peiPerSubscriptionCases : List StepCase :=
  [([musimUe], [], [usesPeiOfSubscription])]

/-- A MUSIM UE uses a PEI of its own for each USIM and each entry of the list of subscriber data that it operates for 5GS-based services. -/
abbrev peiPerSubscription : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiPerSubscriptionCases
  demands x := x.done = true
  respected := { facts := [(musimUe, true)], deed := usesPeiOfSubscription, done := true }
  broken := { facts := [(musimUe, true)], deed := usesPeiOfSubscription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiPerSubscription.watch : Watch peiPerSubscription where read := fun es => onlyAbout (peiPerSubscriptionCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def keepsPeiUntilDeregisteredCases : List StepCase :=
  [([peiGivenWithSame], [], [keepsSamePei])]

/-- Registered with a USIM or an entry, having given a PEI, the UE keeps using this PEI in the registration with this USIM or entry until it is de-registered. -/
abbrev keepsPeiUntilDeregistered : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsPeiUntilDeregisteredCases
  demands x := x.done = true
  respected := { facts := [(peiGivenWithSame, true)], deed := keepsSamePei, done := true }
  broken := { facts := [(peiGivenWithSame, true)], deed := keepsSamePei, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsPeiUntilDeregistered.watch : Watch keepsPeiUntilDeregistered where read := fun es => onlyAbout (keepsPeiUntilDeregisteredCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def peiNotSharedCases : List StepCase :=
  [([peiGivenWithOther], [], [givesThatPei])]

/-- It does not give that PEI in a registration with another USIM or entry. -/
abbrev peiNotShared : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiNotSharedCases
  demands x := x.done = false
  respected := { facts := [(peiGivenWithOther, true)], deed := givesThatPei, done := false }
  broken := { facts := [(peiGivenWithOther, true)], deed := givesThatPei, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiNotShared.watch : Watch peiNotShared where read := fun es => onlyAbout (peiNotSharedCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def peiFormatsCases : List StepCase :=
  [([], [], [peiOfOtherFormat])]

/-- Only the IMEI, the IMEISV, the MAC address with the MAC address usage restriction indication and the EUI-64 serve as PEI. -/
abbrev peiFormats : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE", "5G-RG", "W-AGF"]
  applies x := x.inCase peiFormatsCases
  demands x := x.done = false
  respected := { facts := [], deed := peiOfOtherFormat, done := false }
  broken := { facts := [], deed := peiOfOtherFormat, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiFormats.watch : Watch peiFormats where read := fun es => onlyAbout (peiFormatsCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def imeiForRadioUeCases : List StepCase :=
  [([supports3gppRat], [], [hasImeiPei, givesImeiOrImeisv])]

/-- A UE supporting a 3GPP access technology has a PEI in the IMEI format, and provides an IMEI and an IMEISV when the network asks. -/
abbrev imeiForRadioUe : Rule (Step peiRequested) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase imeiForRadioUeCases
  demands x := x.done = true
  respected := { facts := [(supports3gppRat, true)], deed := hasImeiPei, done := true }
  broken := { facts := [(supports3gppRat, true)], deed := hasImeiPei, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imeiForRadioUe.watch : Watch imeiForRadioUe where read := fun es => onlyAbout (imeiForRadioUeCases.flatMap (·.2.2)) (ueSteps peiRequested .whole es)

def eui64ForNon3gppUeCases : List StepCase :=
  [([onlyNon3gppNas], [], [usesEui64])]

/-- A UE that supports no 3GPP access technology and NAS over untrusted or trusted non-3GPP access has as PEI the EUI-64 of the access technology it uses to connect to the 5GC. -/
abbrev eui64ForNon3gppUe : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eui64ForNon3gppUeCases
  demands x := x.done = true
  respected := { facts := [(onlyNon3gppNas, true)], deed := usesEui64, done := true }
  broken := { facts := [(onlyNon3gppNas, true)], deed := usesEui64, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eui64ForNon3gppUe.watch : Watch eui64ForNon3gppUe where read := fun es => onlyAbout (eui64ForNon3gppUeCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def peiInEmergencyRegistrationCases : List StepCase :=
  [([inEmergencyRegistrationRequest], [hasSupiForEmergency, gutiForEmergency], [putsPei])]

/-- A UE supporting N1 mode includes a PEI in a REGISTRATION REQUEST for emergency registration when it has neither a SUPI nor a valid 5G-GUTI to use for emergency services. -/
abbrev peiInEmergencyRegistration : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiInEmergencyRegistrationCases
  demands x := x.done = true
  respected := { facts := [(inEmergencyRegistrationRequest, true), (hasSupiForEmergency, false), (gutiForEmergency, false)], deed := putsPei, done := true }
  broken := { facts := [(inEmergencyRegistrationRequest, true), (hasSupiForEmergency, false), (gutiForEmergency, false)], deed := putsPei, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiInEmergencyRegistration.watch : Watch peiInEmergencyRegistration where read := fun es => onlyAbout (peiInEmergencyRegistrationCases.flatMap (·.2.2)) (ueSteps fillsMessage .whole es)

def permanentMacOfRgCases : List StepCase :=
  [([wirelineOnlyRg], [], [hasPermanentMac]),
   ([isFnRg], [], [hasPermanentMac]),
   ([isCableRg], [], [cableModemMac])]

/-- A 5G-RG supporting only wireline access and an FN-RG have a permanent MAC address configured by the manufacturer; for a 5G-CRG it is a cable modem MAC address. -/
abbrev permanentMacOfRg : Rule (Step isManufactured) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["5G-RG", "FN-RG"]
  applies x := x.inCase permanentMacOfRgCases
  demands x := x.done = true
  respected := { facts := [(wirelineOnlyRg, true)], deed := hasPermanentMac, done := true }
  broken := { facts := [(wirelineOnlyRg, true)], deed := hasPermanentMac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what a manufacturer configures does not travel in a message"
def permanentMacOfRg.watch : Watch permanentMacOfRg where read := fun es => onlyAbout (permanentMacOfRgCases.flatMap (·.2.2)) (ueSteps isManufactured .whole es)

def rgPeiFromMacCases : List StepCase :=
  [([is5gRg], [hasImei, rgForAun3], [peiFromOwnMac]),
   ([rgForAun3], [], [peiFromGivenMac])]

/-- A 5G-RG with neither IMEI nor IMEISV uses as PEI its permanent MAC address, with the usage restriction indication set to no restrictions; acting on behalf of an AUN3 device, it uses the MAC address that the device provides. -/
abbrev rgPeiFromMac : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgPeiFromMacCases
  demands x := x.done = true
  respected := { facts := [(is5gRg, true), (hasImei, false), (rgForAun3, false)], deed := peiFromOwnMac, done := true }
  broken := { facts := [(is5gRg, true), (hasImei, false), (rgForAun3, false)], deed := peiFromOwnMac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgPeiFromMac.watch : Watch rgPeiFromMac where read := fun es => onlyAbout (rgPeiFromMacCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def wagfPeiFromMacCases : List StepCase :=
  [([wagfForFnRg], [], [peiFromGivenMac]),
   ([wagfForFnRg, macNotUsable], [], [macRestricted]),
   ([wagfForFnRg], [macNotUsable], [macUnrestricted]),
   ([wagfForN5gc], [], [peiFromGivenMac, macUnrestricted])]

/-- The W-AGF acting on behalf of an FN-RG, or of an N5GC device, uses as PEI the MAC address provided by the device. For an FN-RG, the usage restriction indication says not usable as an equipment identifier when this address is not unique or not the permanent one as its configuration says, and no restrictions otherwise; for an N5GC device, no restrictions. -/
abbrev wagfPeiFromMac : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfPeiFromMacCases
  demands x := x.done = true
  respected := { facts := [(wagfForFnRg, true)], deed := peiFromGivenMac, done := true }
  broken := { facts := [(wagfForFnRg, true)], deed := peiFromGivenMac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfPeiFromMac.watch : Watch wagfPeiFromMac where read := fun es => onlyAbout (wagfPeiFromMacCases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def wagfMayUseEui64Cases : List StepCase :=
  [([wagfForN5gc], [], [macAsEui64])]

/-- Based on operator policy, the W-AGF acting on behalf of an N5GC device may encode its MAC address as an EUI-64 and use it as PEI. -/
abbrev wagfMayUseEui64 : Rule (Step givesPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .may
  actors := ["W-AGF"]
  applies x := x.inCase wagfMayUseEui64Cases
  demands x := x.done = true
  respected := { facts := [(wagfForN5gc, true)], deed := macAsEui64, done := true }
  broken := { facts := [(wagfForN5gc, true)], deed := macAsEui64, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfMayUseEui64.watch : Watch wagfMayUseEui64 where read := fun es => onlyAbout (wagfMayUseEui64Cases.flatMap (·.2.2)) (ueSteps givesPei .whole es)

def macPeiIncludedCases : List StepCase :=
  [([is5gRg, inEmergencyRegistrationRequest], [hasImei, hasSupiForEmergency, gutiForEmergency], [putsMacPei]),
   ([is5gRg, inIdentityResponsePei], [hasImei], [putsMacPei]),
   ([is5gRg, inSecurityCompleteImeisv], [hasImei], [putsMacPei]),
   ([rgForAun3, inEmergencyRegistrationRequest], [hasSupiForEmergency, gutiForEmergency], [putsMacPei]),
   ([rgForAun3, inIdentityResponsePei], [], [putsMacPei]),
   ([rgForAun3, inSecurityCompleteImeisv], [], [putsMacPei]),
   ([wagfForFnRg, inIdentityResponsePei], [], [putsMacPei]),
   ([wagfForFnRg, inSecurityCompleteImeisv], [], [putsMacPei])]

/-- A 5G-RG with neither IMEI nor IMEISV, or acting on behalf of an AUN3 device, includes the PEI with the MAC address and the usage restriction indication in a REGISTRATION REQUEST for emergency registration without SUPI nor valid 5G-GUTI for emergency services, in the IDENTITY RESPONSE to a request for the PEI, and in the SECURITY MODE COMPLETE to a request for the IMEISV. So does the W-AGF acting on behalf of an FN-RG in the last two. -/
abbrev macPeiIncluded : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase macPeiIncludedCases
  demands x := x.done = true
  respected := { facts := [(is5gRg, true), (inEmergencyRegistrationRequest, true), (hasImei, false), (hasSupiForEmergency, false), (gutiForEmergency, false)], deed := putsMacPei, done := true }
  broken := { facts := [(is5gRg, true), (inEmergencyRegistrationRequest, true), (hasImei, false), (hasSupiForEmergency, false), (gutiForEmergency, false)], deed := putsMacPei, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macPeiIncluded.watch : Watch macPeiIncluded where read := fun es => onlyAbout (macPeiIncludedCases.flatMap (·.2.2)) (ueSteps fillsMessage .whole es)

def amfMayAskPeiCases : List StepCase :=
  [([], [], [initiates identificationProc])]

/-- The AMF may ask for the PEI at any time with the identification procedure. -/
abbrev amfMayAskPei : Rule (Step wantsPei) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayAskPeiCases
  demands x := x.done = true
  respected := { facts := [], deed := initiates identificationProc, done := true }
  broken := { facts := [], deed := initiates identificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayAskPei.watch : Watch amfMayAskPei where read := fun es => onlyAbout (amfMayAskPeiCases.flatMap (·.2.2)) (networkSteps wantsPei .whole es)

def twifConvertsNaiCases : List StepCase :=
  [([isTwifForN5cw], [], [convertsNai, includesConvertedNai])]

/-- The TWIF acting on behalf of an N5CW device that receives its decorated NAI converts it into an NAI, and includes this NAI as a SUPI of format network specific identifier in the REGISTRATION REQUEST. -/
abbrev twifConvertsNai : Rule (Step getsDecoratedNai) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifConvertsNaiCases
  demands x := x.done = true
  respected := { facts := [(isTwifForN5cw, true)], deed := convertsNai, done := true }
  broken := { facts := [(isTwifForN5cw, true)], deed := convertsNai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifConvertsNai.watch : Watch twifConvertsNai where read := fun es => onlyAbout (twifConvertsNaiCases.flatMap (·.2.2)) (ueSteps getsDecoratedNai .whole es)

def oneGutiForSamePlmnCases : List StepCase :=
  [([samePlmnOnBoth], [], [oneGutiForBoth])]

/-- With both accesses registered to one PLMN or SNPN, the UE and the AMF share a single 5G-GUTI between them. -/
abbrev oneGutiForSamePlmn : Rule (Step keepsGuti) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase oneGutiForSamePlmnCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true)], deed := oneGutiForBoth, done := true }
  broken := { facts := [(samePlmnOnBoth, true)], deed := oneGutiForBoth, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneGutiForSamePlmn.watch : Watch oneGutiForSamePlmn where read := fun es => onlyAbout (oneGutiForSamePlmnCases.flatMap (·.2.2)) (ueSteps keepsGuti .whole es ++ networkSteps keepsGuti .whole es)

def twoGutisForTwoPlmnsCases : List StepCase :=
  [([differentPlmnsOnAccesses], [samePlmnOnBoth], [gutiForEachAccess])]

/-- Registered to different PLMNs or SNPNs over the two accesses, the UE keeps two 5G-GUTIs, one for the registration over each access. -/
abbrev twoGutisForTwoPlmns : Rule (Step keepsGuti) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase twoGutisForTwoPlmnsCases
  demands x := x.done = true
  respected := { facts := [(differentPlmnsOnAccesses, true), (samePlmnOnBoth, false)], deed := gutiForEachAccess, done := true }
  broken := { facts := [(differentPlmnsOnAccesses, true), (samePlmnOnBoth, false)], deed := gutiForEachAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoGutisForTwoPlmns.watch : Watch twoGutisForTwoPlmns where read := fun es => onlyAbout (twoGutisForTwoPlmnsCases.flatMap (·.2.2)) (ueSteps keepsGuti .whole es)

def gutiKeptForOtherAccessCases : List StepCase :=
  [([samePlmnOnBoth], [], [deletes guti5g])]

/-- Asked by a NAS procedure to delete the 5G-GUTI, the UE deletes it only if it is not registered to the same PLMN or SNPN through the other access. -/
abbrev gutiKeptForOtherAccess : Rule (Step toDeleteGuti) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase gutiKeptForOtherAccessCases
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiKeptForOtherAccess.watch : Watch gutiKeptForOtherAccess where read := fun es => onlyAbout (gutiKeptForOtherAccessCases.flatMap (·.2.2)) (ueSteps toDeleteGuti .whole es)

def gutiInRegistrationRequestCases : List StepCase :=
  [([inRegistrationRequest, hasValidGuti], [], [putsGuti])]

/-- A UE supporting N1 mode includes its valid 5G-GUTI, if it has one, in the REGISTRATION REQUEST. -/
abbrev gutiInRegistrationRequest : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase gutiInRegistrationRequestCases
  demands x := x.done = true
  respected := { facts := [(inRegistrationRequest, true), (hasValidGuti, true)], deed := putsGuti, done := true }
  broken := { facts := [(inRegistrationRequest, true), (hasValidGuti, true)], deed := putsGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiInRegistrationRequest.watch : Watch gutiInRegistrationRequest where read := fun es => onlyAbout (gutiInRegistrationRequestCases.flatMap (·.2.2)) (ueSteps fillsMessage .whole es)

def newGutiAtRegistrationCases : List StepCase :=
  [([initialReg], [], [assignsNewGuti]),
   ([mobilityReg], [], [assignsNewGuti])]

/-- The AMF assigns a new 5G-GUTI during a successful initial registration, and during a successful registration for mobility registration update. -/
abbrev newGutiAtRegistration : Rule (Step acceptsRegistration) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newGutiAtRegistrationCases
  demands x := x.done = true
  respected := { facts := [(initialReg, true)], deed := assignsNewGuti, done := true }
  broken := { facts := [(initialReg, true)], deed := assignsNewGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newGutiAtRegistration.watch : Watch newGutiAtRegistration where read := fun es => onlyAbout (newGutiAtRegistrationCases.flatMap (·.2.2)) (networkSteps acceptsRegistration .whole es)

def shouldRenewAtPeriodicCases : List StepCase :=
  [([periodicReg], [], [assignsNewGuti])]

/-- The AMF should assign a new 5G-GUTI during a successful registration for periodic registration update. -/
abbrev shouldRenewAtPeriodic : Rule (Step acceptsRegistration) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldRenewAtPeriodicCases
  demands x := x.done = true
  respected := { facts := [(periodicReg, true)], deed := assignsNewGuti, done := true }
  broken := { facts := [(periodicReg, true)], deed := assignsNewGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRenewAtPeriodic.watch : Watch shouldRenewAtPeriodic where read := fun es => onlyAbout (shouldRenewAtPeriodicCases.flatMap (·.2.2)) (networkSteps acceptsRegistration .whole es)

def mayRenewAnyTimeCases : List StepCase :=
  [([], [], [initiates configurationUpdate])]

/-- The AMF may assign a new 5G-GUTI at any time with the generic UE configuration update procedure. -/
abbrev mayRenewAnyTime : Rule (Step renewalMoment) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRenewAnyTimeCases
  demands x := x.done = true
  respected := { facts := [], deed := initiates configurationUpdate, done := true }
  broken := { facts := [], deed := initiates configurationUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRenewAnyTime.watch : Watch mayRenewAnyTime where read := fun es => onlyAbout (mayRenewAnyTimeCases.flatMap (·.2.2)) (networkSteps renewalMoment .whole es)

def takesNewGutiCases : List StepCase :=
  [([], [], [considersNewValid guti5g, considersOldInvalid guti5g, deletes suciItem]),
   ([runs t3519], [], [stops t3519]),
   ([gutiFileInUsim], [], [storesGutiInUsim]),
   ([], [gutiFileInUsim], [storesGutiInMe])]

/-- Upon a 5GMM message with a new 5G-GUTI, the UE considers the new one as valid and the old one as invalid, deletes any stored SUCI, stops T3519 if it runs, and stores the new 5G-GUTI in the non-volatile memory of the USIM if the USIM has the file for it, else in that of the ME. -/
abbrev takesNewGuti : Rule (Step getsNewGuti) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNewGutiCases
  demands x := x.done = true
  respected := { facts := [], deed := considersNewValid guti5g, done := true }
  broken := { facts := [], deed := considersNewValid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewGuti.watch : Watch takesNewGuti where read := fun es => onlyAbout (takesNewGutiCases.flatMap (·.2.2)) (ueSteps getsNewGuti .whole es)

def oldGutiInvalidOnAcknowledgementCases : List StepCase :=
  [([], [], [considersOldInvalid guti5g])]

/-- The AMF considers the old 5G-GUTI as invalid as soon as it receives the acknowledgement of the registration or generic UE configuration update that assigned the new one. -/
abbrev oldGutiInvalidOnAcknowledgement : Rule (Step getsAcknowledgement) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldGutiInvalidOnAcknowledgementCases
  demands x := x.done = true
  respected := { facts := [], deed := considersOldInvalid guti5g, done := true }
  broken := { facts := [], deed := considersOldInvalid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldGutiInvalidOnAcknowledgement.watch : Watch oldGutiInvalidOnAcknowledgement where read := fun es => onlyAbout (oldGutiInvalidOnAcknowledgementCases.flatMap (·.2.2)) (networkSteps getsAcknowledgement .whole es)

def taiListOfTheAccessCases : List StepCase :=
  [([], [], [onlyApplicableTais, canSpanTechnologies])]

/-- Generating a TAI list, the AMF includes only TAIs applicable on the access where the list is sent; it is able to allocate a TAI list over different NG-RAN access technologies. -/
abbrev taiListOfTheAccess : Rule (Step buildsTaiList) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase taiListOfTheAccessCases
  demands x := x.done = true
  respected := { facts := [], deed := onlyApplicableTais, done := true }
  broken := { facts := [], deed := onlyApplicableTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiListOfTheAccess.watch : Watch taiListOfTheAccess where read := fun es => onlyAbout (taiListOfTheAccessCases.flatMap (·.2.2)) (networkSteps buildsTaiList .whole es)

def noMixedNbN1ListCases : List StepCase :=
  [([], [], [mixesNbN1])]

/-- The AMF does not allocate a TAI list with both tracking areas in NB-N1 mode and tracking areas not in NB-N1 mode. -/
abbrev noMixedNbN1List : Rule (Step buildsTaiList) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noMixedNbN1ListCases
  demands x := x.done = false
  respected := { facts := [], deed := mixesNbN1, done := false }
  broken := { facts := [], deed := mixesNbN1, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMixedNbN1List.watch : Watch noMixedNbN1List where read := fun es => onlyAbout (noMixedNbN1ListCases.flatMap (·.2.2)) (networkSteps buildsTaiList .whole es)

def taiListNotEmptyCases : List StepCase :=
  [([allocatesTaiList], [], [givesNonEmptyList])]

/-- When it accepts the registration or reallocates the TAI list, the AMF gives at least one entry in it. -/
abbrev taiListNotEmpty : Rule (Step buildsTaiList) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase taiListNotEmptyCases
  demands x := x.done = true
  respected := { facts := [(allocatesTaiList, true)], deed := givesNonEmptyList, done := true }
  broken := { facts := [(allocatesTaiList, true)], deed := givesNonEmptyList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiListNotEmpty.watch : Watch taiListNotEmpty where read := fun es => onlyAbout (taiListNotEmptyCases.flatMap (·.2.2)) (networkSteps buildsTaiList .whole es)

def mayLeaveOutSameListCases : List StepCase :=
  [([updatingWithSameList], [], [leavesOutSameList])]

/-- During a mobility or periodic registration update, the AMF may leave out a new TAI list that is identical to the old one. -/
abbrev mayLeaveOutSameList : Rule (Step buildsTaiList) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayLeaveOutSameListCases
  demands x := x.done = true
  respected := { facts := [(updatingWithSameList, true)], deed := leavesOutSameList, done := true }
  broken := { facts := [(updatingWithSameList, true)], deed := leavesOutSameList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveOutSameList.watch : Watch mayLeaveOutSameList where read := fun es => onlyAbout (mayLeaveOutSameListCases.flatMap (·.2.2)) (networkSteps buildsTaiList .whole es)

def mayReallocateTaiListCases : List StepCase :=
  [([], [], [reallocatesTaiList])]

/-- The AMF may reallocate the TAI list. -/
abbrev mayReallocateTaiList : Rule (Step reallocationMoment) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayReallocateTaiListCases
  demands x := x.done = true
  respected := { facts := [], deed := reallocatesTaiList, done := true }
  broken := { facts := [], deed := reallocatesTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReallocateTaiList.watch : Watch mayReallocateTaiList where read := fun es => onlyAbout (mayReallocateTaiListCases.flatMap (·.2.2)) (networkSteps reallocationMoment .whole es)

def taiListStaysValidCases : List StepCase :=
  [([], [newTaiListGiven, deletionCommanded, deregisteredSince], [invalidates taiList])]

/-- The UE keeps its stored TAI list valid until a registration for mobility and periodic registration update or a generic UE configuration update gives a new one, a reject message commands its deletion, or the UE is de-registered from the 5GS. -/
abbrev taiListStaysValid : Rule (Step taiListMoment) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase taiListStaysValidCases
  demands x := x.done = false
  respected := { facts := [(newTaiListGiven, false), (deletionCommanded, false), (deregisteredSince, false)], deed := invalidates taiList, done := false }
  broken := { facts := [(newTaiListGiven, false), (deletionCommanded, false), (deregisteredSince, false)], deed := invalidates taiList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiListStaysValid.watch : Watch taiListStaysValid where read := fun es => onlyAbout (taiListStaysValidCases.flatMap (·.2.2)) (ueSteps taiListMoment .whole es)

def taiListDeletedWhenDeregisteredCases : List StepCase :=
  [([], [], [deletes taiList])]

/-- When the UE is de-registered from the 5GS, it deletes its stored TAI list. -/
abbrev taiListDeletedWhenDeregistered : Rule (Step becomesDeregistered) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase taiListDeletedWhenDeregisteredCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes taiList, done := true }
  broken := { facts := [], deed := deletes taiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiListDeletedWhenDeregistered.watch : Watch taiListDeletedWhenDeregistered where read := fun es => onlyAbout (taiListDeletedWhenDeregisteredCases.flatMap (·.2.2)) (ueSteps becomesDeregistered .whole es)

def lastTaiIncludedCases : List StepCase :=
  [([inRegistrationRequest, lastTaiAvailable], [], [putsLastTai])]

/-- The UE includes its last visited registered TAI, if it has one, in the REGISTRATION REQUEST. -/
abbrev lastTaiIncluded : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lastTaiIncludedCases
  demands x := x.done = true
  respected := { facts := [(inRegistrationRequest, true), (lastTaiAvailable, true)], deed := putsLastTai, done := true }
  broken := { facts := [(inRegistrationRequest, true), (lastTaiAvailable, true)], deed := putsLastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastTaiIncluded.watch : Watch lastTaiIncluded where read := fun es => onlyAbout (lastTaiIncludedCases.flatMap (·.2.2)) (ueSteps fillsMessage .whole es)

def lastTaiStoredCases : List StepCase :=
  [([taiFileInUsim], [], [storesTaiInUsim]),
   ([], [taiFileInUsim], [storesTaiInMe])]

/-- The UE stores the last visited registered TAI in the non-volatile memory of the USIM if the USIM has the file for it, else in that of the ME. -/
abbrev lastTaiStored : Rule (Step storesLastTai) where
  sources := [⟨"24.501", "5.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lastTaiStoredCases
  demands x := x.done = true
  respected := { facts := [(taiFileInUsim, true)], deed := storesTaiInUsim, done := true }
  broken := { facts := [(taiFileInUsim, true)], deed := storesTaiInUsim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastTaiStored.watch : Watch lastTaiStored where read := fun es => onlyAbout (lastTaiStoredCases.flatMap (·.2.2)) (ueSteps storesLastTai .whole es)

end FiveG.Nas
