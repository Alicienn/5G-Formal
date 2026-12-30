import FiveG.Nas.Registration.Granting
import FiveG.Nas.Story

/-! The subjects of: how the AMF completes the acceptance of an initial registration: T3550, SMS over NAS, feature bits, DRX, disaster roaming (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regGranting0p0Scenario : List Event :=
  story 1000 "Grant0p0r0c0" (know [isNetwork, acceptHas "a 5G-GUTI"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1100 "Grant0p0r0c1" (know [isNetwork, acceptHas "a SOR transparent container"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1200 "Grant0p0r0c2" (know [isNetwork, acceptHas "operator-defined access category definitions"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1300 "Grant0p0r0c3" (know [isNetwork, acceptHas "an extended emergency number list"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1400 "Grant0p0r0c4" (know [isNetwork, acceptHas "a CAG information list"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1500 "Grant0p0r0c5" (know [isNetwork, registrationRequestHad "the RCMAP bit", acceptHas "negotiated PEIPS assistance information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1600 "Grant0p0r0c6" (know [isNetwork, acceptHas "negotiated LP-WUSPS assistance information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1700 "Grant0p0r0c7" (know [isNetwork, acceptHas "an LP-WUS status"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1800 "Grant0p0r0c8" (know [isNetwork, acceptHas "a UE radio capability ID"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 1900 "Grant0p0r0c9" (know [isNetwork, acceptHas "a UE radio capability ID deletion indication"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2000 "Grant0p0r0c10" (know [isNetwork, acceptHas "a truncated 5G-S-TMSI configuration"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2100 "Grant0p0r0c11" (know [isNetwork, acceptHas "a service-level-AA pending indication"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2200 "Grant0p0r0c12" (know [isNetwork, acceptHas "an on-demand NSSAI"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2300 "Grant0p0r0c13" (know [isNetwork, acceptHas "new NSSRG information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2400 "Grant0p0r0c14" (know [isNetwork, acceptHas "new S-NSSAI time validity information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2500 "Grant0p0r0c15" (know [isNetwork, acceptHas "new S-NSSAI location validity information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2600 "Grant0p0r0c16" (know [isNetwork, registrationRequestHad "the RCMAN bit", acceptHas "NSAG information"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2700 "Grant0p0r0c17" (know [isNetwork, acceptHas "an alternative NSSAI"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2800 "Grant0p0r0c18" (know [isNetwork, acceptHas "the network slicing subscription change"] ++ on sendsAcceptNow [startsT3550Here, entersCommonInitiated] ++ ends)
  ++ story 2900 "Grant0p0r1c0" (know [isNetwork] ++ on getsInitialComplete [stopsT3550Here, amfEntersRegistered] ++ ends)
  ++ story 3000 "Grant0p0r1c1" (know [isNetwork, acceptHas "a 5G-GUTI"] ++ on getsInitialComplete [holdsGutiValid] ++ ends)
  ++ story 3100 "Grant0p0r1c2" (know [isNetwork, acceptHas "negotiated PEIPS assistance information"] ++ on getsInitialComplete [holdsPeipsValid] ++ ends)
  ++ story 3200 "Grant0p0r1c3" (know [isNetwork, acceptHas "negotiated LP-WUSPS assistance information"] ++ on getsInitialComplete [holdsLpWuspsValid] ++ ends)
  ++ story 3300 "Grant0p0r1c4" (know [isNetwork, acceptHas "a UE radio capability ID"] ++ on getsInitialComplete [holdsCapabilityIdValid] ++ ends)
  ++ story 3400 "Grant0p0r1c5" (know [isNetwork, acceptHas "an LP-WUS status"] ++ on getsInitialComplete [holdsLpWusStatusValid] ++ ends)
  ++ story 3500 "Grant0p0r1c6" (know [isNetwork, acceptHas "the LP-WUS status disabled"] ++ on getsInitialComplete [storesLpWusOff] ++ ends)
  ++ story 3600 "Grant0p0r1c7" (know [isNetwork, acceptHas "the LP-WUS status enabled"] ++ on getsInitialComplete [deletesLpWusOff] ++ ends)
  ++ story 3700 "Grant0p0r2c0" (know [isNetwork, registrationRequestHad "Follow-on request pending"] ++ lack [forUpdate] ++ on initialCompletedAtAmf [] [releasesAtOnce] ++ ends)
  ++ story 3800 "Grant0p0r2c1" (know [isNetwork, downlinkSignallingDue] ++ lack [forUpdate] ++ on initialCompletedAtAmf [] [releasesAtOnce] ++ ends)

def regGranting0p0Subject : Subject where
  title := "T3550 and the completion of an initial registration in the AMF, part 1"
  members := [⟨startsT3550WithContent.watch⟩, ⟨takesCompletion.watch⟩, ⟨keepsConnectionForUe.watch⟩]
  scenario := regGranting0p0Scenario
  together := Or.inr (by decide +kernel)

def regGranting0p1Scenario : List Event :=
  story 1000 "Grant0p1r0c0" (know [isNetwork, mayUseV2xPc5] ++ lack [forUpdate] ++ on initialCompletedAtAmf [] [releasesAtOnce] ++ ends)
  ++ story 1100 "Grant0p1r0c1" (know [isNetwork, mayUseA2xPc5] ++ lack [forUpdate] ++ on initialCompletedAtAmf [] [releasesAtOnce] ++ ends)
  ++ story 1200 "Grant0p1r0c2" (know [isNetwork, mayUseProse] ++ lack [forUpdate] ++ on initialCompletedAtAmf [] [releasesAtOnce] ++ ends)
  ++ story 1300 "Grant0p1r1c0" (know [isNetwork, onboardingAsked] ++ lack [forUpdate] ++ on initialCompletedAtAmf [startsOnboardingTimer] ++ ends)
  ++ story 1400 "Grant0p1r1c1" (know [isNetwork, onlyConfiguresSnpn] ++ lack [forUpdate] ++ on initialCompletedAtAmf [startsOnboardingTimer] ++ ends)

def regGranting0p1Subject : Subject where
  title := "T3550 and the completion of an initial registration in the AMF, part 2"
  members := [⟨shouldKeepForPc5.watch⟩, ⟨mayTimeOnboarding.watch⟩]
  scenario := regGranting0p1Scenario
  together := Or.inr (by decide +kernel)

def regGranting1Scenario : List Event :=
  story 1000 "Grant1p0r0c0" (know [isNetwork, registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated] ++ lack [forUpdate] ++ on settlesSmsHere [sendsAcceptAfterSmsf, keepsSmsfOfUe] ++ ends)
  ++ story 1100 "Grant1p0r0c1" (know [isNetwork, registrationRequestHad "SMS over NAS supported", smsfSelected, smsfActivated, allowsSmsNas] ++ lack [forUpdate] ++ on settlesSmsHere [saysSmsAllowed] ++ ends)
  ++ story 1200 "Grant1p0r1c0" (know [isNetwork] ++ lack [forUpdate, smsfSelected] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 1300 "Grant1p0r1c1" (know [isNetwork] ++ lack [forUpdate, smsfActivated] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 1400 "Grant1p0r1c2" (know [isNetwork] ++ lack [forUpdate, allowsSmsNas] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 1500 "Grant1p0r1c3" (know [isNetwork] ++ lack [forUpdate, registrationRequestHad "SMS over NAS supported"] ++ on settlesSmsHere [saysSmsNotAllowed] ++ ends)
  ++ story 1600 "Grant1p0r2c0" (know [isNetwork, registrationRequestHad "SMS over NAS supported", smsfSelected] ++ lack [forUpdate] ++ on settlesSmsHere [] [sendsAcceptBeforeSmsf] ++ ends)
  ++ story 1700 "Grant1p0r3c0" (know [isNetwork] ++ on sendsAcceptNow [includesResult] ++ ends)

def regGranting1Subject : Subject where
  title := "SMS over NAS and the registration result in the acceptance of an initial registration"
  members := [⟨settlesSmsAllowed.watch⟩, ⟨settlesSmsRefused.watch⟩, ⟨noAcceptBeforeSmsf.watch⟩, ⟨givesRegistrationResult.watch⟩]
  scenario := regGranting1Scenario
  together := Or.inr (by decide +kernel)

def regGranting2Scenario : List Event :=
  story 1000 "Grant2p0r0c0" (know [isNetwork, registrationRequestHad "S1 mode supported", worksWithEps, hasN26Interface] ++ on setsNetworkFeatures [saysNoInterworkingWithoutN26] ++ ends)
  ++ story 1100 "Grant2p0r0c1" (know [isNetwork, registrationRequestHad "S1 mode supported", worksWithEps] ++ lack [hasN26Interface] ++ on setsNetworkFeatures [saysInterworkingWithoutN26] ++ ends)
  ++ story 1200 "Grant2p0r1c0" (know [isNetwork, fallbackInNrCells, fallbackInEutraCells] ++ on setsNetworkFeatures [saysFallbackBoth] ++ ends)
  ++ story 1300 "Grant2p0r1c1" (know [isNetwork, fallbackInNrCells] ++ lack [fallbackInEutraCells] ++ on setsNetworkFeatures [saysFallbackNr] ++ ends)
  ++ story 1400 "Grant2p0r1c2" (know [isNetwork, fallbackInEutraCells] ++ lack [fallbackInNrCells] ++ on setsNetworkFeatures [saysFallbackEutra] ++ ends)
  ++ story 1500 "Grant2p0r1c3" (know [isNetwork] ++ lack [fallbackInNrCells, fallbackInEutraCells] ++ on setsNetworkFeatures [saysNoFallback] ++ ends)
  ++ story 1600 "Grant2p0r2c0" (know [isNetwork, mpsForUe] ++ on setsNetworkFeatures [saysIdentity1Valid] ++ ends)
  ++ story 1700 "Grant2p0r2c1" (know [isNetwork, mcsForUe] ++ on setsNetworkFeatures [saysIdentity2Valid] ++ ends)
  ++ story 1800 "Grant2p0r3c0" (know [isNetwork] ++ on setsNetworkFeatures [saysWhatNetworkSupports] ++ ends)
  ++ story 1900 "Grant2p0r4c0" (know [isNetwork, registrationRequestHad "support of the N1 NAS signalling connection release", grantsRelease] ++ on setsNetworkFeatures [setsCapability "N1 NAS signalling connection release"] ++ ends)
  ++ story 2000 "Grant2p0r4c1" (know [isNetwork, registrationRequestHad "support of the paging indication for voice services", grantsVoicePaging] ++ on setsNetworkFeatures [setsCapability "paging indication for voice services"] ++ ends)
  ++ story 2100 "Grant2p0r4c2" (know [isNetwork, registrationRequestHad "support of the reject paging request", grantsPagingReject] ++ on setsNetworkFeatures [setsCapability "reject paging request"] ++ ends)
  ++ story 2200 "Grant2p0r4c3" (know [isNetwork, registrationRequestHad "support of the paging restriction", grantsPagingRestriction, registrationRequestHad "support of the N1 NAS signalling connection release", grantsRelease] ++ on setsNetworkFeatures [setsCapability "paging restriction"] ++ ends)
  ++ story 2300 "Grant2p0r4c4" (know [isNetwork, registrationRequestHad "support of the paging restriction", grantsPagingRestriction, registrationRequestHad "support of the reject paging request", grantsPagingReject] ++ on setsNetworkFeatures [setsCapability "paging restriction"] ++ ends)
  ++ story 2400 "Grant2p0r4c5" (know [isNetwork, registrationRequestHad "support of ranging and sidelink positioning", grantsRanging] ++ on setsNetworkFeatures [setsCapability "ranging and sidelink positioning support"] ++ ends)

def regGranting2Subject : Subject where
  title := "Features of the network told in the acceptance of an initial registration"
  members := [⟨tellsInterworking.watch⟩, ⟨tellsFallback.watch⟩, ⟨tellsAccessIdentities.watch⟩, ⟨tellsNetworkFeatures.watch⟩, ⟨acceptsUeFeatures.watch⟩]
  scenario := regGranting2Scenario
  together := Or.inr (by decide +kernel)

def regGranting3Scenario : List Event :=
  story 1000 "Grant3p0r0c0" (know [isNetwork, registrationRequestHad "requested DRX parameters"] ++ on givesDrxInAccept [givesNegotiatedDrx] ++ ends)
  ++ story 1100 "Grant3p0r0c1" (know [isNetwork, registrationRequestHad "requested NB-N1 mode DRX parameters"] ++ on givesDrxInAccept [givesNegotiatedDrxNb] ++ ends)
  ++ story 1200 "Grant3p0r0c2" (know [isNetwork, registrationRequestHad "requested extended DRX parameters", grantsEdrx] ++ on givesDrxInAccept [putsNegotiatedEdrx] ++ ends)
  ++ story 1300 "Grant3p0r1c0" (know [isNetwork] ++ lack [registrationRequestHad "requested extended DRX parameters"] ++ on givesDrxInAccept [] [putsNegotiatedEdrx] ++ ends)
  ++ story 1400 "Grant3p0r1c1" (know [isNetwork] ++ lack [grantsEdrx] ++ on givesDrxInAccept [] [putsNegotiatedEdrx] ++ ends)
  ++ story 1500 "Grant3p0r2c0" (know [isNetwork, registrationRequestHad "requested DRX parameters"] ++ on givesDrxInAccept [basesDrxOnRequest] ++ ends)
  ++ story 1600 "Grant3p0r2c1" (know [isNetwork, registrationRequestHad "requested NB-N1 mode DRX parameters"] ++ on givesDrxInAccept [basesDrxNbOnRequest] ++ ends)
  ++ story 1700 "Grant3p0r2c2" (know [isNetwork, registrationRequestHad "requested extended DRX parameters", grantsEdrx] ++ on givesDrxInAccept [basesEdrxOnRequest] ++ ends)
  ++ story 1800 "Grant3p0r3c0" (know [isNetwork, policyWantsMode] ++ on givesPoliciesInAccept [givesInclusionMode] ++ ends)
  ++ story 1900 "Grant3p0r3c1" (know [isNetwork, registrationRequestHad "a request for ciphering keys", keysForUe] ++ on givesPoliciesInAccept [givesCipheringKeys] ++ ends)
  ++ story 2000 "Grant3p0r3c2" (know [isNetwork, registrationRequestHad "support of the access technology utilization control", over .gpp, controlsTechnologies] ++ on givesPoliciesInAccept [givesTechnologyControl] ++ ends)
  ++ story 2100 "Grant3p0r4c0" (know [isNetwork] ++ on givesPoliciesInAccept [] [restrictsOwnTechnology] ++ ends)
  ++ story 2200 "Grant3p0r5c0" (know [isNetwork] ++ on givesPoliciesInAccept [givesCategoryDefinitions] ++ ends)
  ++ story 2300 "Grant3p0r5c1" (know [isNetwork, discontinuousOverSatellite] ++ on givesPoliciesInAccept [givesCoverageOffset] ++ ends)
  ++ story 2400 "Grant3p0r5c2" (know [isNetwork, registrationRequestHad "support of the high priority access exemption policy"] ++ on givesPoliciesInAccept [saysHighPriorityExemption] ++ ends)
  ++ story 2500 "Grant3p0r6c0" (know [isNetwork] ++ lack [forUpdate, discontinuousOverSatellite, registrationRequestHad "support of the high priority access exemption policy"] ++ on givesPoliciesInAccept [] [givesCoverageOffset, saysHighPriorityExemption] ++ ends)

def regGranting3Subject : Subject where
  title := "DRX and policies in the acceptance of an initial registration"
  members := [⟨answersDrx.watch⟩, ⟨noEdrxUnasked.watch⟩, ⟨mayBaseDrx.watch⟩, ⟨givesPolicies.watch⟩, ⟨keepsOwnTechnology.watch⟩, ⟨mayGivePolicies.watch⟩, ⟨noPolicyUnasked.watch⟩]
  scenario := regGranting3Scenario
  together := Or.inr (by decide +kernel)

def regGranting4Scenario : List Event :=
  story 1000 "Grant4p0r0c0" (know [isNetwork, registrationRequestHad "a UE determined PLMN with disaster condition"] ++ lack [forUpdate] ++ on handlesDisasterRequest [takesNamedDisasterPlmn] ++ ends)
  ++ story 1100 "Grant4p0r0c1" (know [isNetwork, registrationRequestHad "an additional GUTI", plmnOfAdditionalHere] ++ lack [forUpdate, registrationRequestHad "a UE determined PLMN with disaster condition"] ++ on handlesDisasterRequest [takesPlmnOfAdditionalGuti] ++ ends)
  ++ story 1200 "Grant4p0r0c2" (know [isNetwork, plmnOfGutiHere] ++ lack [forUpdate, registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"] ++ on handlesDisasterRequest [takesPlmnOfGuti] ++ ends)
  ++ story 1300 "Grant4p0r0c3" (know [isNetwork, plmnOfSuciHere] ++ lack [forUpdate, registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"] ++ on handlesDisasterRequest [takesPlmnOfSuci] ++ ends)
  ++ story 1400 "Grant4p0r0c4" (know [isNetwork, broadcastsDisaster, registrationRequestHad "an additional GUTI", plmnOfAdditionalAbroad] ++ lack [forUpdate, registrationRequestHad "a UE determined PLMN with disaster condition"] ++ on handlesDisasterRequest [takesPlmnByAgreement] ++ ends)
  ++ story 1500 "Grant4p0r0c5" (know [isNetwork, broadcastsDisaster, plmnOfIdentityAbroad] ++ lack [forUpdate, registrationRequestHad "a UE determined PLMN with disaster condition", registrationRequestHad "an additional GUTI"] ++ on handlesDisasterRequest [takesPlmnByAgreement] ++ ends)
  ++ story 1600 "Grant4p0r1c0" (know [isNetwork, disasterHolds, mayRoamInDisaster] ++ lack [forUpdate] ++ on handlesDisasterRequest [saysDisasterGranted] ++ ends)
  ++ story 1700 "Grant4p0r1c1" (know [isNetwork, normalServicePossible] ++ lack [forUpdate] ++ on handlesDisasterRequest [saysNormalInstead] ++ ends)

def regGranting4Subject : Subject where
  title := "Disaster roaming in the acceptance of an initial registration"
  members := [⟨findsDisasterPlmn.watch⟩, ⟨tellsDisasterResult.watch⟩]
  scenario := regGranting4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
