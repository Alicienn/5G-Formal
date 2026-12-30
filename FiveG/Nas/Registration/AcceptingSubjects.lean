import FiveG.Nas.Registration.Accepting
import FiveG.Nas.Story

/-! The subjects of: how the network accepts an initial registration: area, lists, LADN, assistance, timers and features (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def regAccepting0Scenario : List Event :=
  story 1000 "Accep0p0r0c0" (know [isNetwork, emergencyTypeAsked] ++ lack [localRulesRestrict] ++ on processesInitialRequest [] [checksMobilityRestrictions] ++ ends)
  ++ story 1100 "Accep0p0r1c0" (know [isNetwork] ++ on acceptsInitial [sendsInitialAccept] ++ ends)
  ++ story 1200 "Accep0p0r2c0" (know [isNetwork] ++ on acceptsInitial [storesCapabilityOctets] ++ ends)
  ++ story 1300 "Accep0p0r3c0" (know [isNetwork] ++ lack [forUpdate, wholePlmnArea] ++ on acceptsInitialArea [givesTaiList] ++ ends)
  ++ story 1400 "Accep0p0r4c0" (know [isNetwork, wholePlmnArea] ++ lack [forUpdate] ++ on acceptsInitialArea [] [givesTaiList] ++ ends)
  ++ story 1500 "Accep0p0r4c1" (know [isNetwork] ++ lack [forUpdate] ++ on acceptsInitialArea [] [mixesNbTais] ++ ends)
  ++ story 1600 "Accep0p0r4c2" (know [isNetwork, cameOverNon3gpp] ++ lack [forUpdate] ++ on acceptsInitialArea [] [givesSeveralTais] ++ ends)
  ++ story 1700 "Accep0p0r5c0" (know [isNetwork] ++ lack [forUpdate] ++ on acceptsInitialArea [givesServiceArea] ++ ends)
  ++ story 1800 "Accep0p0r5c1" (know [isNetwork] ++ lack [forUpdate, amfOfSnpn] ++ on acceptsInitialArea [givesEquivalentPlmns] ++ ends)
  ++ story 1900 "Accep0p0r5c2" (know [isNetwork, amfOfSnpn, uePutEsi] ++ lack [forUpdate, onboardingAsked] ++ on acceptsInitialArea [givesEquivalentSnpns] ++ ends)
  ++ story 2000 "Accep0p0r6c0" (know [isNetwork] ++ lack [forUpdate, amfOfSnpn] ++ on acceptsInitialArea [] [givesEquivalentSnpns] ++ ends)
  ++ story 2100 "Accep0p0r6c1" (know [isNetwork, amfOfSnpn] ++ lack [forUpdate] ++ on acceptsInitialArea [] [givesEquivalentPlmns] ++ ends)
  ++ story 2200 "Accep0p0r6c2" (know [isNetwork, amfOfSnpn] ++ lack [forUpdate, uePutEsi] ++ on acceptsInitialArea [] [givesEquivalentSnpns] ++ ends)
  ++ story 2300 "Accep0p0r6c3" (know [isNetwork, onboardingAsked] ++ lack [forUpdate] ++ on acceptsInitialArea [] [givesEquivalentSnpns] ++ ends)
  ++ story 2400 "Accep0p0r7c0" (know [isNetwork] ++ lack [forUpdate, gutiAlreadyRenewed] ++ on acceptsInitialArea [givesNewGuti] ++ ends)
  ++ story 2500 "Accep0p0r8c0" (know [isNetwork, cagUpdateNeeded] ++ lack [forUpdate] ++ on acceptsInitialArea [givesCagListInAccept] ++ ends)
  ++ story 2600 "Accep0p0r9c0" (know [isNetwork] ++ lack [forUpdate, ueTakesExtendedCag] ++ on acceptsInitialArea [] [givesCagInExtended] ++ ends)

def regAccepting0Subject : Subject where
  title := "The acceptance of an initial registration, its area and lists of networks"
  members := [⟨noChecksInEmergency.watch⟩, ⟨sendsAcceptWhenAccepted.watch⟩, ⟨storesUeCapabilities.watch⟩, ⟨assignsTaiList.watch⟩, ⟨limitsTaiList.watch⟩, ⟨mayGiveAreaLists.watch⟩, ⟨noWrongEquivalents.watch⟩, ⟨renewsGuti.watch⟩, ⟨givesCagListWhenNeeded.watch⟩, ⟨noExtendedCagWithoutSupport.watch⟩]
  scenario := regAccepting0Scenario
  together := Or.inr (by decide +kernel)

def regAccepting1Scenario : List Event :=
  story 1000 "Accep1p0r0c0" (know [isNetwork, ladnIndicationCame, ladnNamesCame, ladnSubscribed] ++ on determinesLadn [ladnAsRequested] ++ ends)
  ++ story 1100 "Accep1p0r0c1" (know [isNetwork, ladnIndicationCame, wildcardSubscribed] ++ lack [ladnNamesCame] ++ on determinesLadn [ladnAsConfigured] ++ ends)
  ++ story 1200 "Accep1p0r0c2" (know [isNetwork, ladnIndicationCame] ++ lack [ladnNamesCame, wildcardSubscribed] ++ on determinesLadn [ladnAsSubscribed] ++ ends)
  ++ story 1300 "Accep1p0r0c3" (know [isNetwork, ladnIndicationCame, ladnNamesCame, noAskedNameSubscribed] ++ lack [wildcardSubscribed] ++ on determinesLadn [ladnAsSubscribed] ++ ends)
  ++ story 1400 "Accep1p0r0c4" (know [isNetwork] ++ lack [ladnIndicationCame] ++ on determinesLadn [ladnAsSubscribed] ++ ends)
  ++ story 1500 "Accep1p0r1c0" (know [isNetwork] ++ lack [ladnIndicationCame] ++ on determinesLadn [] [ladnTakesWildcard] ++ ends)
  ++ story 1600 "Accep1p0r2c0" (know [isNetwork, hasLadnInfo] ++ lack [forUpdate] ++ on givesLadnInAccept [givesLadnInfo] ++ ends)
  ++ story 1700 "Accep1p0r2c1" (know [isNetwork, uePutLadnDs, hasExtendedLadnInfo] ++ lack [forUpdate] ++ on givesLadnInAccept [givesExtendedLadnInfo] ++ ends)
  ++ story 1800 "Accep1p0r3c0" (know [isNetwork, ladnForOneSlice, hasExtendedLadnInfo] ++ lack [forUpdate, uePutLadnDs, hasLadnInfo] ++ on givesLadnInAccept [ladnOutOfExtended] ++ ends)
  ++ story 1900 "Accep1p0r4c0" (know [isNetwork] ++ lack [forUpdate, uePutLadnDs, hasLadnInfo, hasExtendedLadnInfo] ++ on givesLadnInAccept [] [givesAnyLadnInfo] ++ ends)

def regAccepting1Subject : Subject where
  title := "LADN in the acceptance of an initial registration"
  members := [⟨determinesLadnDnns.watch⟩, ⟨wildcardIsNoLadn.watch⟩, ⟨givesLadnInformation.watch⟩, ⟨mayTurnExtendedLadn.watch⟩, ⟨noLadnWithoutInformation.watch⟩]
  scenario := regAccepting1Scenario
  together := Or.inr (by decide +kernel)

def regAccepting2Scenario : List Event :=
  story 1000 "Accep2p0r0c0" (know [isNetwork, takesWus] ++ lack [forUpdate] ++ on givesAssistanceInAccept [determinesWus] ++ ends)
  ++ story 1100 "Accep2p0r0c1" (know [isNetwork, takesWus] ++ lack [forUpdate, emergencyTypeAsked] ++ on givesAssistanceInAccept [givesWusInAccept] ++ ends)
  ++ story 1200 "Accep2p0r1c0" (know [isNetwork, takesPeips] ++ lack [forUpdate] ++ on givesAssistanceInAccept [determinesPeips, givesPeipsInRegistration] ++ ends)
  ++ story 1300 "Accep2p0r2c0" (know [isNetwork, takesLpWusps] ++ lack [forUpdate] ++ on givesAssistanceInAccept [determinesLpWusps, givesLpWuspsInAccept] ++ ends)
  ++ story 1400 "Accep2p0r3c0" (know [isNetwork, takesWus, probabilityCame] ++ lack [forUpdate] ++ on givesAssistanceInAccept [weighsProbability] ++ ends)
  ++ story 1500 "Accep2p0r3c1" (know [isNetwork, takesPeips, probabilityCame] ++ lack [forUpdate] ++ on givesAssistanceInAccept [weighsProbability] ++ ends)
  ++ story 1600 "Accep2p0r3c2" (know [isNetwork, takesLpWusps, probabilityCame] ++ lack [forUpdate] ++ on givesAssistanceInAccept [weighsProbability] ++ ends)
  ++ story 1700 "Accep2p0r4c0" (know [isNetwork, mayDisableLpWus, wantsLpWusOff] ++ lack [forUpdate] ++ on givesAssistanceInAccept [saysLpWusOff] ++ ends)
  ++ story 1800 "Accep2p0r4c1" (know [isNetwork, mayDisableLpWus, storedLpWusOff] ++ lack [forUpdate, wantsLpWusOff] ++ on givesAssistanceInAccept [saysLpWusOn] ++ ends)
  ++ story 1900 "Accep2p0r5c0" (know [isNetwork, takesUnavailability] ++ lack [forUpdate] ++ on givesAssistanceInAccept [setsCapability "UN-PER"] ++ ends)
  ++ story 2000 "Accep2p0r5c1" (know [isNetwork, takesUnavailability, foundUnavailabilityDuration] ++ lack [forUpdate] ++ on givesAssistanceInAccept [givesUnavailabilityDuration] ++ ends)
  ++ story 2100 "Accep2p0r5c2" (know [isNetwork, takesUnavailability, foundUnavailabilityStart] ++ lack [forUpdate] ++ on givesAssistanceInAccept [givesUnavailabilityStart] ++ ends)
  ++ story 2200 "Accep2p0r6c0" (know [isNetwork, takesUnavailability] ++ lack [forUpdate] ++ on givesAssistanceInAccept [fitsUpdateTimer] ++ ends)

def regAccepting2Subject : Subject where
  title := "Assistance and unavailability information in the acceptance of an initial registration"
  members := [⟨givesWusAssistance.watch⟩, ⟨givesPeipsAssistance.watch⟩, ⟨givesLpWuspsAssistance.watch⟩, ⟨mayWeighProbability.watch⟩, ⟨givesLpWusStatus.watch⟩, ⟨givesUnavailabilityInAccept.watch⟩, ⟨mayFitUpdateTimer.watch⟩]
  scenario := regAccepting2Scenario
  together := Or.inr (by decide +kernel)

def regAccepting3Scenario : List Event :=
  story 1000 "Accep3p0r0c0" (know [isNetwork, micoCame, takesMico] ++ lack [forUpdate] ++ on givesTimersInAccept [givesMico] ++ ends)
  ++ story 1100 "Accep3p0r0c1" (know [isNetwork, activeTimeCame, takesMico, acceptsActiveTime] ++ lack [forUpdate] ++ on givesTimersInAccept [givesActiveTime] ++ ends)
  ++ story 1200 "Accep3p0r0c2" (know [isNetwork, takesMico, t3512Came] ++ lack [forUpdate] ++ on givesTimersInAccept [heedsAskedT3512] ++ ends)
  ++ story 1300 "Accep3p0r1c0" (know [isNetwork] ++ lack [forUpdate, micoCame] ++ on givesTimersInAccept [] [givesMico] ++ ends)
  ++ story 1400 "Accep3p0r1c1" (know [isNetwork] ++ lack [forUpdate, takesMico] ++ on givesTimersInAccept [] [givesMico] ++ ends)
  ++ story 1500 "Accep3p0r2c0" (know [isNetwork, micoCame, takesMico] ++ lack [forUpdate] ++ on givesTimersInAccept [saysWholePlmnArea] ++ ends)
  ++ story 1600 "Accep3p0r2c1" (know [isNetwork, micoCame, takesMico, strictTimerCame] ++ lack [forUpdate] ++ on givesTimersInAccept [saysStrictTimer] ++ ends)
  ++ story 1700 "Accep3p0r3c0" (know [isNetwork] ++ lack [forUpdate, cameOverNon3gpp] ++ on givesTimersInAccept [givesT3512] ++ ends)
  ++ story 1800 "Accep3p0r3c1" (know [isNetwork, cameOverNon3gpp] ++ lack [forUpdate] ++ on givesTimersInAccept [givesNon3gppTimer] ++ ends)
  ++ story 1900 "Accep3p0r4c0" (know [isNetwork, cameOverNon3gpp] ++ lack [forUpdate] ++ on givesTimersInAccept [] [givesT3512] ++ ends)
  ++ story 2000 "Accep3p0r4c1" (know [isNetwork] ++ lack [forUpdate, cameOverNon3gpp] ++ on givesTimersInAccept [] [givesNon3gppTimer] ++ ends)
  ++ story 2100 "Accep3p0r5c0" (know [isNetwork, sgcCame, hasGapTime] ++ lack [forUpdate] ++ on givesTimersInAccept [givesGapTime] ++ ends)
  ++ story 2200 "Accep3p0r6c0" (know [isNetwork] ++ lack [forUpdate, sgcCame] ++ on givesTimersInAccept [] [givesGapTime] ++ ends)
  ++ story 2300 "Accep3p0r6c1" (know [isNetwork] ++ lack [forUpdate, hasGapTime] ++ on givesTimersInAccept [] [givesGapTime] ++ ends)
  ++ story 2400 "Accep3p0r7c0" (know [isNetwork, runsT3447Here, followOnCame] ++ lack [forUpdate, servesHighPriorityUe, emergencyTypeAsked] ++ on givesTimersInAccept [ignoresFollowOn] ++ ends)
  ++ story 2500 "Accep3p0r8c0" (know [isNetwork, runsT3447Here, followOnCame, servesHighPriorityUe] ++ lack [forUpdate] ++ on givesTimersInAccept [] [ignoresFollowOn] ++ ends)
  ++ story 2600 "Accep3p0r8c1" (know [isNetwork, runsT3447Here, followOnCame, emergencyTypeAsked] ++ lack [forUpdate] ++ on givesTimersInAccept [] [ignoresFollowOn] ++ ends)
  ++ story 2700 "Accep3p0r9c0" (know [isNetwork, takesControlPlaneCiot] ++ lack [forUpdate] ++ on givesTimersInAccept [setsCapability "Control plane CIoT 5GS optimization"] ++ ends)
  ++ story 2800 "Accep3p0r9c1" (know [isNetwork, congestedControlPlane] ++ lack [forUpdate] ++ on givesTimersInAccept [givesT3448WhenCongested] ++ ends)
  ++ story 2900 "Accep3p0r9c2" (know [isNetwork, truncatesTmsi] ++ lack [forUpdate] ++ on givesTimersInAccept [givesTruncation] ++ ends)

def regAccepting3Subject : Subject where
  title := "MICO, timers and CIoT in the acceptance of an initial registration"
  members := [⟨givesMicoWhenAsked.watch⟩, ⟨noMicoOtherwise.watch⟩, ⟨mayDetailMico.watch⟩, ⟨timerOfTheAccess.watch⟩, ⟨noTimerOfOtherAccess.watch⟩, ⟨mayGiveGapTime.watch⟩, ⟨noGapTimeOtherwise.watch⟩, ⟨ignoresFollowOnInGap.watch⟩, ⟨heedsFollowOnInGap.watch⟩, ⟨givesCiotInAccept.watch⟩]
  scenario := regAccepting3Scenario
  together := Or.inr (by decide +kernel)

def regAccepting4Scenario : List Event :=
  story 1000 "Accep4p0r0c0" (know [isNetwork, uePutRacs] ++ on givesFeaturesInAccept [givesCapabilityId, givesCapabilityIdDeletion] ++ ends)
  ++ story 1100 "Accep4p0r1c0" (know [isNetwork, uePutRacs] ++ on givesFeaturesInAccept [] [givesBothCapabilityIes] ++ ends)
  ++ story 1200 "Accep4p0r2c0" (know [isNetwork, ueSupportsMintAny] ++ on givesFeaturesInAccept [givesDisasterPlmnList, givesDisasterRoamingRange, givesDisasterReturnRange] ++ ends)
  ++ story 1300 "Accep4p0r3c0" (know [isNetwork] ++ lack [ueSupportsMintAny] ++ on givesFeaturesInAccept [] [givesDisasterPlmnList, givesDisasterRoamingRange, givesDisasterReturnRange] ++ ends)
  ++ story 1400 "Accep4p0r4c0" (know [isNetwork, someTaisForbidden] ++ on givesFeaturesInAccept [givesListsOfForbiddenTais] ++ ends)
  ++ story 1500 "Accep4p0r5c0" (know [isNetwork, uePutRanTiming] ++ on givesFeaturesInAccept [asksReconnection] ++ ends)
  ++ story 1600 "Accep4p0r6c0" (know [isNetwork, mobileIabCame, mbsrUeAuthorized] ++ on givesFeaturesInAccept [saysMbsrAuthorized] ++ ends)
  ++ story 1700 "Accep4p0r6c1" (know [isNetwork, mobileIabCame, mbsrPlainAllowed] ++ on givesFeaturesInAccept [saysMbsrPlain] ++ ends)
  ++ story 1800 "Accep4p0r7c0" (know [isNetwork, takesUpp] ++ on givesFeaturesInAccept [setsCapability "LCS-UPP"] ++ ends)
  ++ story 1900 "Accep4p0r7c1" (know [isNetwork, takesSupl] ++ on givesFeaturesInAccept [setsCapability "SUPL"] ++ ends)
  ++ story 2000 "Accep4p0r7c2" (know [isNetwork, takesManyUpp] ++ on givesFeaturesInAccept [setsCapability "MLCSUP", setsCapability "LCS-UPP"] ++ ends)
  ++ story 2100 "Accep4p0r8c0" (know [isNetwork, takesFacility] ++ on givesFeaturesInAccept [setsCapability "EF5L"] ++ ends)
  ++ story 2200 "Accep4p0r9c0" (know [isNetwork] ++ lack [forUpdate, uePutRacs, uePutRanTiming] ++ on givesFeaturesInAccept [] [givesCapabilityId, givesCapabilityIdDeletion, asksReconnection] ++ ends)

def regAccepting4Subject : Subject where
  title := "Other features in the acceptance of an initial registration"
  members := [⟨mayGiveCapabilityId.watch⟩, ⟨oneCapabilityIe.watch⟩, ⟨mayGiveDisasterLists.watch⟩, ⟨noDisasterListsWithoutMint.watch⟩, ⟨givesSatelliteForbiddenTais.watch⟩, ⟨mayAskReconnection.watch⟩, ⟨answersMobileIab.watch⟩, ⟨givesPositioningBits.watch⟩, ⟨givesFacilityBit.watch⟩, ⟨noFeatureUnasked.watch⟩]
  scenario := regAccepting4Scenario
  together := Or.inr (by decide +kernel)

def regAccepting5Scenario : List Event :=
  story 1000 "Accep5p0r0c0" (know [isNetwork, uavIdCame, uuaaDue] ++ lack [forUpdate, uuaaAlreadyGood, cameOverNon3gpp] ++ on handlesUasInInitial [startsUuaa, saysUuaaPending] ++ ends)
  ++ story 1100 "Accep5p0r1c0" (know [isNetwork, cameOverNon3gpp] ++ lack [forUpdate] ++ on handlesUasInInitial [] [startsUuaa] ++ ends)
  ++ story 1200 "Accep5p0r2c0" (know [isNetwork, uavIdCame, uuaaDue, uuaaAlreadyGood] ++ lack [forUpdate] ++ on handlesUasInInitial [saysUuaaGood] ++ ends)
  ++ story 1300 "Accep5p0r3c0" (know [isNetwork, uuaaNeededNoId] ++ lack [forUpdate] ++ on handlesUasInInitial [sendsInitialAccept, marksNoUas] ++ ends)

def regAccepting5Subject : Subject where
  title := "UAS services in the acceptance of an initial registration"
  members := [⟨startsUuaaInRegistration.watch⟩, ⟨noUuaaMmOverNon3gpp.watch⟩, ⟨saysUuaaResult.watch⟩, ⟨acceptsWithoutUas.watch⟩]
  scenario := regAccepting5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
