import FiveG.Nas.Mobility.Vocabulary

/-! WUS assistance, PEIPS assistance, unavailability period and LP-WUS (24.501 5.3.24, 5.3.25, 5.3.26, 5.3.27). -/
namespace FiveG.Nas

def indicatesWusSupportCases : List StepCase :=
  [([supportsWus], [], [indicatesWusCapability])]

/-- A UE supporting reception of WUS assistance information indicates it in the registration procedure. -/
abbrev indicatesWusSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesWusSupportCases
  demands x := x.done = true
  respected := { facts := [(supportsWus, true)], deed := indicatesWusCapability, done := true }
  broken := { facts := [(supportsWus, true)], deed := indicatesWusCapability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesWusSupport.watch : Watch indicatesWusSupport where read := fun es => onlyAbout (indicatesWusSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayGiveWusProbabilityCases : List StepCase :=
  [([supportsWus], [emergencyRegistrationCase], [putsWusProbability])]

/-- It may include its UE paging probability information in the Requested WUS assistance information IE, except in an emergency case. -/
abbrev mayGiveWusProbability : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveWusProbabilityCases
  demands x := x.done = true
  respected := { facts := [(supportsWus, true), (emergencyRegistrationCase, false)], deed := putsWusProbability, done := true }
  broken := { facts := [(supportsWus, true), (emergencyRegistrationCase, false)], deed := putsWusProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveWusProbability.watch : Watch mayGiveWusProbability where read := fun es => onlyAbout (mayGiveWusProbabilityCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def noWusProbabilityInEmergencyCases : List StepCase :=
  [([emergencyRegistrationCase], [], [putsWusProbability])]

/-- It does not include it in an initial registration for emergency services or an emergency PDU session, in a mobility and periodic registration update for an emergency PDU session in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE, nor in one with an emergency PDU session established. -/
abbrev noWusProbabilityInEmergency : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noWusProbabilityInEmergencyCases
  demands x := x.done = false
  respected := { facts := [(emergencyRegistrationCase, true)], deed := putsWusProbability, done := false }
  broken := { facts := [(emergencyRegistrationCase, true)], deed := putsWusProbability, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWusProbabilityInEmergency.watch : Watch noWusProbabilityInEmergency where read := fun es => onlyAbout (noWusProbabilityInEmergencyCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayNegotiateWusProbabilityCases : List StepCase :=
  [([], [hasEmergencySession], [mayNegotiateWus])]

/-- Without emergency PDU session, the UE and the network may negotiate the UE paging probability information in the registration procedure. -/
abbrev mayNegotiateWusProbability : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase mayNegotiateWusProbabilityCases
  demands x := x.done = true
  respected := { facts := [(hasEmergencySession, false)], deed := mayNegotiateWus, done := true }
  broken := { facts := [(hasEmergencySession, false)], deed := mayNegotiateWus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNegotiateWusProbability.watch : Watch mayNegotiateWusProbability where read := fun es => onlyAbout (mayNegotiateWusProbabilityCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es ++ networkSteps fillsRegistrationRequest .whole es)

def asksAssistanceAfterEmergencyCases : List StepCase :=
  [([supportsWus, missedWusForEmergency], [], [updateForWus]),
   ([supportsPeips, missedPeipsForEmergency], [], [updateForPeips])]

/-- When the emergency PDU session over 3GPP access is released, a UE that missed WUS assistance, or left out NR paging subgrouping, in the last registration because of it initiates a mobility and periodic registration update to ask for it. -/
abbrev asksAssistanceAfterEmergency : Rule (Step emergencyReleased3gpp) where
  sources := [⟨"24.501", "5.3.24"⟩, ⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksAssistanceAfterEmergencyCases
  demands x := x.done = true
  respected := { facts := [(supportsWus, true), (missedWusForEmergency, true)], deed := updateForWus, done := true }
  broken := { facts := [(supportsWus, true), (missedWusForEmergency, true)], deed := updateForWus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksAssistanceAfterEmergency.watch : Watch asksAssistanceAfterEmergency where read := fun es => onlyAbout (asksAssistanceAfterEmergencyCases.flatMap (·.2.2)) (ueSteps emergencyReleased3gpp .whole es)

def givesNegotiatedWusCases : List StepCase :=
  [([acceptsWus], [], [putsNegotiatedWus, storesNegotiatedWus])]

/-- Accepting WUS assistance information for a UE without emergency PDU session, the network indicates the negotiated UE paging probability information in the Negotiated WUS assistance information IE of the REGISTRATION ACCEPT and stores it in the 5GMM context. -/
abbrev givesNegotiatedWus : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesNegotiatedWusCases
  demands x := x.done = true
  respected := { facts := [(acceptsWus, true)], deed := putsNegotiatedWus, done := true }
  broken := { facts := [(acceptsWus, true)], deed := putsNegotiatedWus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNegotiatedWus.watch : Watch givesNegotiatedWus where read := fun es => onlyAbout (givesNegotiatedWusCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def wusOnlyWhenNegotiatedCases : List StepCase :=
  [([], [gotNegotiatedWus], [usesWus]),
   ([emergencySinceNegotiation], [], [usesWus])]

/-- The UE uses WUS assistance information only if it received the Negotiated WUS assistance information IE in the last registration procedure; otherwise it deletes the WUS assistance information received before. With an emergency PDU session established since, the UE and the AMF do not use it. -/
abbrev wusOnlyWhenNegotiated : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase wusOnlyWhenNegotiatedCases
  demands x := x.done = false
  respected := { facts := [(gotNegotiatedWus, false)], deed := usesWus, done := false }
  broken := { facts := [(gotNegotiatedWus, false)], deed := usesWus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wusOnlyWhenNegotiated.watch : Watch wusOnlyWhenNegotiated where read := fun es => onlyAbout (wusOnlyWhenNegotiatedCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es ++ networkSteps wusMoment .whole es)

def dropsWusWithoutNegotiationCases : List StepCase :=
  [([], [gotNegotiatedWus], [deletes wusList])]

/-- Without the Negotiated WUS assistance information IE in the last registration, the UE deletes the WUS assistance information received before. -/
abbrev dropsWusWithoutNegotiation : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsWusWithoutNegotiationCases
  demands x := x.done = true
  respected := { facts := [(gotNegotiatedWus, false)], deed := deletes wusList, done := true }
  broken := { facts := [(gotNegotiatedWus, false)], deed := deletes wusList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsWusWithoutNegotiation.watch : Watch dropsWusWithoutNegotiation where read := fun es => onlyAbout (dropsWusWithoutNegotiationCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es)

def networkDropsWusCases : List StepCase :=
  [([refusesWus], [], [deletes negotiatedProbability])]

/-- Not accepting WUS assistance information, the network deletes the stored negotiated UE paging probability information. -/
abbrev networkDropsWus : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkDropsWusCases
  demands x := x.done = true
  respected := { facts := [(refusesWus, true)], deed := deletes negotiatedProbability, done := true }
  broken := { facts := [(refusesWus, true)], deed := deletes negotiatedProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDropsWus.watch : Watch networkDropsWus where read := fun es => onlyAbout (networkDropsWusCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def indicatesPeipsSupportCases : List StepCase :=
  [([supportsPeips, inInitialOrMobility], [], [indicatesPeips])]

/-- A UE supporting PEIPS assistance information indicates it in an initial registration or a mobility registration update with the NR paging subgrouping capability indication. -/
abbrev indicatesPeipsSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesPeipsSupportCases
  demands x := x.done = true
  respected := { facts := [(supportsPeips, true), (inInitialOrMobility, true)], deed := indicatesPeips, done := true }
  broken := { facts := [(supportsPeips, true), (inInitialOrMobility, true)], deed := indicatesPeips, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesPeipsSupport.watch : Watch indicatesPeipsSupport where read := fun es => onlyAbout (indicatesPeipsSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayGivePeipsProbabilityCases : List StepCase :=
  [([supportsPeips, notEmergencyNow], [], [putsPeipsProbability])]

/-- Having indicated it, outside emergency registration and without active emergency PDU session, it may include its UE paging probability information in the Requested PEIPS assistance information IE. -/
abbrev mayGivePeipsProbability : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGivePeipsProbabilityCases
  demands x := x.done = true
  respected := { facts := [(supportsPeips, true), (notEmergencyNow, true)], deed := putsPeipsProbability, done := true }
  broken := { facts := [(supportsPeips, true), (notEmergencyNow, true)], deed := putsPeipsProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePeipsProbability.watch : Watch mayGivePeipsProbability where read := fun es => onlyAbout (mayGivePeipsProbabilityCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def givesPeipsCases : List StepCase :=
  [([networkAcceptsPeips], [], [putsPeipsInfo, storesPeips])]

/-- Accepting PEIPS assistance information, the network provides it in the Negotiated PEIPS assistance information IE of the REGISTRATION ACCEPT or the Updated one of a CONFIGURATION UPDATE COMMAND of the registration procedure, and stores it with the support indication in the 5GMM context. -/
abbrev givesPeips : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPeipsCases
  demands x := x.done = true
  respected := { facts := [(networkAcceptsPeips, true)], deed := putsPeipsInfo, done := true }
  broken := { facts := [(networkAcceptsPeips, true)], deed := putsPeipsInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPeips.watch : Watch givesPeips where read := fun es => onlyAbout (givesPeipsCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def passesPeipsToLowerLayersCases : List StepCase :=
  [([], [], [passesPeipsDown])]

/-- The UE NAS layer indicates the PEIPS assistance information, and the LP-WUSPS assistance information, to the lower layers. -/
abbrev passesPeipsToLowerLayers : Rule (Step getsPeips) where
  sources := [⟨"24.501", "5.3.25"⟩, ⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesPeipsToLowerLayersCases
  demands x := x.done = true
  respected := { facts := [], deed := passesPeipsDown, done := true }
  broken := { facts := [], deed := passesPeipsDown, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesPeipsToLowerLayers.watch : Watch passesPeipsToLowerLayers where read := fun es => onlyAbout (passesPeipsToLowerLayersCases.flatMap (·.2.2)) (ueSteps getsPeips .whole es)

def peipsOnlyWhenNegotiatedCases : List StepCase :=
  [([], [gotNegotiatedPeips], [usesPeips]),
   ([emergencySincePeips], [], [usesPeips])]

/-- The UE uses PEIPS assistance information only if it received the Negotiated PEIPS assistance information IE in the last initial or mobility registration. With an emergency PDU session over 3GPP access established since, the UE and the AMF do not use it. -/
abbrev peipsOnlyWhenNegotiated : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase peipsOnlyWhenNegotiatedCases
  demands x := x.done = false
  respected := { facts := [(gotNegotiatedPeips, false)], deed := usesPeips, done := false }
  broken := { facts := [(gotNegotiatedPeips, false)], deed := usesPeips, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peipsOnlyWhenNegotiated.watch : Watch peipsOnlyWhenNegotiated where read := fun es => onlyAbout (peipsOnlyWhenNegotiatedCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es ++ networkSteps wusMoment .whole es)

def dropsPeipsWithoutNegotiationCases : List StepCase :=
  [([], [gotNegotiatedPeips], [deletes peipsInfo])]

/-- Otherwise the UE deletes the PEIPS assistance information received before. -/
abbrev dropsPeipsWithoutNegotiation : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsPeipsWithoutNegotiationCases
  demands x := x.done = true
  respected := { facts := [(gotNegotiatedPeips, false)], deed := deletes peipsInfo, done := true }
  broken := { facts := [(gotNegotiatedPeips, false)], deed := deletes peipsInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsPeipsWithoutNegotiation.watch : Watch dropsPeipsWithoutNegotiation where read := fun es => onlyAbout (dropsPeipsWithoutNegotiationCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es)

def networkDropsPeipsCases : List StepCase :=
  [([refusesPeips], [], [deletes peipsContext])]

/-- Not accepting PEIPS assistance information in an initial or mobility registration, the network deletes the PEIPS assistance information of the 5GMM context. -/
abbrev networkDropsPeips : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkDropsPeipsCases
  demands x := x.done = true
  respected := { facts := [(refusesPeips, true)], deed := deletes peipsContext, done := true }
  broken := { facts := [(refusesPeips, true)], deed := deletes peipsContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDropsPeips.watch : Watch networkDropsPeips where read := fun es => onlyAbout (networkDropsPeipsCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def mayUpdatePeipsCases : List StepCase :=
  [([peipsGivenLast], [], [updatesPeips]),
   ([lpWuspsGivenLast], [], [updatesLpWusps])]

/-- Having given PEIPS assistance information in the last initial or mobility registration, the network may update it in a CONFIGURATION UPDATE COMMAND; the same for LP-WUSPS assistance information given in the REGISTRATION ACCEPT. -/
abbrev mayUpdatePeips : Rule (Step assistanceMoment) where
  sources := [⟨"24.501", "5.3.25"⟩, ⟨"24.501", "5.3.27.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayUpdatePeipsCases
  demands x := x.done = true
  respected := { facts := [(peipsGivenLast, true)], deed := updatesPeips, done := true }
  broken := { facts := [(peipsGivenLast, true)], deed := updatesPeips, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdatePeips.watch : Watch mayUpdatePeips where read := fun es => onlyAbout (mayUpdatePeipsCases.flatMap (·.2.2)) (networkSteps assistanceMoment .whole es)

def mayStoreContextsForUnavailabilityCases : List StepCase :=
  [([], [], [storesContexts])]

/-- With support of the unavailability period on both sides, before a period of unavailability not due to discontinuous coverage, the UE may store its 5GMM and 5GSM contexts in the USIM or non-volatile memory of the ME. -/
abbrev mayStoreContextsForUnavailability : Rule (Step unavailabilityAhead) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStoreContextsForUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [], deed := storesContexts, done := true }
  broken := { facts := [], deed := storesContexts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreContextsForUnavailability.watch : Watch mayStoreContextsForUnavailability where read := fun es => onlyAbout (mayStoreContextsForUnavailabilityCases.flatMap (·.2.2)) (ueSteps unavailabilityAhead .whole es)

def mayGiveSatellitePeriodCases : List StepCase :=
  [([satelliteRegistration], [], [givesUnavailabilityPeriod])]

/-- For a UE registered via a satellite NG-RAN cell, the AMF may give the unavailability period duration, its start or both for discontinuous coverage in the registration procedure. -/
abbrev mayGiveSatellitePeriod : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveSatellitePeriodCases
  demands x := x.done = true
  respected := { facts := [(satelliteRegistration, true)], deed := givesUnavailabilityPeriod, done := true }
  broken := { facts := [(satelliteRegistration, true)], deed := givesUnavailabilityPeriod, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSatellitePeriod.watch : Watch mayGiveSatellitePeriod where read := fun es => onlyAbout (mayGiveSatellitePeriodCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def unreachableDuringPeriodCases : List StepCase :=
  [([unavailabilityGiven], [], [considersUnreachable]),
   ([unavailabilityGiven, noStartGiven], [], [startAtReceipt])]

/-- Given unavailability information in the last mobility registration or the de-registration, the AMF considers the UE unreachable until it registers for normal service; without start, it takes as start the receipt of the request; it should set the mobile reachable timer and the implicit de-registration timer from the period. -/
abbrev unreachableDuringPeriod : Rule (Step unavailabilityMoment) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unreachableDuringPeriodCases
  demands x := x.done = true
  respected := { facts := [(unavailabilityGiven, true)], deed := considersUnreachable, done := true }
  broken := { facts := [(unavailabilityGiven, true)], deed := considersUnreachable, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unreachableDuringPeriod.watch : Watch unreachableDuringPeriod where read := fun es => onlyAbout (unreachableDuringPeriodCases.flatMap (·.2.2)) (networkSteps unavailabilityMoment .whole es)

def shouldTimeForUnavailabilityCases : List StepCase :=
  [([unavailabilityGiven], [], [shouldTimeReachability])]

/-- The AMF should set the mobile reachable timer and the implicit de-registration timer from the unavailability period duration and start. -/
abbrev shouldTimeForUnavailability : Rule (Step unavailabilityMoment) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldTimeForUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(unavailabilityGiven, true)], deed := shouldTimeReachability, done := true }
  broken := { facts := [(unavailabilityGiven, true)], deed := shouldTimeReachability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "the AMF does not send these timers"
def shouldTimeForUnavailability.watch : Watch shouldTimeForUnavailability where read := fun es => onlyAbout (shouldTimeForUnavailabilityCases.flatMap (·.2.2)) (networkSteps unavailabilityMoment .whole es)

def amfReleasesAfterUnavailabilityCases : List StepCase :=
  [([gaveUnavailabilityInRegistration], [], [releasesAfterUnavailability])]

/-- The AMF releases the N1 signalling connection after a registration in which the UE gave unavailability information without its start. -/
abbrev amfReleasesAfterUnavailability : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfReleasesAfterUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(gaveUnavailabilityInRegistration, true)], deed := releasesAfterUnavailability, done := true }
  broken := { facts := [(gaveUnavailabilityInRegistration, true)], deed := releasesAfterUnavailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReleasesAfterUnavailability.watch : Watch amfReleasesAfterUnavailability where read := fun es => onlyAbout (amfReleasesAfterUnavailabilityCases.flatMap (·.2.2)) (networkSteps completesRegistration .whole es)

def reportsCoverageLossCases : List StepCase :=
  [([], [], [reportsOutOfCoverage])]

/-- With a discontinuous coverage maximum time offset stored, the UE sends a REGISTRATION REQUEST for mobility and periodic registration update indicating out of satellite coverage at the loss of coverage minus a random value up to the stored offset. -/
abbrev reportsCoverageLoss : Rule (Step coverageLossAhead) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reportsCoverageLossCases
  demands x := x.done = true
  respected := { facts := [], deed := reportsOutOfCoverage, done := true }
  broken := { facts := [], deed := reportsOutOfCoverage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsCoverageLoss.watch : Watch reportsCoverageLoss where read := fun es => onlyAbout (reportsCoverageLossCases.flatMap (·.2.2)) (ueSteps coverageLossAhead .whole es)

def waitsBackInCoverageCases : List StepCase :=
  [([offsetStored], [], [startsOffsetTimer, enters attemptingUpdate])]

/-- Back in satellite coverage of a TA of the registration area, the UE starts the discontinuous coverage maximum time offset timer with a random value up to the stored offset, and enters 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
abbrev waitsBackInCoverage : Rule (Step backInCoverage) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsBackInCoverageCases
  demands x := x.done = true
  respected := { facts := [(offsetStored, true)], deed := startsOffsetTimer, done := true }
  broken := { facts := [(offsetStored, true)], deed := startsOffsetTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsBackInCoverage.watch : Watch waitsBackInCoverage where read := fun es => onlyAbout (waitsBackInCoverageCases.flatMap (·.2.2)) (ueSteps backInCoverage .whole es)

def noSignallingDuringOffsetCases : List StepCase :=
  [([runs offsetTimer], [offsetBreaker], [initiatesNasSignalling2])]

/-- While this timer runs, the UE initiates no NAS signalling on that satellite NG-RAN and PLMN, except in the cases that break the wait, where it stops the timer and initiates the signalling. -/
abbrev noSignallingDuringOffset : Rule (Step nasSignallingToSend) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSignallingDuringOffsetCases
  demands x := x.done = false
  respected := { facts := [((runs offsetTimer), true), (offsetBreaker, false)], deed := initiatesNasSignalling2, done := false }
  broken := { facts := [((runs offsetTimer), true), (offsetBreaker, false)], deed := initiatesNasSignalling2, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSignallingDuringOffset.watch : Watch noSignallingDuringOffset where read := fun es => onlyAbout (noSignallingDuringOffsetCases.flatMap (·.2.2)) (ueSteps nasSignallingToSend .whole es)

def offsetBrokenByCases : List StepCase :=
  [([runs offsetTimer, offsetBreaker], [], [stops offsetTimer, initiatesNasSignalling2])]

/-- In those cases, it stops the timer and initiates the signalling. -/
abbrev offsetBrokenBy : Rule (Step nasSignallingToSend) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase offsetBrokenByCases
  demands x := x.done = true
  respected := { facts := [((runs offsetTimer), true), (offsetBreaker, true)], deed := stops offsetTimer, done := true }
  broken := { facts := [((runs offsetTimer), true), (offsetBreaker, true)], deed := stops offsetTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offsetBrokenBy.watch : Watch offsetBrokenBy where read := fun es => onlyAbout (offsetBrokenByCases.flatMap (·.2.2)) (ueSteps nasSignallingToSend .whole es)

def offsetExpiryCases : List StepCase :=
  [([euprAsked], [], [mobilityUpdateAs])]

/-- When the timer expires, a UE told in the EUPR bit to report the end of the unavailability period performs a mobility registration update. -/
abbrev offsetExpiry : Rule (Step (expires offsetTimer)) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase offsetExpiryCases
  demands x := x.done = true
  respected := { facts := [(euprAsked, true)], deed := mobilityUpdateAs, done := true }
  broken := { facts := [(euprAsked, true)], deed := mobilityUpdateAs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offsetExpiry.watch : Watch offsetExpiry where read := fun es => onlyAbout (offsetExpiryCases.flatMap (·.2.2)) (ueSteps (expires offsetTimer) .whole es)

def endOfPeriodRegistrationCases : List StepCase :=
  [([], [euprNotNeeded], [mobilityUpdateAs]),
   ([euprNotNeeded], [], [choosesRegisteredSubstate])]

/-- Without the Unavailability configuration IE, or told to report the end, the UE triggers a mobility registration update when the period has ended, it is back in coverage of a TA of the registration area and the offset timer has expired; told not to report it, it chooses a substate of 5GMM-REGISTERED. -/
abbrev endOfPeriodRegistration : Rule (Step periodEnded) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endOfPeriodRegistrationCases
  demands x := x.done = true
  respected := { facts := [(euprNotNeeded, false)], deed := mobilityUpdateAs, done := true }
  broken := { facts := [(euprNotNeeded, false)], deed := mobilityUpdateAs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfPeriodRegistration.watch : Watch endOfPeriodRegistration where read := fun es => onlyAbout (endOfPeriodRegistrationCases.flatMap (·.2.2)) (ueSteps periodEnded .whole es)

def unavailabilityStopsTimersCases : List StepCase :=
  [([], [], [stopsTimersForUnavailability, resets registrationCounter, resets serviceCounter])]

/-- When the unavailability period is activated, the UE stops every NAS timer except those listed and aborts their procedures, and resets the registration attempt counter and the service request attempt counter. -/
abbrev unavailabilityStopsTimers : Rule (Step unavailabilityActivated) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unavailabilityStopsTimersCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsTimersForUnavailability, done := true }
  broken := { facts := [], deed := stopsTimersForUnavailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityStopsTimers.watch : Watch unavailabilityStopsTimers where read := fun es => onlyAbout (unavailabilityStopsTimersCases.flatMap (·.2.2)) (ueSteps unavailabilityActivated .whole es)

def noCellAfterUnavailableRegistrationCases : List StepCase :=
  [([], [startGiven], [enters noCellAvailable]),
   ([startGiven, periodActive], [], [enters noCellAvailable])]

/-- After a registration that activates the unavailability period without its start, the UE enters 5GMM-REGISTERED.NO-CELL-AVAILABLE; with the start, only once the period is activated. -/
abbrev noCellAfterUnavailableRegistration : Rule (Step unavailabilityRegistered) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCellAfterUnavailableRegistrationCases
  demands x := x.done = true
  respected := { facts := [(startGiven, false)], deed := enters noCellAvailable, done := true }
  broken := { facts := [(startGiven, false)], deed := enters noCellAvailable, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellAfterUnavailableRegistration.watch : Watch noCellAfterUnavailableRegistration where read := fun es => onlyAbout (noCellAfterUnavailableRegistrationCases.flatMap (·.2.2)) (ueSteps unavailabilityRegistered .whole es)

def mayDeactivateAsInPeriodCases : List StepCase :=
  [([], [startGiven], [deactivatesAsLayer]),
   ([startGiven, periodActive], [], [deactivatesAsLayer])]

/-- It may then deactivate the AS layer. -/
abbrev mayDeactivateAsInPeriod : Rule (Step unavailabilityRegistered) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDeactivateAsInPeriodCases
  demands x := x.done = true
  respected := { facts := [(startGiven, false)], deed := deactivatesAsLayer, done := true }
  broken := { facts := [(startGiven, false)], deed := deactivatesAsLayer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDeactivateAsInPeriod.watch : Watch mayDeactivateAsInPeriod where read := fun es => onlyAbout (mayDeactivateAsInPeriodCases.flatMap (·.2.2)) (ueSteps unavailabilityRegistered .whole es)

def mayDeregisterLocallyInPeriodCases : List StepCase :=
  [([], [], [localDeregistrationNoCell])]

/-- In the unavailability period, a UE that needs to de-register may perform a local de-registration and enter 5GMM-DEREGISTERED.NO-CELL-AVAILABLE. -/
abbrev mayDeregisterLocallyInPeriod : Rule (Step deregistersInUnavailability) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDeregisterLocallyInPeriodCases
  demands x := x.done = true
  respected := { facts := [], deed := localDeregistrationNoCell, done := true }
  broken := { facts := [], deed := localDeregistrationNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDeregisterLocallyInPeriod.watch : Watch mayDeregisterLocallyInPeriod where read := fun es => onlyAbout (mayDeregisterLocallyInPeriodCases.flatMap (·.2.2)) (ueSteps deregistersInUnavailability .whole es)

def noCellAfterUnavailableDeregistrationCases : List StepCase :=
  [([], [], [enters deregisteredNoCell, deactivatesAsLayer])]

/-- After a de-registration that activates the unavailability period, the UE enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE and deactivates the AS layer. -/
abbrev noCellAfterUnavailableDeregistration : Rule (Step unavailabilityDeregistered) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCellAfterUnavailableDeregistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := enters deregisteredNoCell, done := true }
  broken := { facts := [], deed := enters deregisteredNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellAfterUnavailableDeregistration.watch : Watch noCellAfterUnavailableDeregistration where read := fun es => onlyAbout (noCellAfterUnavailableDeregistrationCases.flatMap (·.2.2)) (ueSteps unavailabilityDeregistered .whole es)

def registersAfterUnavailabilityCases : List StepCase :=
  [([], [], [activatesAs, registersAs55122])]

/-- Coming out of the unavailability period, the UE activates the AS layer if deactivated and registers as 5.5.1.2.2 and 5.5.1.3.2 say. -/
abbrev registersAfterUnavailability : Rule (Step unavailabilityEnds) where
  sources := [⟨"24.501", "5.3.26"⟩, ⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registersAfterUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [], deed := activatesAs, done := true }
  broken := { facts := [], deed := activatesAs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterUnavailability.watch : Watch registersAfterUnavailability where read := fun es => onlyAbout (registersAfterUnavailabilityCases.flatMap (·.2.2)) (ueSteps unavailabilityEnds .whole es)

def indicatesLpWuspsSupportCases : List StepCase :=
  [([supportsLpWusps, inInitialOrMobility], [], [indicatesLpWusps])]

/-- A UE supporting LP-WUSPS assistance information indicates it in an initial registration or a mobility registration update. -/
abbrev indicatesLpWuspsSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesLpWuspsSupportCases
  demands x := x.done = true
  respected := { facts := [(supportsLpWusps, true), (inInitialOrMobility, true)], deed := indicatesLpWusps, done := true }
  broken := { facts := [(supportsLpWusps, true), (inInitialOrMobility, true)], deed := indicatesLpWusps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesLpWuspsSupport.watch : Watch indicatesLpWuspsSupport where read := fun es => onlyAbout (indicatesLpWuspsSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def givesLpWuspsCases : List StepCase :=
  [([networkAcceptsLpWusps], [], [putsLpWusps, storesLpWusps])]

/-- Accepting LP-WUSPS assistance information without disabling LP-WUS, the network provides the Negotiated LP-WUSPS assistance information IE in the REGISTRATION ACCEPT and stores it with the support indication in the 5GMM context. -/
abbrev givesLpWusps : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesLpWuspsCases
  demands x := x.done = true
  respected := { facts := [(networkAcceptsLpWusps, true)], deed := putsLpWusps, done := true }
  broken := { facts := [(networkAcceptsLpWusps, true)], deed := putsLpWusps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesLpWusps.watch : Watch givesLpWusps where read := fun es => onlyAbout (givesLpWuspsCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def passesLpWuspsToLowerLayersCases : List StepCase :=
  [([], [], [passesLpWuspsDown])]

/-- The UE NAS layer indicates the LP-WUSPS assistance information to the lower layers. -/
abbrev passesLpWuspsToLowerLayers : Rule (Step getsLpWusps) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesLpWuspsToLowerLayersCases
  demands x := x.done = true
  respected := { facts := [], deed := passesLpWuspsDown, done := true }
  broken := { facts := [], deed := passesLpWuspsDown, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesLpWuspsToLowerLayers.watch : Watch passesLpWuspsToLowerLayers where read := fun es => onlyAbout (passesLpWuspsToLowerLayersCases.flatMap (·.2.2)) (ueSteps getsLpWusps .whole es)

def lpWuspsOnlyWhenNegotiatedCases : List StepCase :=
  [([], [gotNegotiatedLpWusps], [usesLpWusps])]

/-- The UE uses LP-WUSPS assistance information only if it received the Negotiated LP-WUSPS assistance information IE in the last initial or mobility registration; otherwise it deletes that received before. -/
abbrev lpWuspsOnlyWhenNegotiated : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lpWuspsOnlyWhenNegotiatedCases
  demands x := x.done = false
  respected := { facts := [(gotNegotiatedLpWusps, false)], deed := usesLpWusps, done := false }
  broken := { facts := [(gotNegotiatedLpWusps, false)], deed := usesLpWusps, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lpWuspsOnlyWhenNegotiated.watch : Watch lpWuspsOnlyWhenNegotiated where read := fun es => onlyAbout (lpWuspsOnlyWhenNegotiatedCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es)

def dropsLpWuspsWithoutNegotiationCases : List StepCase :=
  [([], [gotNegotiatedLpWusps], [deletes lpWuspsInfo])]

/-- Otherwise it deletes the LP-WUSPS assistance information received before. -/
abbrev dropsLpWuspsWithoutNegotiation : Rule (Step wusMoment) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsLpWuspsWithoutNegotiationCases
  demands x := x.done = true
  respected := { facts := [(gotNegotiatedLpWusps, false)], deed := deletes lpWuspsInfo, done := true }
  broken := { facts := [(gotNegotiatedLpWusps, false)], deed := deletes lpWuspsInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsLpWuspsWithoutNegotiation.watch : Watch dropsLpWuspsWithoutNegotiation where read := fun es => onlyAbout (dropsLpWuspsWithoutNegotiationCases.flatMap (·.2.2)) (ueSteps wusMoment .whole es)

def networkDropsLpWuspsCases : List StepCase :=
  [([refusesLpWusps], [], [deletes lpWuspsContext])]

/-- Not accepting LP-WUSPS assistance information in an initial or mobility registration, the network deletes that of the 5GMM context. -/
abbrev networkDropsLpWusps : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkDropsLpWuspsCases
  demands x := x.done = true
  respected := { facts := [(refusesLpWusps, true)], deed := deletes lpWuspsContext, done := true }
  broken := { facts := [(refusesLpWusps, true)], deed := deletes lpWuspsContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDropsLpWusps.watch : Watch networkDropsLpWusps where read := fun es => onlyAbout (networkDropsLpWuspsCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def maySupportPeipsCases : List StepCase :=
  [([], [], [supportsPeipsCapability])]

/-- The UE and the network may support PEIPS assistance information. -/
abbrev maySupportPeips : Rule (Step capabilityMoment) where
  sources := [⟨"24.501", "5.3.25"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase maySupportPeipsCases
  demands x := x.done = true
  respected := { facts := [], deed := supportsPeipsCapability, done := true }
  broken := { facts := [], deed := supportsPeipsCapability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capability shows only through later behaviour"
def maySupportPeips.watch : Watch maySupportPeips where read := fun es => onlyAbout (maySupportPeipsCases.flatMap (·.2.2)) (ueSteps capabilityMoment .whole es ++ networkSteps capabilityMoment .whole es)

def maySupportLpWusCases : List StepCase :=
  [([], [], [hasLpWus]),
   ([lpWusSupported], [], [hasLpWusDisabling, supportsLpWuspsCapability])]

/-- The UE and the network may support LP-WUS; supporting it, they may support LP-WUS disabling and LP-WUSPS assistance information. -/
abbrev maySupportLpWus : Rule (Step capabilityMoment) where
  sources := [⟨"24.501", "5.3.27.1"⟩, ⟨"24.501", "5.3.27.2"⟩, ⟨"24.501", "5.3.27.3"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase maySupportLpWusCases
  demands x := x.done = true
  respected := { facts := [], deed := hasLpWus, done := true }
  broken := { facts := [], deed := hasLpWus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capability shows only through later behaviour"
def maySupportLpWus.watch : Watch maySupportLpWus where read := fun es => onlyAbout (maySupportLpWusCases.flatMap (·.2.2)) (ueSteps capabilityMoment .whole es ++ networkSteps capabilityMoment .whole es)

end FiveG.Nas
