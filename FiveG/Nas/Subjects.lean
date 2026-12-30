import FiveG.Nas.Story

/-! The subjects of the de-registration procedure (24.501 5.5.2, 8.2.12 to 8.2.15): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- A de-registration for each reason that a UE can have, and a UE that is switched off without having sent anything. -/
def ueInitiationScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, wanted .gpp, hasValidGuti, needsNonCleartext]
    ++ lack [connected .gpp, wanted .non, samePlmnOnBoth]
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample (tlvE 0x71 (ueRequest true [.gpp] 0 gutiExample))), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ on (isOff) []
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister eCallInactivity) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, hasValidSuci]
    ++ lack [hasValidGuti]
    ++ on (isToDeregister usimRemoval) [sends .gpp (ueRequest true [.gpp] 0 suciExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, wanted .gpp, wanted .non, hasValidSuci]
    ++ lack [hasValidGuti]
    ++ on (isToDeregister disabling5gs) [sends .gpp (ueRequest false [.gpp, .non] 0 suciExample), starts t3521, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non, performs freshSuci, starts t3519, stores suciSent]
    ++ on (emergencySessionAsked) [sends .gpp (registrationRequest 1 suciExample), aborts ueDeregistration, performs localDeregistration]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, hasValidSuci, connected .gpp, needsNonCleartext, storedSuciIs suciExample]
    ++ lack [hasValidGuti]
    ++ [(.deed, starts t3519), (.deed, starts t3346)]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 suciExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registering .gpp]
    ++ lack [registered .gpp, hasValidGuti, hasValidSuci]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 imeiExample), starts t3521, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, hasValidGuti, unavailabilitySupported]
    ++ lack [canStoreContexts]
    ++ on (isToDeregister unavailability) [sends .gpp (ueRequest false [.gpp] 0 gutiExample (tlv 0x3c [8, 0, 1, 0])), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, hasValidGuti, connected .gpp, annexCConditions]
    ++ on (isToDeregister steering) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 9000 "UE9" (know [isUe, registered .gpp, hasValidGuti, registeredForDisasterRoaming]
    ++ on (isToDeregister disasterRoamingDisabled) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 10000 "UE10" (know [isUe, registered .gpp, hasValidGuti, registered .non, registeredForDisasterRoaming]
    ++ lack [samePlmnOnBoth]
    ++ on (isToDeregister registeredElsewhere) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 11000 "UE11" (know [isUe, registered .gpp, hasValidGuti, registeredForEmergency, inSuitableCell]
    ++ on (isToDeregister emergencyOver) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), performs reregistration, starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 12000 "UE12" (know [isUe, registered .gpp, hasValidGuti, registeredForOnboarding]
    ++ on (isToDeregister subscriberDataConfigured) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++  story 13000 "UE13" (know [isUe, registered .gpp, hasValidGuti, is5gRg]
    ++ lack [hasRegisteredAun3]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ ends)
  ++[holds 90001 0 "UE99" isUe, happens 90002 0 "UE99" (isToDeregister switchOff), happens 90003 5000000 "UE99" isOff]

def ueInitiationSubject : Subject where
  title := "NAS: the UE starts a de-registration"
  members := [⟨deregistersAtSwitchOff.watch⟩, ⟨deregistersAtECallInactivity.watch⟩, ⟨deregistersAtUsimRemoval.watch⟩, ⟨deregistersWhenWanted.watch⟩, ⟨leavesDisasterRoaming.watch⟩, ⟨leavesForSteering.watch⟩,
    ⟨leavesWhenDisasterRoamingDisabled.watch⟩, ⟨mayDeregisterDuringT3346.watch⟩, ⟨mayRegainNormalServices.watch⟩, ⟨leavesOnboarding.watch⟩, ⟨emergencySessionFirst.watch⟩, ⟨startsT3521.watch⟩,
    ⟨noT3521AtSwitchOff.watch⟩, ⟨entersDeregisteredInitiated.watch⟩, ⟨unavailabilityStartsT3521.watch⟩, ⟨generatesFreshSuci.watch⟩, ⟨noFreshSuciOtherwise.watch⟩, ⟨leavesWhereRegistered.watch⟩,
    ⟨leavesBothInSamePlmn.watch⟩, ⟨indicatesWantedAccess.watch⟩, ⟨indicatesSomeAccess.watch⟩, ⟨disasterRoamingLeftOver3gpp.watch⟩, ⟨unavailabilityOver3gpp.watch⟩, ⟨indicatesSwitchOff.watch⟩,
    ⟨noSwitchOffOtherwise.watch⟩, ⟨identifiesByGuti.watch⟩, ⟨identifiesBySuci.watch⟩, ⟨identifiesByStoredSuci.watch⟩, ⟨identifiesByPei.watch⟩, ⟨tellsUnavailability.watch⟩,
    ⟨mayTellUnavailability.watch⟩, ⟨unavailabilityOnlyThen.watch⟩, ⟨includesContainer.watch⟩, ⟨containerOnlyThen.watch⟩, ⟨aun3First.watch⟩, ⟨triesFiveSeconds.watch⟩,
    ⟨mayTurnOffOnceSent.watch⟩]
  scenario := ueInitiationScenario
  together := Or.inr (by decide +kernel)

/-- The network accepts a de-registration, or completes it at once for "switch off"; the UE gets the acceptance. -/
def completionScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, registered .non]
    ++ on (receives .gpp (ueRequest false [.gpp, .non] 0 gutiExample)) [sends .gpp networkAccept, marksInactive .gpp, (enters deregistered).over .gpp, marksInactive .non, (enters deregistered).over .non, deletes radioCapability]
    ++ ends)
  ++  story 2000 "NW2" (know [isNetwork, registered .gpp]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [completes ueDeregistration, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, hasValidGuti, n1ModeOnly]
    ++ lack [singleRegistration]
    ++ on (isToDeregister disabling5gs) [sends .gpp (ueRequest false [.gpp, .non] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non] [performs freshSuci]
    ++ on (receives .gpp networkAccept) [stops t3521, deletes suciItem, (enters nullState).over .gpp, (enters nullState).over .non] [performs asDetachAccept]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, hasValidGuti, n1ModeOnly, singleRegistration, supportsAGbOrIu, hasValidSuci]
    ++ lack [hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp, .non] 0 suciExample), starts t3521, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non, performs freshSuci, starts t3519, stores suciSent]
    ++ on (receives .gpp networkAccept) [stops t3521, deletes suciItem, stops t3519, (enters deregistered).over .gpp, (enters deregistered).over .non, performs asDetachAccept, disablesN1 .gpp]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, hasValidGuti]
    ++ lack [singleRegistration]
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci, performs asDetachAccept, disablesN1 .gpp]
    ++ ends)

def completionSubject : Subject where
  title := "NAS: a de-registration that the UE started is completed"
  members := [⟨acceptsDeregistration.watch⟩, ⟨noAcceptForSwitchOff.watch⟩, ⟨switchOffCompletesAtReceipt.watch⟩, ⟨acceptAnswersRequest.watch⟩, ⟨marksInactive3gpp.watch⟩, ⟨marksInactiveNon3gpp.watch⟩,
    ⟨forgetsRadioCapability.watch⟩, ⟨stopsT3521AtAccept.watch⟩, ⟨stopsT3519AtAccept.watch⟩, ⟨nullOver3gpp.watch⟩, ⟨deregisteredOver3gpp.watch⟩, ⟨nullOverNon3gpp.watch⟩,
    ⟨deregisteredOverNon3gpp.watch⟩, ⟨proceedsAsDetachAccept.watch⟩, ⟨noDetachAcceptOtherwise.watch⟩, ⟨disablesN1AfterDeregistration.watch⟩, ⟨keepsN1AfterDeregistration.watch⟩]
  scenario := completionScenario
  together := Or.inr (by decide +kernel)

/-- For 3GPP access, non-3GPP access or both: PDU sessions over one access, MA PDU sessions over one and over both, one with a PDN connection. -/
def ueSessionsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ on (receives .gpp (ueRequest false [.gpp, .non] 0 gutiExample)) [sends .gpp networkAccept, marksInactive .gpp, (enters deregistered).over .gpp, marksInactive .non, (enters deregistered).over .non, deletes radioCapability, (releases).of (session 1), (leavesMulticast).of (session 1), (releasesUserPlane .gpp).of (session 3), (releasesUserPlane .non).of (session 3)]
    ++ ends)
  ++  story 2000 "NW2" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .non].map (·.of (session 2)))
    ++ lack ([sessionOn .gpp, maSession].map (·.of (session 2)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability, (releasesUserPlane .gpp).of (session 3), (releases).of (session 4)] [(releases).of (session 2)]
    ++ ends)
  ++  story 3000 "NW3" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 5)))
    ++ lack ([sessionOn .gpp, pdnLeg].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession, pdnLeg].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (receives .gpp (ueRequest false [.non] 0 gutiExample)) [sends .gpp networkAccept, marksInactive .non, (enters deregistered).over .non, (releasesUserPlane .non).of (session 3), (releases).of (session 5), (releasesUserPlane .non).of (session 6)] [(releases).of (session 1)]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, hasValidGuti]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp, .non] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non] [performs freshSuci]
    ++ on (receives .gpp networkAccept) [(enters deregistered).over .non, (releases).of (session 1), (leavesMulticast).of (session 1), (releasesUserPlane .gpp).of (session 3), (releasesUserPlane .non).of (session 3)]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, hasValidGuti]
    ++ know ([sessionOn .non].map (·.of (session 2)))
    ++ lack ([sessionOn .gpp, maSession].map (·.of (session 2)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (receives .gpp networkAccept) [(releasesUserPlane .gpp).of (session 3), (releases).of (session 4)] [(releases).of (session 2)]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, hasValidGuti]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 5)))
    ++ lack ([sessionOn .gpp, pdnLeg].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession, pdnLeg].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.non] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .non] [performs freshSuci]
    ++ on (receives .gpp networkAccept) [(enters deregistered).over .non, (releasesUserPlane .non).of (session 3), (releases).of (session 5), (releasesUserPlane .non).of (session 6)] [performs asDetachAccept, (releases).of (session 1)]
    ++ ends)

def ueSessionsSubject : Subject where
  title := "NAS: PDU sessions when the UE de-registers"
  members := [⟨amfReleasesSessions.watch⟩, ⟨amfKeepsOtherSessions.watch⟩, ⟨amfReleasesMa3gpp.watch⟩, ⟨amfFreesUserPlane3gpp.watch⟩, ⟨amfReleasesMaNon3gpp.watch⟩, ⟨amfFreesUserPlaneNon3gpp.watch⟩,
    ⟨amfFreesUserPlaneBesidePdn.watch⟩, ⟨amfLeavesMulticast.watch⟩, ⟨ueReleasesSessions.watch⟩, ⟨ueKeepsOtherSessions.watch⟩, ⟨ueReleasesMa3gpp.watch⟩, ⟨ueFreesUserPlane3gpp.watch⟩,
    ⟨ueReleasesMaNon3gpp.watch⟩, ⟨ueFreesUserPlaneNon3gpp.watch⟩, ⟨ueFreesUserPlaneBesidePdn.watch⟩, ⟨ueLeavesMulticast.watch⟩]
  scenario := ueSessionsScenario
  together := Or.inr (by decide +kernel)

/-- The same PDU sessions, when the network starts. -/
def networkSessionsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp, .non]), starts t3522, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non, (releases).of (session 1), (leavesMulticast).of (session 1), (releases).of (session 3)]
    ++ ends)
  ++  story 2000 "NW2" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .non].map (·.of (session 2)))
    ++ lack ([sessionOn .gpp, maSession].map (·.of (session 2)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp, (releases).of (session 4)] [(releases).of (session 2)]
    ++ ends)
  ++  story 3000 "NW3" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 5)))
    ++ lack ([sessionOn .gpp, pdnLeg].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession, pdnLeg].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.non]), starts t3522, (enters deregisteredInitiated).over .non, (releases).of (session 5)] [(releases).of (session 1)]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ on (receives .gpp (networkRequest false [.gpp, .non])) [sends .gpp ueAccept, (enters deregistered).over .gpp, (enters deregistered).over .non, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, (releases).of (session 1), (leavesMulticast).of (session 1), (releases).of (session 3)] [deletes guti5g, deletes ngKsi]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .non].map (·.of (session 2)))
    ++ lack ([sessionOn .gpp, maSession].map (·.of (session 2)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, (releasesUserPlane .gpp).of (session 3), (releases).of (session 4)] [deletes guti5g, deletes ngKsi, (releases).of (session 2)]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 5)))
    ++ lack ([sessionOn .gpp, pdnLeg].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession, pdnLeg].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (receives .gpp (networkRequest false [.non])) [sends .gpp ueAccept, (enters deregistered).over .non, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, (releasesUserPlane .non).of (session 3), (releases).of (session 5), (releasesUserPlane .non).of (session 6)] [deletes guti5g, deletes ngKsi, (releases).of (session 1)]
    ++ ends)

def networkSessionsSubject : Subject where
  title := "NAS: PDU sessions when the network de-registers the UE"
  members := [⟨amfOwnReleasesSessions.watch⟩, ⟨amfOwnKeepsOtherSessions.watch⟩, ⟨amfOwnReleasesMa3gpp.watch⟩, ⟨amfOwnReleasesMaNon3gpp.watch⟩, ⟨amfOwnReleasesMaOnBoth.watch⟩, ⟨amfOwnLeavesMulticast.watch⟩,
    ⟨ueAskedReleasesSessions.watch⟩, ⟨ueAskedKeepsOtherSessions.watch⟩, ⟨ueAskedReleasesMa3gpp.watch⟩, ⟨ueAskedFreesUserPlane3gpp.watch⟩, ⟨ueAskedReleasesMaNon3gpp.watch⟩, ⟨ueAskedFreesUserPlaneNon3gpp.watch⟩,
    ⟨ueAskedFreesUserPlaneBesidePdn.watch⟩, ⟨ueAskedReleasesMaOnBoth.watch⟩, ⟨ueAskedLeavesMulticast.watch⟩]
  scenario := networkSessionsScenario
  together := Or.inr (by decide +kernel)

/-- One UE for each abnormal case: lower layers, access barring, T3521, collisions, tracking areas, a suspended connection. -/
def abnormalUeScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister disabling5gs) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (lowerLayerFailure) [aborts ueDeregistration, (enters nullState).over .gpp, stops t3521]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (lowerLayerFailure) [aborts ueDeregistration, (enters deregistered).over .gpp, stops t3521]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) []
    ++ on (accessBarred) [performs staysInCell, performs cellReselection, performs localDeregistration] [sends .gpp (ueRequest false [.gpp] 0 gutiExample), performs coreNetworkChange]
    ++ know [stillNeeded]
    ++ on (barringAlleviated) [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, hasValidGuti, accessCategory 3]
    ++ on (isToDeregister otherReason) []
    ++ on (allBarredBut02) [performs staysInCell, performs cellReselection, performs localDeregistration] [sends .gpp (ueRequest false [.gpp] 0 gutiExample), performs coreNetworkChange]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, hasValidGuti, accessCategory 3]
    ++ on (isToDeregister disabling5gs) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (allBarredBut02) [aborts ueDeregistration, (enters nullState).over .gpp, stops t3521]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, hasValidGuti, accessCategory 3]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (allBarredBut02) [aborts ueDeregistration, (enters deregistered).over .gpp, stops t3521]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [aborts ueDeregistration, (enters deregistered).over .gpp] [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister disabling5gs) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521] [aborts ueDeregistration]
    ++ on (expires t3521) [aborts ueDeregistration, (enters nullState).over .gpp] [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521]
    ++ ends)
  ++  story 9000 "UE9" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister steering) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (expires t3521) [aborts ueDeregistration, performs n1Release, (enters deregistered).over .gpp] [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)
  ++  story 10000 "UE10" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ on (receives .gpp (networkRequest false [.gpp])) [ignores theMessage, continues ueDeregistration] [sends .gpp ueAccept]
    ++ ends)
  ++  story 11000 "UE11" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (receives .gpp (networkRequest true [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp] [ignores theMessage]
    ++ ends)
  ++  story 12000 "UE12" (know [isUe, registered .gpp, hasValidGuti, registered .non, samePlmnOnBoth]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (receives .gpp (networkRequest true [.gpp, .non])) [sends .gpp ueAccept, sends .non (registrationRequest 1 gutiExample), (enters deregistered).over .gpp, (enters deregistered).over .non] [ignores theMessage]
    ++ ends)
  ++  story 13000 "UE13" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ on (receives .gpp (otherMessage 0x5b [1])) [ignores theMessage, continues ueDeregistration]
    ++ ends)
  ++  story 14000 "UE14" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (receives .gpp (otherMessage 0x54)) [ignores theMessage, continues ueDeregistration]
    ++ on (receives .gpp (otherMessage 0x68 [9])) [ignores theMessage, continues ueDeregistration]
    ++ on (receives .gpp (otherMessage 0x5b [1])) [continues commonProcedure, continues ueDeregistration] [ignores theMessage]
    ++ ends)
  ++  story 15000 "UE15" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (leavesTaiList) [sends .gpp (registrationRequest 2 gutiExample), aborts ueDeregistration, stops t3521] [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ on (registrationSucceeds .gpp) [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)
  ++  story 16000 "UE16" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister steering) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (leavesTaiList) [aborts ueDeregistration, performs localDeregistration, (enters deregistered).over .gpp, stops t3521]
    ++ ends)
  ++  story 17000 "UE17" (know [isUe, registered .gpp, hasValidGuti]
    ++ lack [inTaiList]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (requestNotTransmitted) [sends .gpp (registrationRequest 2 gutiExample), aborts ueDeregistration, stops t3521] [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)
  ++  story 18000 "UE18" (know [isUe, registered .gpp, hasValidGuti]
    ++ lack [inTaiList]
    ++ on (isToDeregister usimRemoval) [sends .gpp (ueRequest true [.gpp] 0 gutiExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ on (requestNotTransmitted) [aborts ueDeregistration, performs localDeregistration, (enters deregistered).over .gpp]
    ++ ends)
  ++  story 19000 "UE19" (know [isUe, registered .gpp, hasValidGuti]
    ++ lack [inTaiList]
    ++ on (isToDeregister steering) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (requestNotTransmitted) [aborts ueDeregistration, performs localDeregistration, (enters deregistered).over .gpp, stops t3521]
    ++ ends)
  ++  story 20000 "UE20" (know [isUe, registered .gpp, hasValidGuti, inTaiList]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (requestNotTransmitted) [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)
  ++  story 21000 "UE21" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample), (enters deregisteredInitiated).over .gpp] [starts t3521, performs freshSuci]
    ++ on (rrcSuspended) [performs localDeregistration]
    ++ ends)
  ++  story 22000 "UE22" (know [isUe, registered .gpp, hasValidGuti]
    ++ on (isToDeregister otherReason) [sends .gpp (ueRequest false [.gpp] 0 gutiExample), starts t3521, (enters deregisteredInitiated).over .gpp] [performs freshSuci]
    ++ on (rrcSuspended) [starts ueWait, stops t3521] [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ know [stillNeeded]
    ++ on (expires ueWait) [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ ends)

def abnormalUeSubject : Subject where
  title := "NAS: abnormal cases of a de-registration that the UE started"
  members := [⟨connectionLossAborts.watch⟩, ⟨connectionLossEntersNull.watch⟩, ⟨connectionLossEntersDeregistered.watch⟩, ⟨connectionLossStopsT3521.watch⟩, ⟨barredNotSent.watch⟩, ⟨barredStays.watch⟩,
    ⟨barredKeepsCoreNetwork.watch⟩, ⟨barredMayLeaveLocally.watch⟩, ⟨signalsOnceUnbarred.watch⟩, ⟨mostBarredNotSent.watch⟩, ⟨mostBarredStays.watch⟩, ⟨mostBarredKeepsCoreNetwork.watch⟩,
    ⟨mostBarredMayLeaveLocally.watch⟩, ⟨mostBarredOnceSentAborts.watch⟩, ⟨mostBarredOnceSentEntersNull.watch⟩, ⟨mostBarredOnceSentEntersDeregistered.watch⟩, ⟨mostBarredStopsT3521.watch⟩, ⟨steeringGivesUpAtExpiry.watch⟩,
    ⟨steeringDoesNotRepeat.watch⟩, ⟨repeatsAtExpiry.watch⟩, ⟨doesNotAbortBeforeFifth.watch⟩, ⟨doesNotRepeatAtFifth.watch⟩, ⟨fifthExpiryAborts.watch⟩, ⟨fifthExpiryEntersNull.watch⟩,
    ⟨fifthExpiryEntersDeregistered.watch⟩, ⟨ignoresRequestWhileSwitchingOff.watch⟩, ⟨noAcceptWhileSwitchingOff.watch⟩, ⟨treatsRequestOtherwise.watch⟩, ⟨doesNotIgnoreRequest.watch⟩, ⟨needNotReregister.watch⟩,
    ⟨reregistersOverOther.watch⟩, ⟨ignoresCommonWhileSwitchingOff.watch⟩, ⟨ignoresConfigurationUpdate.watch⟩, ⟨ignoresServiceLevelAa.watch⟩, ⟨commonProcedureGoesOn.watch⟩, ⟨doesNotIgnoreCommon.watch⟩,
    ⟨taiChangeAborts.watch⟩, ⟨taiChangeWaits.watch⟩, ⟨taiChangeLeavesLocally.watch⟩, ⟨taiChangeStopsT3521.watch⟩, ⟨initiatesAgain.watch⟩, ⟨failureElsewhereAborts.watch⟩,
    ⟨failureElsewhereWaits.watch⟩, ⟨failureElsewhereLeavesLocally.watch⟩, ⟨failureStopsT3521.watch⟩, ⟨restartsAfterFailure.watch⟩, ⟨suspendedMayLeaveLocally.watch⟩, ⟨suspendedWaits.watch⟩,
    ⟨suspendedStartsWait.watch⟩, ⟨restartsAfterWait.watch⟩, ⟨suspendedStopsT3521.watch⟩]
  scenario := abnormalUeScenario
  together := Or.inr (by decide +kernel)

/-- A de-registration for each reason that a network can have, with the 5GMM cause and the IEs that go with it. -/
def networkInitiationScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, wanted .gpp, toBeInformed]
    ++ lack [wanted .non, reregistrationNeeded, causeProvided, samePlmnOnBoth, congestionControl]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), providesNon3gppTimer, starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 2000 "NW2" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth, wanted .gpp, wanted .non, reregistrationNeeded, causeProvided, congestionControl]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest true [.gpp, .non] (causeIe 22 ++ tlv 0x5f [33])), starts t3522, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non]
    ++ ends)
  ++  story 3000 "NW3" (know [isNetwork, registered .gpp]
    ++ know ([emergencySession, sessionOn .gpp].map (·.of (session 1)))
    ++ on (isToDeregister otherNetworkReason) [releasesNonEmergency]
    ++ ends)
  ++  story 4000 "NW4" (know [isNetwork, registered .gpp, registeredForOnboarding]
    ++ lack [connected .gpp]
    ++ on (isToDeregister onboardingTooLong) [performs localDeregistration]
    ++ ends)
  ++  story 5000 "NW5" (know [isNetwork, registered .gpp, onlyForSnpnConfiguration, connected .gpp]
    ++ on (isToDeregister onboardingTooLong) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 6000 "NW6" (know [isNetwork, registered .gpp, supportsExtendedRejectedNssai, mappedRequired, rejectsSlices]
    ++ on (isToDeregister nssaaFailure) [sends .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x68 [0x00, 0x52, 1, 0, 0, 7, 1])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 7000 "NW7" (know [isNetwork, registered .gpp, rejectsSlices]
    ++ lack [supportsExtendedRejectedNssai]
    ++ on (isToDeregister nssaaFailure) [sends .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x6d [0x12, 1])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 8000 "NW8" (know [isNetwork, registered .gpp, supportsExtendedRejectedNssai]
    ++ on (isToDeregister sliceAdmission) [sends .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x68 [0x10, 33, 0x13, 1])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 9000 "NW9" (know [isNetwork, registered .gpp, supportsCag, supportsExtendedCagList, hasNewCagList]
    ++ on (isToDeregister cagRestrictions) [sends .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x75 [] ++ tlvE 0x71 [])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 10000 "NW10" (know [isNetwork, registered .gpp]
    ++ lack [supportsCag, supportsExtendedCagList]
    ++ on (isToDeregister cagRestrictions) [sends .gpp (networkRequest false [.gpp] (causeIe 7)), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 11000 "NW11" (know [isNetwork, registered .gpp, satelliteAccess]
    ++ on (isToDeregister locationNotAllowed) [sends .gpp (networkRequest false [.gpp] (causeIe 78 ++ tlv 0x3a [33])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 12000 "NW12" (know [isNetwork, registered .gpp, supportsUtilizationControl]
    ++ on (isToDeregister utilizationUpdate) [sends .gpp (networkRequest false [.gpp] (causeIe 15 ++ tlv 0x63 [0, 8])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 13000 "NW13" (know [isNetwork, registered .gpp, supportsUtilizationControl, satelliteAccess]
    ++ on (isToDeregister utilizationUpdate) [sends .gpp (networkRequest false [.gpp] (causeIe 15 ++ tlv 0x63 [0, 32])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 14000 "NW14" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister uuaaFailure) [sends .gpp (networkRequest false [.gpp] (causeIe 79)), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 15000 "NW15" (know [isNetwork, registered .gpp, supportsMint, forbiddenPlmn, hasNewWaitRange]
    ++ on (isToDeregister disasterOver) [sends .gpp (networkRequest false [.gpp] (causeIe 11 ++ tlv 0x2c [1, 2])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 16000 "NW16" (know [isNetwork, registered .gpp, supportsMint]
    ++ lack [forbiddenPlmn]
    ++ on (isToDeregister disasterOver) [sends .gpp (networkRequest false [.gpp] (causeIe 13)), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 17000 "NW17" (know [isNetwork, registered .gpp, satelliteAccess]
    ++ on (isToDeregister satelliteTaisForbidden) [sends .gpp (networkRequest false [.gpp] (tlv 0x1d [0x40, 0, 0xf1, 0x10, 0, 0, 1] ++ tlv 0x1e [0x40, 0, 0xf1, 0x10, 0, 0, 2])), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 18000 "NW18" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister iabNotAuthorized) [sends .gpp (networkRequest false [.gpp] (causeIe 36)), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 19000 "NW19" (know [isNetwork, registered .gpp, allowedAsUe]
    ++ on (isToDeregister mbsrNoLonger) [sends .gpp (networkRequest true [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 20000 "NW20" (know [isNetwork, registered .gpp]
    ++ lack [allowedAsUe]
    ++ on (isToDeregister mbsrNoLonger) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)
  ++  story 21000 "NW21" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister mbsrNow) [sends .gpp (networkRequest true [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ ends)

def networkInitiationSubject : Subject where
  title := "NAS: the network starts a de-registration"
  members := [⟨informsUe.watch⟩, ⟨informsOfReregistration.watch⟩, ⟨sparesEmergencySession.watch⟩, ⟨releasesOthersInEmergency.watch⟩, ⟨endsOnboardingInIdle.watch⟩, ⟨endsOnboardingInConnected.watch⟩,
    ⟨providesTimer.watch⟩, ⟨startsT3522.watch⟩, ⟨networkEntersInitiated.watch⟩, ⟨indicatesReregistration.watch⟩, ⟨networkIndicatesSomeAccess.watch⟩, ⟨networkIndicatesWantedAccess.watch⟩,
    ⟨networkWhereRegistered.watch⟩, ⟨networkBothInSamePlmn.watch⟩, ⟨mayGiveCause.watch⟩, ⟨causeIfProvided.watch⟩, ⟨causeForNssaa.watch⟩, ⟨extendedForNssaa.watch⟩,
    ⟨rejectedForNssaa.watch⟩, ⟨providesMapped.watch⟩, ⟨causeForAdmission.watch⟩, ⟨mayGiveBackOff.watch⟩, ⟨causeForCag.watch⟩, ⟨givesCagList.watch⟩,
    ⟨otherCauseWithoutCag.watch⟩, ⟨causeForLocation.watch⟩, ⟨updatesUtilization.watch⟩, ⟨updatesUtilizationBySatellite.watch⟩, ⟨causeForUas.watch⟩, ⟨causeForDisasterForbidden.watch⟩,
    ⟨causeForDisasterAllowable.watch⟩, ⟨mayGiveWaitRange.watch⟩, ⟨listsForbiddenTais.watch⟩, ⟨causeForIab.watch⟩, ⟨mbsrStaysAsUe.watch⟩, ⟨mbsrLeaves.watch⟩,
    ⟨mbsrReturns.watch⟩, ⟨mayGiveT3346.watch⟩, ⟨onlyGiveT3346.watch⟩, ⟨mayGiveRejected.watch⟩, ⟨mayGiveCagList.watch⟩, ⟨mayGiveExtendedRejected.watch⟩,
    ⟨onlyGiveExtendedRejected.watch⟩, ⟨mayAssignWaitRange.watch⟩, ⟨mayGiveExtendedCagList.watch⟩, ⟨onlyGiveExtendedCagList.watch⟩, ⟨mayGiveLowerBound.watch⟩, ⟨onlyGiveLowerBound.watch⟩,
    ⟨roamingTaisViaSatellite.watch⟩, ⟨regionalTaisViaSatellite.watch⟩, ⟨utilizationRestricts.watch⟩]
  scenario := networkInitiationScenario
  together := Or.inr (by decide +kernel)

/-- The network started: acceptance, five expiries of T3522, lower layers, collisions. The UE started where it is not authorized, or registers again. -/
def networkScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp ueAccept) [stops t3522, (enters deregistered).over .gpp]
    ++ ends)
  ++  story 2000 "NW2" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (expires t3522) [sends .gpp (networkRequest false [.gpp]), starts t3522] [aborts networkDeregistration]
    ++ on (expires t3522) [sends .gpp (networkRequest false [.gpp]), starts t3522] [aborts networkDeregistration]
    ++ on (expires t3522) [sends .gpp (networkRequest false [.gpp]), starts t3522] [aborts networkDeregistration]
    ++ on (expires t3522) [sends .gpp (networkRequest false [.gpp]), starts t3522] [aborts networkDeregistration]
    ++ on (expires t3522) [aborts networkDeregistration, (enters deregistered).over .gpp] [sends .gpp (networkRequest false [.gpp]), starts t3522]
    ++ ends)
  ++  story 3000 "NW3" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (lowerLayerFailure) [aborts networkDeregistration, (enters deregistered).over .gpp]
    ++ ends)
  ++  story 4000 "NW4" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [completes ueDeregistration, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability, completes networkDeregistration]
    ++ ends)
  ++  story 5000 "NW5" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp, .non]), starts t3522, (enters deregisteredInitiated).over .gpp, (enters deregisteredInitiated).over .non]
    ++ know [stillNeeded]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [sends .non (networkRequest false [.non]), completes ueDeregistration, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 6000 "NW6" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 7000 "NW7" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp (registrationRequest 1 gutiExample)) [aborts networkDeregistration, continues registrationAfterSessions]
    ++ ends)
  ++  story 8000 "NW8" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .non (registrationRequest 1 gutiExample)) [continues networkDeregistration, continues registrationProcedure]
    ++ ends)
  ++  story 9000 "NW9" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp (registrationRequest 2 gutiExample)) [continues networkDeregistration, ignores theMessage]
    ++ ends)
  ++  story 10000 "NW10" (know [isNetwork, registered .gpp]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp] (causeIe 11)), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .gpp (registrationRequest 2 gutiExample)) [aborts networkDeregistration, continues registrationProcedure]
    ++ ends)
  ++  story 11000 "NW11" (know [isNetwork, registered .gpp, registered .non, samePlmnOnBoth]
    ++ on (isToDeregister otherNetworkReason) [sends .gpp (networkRequest false [.gpp]), starts t3522, (enters deregisteredInitiated).over .gpp]
    ++ on (receives .non (otherMessage 0x4c)) [continues networkDeregistration, continues serviceProcedure]
    ++ ends)
  ++  story 12000 "NW12" (know [isNetwork, registered .gpp, snpnCell]
    ++ lack [hasSnpnSubscription, globallyUniqueSnpn]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, sends .gpp (networkRequest false [.gpp] (causeIe 74)), marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 13000 "NW13" (know [isNetwork, registered .gpp, snpnCell, globallyUniqueSnpn]
    ++ lack [hasSnpnSubscription]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, sends .gpp (networkRequest false [.gpp] (causeIe 75)), marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 14000 "NW14" (know [isNetwork, registered .gpp, cagCell, supportsCag]
    ++ lack [cellCagAuthorized]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, sends .gpp (networkRequest false [.gpp] (causeIe 76)), marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 15000 "NW15" (know [isNetwork, registered .gpp, onlyViaCag, supportsCag]
    ++ lack [cagCell]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, sends .gpp (networkRequest false [.gpp] (causeIe 76)), marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 16000 "NW16" (know [isNetwork, registered .gpp, onlyViaCag]
    ++ lack [cagCell, supportsCag]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [sends .gpp networkAccept, sends .gpp (networkRequest false [.gpp] (causeIe 7)), marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 17000 "NW17" (know [isNetwork, registered .gpp, cagCell]
    ++ lack [cellCagAuthorized]
    ++ on (receives .gpp (ueRequest true [.gpp] 0 gutiExample)) [completes ueDeregistration, marksInactive .gpp, (enters deregistered).over .gpp, deletes radioCapability]
    ++ ends)
  ++  story 18000 "NW18" (know [isNetwork, registered .gpp]
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) []
    ++ on (receives .gpp (registrationRequest 1 gutiExample)) [aborts ueDeregistration, continues registrationProcedure]
    ++ ends)

def networkSubject : Subject where
  title := "NAS: how a de-registration ends in the network"
  members := [⟨answersTemporarilyNotAuthorized.watch⟩, ⟨answersPermanentlyNotAuthorized.watch⟩, ⟨answersCagNotAuthorized.watch⟩, ⟨answersCagCellsOnly.watch⟩, ⟨answersWithoutCag.watch⟩, ⟨no76WithoutCag.watch⟩,
    ⟨doesNotAnswerSwitchOff.watch⟩, ⟨registrationOvertakesUe.watch⟩, ⟨stopsT3522.watch⟩, ⟨networkDeregisteredAtAccept.watch⟩, ⟨networkRepeats.watch⟩, ⟨networkDoesNotAbortYet.watch⟩,
    ⟨networkAbortsAtFifth.watch⟩, ⟨networkStopsRepeating.watch⟩, ⟨networkLosesLowerLayer.watch⟩, ⟨bothCompleted.watch⟩, ⟨ueOneCompleted.watch⟩, ⟨initiatesForTheRest.watch⟩,
    ⟨acceptsInCollision.watch⟩, ⟨registrationOvertakesNetwork.watch⟩, ⟨registrationElsewhere.watch⟩, ⟨ignoresMobility.watch⟩, ⟨yieldsToMobility.watch⟩, ⟨goesOnDespiteService.watch⟩,
    ⟨serviceElsewhere.watch⟩]
  scenario := networkScenario
  together := Or.inr (by decide +kernel)

/-- Each message, with and without optional IEs. -/
def messagesScenario : List Event :=
[holds 1 0 "UE" isUe, holds 2 0 "NW" isNetwork, passes 3 0 "UE" "NW" .gpp (ueRequest false [.gpp] 0 gutiExample (tlv 0x3c [8, 0, 1, 0])), passes 4 0 "NW" "UE" .gpp networkAccept,
    passes 5 0 "NW" "UE" .gpp (networkRequest false [.gpp] (causeIe 22 ++ tlv 0x5f [33])), passes 6 0 "UE" "NW" .gpp ueAccept]

def messagesSubject : Subject where
  title := "NAS: the four de-registration messages"
  members := [⟨ueRequestDirection.watch⟩, ⟨ueRequestMandatory.watch⟩, ⟨ueRequestOptional.watch⟩, ⟨networkAcceptDirection.watch⟩, ⟨networkAcceptContent.watch⟩, ⟨networkRequestDirection.watch⟩,
    ⟨networkRequestMandatory.watch⟩, ⟨networkRequestOptional.watch⟩, ⟨ueAcceptDirection.watch⟩, ⟨ueAcceptContent.watch⟩]
  scenario := messagesScenario
  together := Or.inr (by decide +kernel)

/-- Rejected S-NSSAIs, a new registration for one access and for both, forbidden TAIs from a satellite, a 5G-RG. -/
def ueCompletionScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x6d [0x10, 1, 0x11, 2, 0x12, 6, 0x13, 3]))) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (storesRejected forPlmn).of [1], (storesRejected forArea).of [2], (storesRejected forNssaa).of [6], (storesRejected forMaximum).of [3], (startsOwnValue t3526).of [3]]
    ++ on isOff [(attemptsToUse .gpp).of [1], (attemptsToUse .gpp).of [2], (attemptsToUse .gpp).of [6], (attemptsToUse .gpp).of [3]]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp]
    ++ [(.deed, (starts t3526).of [3])]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x68 [0x10, 33, 0x13, 3, 0x10, 0, 0x13, 4, 0x10, 0xe0, 0x13, 5]))) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (storesRejected forMaximum).of [3], (stops t3526).of [3], (startsAsReceived t3526).of [3], (storesRejected forMaximum).of [5]] [(storesRejected forMaximum).of [4], (starts t3526).of [4], (startsAsReceived t3526).of [4], (startsOwnValue t3526).of [4], (starts t3526).of [5], (startsAsReceived t3526).of [5], (startsOwnValue t3526).of [5]]
    ++ on ((expires t3526).of [3]) [(removesRejected forMaximum).of [3]]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, is5gRg]
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, deletes aun3Contexts, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns]
    ++ on (acceptNotTransmitted) [sends .gpp ueAccept, continues networkDeregistration]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, singleRegistration]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 1)))
    ++ lack ([sessionOn .non, maSession].map (·.of (session 1)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ [(.deed, starts t3346), (.deed, starts t3396), (.deed, starts t3584), (.deed, starts t3585), (.deed, starts backOff5gsm), (.deed, starts backOffEsm)]
    ++ on (receives .gpp (networkRequest true [.gpp] (causeIe 11))) [sends .gpp ueAccept, stops t3346, stops t3396, stops t3584, stops t3585, (enters deregistered).over .gpp, deletes rejectedNssai, ignores theCause, stops backOff5gsm, stops backOffEsm] [sends .gpp (registrationRequest 1 gutiExample)]
    ++ on (n1Released) [sends .gpp (registrationRequest 1 gutiExample)]
    ++ on (registrationSucceeds .gpp) [(reestablishes).of (session 1), (reestablishesUserPlane .gpp).of (session 3), (reestablishes).of (session 4)]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .non].map (·.of (session 2)))
    ++ lack ([sessionOn .gpp, maSession].map (·.of (session 2)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 3)))
    ++ lack ([pdnLeg].map (·.of (session 3)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 5)))
    ++ lack ([sessionOn .gpp, pdnLeg].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession, pdnLeg].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (receives .gpp (networkRequest true [.non])) [sends .gpp ueAccept, (enters deregistered).over .non, deletes rejectedNssai] [sends .gpp (registrationRequest 1 gutiExample)]
    ++ on (n1Released) [sends .non (registrationRequest 1 gutiExample)]
    ++ on (registrationSucceeds .non) [(reestablishes).of (session 2), (reestablishesUserPlane .non).of (session 3), (reestablishes).of (session 5), (reestablishesUserPlane .non).of (session 6)]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth]
    ++ know ([sessionOn .gpp, maSession].map (·.of (session 4)))
    ++ lack ([sessionOn .non].map (·.of (session 4)))
    ++ on (receives .gpp (networkRequest true [.gpp, .non])) [sends .gpp ueAccept, (enters deregistered).over .gpp, (enters deregistered).over .non, deletes rejectedNssai] [sends .gpp (registrationRequest 1 gutiExample)]
    ++ on (n1Released) [sends .gpp (registrationRequest 1 gutiExample), sends .non (registrationRequest 1 gutiExample)]
    ++ on (registrationSucceeds .gpp) [(reestablishes).of (session 4)]
    ++ on (registrationSucceeds .non) []
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, tsorTimersStopped]
    ++ on (receives .gpp (networkRequest true [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai] [sends .gpp (registrationRequest 1 gutiExample)]
    ++ on (n1Released) [performs higherPriorityPlmn]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, satelliteAccess, servingPlmn [0, 0xf1, 0x10]]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12 ++ tlv 0x1d [0x41, 0, 0xf1, 0x10, 0, 0, 1, 0, 0xf2, 0x20, 0, 0, 2] ++ tlv 0x1e [0x41, 0, 0xf1, 0x10, 0, 0, 1, 0, 0xf2, 0x20, 0, 0, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, (stores taiForRoaming).of [0, 0xf1, 0x10, 0, 0, 1], (stores taiForRegional).of [0, 0xf1, 0x10, 0, 0, 1], (ignores theTai).of [0, 0xf2, 0x20, 0, 0, 2]] [stores currentTaiRegional, (stores taiForRoaming).of [0, 0xf2, 0x20, 0, 0, 2], (stores taiForRegional).of [0, 0xf2, 0x20, 0, 0, 2]]
    ++ ends)
  ++  story 9000 "UE9" (know [isUe, registered .gpp, satelliteAccess, servingPlmn [0, 0xf1, 0x10]]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15 ++ tlv 0x1d [0x41, 0, 0xf1, 0x10, 0, 0, 1, 0, 0xf2, 0x20, 0, 0, 2] ++ tlv 0x63 [0, 8]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, performs cellSearch, stores utilizationWithPlmn] [stores currentTaiRoaming, (stores taiForRoaming).of [0, 0xf1, 0x10, 0, 0, 1], (stores taiForRoaming).of [0, 0xf2, 0x20, 0, 0, 2]]
    ++ ends)

def ueCompletionSubject : Subject where
  title := "NAS: the UE accepts a de-registration from the network"
  members := [⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩, ⟨sendsAcceptAgain.watch⟩, ⟨deletesRejectedNssai.watch⟩, ⟨forgetsAun3.watch⟩, ⟨ignoresCause.watch⟩,
    ⟨stopsBackOffTimers.watch⟩, ⟨stops5gsmBackOff.watch⟩, ⟨stopsEsmBackOff.watch⟩, ⟨waitsForRelease.watch⟩, ⟨seeksHigherPriority.watch⟩, ⟨reregisters.watch⟩,
    ⟨reestablishesSessions3gpp.watch⟩, ⟨reestablishesMa3gpp.watch⟩, ⟨restoresUserPlane3gpp.watch⟩, ⟨reestablishesSessionsNon3gpp.watch⟩, ⟨reestablishesMaNon3gpp.watch⟩, ⟨restoresUserPlaneNon3gpp.watch⟩,
    ⟨restoresUserPlaneBesidePdn.watch⟩, ⟨reestablishesMaOfBoth.watch⟩, ⟨storesRejectedForPlmn.watch⟩, ⟨storesRejectedForArea.watch⟩, ⟨storesRejectedForNssaa.watch⟩, ⟨storesRejectedForMaximum.watch⟩,
    ⟨zeroBackOffNotRejected.watch⟩, ⟨stopsT3526.watch⟩, ⟨startsT3526AsReceived.watch⟩, ⟨startsT3526WithOwnValue.watch⟩, ⟨noT3526Otherwise.watch⟩, ⟨removesAfterT3526.watch⟩,
    ⟨doesNotUseRejectedForPlmn.watch⟩, ⟨doesNotUseRejectedForArea.watch⟩, ⟨doesNotUseRejectedForNssaa.watch⟩, ⟨doesNotUseRejectedForMaximum.watch⟩, ⟨storesRoaming.watch⟩, ⟨ignoresOtherRoaming.watch⟩,
    ⟨storesRegional.watch⟩, ⟨ignoresOtherRegional.watch⟩, ⟨ignoresForeignTais.watch⟩, ⟨utilizationInstead.watch⟩]
  scenario := ueCompletionScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
