import FiveG.Nas.Initiation
import FiveG.Nas.Completion
import FiveG.Nas.Abnormal
import FiveG.Nas.NetworkInitiation
import FiveG.Nas.NetworkCompletion
import FiveG.Nas.Messages
import FiveG.Nas.UeCompletion
import FiveG.Nas.Illegal
import FiveG.Nas.PlaceNotAllowed
import FiveG.Nas.SnpnNotAllowed
import FiveG.Nas.ServiceNotAllowed
import FiveG.Nas.CagNotAllowed
import FiveG.Nas.OtherCauses

/-! The subjects of the de-registration procedure (24.501 5.5.2, 8.2.12 to 8.2.15): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- To write courses of events shortly: facts that hold, facts that do not, a cause with what the node does and does not do, the end. -/
def know (l : List Act) : List (Saying × Act) := l.map (.fact, ·)
def lack (l : List Act) : List (Saying × Act) := l.map (.noFact, ·)
def on (cause : Act) (done : List Act) (omitted : List Act := []) : List (Saying × Act) := (.cause, cause) :: done.map (.deed, ·) ++ omitted.map (.omission, ·)
def ends : List (Saying × Act) := [(.settled, { verb := "settles" })]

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
    ⟨failureElsewhereWaits.watch⟩, ⟨failureElsewhereLeavesLocally.watch⟩, ⟨failureElsewhereStopsT3521.watch⟩, ⟨restartsAfterFailure.watch⟩, ⟨suspendedMayLeaveLocally.watch⟩, ⟨suspendedWaits.watch⟩,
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

/-- In a PLMN, in an SNPN with and without equivalent SNPNs, during onboarding; then the UE is switched off and considers the USIM as valid again. -/
def illegalScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsOtherAccess]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, deletes equivalentPlmns, (enters noSupi).over .gpp, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsTaiList, asDetachRequest eKsi, invalidates usimForNonEps, performs otherAccessLikewise]
    ++ on isOff [revalidates usimFor5gs, revalidates usimForNonEps]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, snpnMode, snpnCell, akaInSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, deletes equivalentSnpns, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntry, revalidates usimForSnpn]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, deletes equivalentSnpns, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntryFor3gpp]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 3))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, singleRegistration, supportsOtherAccess]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, (enters noSupi).over .gpp, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, performs otherAccessLikewise]
    ++ on isOff [revalidates usimFor5gs]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, akaInSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntry, revalidates usimForSnpn]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, (enters noSupi).over .gpp]
    ++ on isOff [revalidates subscriberEntryFor3gpp]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)

def illegalSubject : Subject where
  title := "NAS: the network refuses the UE, #3, #6 and #7"
  members := [⟨usimInvalidFor5gs.watch⟩, ⟨usimInvalidForNonEps.watch⟩, ⟨usimInvalidForSnpn.watch⟩, ⟨entryInvalid.watch⟩, ⟨entryInvalidFor3gpp.watch⟩, ⟨illegalStatus.watch⟩,
    ⟨illegalUsim.watch⟩, ⟨illegalEntry.watch⟩, ⟨illegalEntryFor3gpp.watch⟩, ⟨illegalUsimInSnpn.watch⟩, ⟨illegalPlmns.watch⟩, ⟨illegalSnpns.watch⟩,
    ⟨illegalNoSupi.watch⟩, ⟨illegalEmm.watch⟩, ⟨illegalNonEps.watch⟩, ⟨illegalOnboarding.watch⟩, ⟨illegalOtherAccess.watch⟩, ⟨noServicesStatus.watch⟩,
    ⟨noServicesUsim.watch⟩, ⟨noServicesEntry.watch⟩, ⟨noServicesEntryFor3gpp.watch⟩, ⟨noServicesUsimInSnpn.watch⟩, ⟨noServicesNoSupi.watch⟩, ⟨noServicesEmm.watch⟩,
    ⟨noServicesOnboarding.watch⟩, ⟨noServicesOtherAccess.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := illegalScenario
  together := Or.inr (by decide +kernel)

/-- With and without a disaster return wait range, T3245, single-registration mode; for both accesses; in a PLMN and in an SNPN. -/
def noPlmnScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, singleRegistration, supportsOtherAccessToSamePlmn, usesT3245, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp, .non] (causeIe 11 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter, (enters plmnSearch).over .gpp, performs plmnSelection, (enters limitedService).over .non, performs networkSelection, stores plmnForbidden, starts t3245, performs t3245Handling, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, performs otherAccessLikewise, deletes waitRange, stores waitRange]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp]
    ++ lack [usesT3245, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 11 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden] [starts t3245, stores waitRange]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, (enters limitedService).over .gpp, stores currentTaiRegional, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12 ++ tlv 0x1e [0, 0, 0xf1, 0x10, 0, 0, 1]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp] [deletes guti5g, deletes ngKsi, stores currentTaiRegional]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 12))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, stores currentTaiRegionalSnpn, stores currentTaiRegionalGin] [stores currentTaiRegional]
    ++ ends)

def noPlmnSubject : Subject where
  title := "NAS: the network refuses the PLMN or the tracking area, #11 and #12"
  members := [⟨noPlmnStatus.watch⟩, ⟨noPlmnSearch.watch⟩, ⟨noPlmnSearchNon3gpp.watch⟩, ⟨noPlmnForbids.watch⟩, ⟨noPlmnT3245.watch⟩, ⟨noPlmnNoT3245.watch⟩,
    ⟨noPlmnEmm.watch⟩, ⟨noPlmnOtherAccess.watch⟩, ⟨noPlmnWaitRange.watch⟩, ⟨noPlmnNoWaitRange.watch⟩, ⟨noAreaStatus.watch⟩, ⟨noAreaForgetsArea.watch⟩,
    ⟨noAreaForgetsIds.watch⟩, ⟨noAreaKeepsIds.watch⟩, ⟨noAreaLimited.watch⟩, ⟨noAreaStoresTai.watch⟩, ⟨noAreaLeavesTai.watch⟩, ⟨noAreaStoresTaiOfSnpn.watch⟩,
    ⟨noAreaStoresTaiWithGins.watch⟩, ⟨noAreaEmm.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noPlmnScenario
  together := Or.inr (by decide +kernel)

/-- Tracking areas where roaming is not allowed, cells that are not suitable, places where the PLMN may not operate. -/
def noRoamingScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsMint]
    ++ lack [samePlmnOnBoth, forbiddenPlmn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 13 ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, stores currentTaiRoaming, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, deletes waitRange, stores waitRange]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, registered .non, samePlmnOnBoth, singleRegistration, forbiddenPlmn, supportsMint]
    ++ on (receives .gpp (networkRequest false [.gpp, .non] (causeIe 13 ++ tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1] ++ tlv 0x2c [1, 2]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, (enters limitedService).over .non, performs networkSelection, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns, deletes equivalentSnpns, stores currentTaiRoaming, stores waitRange]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 13))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentSnpns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, stores currentTaiRoamingSnpn, stores currentTaiRoamingGin] [stores currentTaiRoaming]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, (enters limitedService).over .gpp, performs cellSearch, stores currentTaiRoaming, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15 ++ tlv 0x63 [0, 8]))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, performs cellSearch, stores utilizationWithPlmn] [deletes guti5g, deletes ngKsi, stores currentTaiRoaming]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 15))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, (enters limitedService).over .gpp, performs cellSearch, stores currentTaiRoamingSnpn, stores currentTaiRoamingGin] [stores currentTaiRoaming]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, singleRegistration, satelliteAccess]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 78))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, deletes guti5g, deletes ngKsi, deletes equivalentPlmns, stores plmnAtLocation, starts locationTimer, (enters plmnSearch).over .gpp, performs plmnSelection, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, satelliteFeatures, samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 78))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, deletes lastTai, deletes taiList, stores lspPlmnAtLocation, starts locationTimer, (enters plmnSearch).over .gpp, performs plmnSelection] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns]
    ++ ends)

def noRoamingSubject : Subject where
  title := "NAS: the network refuses the place, #13, #15 and #78"
  members := [⟨noRoamingStatus.watch⟩, ⟨noRoamingForgetsArea.watch⟩, ⟨noRoamingForgetsIds.watch⟩, ⟨noRoamingKeepsIds.watch⟩, ⟨noRoamingForgetsPlmns.watch⟩, ⟨noRoamingForgetsSnpns.watch⟩,
    ⟨noRoamingKeepsPlmns.watch⟩, ⟨noRoamingSearch.watch⟩, ⟨noRoamingSearchNon3gpp.watch⟩, ⟨noRoamingStoresTai.watch⟩, ⟨noRoamingLeavesTai.watch⟩, ⟨noRoamingStoresTaiOfSnpn.watch⟩,
    ⟨noRoamingStoresTaiWithGins.watch⟩, ⟨noRoamingEmm.watch⟩, ⟨noRoamingWaitRange.watch⟩, ⟨noRoamingNoWaitRange.watch⟩, ⟨noCellStatus.watch⟩, ⟨noCellForgetsArea.watch⟩,
    ⟨noCellForgetsIds.watch⟩, ⟨noCellKeepsIds.watch⟩, ⟨noCellLimited.watch⟩, ⟨noCellStoresTai.watch⟩, ⟨noCellLeavesTai.watch⟩, ⟨noCellStoresTaiOfSnpn.watch⟩,
    ⟨noCellStoresTaiWithGins.watch⟩, ⟨noCellUtilization.watch⟩, ⟨noCellEmm.watch⟩, ⟨notHereStatus.watch⟩, ⟨notHereForgetsArea.watch⟩, ⟨notHereForgetsIds.watch⟩,
    ⟨notHereKeepsIds.watch⟩, ⟨notHereForgetsPlmns.watch⟩, ⟨notHereKeepsPlmns.watch⟩, ⟨notHereSatellite.watch⟩, ⟨notHereTerrestrial.watch⟩, ⟨notHereSearch.watch⟩,
    ⟨notHereEmm.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noRoamingScenario
  together := Or.inr (by decide +kernel)

/-- In a PLMN, and in SNPNs of each sort. -/
def noIabScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, iabNode, singleRegistration, usesT3245]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden, starts t3245, performs t3245Handling, asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, iabNode]
    ++ lack [usesT3245]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnSelection, stores plmnForbidden] [starts t3245]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarily]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, supportsCredentialsHolder]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyEntry, stores snpnTemporarilyGin]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyLocalized, stores snpnTemporarilyLocalizedGin]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, iabNode, snpnMode, snpnCell, registeringForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 36))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters plmnSearch).over .gpp, performs snpnSelection, stores snpnTemporarilyOnboarding]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 93))) [sends .gpp ueAccept, deletes rejectedNssai, (enters plmnSearch).over .gpp, performs plmnSelection]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 93))) [sends .gpp ueAccept, deletes rejectedNssai, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)

def noIabSubject : Subject where
  title := "NAS: the network refuses an IAB-node or ends onboarding, #36 and #93"
  members := [⟨noIabStatus.watch⟩, ⟨noIabSearch.watch⟩, ⟨noIabForbids.watch⟩, ⟨noIabT3245.watch⟩, ⟨noIabNoT3245.watch⟩, ⟨noIabEmm.watch⟩,
    ⟨noIabSearchSnpn.watch⟩, ⟨noIabListPlain.watch⟩, ⟨noIabList.watch⟩, ⟨noIabListLocalized.watch⟩, ⟨noIabListOnboarding.watch⟩, ⟨noIabListWithGins.watch⟩,
    ⟨noIabListLocalizedWithGins.watch⟩, ⟨onboardingEndsPlmn.watch⟩, ⟨onboardingEndsSnpn.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noIabScenario
  together := Or.inr (by decide +kernel)

/-- SNPNs with a credentials holder, for localized services, for onboarding. -/
def noSnpnScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsCredentialsHolder]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyEntry, stores snpnTemporarilyGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyLocalized, stores snpnTemporarilyLocalizedGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 74))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnTemporarilyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsCredentialsHolder, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanently, stores snpnPermanentlyGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, snpnMode, snpnCell, localizedSnpn, localizedServicesEnabled, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanentlyLocalized, stores snpnPermanentlyLocalizedGin, (enters plmnSearch).over .gpp, performs snpnSelection]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, snpnMode, snpnCell, registeredForOnboarding, globallyUniqueSnpn]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 75))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter, stores snpnPermanentlyOnboarding, (enters plmnSearch).over .gpp, performs snpnSelectionAny]
    ++ ends)

def noSnpnSubject : Subject where
  title := "NAS: the network refuses the SNPN, #74 and #75"
  members := [⟨snpnForNowStatus.watch⟩, ⟨snpnForNowList.watch⟩, ⟨snpnForNowListLocalized.watch⟩, ⟨snpnForNowListOnboarding.watch⟩, ⟨snpnForNowListWithGins.watch⟩, ⟨snpnForNowListLocalizedWithGins.watch⟩,
    ⟨snpnForNowSearch.watch⟩, ⟨snpnForNowSelection.watch⟩, ⟨snpnForNowSelectionAny.watch⟩, ⟨snpnForGoodStatus.watch⟩, ⟨snpnForGoodList.watch⟩, ⟨snpnForGoodListLocalized.watch⟩,
    ⟨snpnForGoodListOnboarding.watch⟩, ⟨snpnForGoodListWithGins.watch⟩, ⟨snpnForGoodListLocalizedWithGins.watch⟩, ⟨snpnForGoodSearch.watch⟩, ⟨snpnForGoodSelection.watch⟩, ⟨snpnForGoodSelectionAny.watch⟩,
    ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noSnpnScenario
  together := Or.inr (by decide +kernel)

/-- Congestion, N1 mode, non-3GPP access, a wireline access area, UAS services. -/
def noServiceScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration]
    ++ [(.deed, starts t3346)]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 22 ++ tlv 0x5f [33]))) [sends .gpp ueAccept, deletes rejectedNssai, stops t3346, setsUpdateStatus notUpdated, resets registrationCounter, (enters attemptingRegistration).over .gpp, startsAsReceived t3346, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 27))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, (enters limitedService).over .gpp, disablesN1 .gpp, disablesN1 .non, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .non, samePlmnOnBoth, singleRegistration]
    ++ lack [registered .gpp]
    ++ on (receives .non (networkRequest false [.non] (causeIe 72))) [sends .non ueAccept, (enters deregistered).over .non, deletes rejectedNssai, (setsUpdateStatus roamingNotAllowed).over .non, storesUpdateStatus.over .non, (deletes guti5g).over .non, (deletes lastTai).over .non, (deletes taiList).over .non, (deletes ngKsi).over .non, (resets registrationCounter).over .non, disablesN1 .non, (enters plmnSearch).over .gpp, performs plmnSelection] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .non, wirelineAccess]
    ++ on (receives .non (networkRequest false [.non] (causeIe 77))) [sends .non ueAccept, (enters deregistered).over .non, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, performs wirelineHandling] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, singleRegistration, supportsUas]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 79))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
    ++ on n1Released [sends .gpp (registrationRequest 1 gutiExample)] [includesUavId]
    ++ ends)

def noServiceSubject : Subject where
  title := "NAS: the network refuses a service, #22, #27, #72, #77 and #79"
  members := [⟨congestionStops.watch⟩, ⟨congestionStatus.watch⟩, ⟨congestionEps.watch⟩, ⟨noN1Status.watch⟩, ⟨noN1Disables.watch⟩, ⟨noN1Eps.watch⟩,
    ⟨noNon3gppStatus.watch⟩, ⟨noNon3gppDisables.watch⟩, ⟨noNon3gppSearch.watch⟩, ⟨noWirelineStatus.watch⟩, ⟨noUasStatus.watch⟩, ⟨noUasState.watch⟩,
    ⟨noUasEps.watch⟩, ⟨noUavIdAgain.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noServiceScenario
  together := Or.inr (by decide +kernel)

/-- A UE with other S-NSSAIs, one that waits for room, one whose S-NSSAIs are all rejected, one with default S-NSSAIs only, one refused in its registration area. -/
def noSlicesScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, hasAllowedNssai, hasConfiguredNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection, performs registrationWithOtherSlices, setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] [disablesN1ForPlmn]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, hasAllowedNssai, waitsForRoom]
    ++ lack [hasConfiguredNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, performs staysInCell, performs useAfterRoom] [disablesN1ForPlmn]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, hasConfiguredNssai, allRejectedForGood]
    ++ lack [hasAllowedNssai, someSliceNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, disablesN1ForPlmn]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, someDefaultNotRejected]
    ++ lack [hasAllowedNssai, hasConfiguredNssai]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters normalService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection, performs registrationWithDefaultSlices]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, allRejectedForGood]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, someRejectedInArea]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, (enters plmnSearch).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, performs plmnOrSnpnSelection, disablesN1ForPlmn]
    ++ ends)
  ++  story 6000 "UE6" (know [isUe, registered .gpp, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, allRejectedForGood]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (enters limitedService).over .gpp, performs cellSearchOutsideArea, stores areaTaisRoaming] [disablesN1ForPlmn]
    ++ ends)
  ++  story 7000 "UE7" (know [isUe, registered .gpp, snpnMode, snpnCell, supportsEquivalentSnpns, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter, (enters limitedService).over .gpp, performs cellSearchOutsideArea, stores areaTaisRoamingSnpn, stores areaTaisRoamingEntry]
    ++ ends)
  ++  story 8000 "UE8" (know [isUe, registered .gpp, someRejectedInArea]
    ++ lack [hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 62 ++ tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1]))) [sends .gpp ueAccept, (enters limitedService).over .gpp, deletes rejectedNssai, setsUpdateStatus notUpdated, resets registrationCounter] [stores areaTaisRoaming]
    ++ ends)

def noSlicesSubject : Subject where
  title := "NAS: the network has no slice for the UE, #62"
  members := [⟨noSlicesStatus.watch⟩, ⟨noSlicesState.watch⟩, ⟨noSlicesOtherSlices.watch⟩, ⟨noSlicesSelection.watch⟩, ⟨noSlicesDisablesN1.watch⟩, ⟨noSlicesKeepsN1.watch⟩,
    ⟨noSlicesDefaultSlices.watch⟩, ⟨noSlicesArea.watch⟩, ⟨noSlicesAreaTais.watch⟩, ⟨noSlicesAreaTaisLeft.watch⟩, ⟨noSlicesAreaTaisOfSnpn.watch⟩, ⟨noSlicesAreaTaisOfEntry.watch⟩,
    ⟨noSlicesDefaultSelection.watch⟩, ⟨noSlicesDefaultDisablesN1.watch⟩, ⟨noSlicesWaitsForRoom.watch⟩, ⟨noSlicesEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noSlicesScenario
  together := Or.inr (by decide +kernel)

/-- From a CAG cell and a non-CAG cell, with and without a new "CAG information list". -/
def noCagScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, cagCell, inHomePlmn, cellCagAuthorized]
    ++ lack [onlyViaCag]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x75 []))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag wholeList, (enters limitedService).over .gpp, performs cellSearchCag, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, cagListHasServingEntry]
    ++ lack [inHomePlmn, cagCell, someCagAuthorized]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x75 []))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag servingEntry, (enters plmnSearch).over .gpp, performs plmnSelectionCag] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp]
    ++ lack [inHomePlmn, cagListHasServingEntry, cagCell]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76 ++ tlvE 0x71 []))) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag servingEntryRemoved] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp, cagCell, cellCagAuthorized, onlyViaCag]
    ++ lack [someCagAuthorized]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag cellIdsDeleted, (enters plmnSearch).over .gpp, performs plmnSelectionCag]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .gpp, someCagAuthorized]
    ++ lack [hasCagEntry, hasCagList]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 76))) [sends .gpp ueAccept, deletes rejectedNssai, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter, updatesCag indicationStored, updatesCag entryAdded, updatesCag listCreated, (enters limitedService).over .gpp, performs cellSearchCag]
    ++ ends)

def noCagSubject : Subject where
  title := "NAS: the network refuses the CAG cell, #76"
  members := [⟨noCagStatus.watch⟩, ⟨noCagReplaces.watch⟩, ⟨noCagReplacesEntry.watch⟩, ⟨noCagRemovesEntry.watch⟩, ⟨noCagForgetsCell.watch⟩, ⟨noCagStoresIndication.watch⟩,
    ⟨noCagAddsEntry.watch⟩, ⟨noCagCreatesList.watch⟩, ⟨noCagOnlyReplaces.watch⟩, ⟨noCagCell.watch⟩, ⟨noCagCellPlmn.watch⟩, ⟨noCagNonCag.watch⟩,
    ⟨noCagNonCagPlmn.watch⟩, ⟨noCagEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := noCagScenario
  together := Or.inr (by decide +kernel)

/-- No cause, an unknown one, and #11 and #15 where they are abnormal. -/
def otherCausesScenario : List Event :=
  story 1000 "UE1" (know [isUe, registered .gpp, singleRegistration, supportsS1]
    ++ lack [samePlmnOnBoth]
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, (enters deregistered).over .gpp, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, deletes guti5g, deletes ngKsi, performs eutranSelection, performs plmnSelection, disablesN1 .gpp, setsEpsStatus epsNotUpdated, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 2000 "UE2" (know [isUe, registered .gpp, singleRegistration]
    ++ lack [samePlmnOnBoth, supportsS1]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 99))) [sends .gpp ueAccept, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, deletes guti5g, deletes ngKsi, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection, performs eutranSelection, performs plmnSelection, disablesN1 .gpp, setsEpsStatus epsNotUpdated, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++  story 3000 "UE3" (know [isUe, registered .gpp, samePlmnOnBoth, supportsS1, snpnMode, snpnCell]
    ++ lack [singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 11))) [sends .gpp ueAccept, (enters attemptingRegistration).over .gpp, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentSnpns] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter, deletes guti5g, deletes ngKsi]
    ++ ends)
  ++  story 4000 "UE4" (know [isUe, registered .gpp]
    ++ lack [supportsS1, singleRegistration]
    ++ on (receives .gpp (networkRequest false [.gpp])) [sends .gpp ueAccept, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns, (enters plmnSearch).over .gpp, performs plmnOrSnpnSelection] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)
  ++  story 5000 "UE5" (know [isUe, registered .non]
    ++ lack [singleRegistration]
    ++ on (receives .non (networkRequest false [.non] (causeIe 15))) [sends .non ueAccept, (enters attemptingRegistration).over .non, deletes rejectedNssai, deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502, deletes equivalentPlmns] [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
    ++ ends)

def otherCausesSubject : Subject where
  title := "NAS: the network gives no 5GMM cause, or an unexpected one"
  members := [⟨leavesEpsAlone.watch⟩, ⟨abnormalStatus.watch⟩, ⟨abnormalPlmns.watch⟩, ⟨abnormalSnpns.watch⟩, ⟨abnormalForgetsIds.watch⟩, ⟨abnormalKeepsIds.watch⟩,
    ⟨abnormalMaySearch.watch⟩, ⟨abnormalAttempts.watch⟩, ⟨abnormalAttemptsOrSearches.watch⟩, ⟨abnormalSingleState.watch⟩, ⟨abnormalSelectsEutran.watch⟩, ⟨abnormalSelectsPlmn.watch⟩,
    ⟨abnormalDisablesN1.watch⟩, ⟨abnormalEps.watch⟩, ⟨ueAccepts.watch⟩, ⟨ueDeregistered.watch⟩]
  scenario := otherCausesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
