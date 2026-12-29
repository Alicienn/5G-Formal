import FiveG.Nas.Reading

/-! When a UE de-registers, and what its DEREGISTRATION REQUEST says (24.501 5.5.2.1, 5.5.2.2.1, 8.2.12.2, 8.2.12.3). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Occasions -/

/-- If the UE is switched off, it invokes the de-registration procedure: it sends a DEREGISTRATION REQUEST. -/
abbrev deregistersAtSwitchOff : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = switchOff ∧ (x.is (registered .gpp) ∨ x.is (registered .non)) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true)], reason := switchOff, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registered .gpp, true)], reason := switchOff, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersAtSwitchOff.watch : Watch deregistersAtSwitchOff where read := ueSteps toDeregister

/-- As part of the eCall inactivity procedure, the UE invokes the de-registration procedure. -/
abbrev deregistersAtECallInactivity : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = eCallInactivity ∧ x.is (registered .gpp) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true)], reason := eCallInactivity, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registered .gpp, true)], reason := eCallInactivity, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersAtECallInactivity.watch : Watch deregistersAtECallInactivity where read := ueSteps toDeregister

/-- As part of USIM removal, the UE invokes the de-registration procedure. -/
abbrev deregistersAtUsimRemoval : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = usimRemoval ∧ (x.is (registered .gpp) ∨ x.is (registered .non)) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true)], reason := usimRemoval, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registered .gpp, true)], reason := usimRemoval, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersAtUsimRemoval.watch : Watch deregistersAtUsimRemoval where read := ueSteps toDeregister

/-- To de-register for 5GS services over an access where it is registered, for whatever other reason, the UE initiates the procedure by sending a DEREGISTRATION REQUEST. -/
abbrev deregistersWhenWanted : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason ∈ [disabling5gs, unavailability, otherReason] ∧ (x.is (registered .gpp) ∨ x.is (registered .non)) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true)], reason := otherReason, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registered .gpp, true)], reason := otherReason, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistersWhenWanted.watch : Watch deregistersWhenWanted where read := ueSteps toDeregister

/-- If the UE is registered for disaster roaming over 3GPP access and has successfully registered over non-3GPP access on another PLMN, it invokes the de-registration procedure. -/
abbrev leavesDisasterRoaming : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = registeredElsewhere ∧ x.is registeredForDisasterRoaming ∧ x.is (registered .gpp) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registeredForDisasterRoaming, true), (registered .gpp, true)], reason := registeredElsewhere, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registeredForDisasterRoaming, true), (registered .gpp, true)], reason := registeredElsewhere, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesDisasterRoaming.watch : Watch leavesDisasterRoaming where read := ueSteps toDeregister

/-- If the UE in 5GMM-CONNECTED mode determines to obtain service on a higher priority PLMN due to SOR then, under the conditions of 23.122 annex C, it performs the UE-initiated de-registration procedure. -/
abbrev leavesForSteering : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = steering ∧ x.is annexCConditions ∧ x.is (connected .gpp) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(annexCConditions, true), (connected .gpp, true)], reason := steering, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(annexCConditions, true), (connected .gpp, true)], reason := steering, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesForSteering.watch : Watch leavesForSteering where read := ueSteps toDeregister

/-- If the UE is registered for disaster roaming services and is told "Disaster roaming is disabled in the UE", it performs the UE-initiated de-registration procedure. -/
abbrev leavesWhenDisasterRoamingDisabled : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = disasterRoamingDisabled ∧ x.is registeredForDisasterRoaming ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registeredForDisasterRoaming, true)], reason := disasterRoamingDisabled, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registeredForDisasterRoaming, true)], reason := disasterRoamingDisabled, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesWhenDisasterRoamingDisabled.watch : Watch leavesWhenDisasterRoamingDisabled where read := ueSteps toDeregister

/-- The UE is allowed to initiate the de-registration procedure even if timer T3346 is running. -/
abbrev mayDeregisterDuringT3346 : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (runs t3346) ∧ (x.is (registered .gpp) ∨ x.is (registered .non)) ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(runs t3346, true), (registered .gpp, true)], reason := otherReason, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(runs t3346, true), (registered .gpp, true)], reason := otherReason, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDeregisterDuringT3346.watch : Watch mayDeregisterDuringT3346 where read := ueSteps toDeregister

/-- When upper layers indicate that emergency services are no longer required, the UE still registered for emergency services may perform the UE-initiated de-registration procedure, then a re-registration, if it is in or moves to a suitable cell. -/
abbrev mayRegainNormalServices : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.reason = emergencyOver ∧ x.is registeredForEmergency ∧ x.is inSuitableCell ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName, performs reregistration]
  demands x := x.done = true
  respected := { facts := [(registeredForEmergency, true), (inSuitableCell, true)], reason := emergencyOver, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registeredForEmergency, true), (inSuitableCell, true)], reason := emergencyOver, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRegainNormalServices.watch : Watch mayRegainNormalServices where read := ueSteps toDeregister

/-- A UE registered for onboarding services in SNPN should de-register after completing the configuration of one or more entries of the "list of subscriber data". -/
abbrev leavesOnboarding : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.reason = subscriberDataConfigured ∧ x.is registeredForOnboarding ∧ ¬ x.is underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true)], reason := subscriberDataConfigured, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(registeredForOnboarding, true)], reason := subscriberDataConfigured, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOnboarding.watch : Watch leavesOnboarding where read := ueSteps toDeregister

/-- If the de-registration is not due to switch off and upper layers request an emergency PDU session before it is completed, the UE aborts it, performs a local de-registration and initiates a registration procedure. -/
abbrev emergencySessionFirst : Rule (Step emergencySessionAsked) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.concerns [aborts ueDeregistration, performs localDeregistration, comesToSend registrationRequestName]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencySessionFirst.watch : Watch emergencySessionFirst where read := ueSteps emergencySessionAsked

/-! ## With the DEREGISTRATION REQUEST of the UE -/

/-- If the request is not due to switch off and the UE is in 5GMM-REGISTERED or 5GMM-REGISTERED-INITIATED, T3521 is started after the request is sent. -/
abbrev startsT3521 : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asksSwitchOff ∧ (∃ a ∈ Access.all, x.is (requestFor a) ∧ (x.is (registered a) ∨ x.is (registering a))) ∧ x.concerns [starts t3521]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (requestFor .gpp, true), (registered .gpp, true)], deed := starts t3521, done := true }
  broken := { facts := [(asksSwitchOff, false), (requestFor .gpp, true), (registered .gpp, true)], deed := starts t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3521.watch : Watch startsT3521 where read := ueSteps (sendsKind ueRequestName)

/-- T3521 is started if the request is not due to switch off: for switch off it is not started. -/
abbrev noT3521AtSwitchOff : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksSwitchOff ∧ x.concerns [starts t3521]
  demands x := x.done = false
  respected := { facts := [(asksSwitchOff, true)], deed := starts t3521, done := false }
  broken := { facts := [(asksSwitchOff, true)], deed := starts t3521, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3521AtSwitchOff.watch : Watch noT3521AtSwitchOff where read := ueSteps (sendsKind ueRequestName)

/-- With the request, the UE enters the state 5GMM-DEREGISTERED-INITIATED. -/
abbrev entersDeregisteredInitiated : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters deregisteredInitiated]
  demands x := x.done = true
  respected := { facts := [], deed := enters deregisteredInitiated, done := true }
  broken := { facts := [], deed := enters deregisteredInitiated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entersDeregisteredInitiated.watch : Watch entersDeregisteredInitiated where read := ueSteps (sendsKind ueRequestName)

/-- For the unavailability of a UE that cannot store its contexts, with the support of the network and not due to discontinuous coverage, the UE sends a normal de-registration, starts T3521 and enters 5GMM-DEREGISTERED-INITIATED. -/
abbrev unavailabilityStartsT3521 : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = unavailability ∧ x.isNot asksSwitchOff ∧ x.is unavailabilitySupported ∧ x.isNot canStoreContexts ∧ x.isNot discontinuousCoverage ∧ x.concerns [starts t3521, enters deregisteredInitiated]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, deed := starts t3521, done := true }
  broken := { facts := [(asksSwitchOff, false), (unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, deed := starts t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityStartsT3521.watch : Watch unavailabilityStartsT3521 where read := ueSteps (sendsKind ueRequestName)

/-- Without a valid 5G-GUTI, if T3519 is not running and the de-registration is not due to USIM removal, the UE generates a fresh SUCI, sends it in the request, starts T3519 and stores the SUCI. -/
abbrev generatesFreshSuci : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasValidGuti ∧ x.is hasValidSuci ∧ x.isNot (runs t3519) ∧ x.notDueTo [usimRemoval] ∧ x.concerns [performs freshSuci, starts t3519, stores suciSent]
  demands x := x.done = true
  respected := { facts := [(hasValidGuti, false), (hasValidSuci, true), (runs t3519, false)], reason := otherReason, deed := performs freshSuci, done := true }
  broken := { facts := [(hasValidGuti, false), (hasValidSuci, true), (runs t3519, false)], reason := otherReason, deed := performs freshSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generatesFreshSuci.watch : Watch generatesFreshSuci where read := ueSteps (sendsKind ueRequestName)

/-- A fresh SUCI is generated only without a valid 5G-GUTI, if T3519 is not running and the de-registration is not due to USIM removal. -/
abbrev noFreshSuciOtherwise : Rule (Step (sendsKind ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is hasValidGuti ∨ x.is (runs t3519) ∨ x.reason = usimRemoval) ∧ x.concerns [performs freshSuci]
  demands x := x.done = false
  respected := { facts := [(hasValidGuti, true)], deed := performs freshSuci, done := false }
  broken := { facts := [(hasValidGuti, true)], deed := performs freshSuci, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFreshSuciOtherwise.watch : Watch noFreshSuciOtherwise where read := ueSteps (sendsKind ueRequestName)

/-! ## What the DEREGISTRATION REQUEST of the UE says -/

/-- The UE de-registers for 5GS services over an access when it is registered over this access, or registering there. -/
abbrev leavesWhereRegistered : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ∀ a ∈ x.accesses, x.is (registered a) ∨ x.isNot (registered a) ∧ (x.is (registering a) ∨ x.isNot (registering a))
  demands x := ∀ a ∈ x.accesses, x.is (registered a) ∨ x.is (registering a)
  respected := { facts := [(registered .gpp, true)] }
  broken := { facts := [(registered .gpp, false), (registering .gpp, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesWhereRegistered.watch : Watch leavesWhereRegistered where read := requestsOfUe

/-- The UE de-registers for both 3GPP access and non-3GPP access when it is registered in the same PLMN over both. -/
abbrev leavesBothInSamePlmn : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∨ x.isNot samePlmnOnBoth
  demands x := x.accesses = [.gpp, .non] → x.is samePlmnOnBoth
  respected := { facts := [(samePlmnOnBoth, true)], accesses := [.gpp, .non] }
  broken := { facts := [(samePlmnOnBoth, false)], accesses := [.gpp, .non] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesBothInSamePlmn.watch : Watch leavesBothInSamePlmn where read := requestsOfUe

/-- The access type of the request is the appropriate one: it indicates each access for which the UE is to de-register, and no other. -/
abbrev indicatesWantedAccess : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ∀ a ∈ Access.all, x.is (wanted a) ∨ x.isNot (wanted a)
  demands x := ∀ a ∈ Access.all, a ∈ x.accesses ↔ x.is (wanted a)
  respected := { facts := [(wanted .gpp, true), (wanted .non, false)] }
  broken := { facts := [(wanted .gpp, true), (wanted .non, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesWantedAccess.watch : Watch indicatesWantedAccess where read := requestsOfUe

/-- The access type of the request indicates 3GPP access, non-3GPP access or both. -/
abbrev indicatesSomeAccess : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := True
  demands x := x.accesses ≠ []
  respected := { facts := [] }
  broken := { facts := [], accesses := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSomeAccess.watch : Watch indicatesSomeAccess where read := requestsOfUe

/-- A UE registered for disaster roaming over 3GPP access that has successfully registered over non-3GPP access on another PLMN de-registers for 3GPP access. -/
abbrev disasterRoamingLeftOver3gpp : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = registeredElsewhere ∧ x.is registeredForDisasterRoaming
  demands x := x.accesses = [.gpp]
  respected := { facts := [(registeredForDisasterRoaming, true)], reason := registeredElsewhere }
  broken := { facts := [(registeredForDisasterRoaming, true)], reason := registeredElsewhere, accesses := [.non] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRoamingLeftOver3gpp.watch : Watch disasterRoamingLeftOver3gpp where read := requestsOfUe

/-- The de-registration for an event that makes the UE unavailable is for 3GPP access, and is used when the UE is not able to store its 5GMM and 5GSM contexts. -/
abbrev unavailabilityOver3gpp : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = unavailability ∧ (x.is canStoreContexts ∨ x.isNot canStoreContexts)
  demands x := .gpp ∈ x.accesses ∧ x.isNot canStoreContexts
  respected := { facts := [(canStoreContexts, false)], reason := unavailability }
  broken := { facts := [(canStoreContexts, true)], reason := unavailability }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityOver3gpp.watch : Watch unavailabilityOver3gpp where read := requestsOfUe

/-- A request due to the UE being switched off, or to USIM removal, indicates "switch off" in the De-registration type. -/
abbrev indicatesSwitchOff : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason ∈ [switchOff, usimRemoval]
  demands x := x.switchOff = true
  respected := { facts := [], reason := usimRemoval, switchOff := true }
  broken := { facts := [], reason := usimRemoval }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSwitchOff.watch : Watch indicatesSwitchOff where read := requestsOfUe

/-- A request that is due neither to switch off nor to USIM removal does not indicate "switch off". -/
abbrev noSwitchOffOtherwise : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.notDueTo [switchOff, usimRemoval]
  demands x := x.switchOff = false
  respected := { facts := [], reason := otherReason }
  broken := { facts := [], reason := otherReason, switchOff := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSwitchOffOtherwise.watch : Watch noSwitchOffOtherwise where read := requestsOfUe

/-- A UE with a valid 5G-GUTI populates the 5GS mobile identity with it. -/
abbrev identifiesByGuti : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is hasValidGuti
  demands x := x.identityKind = .guti ∧ (x.guti = none ∨ x.guti = some x.identity)
  respected := { facts := [(hasValidGuti, true)], identity := gutiExample, guti := some gutiExample }
  broken := { facts := [(hasValidGuti, true)], identity := suciExample, guti := some gutiExample }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesByGuti.watch : Watch identifiesByGuti where read := requestsOfUe

/-- A UE without a valid 5G-GUTI, but with a valid SUCI, populates the 5GS mobile identity with its SUCI. -/
abbrev identifiesBySuci : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasValidGuti ∧ x.is hasValidSuci
  demands x := x.identityKind = .suci
  respected := { facts := [(hasValidGuti, false), (hasValidSuci, true)], identity := suciExample }
  broken := { facts := [(hasValidGuti, false), (hasValidSuci, true)], identity := imeiExample }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesBySuci.watch : Watch identifiesBySuci where read := requestsOfUe

/-- Without a valid 5G-GUTI, if T3519 is running, the UE sends the request with the stored SUCI. -/
abbrev identifiesByStoredSuci : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasValidGuti ∧ ¬ x.isNot hasValidSuci ∧ x.is (runs t3519) ∧ x.suci ≠ none
  demands x := x.suci = some x.identity
  respected := { facts := [(hasValidGuti, false), (runs t3519, true)], identity := suciExample, suci := some suciExample }
  broken := { facts := [(hasValidGuti, false), (runs t3519, true)], identity := imeiExample, suci := some suciExample }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesByStoredSuci.watch : Watch identifiesByStoredSuci where read := requestsOfUe

/-- A UE with neither a valid 5G-GUTI nor a valid SUCI populates the 5GS mobile identity with its PEI: IMEI, IMEISV, MAC address or EUI-64. -/
abbrev identifiesByPei : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasValidGuti ∧ x.isNot hasValidSuci
  demands x := x.identityKind ∈ [.imei, .imeisv, .mac, .eui64]
  respected := { facts := [(hasValidGuti, false), (hasValidSuci, false)], identity := imeiExample }
  broken := { facts := [(hasValidGuti, false), (hasValidSuci, false)], identity := suciExample }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesByPei.watch : Watch identifiesByPei where read := requestsOfUe

/-- If the network indicated support for the unavailability period, an event makes the UE unavailable, this is not due to NR satellite access discontinuous coverage and the UE cannot store its contexts, the UE includes the unavailability period duration in the Unavailability information IE (0x3C), with the type "unavailability due to UE reasons" (0), and sets "Normal de-registration". -/
abbrev tellsUnavailability : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = unavailability ∧ x.is unavailabilitySupported ∧ x.isNot canStoreContexts ∧ x.isNot discontinuousCoverage
  demands x := x.switchOff = false ∧ ∃ v ∈ x.ies.lookup 0x3c, octetAt v 0 % 8 = 0 ∧ octetAt v 0 / 8 % 2 = 1 ∧ 4 ≤ v.length
  respected := { facts := [(unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [8, 0, 1, 0])] }
  broken := { facts := [(unavailabilitySupported, true), (canStoreContexts, false), (discontinuousCoverage, false)], reason := unavailability }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsUnavailability.watch : Watch tellsUnavailability where read := requestsOfUe

/-- The UE may include the Unavailability information IE when an event makes it unavailable for a certain period and this is not due to NR satellite access discontinuous coverage. -/
abbrev mayTellUnavailability : Rule SentByUe where
  sources := [⟨"24.501", "8.2.12.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.reason = unavailability ∧ x.isNot discontinuousCoverage
  demands x := x.has 0x3c
  respected := { facts := [(discontinuousCoverage, false)], reason := unavailability, ies := [(0x3c, [0])] }
  broken := { facts := [(discontinuousCoverage, false)], reason := unavailability }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellUnavailability.watch : Watch mayTellUnavailability where read := requestsOfUe

/-- The Unavailability information IE is included for no other event, nor when the unavailability is due to NR satellite access discontinuous coverage. -/
abbrev unavailabilityOnlyThen : Rule SentByUe where
  sources := [⟨"24.501", "8.2.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason ≠ ""
  demands x := x.has 0x3c → x.reason = unavailability ∧ ¬ x.is discontinuousCoverage
  respected := { facts := [], reason := unavailability, ies := [(0x3c, [0])] }
  broken := { facts := [], reason := otherReason, ies := [(0x3c, [0])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailabilityOnlyThen.watch : Watch unavailabilityOnlyThen where read := requestsOfUe

/-- A UE that sends the request from 5GMM-IDLE mode, as an initial NAS message, and needs to send non-cleartext IEs includes the NAS message container IE, as 4.4.6 says. -/
abbrev includesContainer : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩, ⟨"24.501", "8.2.12.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (connected x.way) ∧ x.is needsNonCleartext
  demands x := x.container = true
  respected := { facts := [(connected .gpp, false), (needsNonCleartext, true)], container := true }
  broken := { facts := [(connected .gpp, false), (needsNonCleartext, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesContainer.watch : Watch includesContainer where read := requestsOfUe

/-- The NAS message container IE is included only in an initial NAS message, when the UE needs to send non-cleartext IEs. -/
abbrev containerOnlyThen : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩, ⟨"24.501", "8.2.12.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.container = true ∧ (x.is (connected x.way) ∨ x.isNot (connected x.way)) ∧ (x.is needsNonCleartext ∨ x.isNot needsNonCleartext)
  demands x := x.isNot (connected x.way) ∧ x.is needsNonCleartext
  respected := { facts := [(connected .gpp, false), (needsNonCleartext, true)], container := true }
  broken := { facts := [(connected .gpp, true), (needsNonCleartext, true)], container := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerOnlyThen.watch : Watch containerOnlyThen where read := requestsOfUe

/-- The 5G-RG does not initiate the de-registration procedure for itself until it has successfully de-registered all the AUN3 devices connected to it. -/
abbrev aun3First : Rule SentByUe where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE", "5G-RG"]
  applies x := x.is is5gRg ∧ (x.is hasRegisteredAun3 ∨ x.isNot hasRegisteredAun3)
  demands x := x.isNot hasRegisteredAun3
  respected := { facts := [(is5gRg, true), (hasRegisteredAun3, false)] }
  broken := { facts := [(is5gRg, true), (hasRegisteredAun3, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aun3First.watch : Watch aun3First where read := requestsOfUe

/-! ## Switching off -/

/-- A UE that is to be switched off tries for a period of 5 seconds to send the DEREGISTRATION REQUEST: it is not off before, unless it has sent it. -/
abbrev triesFiveSeconds : Rule SwitchedOff where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := True
  demands x := x.sent = true ∨ 5000000 ≤ x.tried
  respected := ⟨false, 5000000⟩
  broken := ⟨false, 1000000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triesFiveSeconds.watch : Watch triesFiveSeconds where read := switchedOffUes

/-- During these 5 seconds, the UE may be switched off as soon as the DEREGISTRATION REQUEST has been sent. -/
abbrev mayTurnOffOnceSent : Rule SwitchedOff where
  sources := [⟨"24.501", "5.5.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.sent = true
  demands x := x.tried < 5000000
  respected := ⟨true, 100⟩
  broken := ⟨true, 6000000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTurnOffOnceSent.watch : Watch mayTurnOffOnceSent where read := switchedOffUes

end FiveG.Nas
