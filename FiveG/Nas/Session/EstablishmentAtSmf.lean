import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the SMF does with a PDU SESSION ESTABLISHMENT REQUEST before it accepts or rejects it: default DNN, DN authentication and UUAA-SM, SSC mode 3 relocation, onboarding, steering functionalities of an MA PDU session (24.501 6.4.1.2). -/
namespace FiveG.Nas

def usesDefaultDnnCases : List StepCase :=
  [([], [dnnProvided], [usesDefaultDnnDeed])]

/-- Without a requested DNN, the SMF uses the default DNN. -/
abbrev usesDefaultDnn : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase usesDefaultDnnCases
  demands x := x.done = true
  respected := { facts := [(dnnProvided, false)], deed := usesDefaultDnnDeed, done := true }
  broken := { facts := [(dnnProvided, false)], deed := usesDefaultDnnDeed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesDefaultDnn.watch : Watch usesDefaultDnn where read := fun es => onlyAbout (usesDefaultDnnCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def checksAuthContainersCases : List StepCase :=
  [([dnAuthByPolicy], [emergencySession, estRequestTypeIs existingSession], [checksDnContainers])]

/-- For a non-emergency PDU session whose request type is not existing PDU session, when its local policy requires the PDU session authentication and authorization by the external DN, the SMF checks whether the request has the SM PDU DN request container IE or the Service-level-AA container IE. -/
abbrev checksAuthContainers : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase checksAuthContainersCases
  demands x := x.done = true
  respected := { facts := [(dnAuthByPolicy, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := checksDnContainers, done := true }
  broken := { facts := [(dnAuthByPolicy, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := checksDnContainers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksAuthContainers.watch : Watch checksAuthContainers where read := fun es => onlyAbout (checksAuthContainersCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def startsEapAuthenticationCases : List StepCase :=
  [([dnAuthBySubscription, dnContainerIncluded, dnContainerCompliant], [emergencySession, estRequestTypeIs existingSession], [proceedsEap, holdsUntilEap]),
   ([dnAuthBySubscription], [emergencySession, estRequestTypeIs existingSession, dnContainerIncluded], [proceedsEap, holdsUntilEap]),
   ([dnAuthBySubscription, dnContainerIncluded], [emergencySession, estRequestTypeIs existingSession, dnContainerCompliant], [treatsAsAbnormal])]

/-- For such a PDU session, when local policy and subscription require this authentication: with an SM PDU DN request container compliant with them, or without the container, the SMF proceeds with the EAP authentication of 33.501 and neither accepts nor rejects the request until it finalizes; with a container that is not compliant, it handles an abnormal case of 6.4.1.7. -/
abbrev startsEapAuthentication : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase startsEapAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(dnAuthBySubscription, true), (dnContainerIncluded, true), (dnContainerCompliant, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := proceedsEap, done := true }
  broken := { facts := [(dnAuthBySubscription, true), (dnContainerIncluded, true), (dnContainerCompliant, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := proceedsEap, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsEapAuthentication.watch : Watch startsEapAuthentication where read := fun es => onlyAbout (startsEapAuthenticationCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def relocationAcceptedByUeCases : List StepCase :=
  [([oldIdGiven, oldSessionExists], [], [takesRelocationAccepted])]

/-- Given an old PDU session ID for which a PDU session exists, the SMF takes the relocation of the SSC mode 3 PDU session anchor with multiple PDU sessions of 23.502 as accepted by the UE. -/
abbrev relocationAcceptedByUe : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase relocationAcceptedByUeCases
  demands x := x.done = true
  respected := { facts := [(oldIdGiven, true), (oldSessionExists, true)], deed := takesRelocationAccepted, done := true }
  broken := { facts := [(oldIdGiven, true), (oldSessionExists, true)], deed := takesRelocationAccepted, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocationAcceptedByUe.watch : Watch relocationAcceptedByUe where read := fun es => onlyAbout (relocationAcceptedByUeCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def onboardingFromIndicationCases : List StepCase :=
  [([onboardingIndicated], [], [takesForOnboarding])]

/-- Given the onboarding indication by the AMF, the SMF takes the PDU session as established for onboarding services in SNPN. -/
abbrev onboardingFromIndication : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase onboardingFromIndicationCases
  demands x := x.done = true
  respected := { facts := [(onboardingIndicated, true)], deed := takesForOnboarding, done := true }
  broken := { facts := [(onboardingIndicated, true)], deed := takesForOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingFromIndication.watch : Watch onboardingFromIndication where read := fun es => onlyAbout (onboardingFromIndicationCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def portManagementAs23502Cases : List StepCase :=
  [([tpmicSet, portContainerIncluded, sessionType "Ethernet", macAddressIncluded], [], [operatesAs23502Ports]),
   ([tpmicSet, portContainerIncluded], [sessionType "Ethernet"], [operatesAs23502Ports])]

/-- When the UE set the TPMIC bit and included the Port management information container IE, and for an Ethernet PDU session the DS-TT Ethernet port MAC address IE, the SMF operates as 23.502 4.3.2.2.1 says. -/
abbrev portManagementAs23502 : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase portManagementAs23502Cases
  demands x := x.done = true
  respected := { facts := [(tpmicSet, true), (portContainerIncluded, true), (sessionType "Ethernet", true), (macAddressIncluded, true)], deed := operatesAs23502Ports, done := true }
  broken := { facts := [(tpmicSet, true), (portContainerIncluded, true), (sessionType "Ethernet", true), (macAddressIncluded, true)], deed := operatesAs23502Ports, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def portManagementAs23502.watch : Watch portManagementAs23502 where read := fun es => onlyAbout (portManagementAs23502Cases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def startsUuaaSmCases : List StepCase :=
  [([slaContainerIncluded, slaByPolicy, uasSubscriptionValid, containerHasUavId], [emergencySession, estRequestTypeIs existingSession], [proceedsUuaa, holdsUntilUuaa])]

/-- For a non-emergency PDU session whose request type is not existing PDU session, with the Service-level-AA container IE, when local policy requires service-level authentication and authorization by the external DN, a valid subscription exists for the DNN, or the DNN and S-NSSAI, and the container has the CAA-level UAV ID, the SMF proceeds with UUAA-SM of 23.256 and neither accepts nor rejects the request until it completes. -/
abbrev startsUuaaSm : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase startsUuaaSmCases
  demands x := x.done = true
  respected := { facts := [(slaContainerIncluded, true), (slaByPolicy, true), (uasSubscriptionValid, true), (containerHasUavId, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := proceedsUuaa, done := true }
  broken := { facts := [(slaContainerIncluded, true), (slaByPolicy, true), (uasSubscriptionValid, true), (containerHasUavId, true), (emergencySession, false), (estRequestTypeIs existingSession, false)], deed := proceedsUuaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsUuaaSm.watch : Watch startsUuaaSm where read := fun es => onlyAbout (startsUuaaSmCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def ensuresSteeringCases : List StepCase :=
  [([maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlAnyNoRtt], [], [ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with active-standby, load balancing or priority based steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby"]),
   ([maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlAnyRtt], [], [ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with any steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby"]),
   ([maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlActiveStandby], [], [ensuresNewSessionCapability "DL and UL: the functionalities indicated and ATSSS-LL with active-standby"]),
   ([maRequested, ueSteering llAnyMode, dnnSteering llAnyMode], [], [ensuresNewSessionCapability "DL and UL: ATSSS-LL with any steering mode allowed for ATSSS-LL"]),
   ([maRequested, ueSteering othersWithLlAnyMode, dnnSteering notIndicatedButLlAny], [], [ensuresNewSessionCapability "DL and UL: ATSSS-LL with any steering mode allowed for ATSSS-LL"]),
   ([maRequested, ueSteering othersWithLlAtLeastActiveStandby, dnnSteering notIndicatedButLlActiveStandby], [], [ensuresNewSessionCapability "DL and UL: ATSSS-LL with active-standby"]),
   ([maRequested, ueSteering onlyMpquicIp, dnnSteering mpquicIpAny], [], [ensuresNewSessionCapability "DL and UL: MPQUIC-IP with any steering mode"])]

/-- For an MA PDU session, the SMF reads the steering functionalities the UE supports in the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits if one is set, otherwise in the ATSSS-ST bits, and gives the PDU session the capabilities that the cases a), b), h), i) and j) pair with what the DNN configuration allows; MPQUIC-E is left out in the case of 23.502 4.22.2.2. -/
abbrev ensuresSteering : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ensuresSteeringCases
  demands x := x.done = true
  respected := { facts := [(maRequested, true), (ueSteering othersWithLlActiveStandby, true), (dnnSteering indicatedAndLlAnyNoRtt, true)], deed := ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with active-standby, load balancing or priority based steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby", done := true }
  broken := { facts := [(maRequested, true), (ueSteering othersWithLlActiveStandby, true), (dnnSteering indicatedAndLlAnyNoRtt, true)], deed := ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with active-standby, load balancing or priority based steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ensuresSteering.watch : Watch ensuresSteering where read := fun es => onlyAbout (ensuresSteeringCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

end FiveG.Nas
