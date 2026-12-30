import FiveG.Nas.Session.EstablishmentAtSmf
import FiveG.Nas.Story

/-! The subjects of EstablishmentAtSmf.lean: 5GSM: what the SMF does with a PDU SESSION ESTABLISHMENT REQUEST before answering (24.501 6.4.1.2). -/
namespace FiveG.Nas

def establishmentAtSmf1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isNetwork] ++ lack [dnnProvided] ++ on getsEstablishmentRequest [usesDefaultDnnDeed] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isNetwork, dnAuthByPolicy] ++ lack [emergencySession, estRequestTypeIs existingSession] ++ on getsEstablishmentRequest [checksDnContainers] ++ ends)
  ++ story 1200 "Est1r2x0" (know [isNetwork, dnAuthBySubscription, dnContainerIncluded, dnContainerCompliant] ++ lack [emergencySession, estRequestTypeIs existingSession] ++ on getsEstablishmentRequest [proceedsEap, holdsUntilEap] ++ ends)
  ++ story 1300 "Est1r2x1" (know [isNetwork, dnAuthBySubscription] ++ lack [emergencySession, estRequestTypeIs existingSession, dnContainerIncluded] ++ on getsEstablishmentRequest [proceedsEap, holdsUntilEap] ++ ends)
  ++ story 1400 "Est1r2x2" (know [isNetwork, dnAuthBySubscription, dnContainerIncluded] ++ lack [emergencySession, estRequestTypeIs existingSession, dnContainerCompliant] ++ on getsEstablishmentRequest [treatsAsAbnormal] ++ ends)
  ++ story 1500 "Est1r3x0" (know [isNetwork, oldIdGiven, oldSessionExists] ++ lack [] ++ on getsEstablishmentRequest [takesRelocationAccepted] ++ ends)
  ++ story 1600 "Est1r4x0" (know [isNetwork, onboardingIndicated] ++ lack [] ++ on getsEstablishmentRequest [takesForOnboarding] ++ ends)
  ++ story 1700 "Est1r5x0" (know [isNetwork, tpmicSet, portContainerIncluded, sessionType "Ethernet", macAddressIncluded] ++ lack [] ++ on getsEstablishmentRequest [operatesAs23502Ports] ++ ends)
  ++ story 1800 "Est1r5x1" (know [isNetwork, tpmicSet, portContainerIncluded] ++ lack [sessionType "Ethernet"] ++ on getsEstablishmentRequest [operatesAs23502Ports] ++ ends)
  ++ story 1900 "Est1r6x0" (know [isNetwork, slaContainerIncluded, slaByPolicy, uasSubscriptionValid, containerHasUavId] ++ lack [emergencySession, estRequestTypeIs existingSession] ++ on getsEstablishmentRequest [proceedsUuaa, holdsUntilUuaa] ++ ends)
  ++ story 2000 "Est1r7x0" (know [isNetwork, maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlAnyNoRtt] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with active-standby, load balancing or priority based steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby"] ++ ends)
  ++ story 2100 "Est1r7x1" (know [isNetwork, maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlAnyRtt] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL: the functionalities indicated and ATSSS-LL with any steering mode; UL: the functionalities indicated and ATSSS-LL with active-standby"] ++ ends)
  ++ story 2200 "Est1r7x2" (know [isNetwork, maRequested, ueSteering othersWithLlActiveStandby, dnnSteering indicatedAndLlActiveStandby] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL and UL: the functionalities indicated and ATSSS-LL with active-standby"] ++ ends)
  ++ story 2300 "Est1r7x3" (know [isNetwork, maRequested, ueSteering llAnyMode, dnnSteering llAnyMode] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL and UL: ATSSS-LL with any steering mode allowed for ATSSS-LL"] ++ ends)
  ++ story 2400 "Est1r7x4" (know [isNetwork, maRequested, ueSteering othersWithLlAnyMode, dnnSteering notIndicatedButLlAny] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL and UL: ATSSS-LL with any steering mode allowed for ATSSS-LL"] ++ ends)
  ++ story 2500 "Est1r7x5" (know [isNetwork, maRequested, ueSteering othersWithLlAtLeastActiveStandby, dnnSteering notIndicatedButLlActiveStandby] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL and UL: ATSSS-LL with active-standby"] ++ ends)
  ++ story 2600 "Est1r7x6" (know [isNetwork, maRequested, ueSteering onlyMpquicIp, dnnSteering mpquicIpAny] ++ lack [] ++ on getsEstablishmentRequest [ensuresNewSessionCapability "DL and UL: MPQUIC-IP with any steering mode"] ++ ends)

def establishmentAtSmf1Subject : Subject where
  title := "5GSM: what the SMF does with a PDU SESSION ESTABLISHMENT REQUEST before answering, part 1"
  members := [⟨usesDefaultDnn.watch⟩, ⟨checksAuthContainers.watch⟩, ⟨startsEapAuthentication.watch⟩, ⟨relocationAcceptedByUe.watch⟩, ⟨onboardingFromIndication.watch⟩, ⟨portManagementAs23502.watch⟩, ⟨startsUuaaSm.watch⟩, ⟨ensuresSteering.watch⟩]
  scenario := establishmentAtSmf1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
