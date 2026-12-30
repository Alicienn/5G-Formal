import FiveG.Nas.Session.EstablishmentAccepted
import FiveG.Nas.Story

/-! The subjects of EstablishmentAccepted.lean: 5GSM: what the UE does with the PDU SESSION ESTABLISHMENT ACCEPT (24.501 6.4.1.3). -/
namespace FiveG.Nas

def establishmentAccepted1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe] ++ lack [] ++ on getsEstablishmentAccept [stops t3580, releasesPtiValue, considersSessionEstablished] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isUe, bearerCreateOp, createdWithoutDescription] ++ lack [] ++ on getsEstablishmentAccept [asksLonelyMappedDeletion] ++ ends)
  ++ story 1200 "Est1r2x0" (know [isUe, ebiWithoutMapped] ++ lack [] ++ on getsEstablishmentAccept [keepsEbiAssociation] ++ ends)
  ++ story 1300 "Est1r3x0" (know [isUe, asksHandover] ++ lack [] ++ on getsEstablishmentAccept [deletesStored oldParameters] ++ ends)
  ++ story 1400 "Est1r4x0" (know [isUe, movesToNon3gpp, mbsAssociated] ++ lack [] ++ on getsEstablishmentAccept [leavesMulticast] ++ ends)
  ++ story 1500 "Est1r5x0" (know [isUe, overOtherAccessOfMa] ++ lack [estPdnAsResource] ++ on getsEstablishmentAccept [deletesStored "authorized QoS rules", deletesStored "session-AMBR"] ++ ends)
  ++ story 1600 "Est1r5x1" (know [isUe, overOtherAccessOfMa, withIe authorizedDescriptionsIe] ++ lack [estPdnAsResource] ++ on getsEstablishmentAccept [deletesStored "authorized QoS flow descriptions"] ++ ends)
  ++ story 1700 "Est1r5x2" (know [isUe, overOtherAccessOfMa, withIe "Mapped EPS bearer contexts"] ++ lack [estPdnAsResource] ++ on getsEstablishmentAccept [deletesStored "mapped EPS bearer contexts"] ++ ends)
  ++ story 1800 "Est1r6x0" (know [isUe, supportsUsageControl, onDemandSlice, sliceTimerRunning] ++ lack [maSession] ++ on getsEstablishmentAccept [resetsSliceTimer "over the access type of the PDU session"] ++ ends)
  ++ story 1900 "Est1r6x1" (know [isUe, supportsUsageControl, onDemandSlice, sliceTimerRunning, maSession] ++ lack [] ++ on getsEstablishmentAccept [resetsSliceTimer "over both accesses"] ++ ends)
  ++ story 2000 "Est1r7x0" (know [isUe] ++ lack [] ++ on getsEstablishmentAccept [stores "authorized QoS rules received", stores "session-AMBR received"] ++ ends)
  ++ story 2100 "Est1r7x1" (know [isUe, withIe authorizedDescriptionsIe] ++ lack [] ++ on getsEstablishmentAccept [stores "authorized QoS flow descriptions received"] ++ ends)
  ++ story 2200 "Est1r8x0" (know [isUe, qosAtUeMaximum] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 26] ++ ends)
  ++ story 2300 "Est1r9x0" (know [isUe, ieValue alwaysOnIe "Always-on PDU session required", withIe alwaysOnIe] ++ lack [] ++ on getsEstablishmentAccept [takesAlwaysOn] ++ ends)
  ++ story 2400 "Est1r10x0" (know [isUe, ieValue alwaysOnIe "Always-on PDU session not allowed"] ++ lack [ieValue alwaysOnIe "Always-on PDU session required"] ++ on getsEstablishmentAccept [] [takesAlwaysOn] ++ ends)
  ++ story 2500 "Est1r10x1" (know [isUe] ++ lack [withIe alwaysOnIe] ++ on getsEstablishmentAccept [] [takesAlwaysOn] ++ ends)
  ++ story 2600 "Est1r11x0" (know [isUe, withIe "Mapped EPS bearer contexts"] ++ lack [] ++ on getsEstablishmentAccept [stores "mapped EPS bearer contexts received", stores "associations of the QoS flows with the mapped EPS bearer contexts"] ++ ends)
  ++ story 2700 "Est1r12x0" (know [isUe, mappedWithoutDefault] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer contexts" 85, deletesEbis] ++ ends)
  ++ story 2800 "Est1r13x0" (know [isUe] ++ lack [withIe "Control plane only indication"] ++ on getsEstablishmentAccept [] [usesControlPlaneCiotForIt] ++ ends)

def establishmentAccepted1Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT ACCEPT, part 1"
  members := [⟨endsOnAccept.watch⟩, ⟨asksDeletionOfLonelyMapped.watch⟩, ⟨keepsLonelyEbi.watch⟩, ⟨dropsOldParametersAtHandover.watch⟩, ⟨leavesMbsAtHandover.watch⟩, ⟨resetsOnOtherAccessOfMa.watch⟩, ⟨resetsSliceUsageTimer.watch⟩, ⟨storesQosOfAccept.watch⟩, ⟨mayReleaseAtQosMaximum.watch⟩, ⟨alwaysOnAsTold.watch⟩, ⟨notAlwaysOnUnlessRequired.watch⟩, ⟨storesMappedOfAccept.watch⟩, ⟨dropsMappedWithoutDefault.watch⟩, ⟨controlPlaneOnlyIfTold.watch⟩]
  scenario := establishmentAccepted1Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccepted2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, sessionType "Unstructured", supportsChangeToS1, descriptionsWithEbi] ++ lack [ueNonIpS1] ++ on getsEstablishmentAccept [removesEbis, estAsksDeletion "mapped EPS bearer context" 85] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, sessionType "Ethernet", supportsChangeToS1, descriptionsWithEbi] ++ lack [ueNonIpS1] ++ on getsEstablishmentAccept [removesEbis, estAsksDeletion "mapped EPS bearer context" 85] ++ ends)
  ++ story 1200 "Est2r1x0" (know [isUe, registeredForDisasterRoaming, descriptionsWithEbi] ++ lack [emergencySession] ++ on getsEstablishmentAccept [removesEbis] ++ ends)
  ++ story 1300 "Est2r1x1" (know [isUe, registeredForDisasterRoaming, withIe "Mapped EPS bearer contexts"] ++ lack [emergencySession] ++ on getsEstablishmentAccept [deletesMappedReceived] ++ ends)
  ++ story 1400 "Est2r2x0" (know [isUe, withIe "MTU parameter in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "MTU size received"] ++ ends)
  ++ story 1500 "Est2r3x0" (know [isUe, is5gRg, withIe "ACS information parameter in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "ACS URL"] ++ ends)
  ++ story 1600 "Est2r4x0" (know [isUe, indicatedCiot, withIe "small data rate control parameters container"] ++ lack [] ++ on getsEstablishmentAccept [storesAndUses "small data rate control parameters"] ++ ends)
  ++ story 1700 "Est2r4x1" (know [isUe, indicatedCiot, withIe "additional small data rate control parameters for exception data container"] ++ lack [] ++ on getsEstablishmentAccept [storesAndUses "additional small data rate control parameters for exception data"] ++ ends)
  ++ story 1800 "Est2r4x2" (know [isUe, indicatedCiot, withIe "initial small data rate control parameters container"] ++ lack [] ++ on getsEstablishmentAccept [usesInitialRates] ++ ends)
  ++ story 1900 "Est2r4x3" (know [isUe, indicatedCiot, withIe "initial additional small data rate control parameters for exception data container"] ++ lack [] ++ on getsEstablishmentAccept [usesInitialRates] ++ ends)
  ++ story 2000 "Est2r5x0" (know [isUe, withIe "Serving PLMN rate control"] ++ lack [] ++ on getsEstablishmentAccept [storesAndUses "serving PLMN rate control"] ++ ends)
  ++ story 2100 "Est2r6x0" (know [isUe, withIe "APN rate control parameters container"] ++ lack [] ++ on getsEstablishmentAccept [replacesApnRates] ++ ends)
  ++ story 2200 "Est2r6x1" (know [isUe, withIe "additional APN rate control for exception data parameters container"] ++ lack [] ++ on getsEstablishmentAccept [replacesApnRates] ++ ends)
  ++ story 2300 "Est2r6x2" (know [isUe, withIe "initial APN rate control parameters container"] ++ lack [] ++ on getsEstablishmentAccept [replacesApnStatus] ++ ends)
  ++ story 2400 "Est2r6x3" (know [isUe, withIe "initial additional APN rate control for exception data parameters container"] ++ lack [] ++ on getsEstablishmentAccept [replacesApnStatus] ++ ends)
  ++ story 2500 "Est2r7x0" (know [isUe, withIe "DNS server security information in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "DNS server security information", usesDnsTls] ++ ends)
  ++ story 2600 "Est2r8x0" (know [isUe, forC2, withIe "Service-level-AA container"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "service-level-AA contents"] ++ ends)
  ++ story 2700 "Est2r9x0" (know [isUe, withIe "PVS IP addresses or names in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "PVS IP addresses or names"] ++ ends)
  ++ story 2800 "Est2r9x1" (know [isUe, withIe "ECS addresses or FQDNs in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "ECS configuration information"] ++ ends)
  ++ story 2900 "Est2r9x2" (know [isUe, supportsDnsInPco, withIe "DNS server addresses in the ePCO"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "DNS server addresses"] ++ ends)

def establishmentAccepted2Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT ACCEPT, part 2"
  members := [⟨dropsEbisOfNonIpSession.watch⟩, ⟨dropsEpsDataInDisasterRoaming.watch⟩, ⟨passesMtu.watch⟩, ⟨rgPassesAcs.watch⟩, ⟨usesSmallDataRates.watch⟩, ⟨usesServingRate.watch⟩, ⟨keepsApnRates.watch⟩, ⟨usesDnsSecurity.watch⟩, ⟨passesC2Contents.watch⟩, ⟨passesConfigurationServers.watch⟩]
  scenario := establishmentAccepted2Scenario
  together := Or.inr (by decide +kernel)

def establishmentAccepted3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isUe, ieValue mbsContainerIe "MBS join is accepted"] ++ lack [] ++ on getsEstablishmentAccept [mbsOutcome "joined", stores mbsTmgi, stores "MBS service area received with the TMGI", tellsLower mbsTmgi] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isUe, ieValue mbsContainerIe "MBS join is rejected"] ++ lack [] ++ on getsEstablishmentAccept [mbsOutcome "join rejected", stores "MBS service area received with the TMGI"] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isUe, ieValue mbsContainerIe "MBS join is rejected", mbsNotStarted, mbsTimerIs "neither zero nor deactivated"] ++ lack [] ++ on getsEstablishmentAccept [startsAsReceived t3587] ++ ends)
  ++ story 1300 "Est3r1x0" (know [isUe, ieValue mbsContainerIe "MBS join is accepted", mbsStartGiven] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "MBS start time"] ++ ends)
  ++ story 1400 "Est3r2x0" (know [isUe, requestHas "PDU session pair ID"] ++ lack [] ++ on getsEstablishmentAccept [associatesPairId] ++ ends)
  ++ story 1500 "Est3r2x1" (know [isUe, requestHas "RSN"] ++ lack [] ++ on getsEstablishmentAccept [associatesRsn] ++ ends)
  ++ story 1600 "Est3r3x0" (know [isUe, withIe "alternative S-NSSAI"] ++ lack [] ++ on getsEstablishmentAccept [takesAlternative] ++ ends)
  ++ story 1700 "Est3r4x0" (know [isUe, supportsEdc, withIe "EDC usage allowed indicator"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "use of EDC allowed by the network"] ++ ends)
  ++ story 1800 "Est3r4x1" (know [isUe, supportsEdc, withIe "EDC usage required indicator"] ++ lack [] ++ on getsEstablishmentAccept [tellsUpper "use of EDC required by the network"] ++ ends)
  ++ story 1900 "Est3r5x0" (know [isUe, withIe "Network support of MAC address range in 5GS indicator"] ++ lack [] ++ on getsEstablishmentAccept [takesNetworkMacRanges] ++ ends)
  ++ story 2000 "Est3r6x0" (know [isUe, withIe "Protocol description"] ++ lack [] ++ on getsEstablishmentAccept [storesProtocolDescriptions] ++ ends)
  ++ story 2100 "Est3r6x1" (know [isUe, is5gRg, withIe "ECN marking for L4S indication"] ++ lack [] ++ on getsEstablishmentAccept [storesL4s] ++ ends)
  ++ story 2200 "Est3r7x0" (know [isUe, withIe "Protocol description"] ++ lack [] ++ on getsEstablishmentAccept [mayUseProtocolDescriptions] ++ ends)
  ++ story 2300 "Est3r7x1" (know [isUe, is5gRg, withIe "ECN marking for L4S indication"] ++ lack [] ++ on getsEstablishmentAccept [marksL4s] ++ ends)
  ++ story 2400 "Est3r8x0" (know [isUe, ieValue "RQ timer" "deactivated or zero"] ++ lack [] ++ on getsEstablishmentAccept [takesNoRqos] ++ ends)
  ++ story 2500 "Est3r9x0" (know [isUe, singleWithoutCause] ++ lack [] ++ on wantsEstablishment [asksOtherIpVersion] ++ ends)
  ++ story 2600 "Est3r10x0" (know [isUe, napsReceived] ++ lack [] ++ on registersForPathSwitch [includesNsonr] ++ ends)
  ++ story 2700 "Est3r11x0" (know [isUe, ieValue mbsContainerIe "MBS join is rejected", mbsTimerIs "zero"] ++ lack [] ++ on getsEstablishmentAccept [joinsMbs] ++ ends)

def establishmentAccepted3Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT ACCEPT, part 3"
  members := [⟨handlesMbsDecision.watch⟩, ⟨mayPassMbsStart.watch⟩, ⟨associatesRedundancy.watch⟩, ⟨takesAlternativeOfAccept.watch⟩, ⟨passesEdcUsage.watch⟩, ⟨takesNetworkMacSupport.watch⟩, ⟨storesSetHandling.watch⟩, ⟨mayUseSetHandling.watch⟩, ⟨noRqosWithZeroTimer.watch⟩, ⟨mayAskOtherIpVersion.watch⟩, ⟨mayAskPathSwitchWithOld.watch⟩, ⟨mayJoinAfterZeroBackOff.watch⟩]
  scenario := establishmentAccepted3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
