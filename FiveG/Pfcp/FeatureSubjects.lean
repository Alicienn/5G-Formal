import FiveG.Pfcp.EdgeComputing
import FiveG.Pfcp.N6Delay
import FiveG.Pfcp.SlicesAndPaging
import FiveG.Pfcp.Multicast
import FiveG.Pfcp.MulticastSessions
import FiveG.Pfcp.ExtendedReality
import FiveG.Pfcp.QosMonitoring
import FiveG.Pfcp.HeaderHandling
import FiveG.Pfcp.Delivery
import FiveG.Pfcp.InformationElements
import FiveG.Pfcp.ProtocolErrors
import FiveG.Pfcp.FeatureUse

/-! The rules of the clauses 5.32 to 5.43, 6.4, 6.5, 7.1, 7.2.3 and 7.6 of 29.244 by subject, each with a course of events in which many are at work and none is broken. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- Uplink buffering and edge computing: all that the rules of `edgeComputing` ask for and allow. -/
def edgeComputingScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.handles .buffersTheUplink [.quotaActionAnnounced, .quotaFarBuffers, .zeroQuota] true),
  does "upf" (.handles .buffersTheUplink [.quotaActionAnnounced, .quotaFarBuffers, .quotaExhausted] true),
  does "upf" (.handles .buffersTheCountGiven [.packetCountGiven] true),
  does "upf" (.handles .replacesTheAddresses [.replacementAsked] true),
  does "smf" (.handles .sharesTheN6Tunnel [.overlappingAddresses] false),
  does "smf" (.handles .takesTheTunnelFromTheProfile [.encapsulatingN6Tunnel] true),
  does "upf" (.handles .matchesTheTunnelFirst [.n6TunnelProvisioned] true),
  does "upf" (.handles .assignsAMappedAddress [.mappingAsked] true),
  does "upf" (.handles .replacesByTheMapping [.mappingAsked] true),
  opens "smf" "upf" 1 1 [pdr 1 9 [fromSide 0] [farId 1], far 1 4], does "smf" (.wants .relocationBuffering [1] []), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [pdr 1 9 [fromSide 0] [farId 1], far 1 4], opened "smf" "upf" 3 3 103, asks "smf" "upf" 4 103 [group 10 [farId 1, ie 44 [2, 0]]], does "smf" (.wants .relocationDone [1] []), agrees "smf" "upf" 4 3,
  opens "smf" "upf" 5 5 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 9, 0, 1]]]], does "smf" (.wants .targetServer [1] [10, 9, 0, 1]), opened "smf" "upf" 5 5 105,
  opens "smf" "upf" 7 7 [pdr 1 9 [fromSide 1] [farId 1], far 1 2 [group 4 [towards 0, ie 293 [8, 10, 9, 0, 1]]]], does "smf" (.wants .sourceServer [1] [10, 9, 0, 1]), opened "smf" "upf" 7 7 107,
  opens "smf" "upf" 9 9 [pdr 1 9 [fromSide 0, ie 294 [1, 97]] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [1, 10, 9, 0, 5]]]], does "smf" (.wants .visitedResolver [1] [10, 9, 0, 5]), opened "smf" "upf" 9 9 109,
  opens "smf" "upf" 11 11 [pdr 1 9 [fromSide 1, ie 294 [2, 97]] [farId 1], far 1 2 [group 4 [towards 0, ie 293 [8, 10, 9, 0, 6]]]], does "smf" (.wants .homeResolver [1] [10, 9, 0, 6]), opened "smf" "upf" 11 11 111,
  opens "smf" "upf" 13 13 [pdr 1 9 [fromSide 0, ie 294 [1, 97]] [farId 1], far 1 2 [group 4 [towards 1, headerTo 3]]], does "smf" (.wants .dnsToTheLocalServer [1] []), opened "smf" "upf" 13 13 113,
  opens "smf" "upf" 15 15 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, headerTo 3]]], does "smf" (.wants .localTrafficToTheAnchor [1] []), opened "smf" "upf" 15 15 115,
  opens "smf" "upf" 17 17 [pdr 1 9 [fromSide 0] [farId 1, ie 106 [97]], far 1 2 [group 4 [towards 1, headerTo 3]]], does "smf" (.wants .dnsToTheAnchor [1] []), opened "smf" "upf" 17 17 117,
  opens "smf" "upf" 19 19 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 351 [9, 10, 9, 1, 1, 10, 9, 1, 2]]]], does "smf" (.wants .dnsIntoN6Tunnel [1] [10, 9, 1, 1, 10, 9, 1, 2]), opened "smf" "upf" 19 19 119,
  opens "smf" "upf" 21 21 [pdr 1 9 [fromSide 1, endpointId 4] [farId 1], group 127 [endpointId 4, ie 351 [9, 10, 9, 1, 2, 10, 9, 1, 1]], far 1 2], does "smf" (.wants .dnsFromN6Tunnel [1] [10, 9, 1, 2, 10, 9, 1, 1]), opened "smf" "upf" 21 21 121,
  opens "smf" "upf" 23 23 [pdr 1 9 [fromSide 1, ie 350 [1]] [farId 1], far 1 2 [group 4 [towards 0, ie 293 [1, 10, 45, 0, 2]]]], does "smf" (.wants .mappedDownlink [1] [10, 45, 0, 2]), opened "smf" "upf" 23 23 123,
  opens "smf" "upf" 25 25 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, ie 293 [64]]]], does "smf" (.wants .mappedUplink [1] []), opened "smf" "upf" 25 25 125,
  opens "smf" "upf" 27 27 [pdr 1 9 [fromSide 1, ie 350 [1]] [farId 1], pdr 2 8 [fromSide 1, ie 350 [1]] [farId 1], far 1 2], does "smf" (.wants .oneMappedAddress [1, 2] []), opened "smf" "upf" 27 27 127])
/-- What the SMF and the UPF do for online charging in the uplink, for the relocation and the discovery of edge application servers. -/
def edgeComputing : Subject where
  title := "Uplink buffering and edge computing"
  members := [⟨uplinkWaitsForQuota.watch⟩, ⟨relocationBuffersThenForwards.watch⟩, ⟨serverAddressesAreReplaced.watch⟩, ⟨visitedDnsIsRedirected.watch⟩,
    ⟨addressesAreReplacedAsAsked.watch⟩, ⟨localDnsTrafficIsRouted.watch⟩, ⟨dnsTakesTheN6Tunnel.watch⟩, ⟨dnsTakesTheMappedAddress.watch⟩,
    ⟨pdrsMayShareAMappedAddress.watch⟩, ⟨overlappingSessionsHaveTheirTunnel.watch⟩, ⟨tunnelMayComeFromTheProfile.watch⟩, ⟨visitedUpfTellsTerminalsApart.watch⟩]
  scenario := edgeComputingScenario
  together := Or.inr (by decide +kernel)

/-- Measuring the N6 delay: all that the rules of `n6Delay` ask for and allow. -/
def n6DelayScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 201 [ie 60 (nodeId 1), group 355 [ie 377 [0, 1], ie 375 [5]], group 355 [ie 377 [0, 2], ie 375 [4]]]),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 202 [ie 60 (nodeId 1), group 355 [ie 377 [0, 1]], group 355 [ie 377 [0, 2], ie 375 [2]]]),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 203 [ie 60 (nodeId 1), group 355 []]),
  does "upf" (.updatesInstances { kind := .n6Delay, before := [(1, ie 375 [1]), (2, ie 375 [4])], received := [(1, []), (3, ie 375 [2])], after := [(2, ie 375 [4]), (3, ie 375 [2])] }),
  does "upf" (.updatesInstances { kind := .qosMonitoring, before := [(1, ie 244 [1])], received := [(1, ie 244 [2])], after := [(1, ie 244 [2])] }),
  does "upf" (.updatesInstances { kind := .headerRule, before := [(1, ie 364 [97] ++ ie 365 [1])], received := [(1, ie 365 [])], after := [(1, ie 364 [97])] }),
  does "upf" (.updatesInstances { kind := .headerControl, allDeleted := true, before := [(1, ie 368 [1])], received := [], after := [] }),
  does "upf" (.handles .measuresTheN6Delay [.delayAsked] true),
  does "upf" (.handles .takesOwampRoles [.owampUsed] true),
  does "upf" (.handles .takesTwampRoles [.twampUsed] true),
  does "upf" (.handles .takesTheStampRole [.stampUsed] true),
  does "upf" (.handles .sendsNodeReports [.delayMeasured] true),
  does "upf" (.handles .reportsOneWayDelays [.delayMeasured] true),
  does "upf" (.handles .reportsTheDelayFailure [.endpointUnreachable] true),
  does "upf" (.handles .sendsNodeReports [.measuresAgain] true),
  does "upf" (.handles .goesOnMeasuringTheN6Delay [.delayStopped] false),
  does "upf" (.handles .triesAgain [.failureReported] true),
  does "upf" (.handles .reportsResults [.immediateReport] true),
  does "upf" (.handles .reportsResults [.periodOver] true),
  does "upf" (.handles .reportsResults [.thresholdMet] true),
  does "upf" (.handles .reportsTheLastResults [.waitOver, .metDuringTheWait] true),
  does "upf" (.handles .reportsResults [.waitRunning] false)])
/-- How the SMF asks for measurements of the N6 delay, and what the UPF does. -/
def n6Delay : Subject where
  title := "Measuring the N6 delay"
  members := [⟨delayMayBeMeasured.watch⟩, ⟨delayNeedsTheFeature.watch⟩, ⟨reportingTypesExclude.watch⟩, ⟨instancesFollowTheUpdate.watch⟩,
    ⟨n6DelayIsMeasuredAsAsked.watch⟩, ⟨stoppedDelaysAreNotMeasured.watch⟩, ⟨delayShouldBeTriedAgain.watch⟩, ⟨resultsAreReportedInTime.watch⟩,
    ⟨noReportDuringTheWait.watch⟩]
  scenario := n6DelayScenario
  together := Or.inr (by decide +kernel)

/-- Slices, paging policy, events, failed PFDs and energy: all that the rules of `slicesAndPaging` ask for and allow. -/
def slicesAndPagingScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.handles .allocatesPerSlice [.slicesInForce] true),
  does "upf" (.handles .allocatesPerInstance [.slicesNotInForce] true),
  does "upf" (.handles .servesSeveralSlices [] true),
  does "smf" (.supports .partialPfds true),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 210 [ie 60 (nodeId 1), startedAt 1, ie 89 allCpFeatures]),
  does "smf" (.handles .knowsThatPfdsFailed [.pfdsPartlyAccepted] true),
  does "smf" (.handles .storesTheFailedApplications [.pfdsPartlyAccepted] true),
  does "smf" (.handles .logsTheError [.pfdsPartlyAccepted] true),
  does "smf" (.handles .provisionsFailedPfds [.upWithoutPartialPfds] false),
  does "smf" (.handles .countsForTheEnergy [.notIn3gppAccess] false),
  opens "smf" "upf" 1 1 [pdr 1 9 [fromSide 1, ie 23 [2, 0, 40, 252], ie 23 [2, 0, 72, 252]] [farId 1, qerId 1], far 1 2, qer 1 [ie 158 [3]]], does "smf" (.wants .pagingPolicy [1] [3, 40, 72]), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [group 316 [ie 317 [3, 10], ie 124 [5]]], opened "smf" "upf" 3 3 103,
  opens "smf" "upf" 5 5 [ie 159 [1, 97], ie 257 [1]], does "smf" (.wants .subscribableSession [] []), opened "smf" "upf" 5 5 105,
  opens "smf" "upf" 7 7 [pdr 1 9 [fromSide 1] [farId 1, urrId 1], far 1 2, urr 1 2 [2, 0, 0]], does "smf" (.wants .energyVolumes [1] []), opened "smf" "upf" 7 7 107,
  opens "smf" "upf" 9 9 [urr 1 2 [2, 0, 0]], opened "smf" "upf" 9 9 109, asks "smf" "upf" 10 109 [group 77 [urrId 1]], does "smf" (.wants .volumesAtPathChange [1] []), agrees "smf" "upf" 10 9,
  opens "smf" "upf" 11 11 [urr 1 2 [2, 0, 0]], opened "smf" "upf" 11 11 111, asks "smf" "upf" 12 111 [group 13 [urrId 1, ie 100 [2]]], does "smf" (.wants .energyNoLonger [1] []), agrees "smf" "upf" 12 11,
  opens "smf" "upf" 13 13 [urr 1 2 [2, 0, 0]], opened "smf" "upf" 13 13 113, asks "smf" "upf" 14 113 [group 17 [urrId 1]], does "smf" (.wants .energyNoLonger [1] []), agrees "smf" "upf" 14 13])
/-- What the CP function and the UP function do for slices, for the paging policy, for event subscriptions, after PFDs that failed, and for the energy consumption. -/
def slicesAndPaging : Subject where
  title := "Slices, paging policy, events, failed PFDs and energy"
  members := [⟨resourcesFollowTheSlice.watch⟩, ⟨severalSlicesMayBeServed.watch⟩, ⟨eachPagingPolicyHasItsPdr.watch⟩, ⟨pagingControlMayHave.watch⟩,
    ⟨anchorShouldKnowDnnAndSlice.watch⟩, ⟨partialPfdsAreAnnounced.watch⟩, ⟨failedPfdsAreRemembered.watch⟩, ⟨failedPfdsShouldNotGoElsewhere.watch⟩,
    ⟨energyNeedsVolumes.watch⟩, ⟨pathChangeAsksForUsage.watch⟩, ⟨energyMeasurementMayStop.watch⟩, ⟨onlyAccess3gppCounts.watch⟩]
  scenario := slicesAndPagingScenario
  together := Or.inr (by decide +kernel)

/-- MBS sessions over N4mb: all that the rules of `mbsSessions` ask for and allow. -/
def mbsSessionsScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "mb-smf" "mb-upf" .n4mb 3 ++ [
  does "mb-smf" (.handles .takesAnMbUpf [.mbsSessionAsked] true),
  does "mb-smf" (.handles .keepsASessionForEachArea [.locationDependent] true),
  does "mb-upf" (.handles .filtersTheInnerLayer [.tunnelledOverN6mb] true),
  does "mb-upf" (.handles .joinsTheSourceTree [.joinAsked] true),
  does "mb-upf" (.handles .assignsOneIngressTunnel [.ingressTunnelAsked] true),
  does "mb-upf" (.handles .sendsToTheLowLayerAddress [.lowLayerDelivery] true),
  does "mb-upf" (.handles .replicatesToTheTunnels [.unicastDelivery] true),
  goes "mb-smf" "mb-upf" (sessionMessage .sessionEstablishmentRequest 0 220 ([ie 60 (nodeId 1), seidIs 70 1] ++ [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]])),
  goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 70 220 [ie 60 (nodeId 2), causeIs 1, seidIs 71 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]),
  does "mb-upf" (.handles .dropsTheMbsTunnels [.tunnelsToDelete] true),
  does "mb-upf" (.handles .keepsTheMbsTunnels [.tunnelsToKeep] true),
  does "mb-smf" (.handles .supportsSessionCharging [.mbsChargingSupported] true),
  opens "mb-smf" "mb-upf" 1 1 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], does "mb-smf" (.wants .mbsDelivery [1] [2]), does "mb-smf" (.wants .mbsDelivery [1] [2]), does "mb-smf" (.wants .mbsDelivery [1] [2]), does "mb-smf" (.wants .mbsDelivery [1] [2]), does "mb-smf" (.wants .mbsDelivery [1] [2]), goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 1 1 [ie 60 (nodeId 2), causeIs 1, seidIs 101 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]),
  opens "mb-smf" "mb-upf" 3 3 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 314 [0, 1], ie 307 [2]], pdr 1 9 [fromSide 1, ie 188 [2, 232, 0, 0, 1]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], does "mb-smf" (.wants .mbsDelivery [1] [13]), opened "mb-smf" "mb-upf" 3 3 103,
  opens "mb-smf" "mb-upf" 5 5 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], far 1 1, qer 1 [ie 124 [5], ie 319 [1]]], does "mb-smf" (.wants .mbsDelivery [1] [0]), goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 5 5 [ie 60 (nodeId 2), causeIs 1, seidIs 105 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]]]),
  opens "mb-smf" "mb-upf" 7 7 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], far 1 1, qer 1 [ie 124 [5], ie 319 [1]]], goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 7 7 [ie 60 (nodeId 2), causeIs 1, seidIs 107 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]]]), asks "mb-smf" "mb-upf" 8 107 [group 10 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]]], does "mb-smf" (.wants .mbsForwarding [1] [4]), agrees "mb-smf" "mb-upf" 8 7,
  opens "mb-smf" "mb-upf" 9 9 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]], ie 117 [0, 0, 0, 60]], does "mb-smf" (.wants .mbsActivityWatched [1] [1]), goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 9 9 [ie 60 (nodeId 2), causeIs 1, seidIs 109 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]),
  opens "mb-smf" "mb-upf" 11 11 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 11 11 [ie 60 (nodeId 2), causeIs 1, seidIs 111 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]), asks "mb-smf" "mb-upf" 12 111 [group 10 [farId 1, ie 44 [12, 0]]], does "mb-smf" (.wants .mbsDeactivated [1] [1]), agrees "mb-smf" "mb-upf" 12 11,
  opens "mb-smf" "mb-upf" 13 13 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 13 13 [ie 60 (nodeId 2), causeIs 1, seidIs 113 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]), asks "mb-smf" "mb-upf" 14 113 [group 10 [farId 1, ie 44 [1, 0]]], does "mb-smf" (.wants .mbsDeactivated [1] [2]), agrees "mb-smf" "mb-upf" 14 13,
  opens "mb-smf" "mb-upf" 15 15 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 15 15 [ie 60 (nodeId 2), causeIs 1, seidIs 115 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]), asks "mb-smf" "mb-upf" 16 115 [group 10 [farId 1, ie 44 [1, 0]], ie 49 [32]], does "mb-smf" (.wants .mbsTunnelsDropped [] []), agrees "mb-smf" "mb-upf" 16 15,
  opens "mb-smf" "mb-upf" 17 17 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 314 [0, 1], ie 307 [2]], pdr 1 9 [fromSide 1, ie 188 [2, 232, 0, 0, 1]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], opened "mb-smf" "mb-upf" 17 17 117, asks "mb-smf" "mb-upf" 18 117 [group 10 [farId 1, ie 44 [0, 16], group 302 [ie 84 [1]]]], does "mb-smf" (.wants .mbsForwarding [1] [36]), agrees "mb-smf" "mb-upf" 18 17,
  opens "mb-smf" "mb-upf" 19 19 [group 300 [ie 305 [1, 1, 2, 3, 4, 5, 6], ie 307 [1]], pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, qerId 1], group 3 [farId 1, ie 44 [0, 8], group 301 [ie 84 [1]]], qer 1 [ie 124 [5], ie 319 [1]]], goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 19 19 [ie 60 (nodeId 2), causeIs 1, seidIs 119 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]], group 303 [ie 306 [1]]]), asks "mb-smf" "mb-upf" 20 119 [ie 117 [0, 0, 0, 60]], does "mb-smf" (.wants .mbsInactivityTriggers [] []), agrees "mb-smf" "mb-upf" 20 19,
  opens "mb-smf" "mb-upf" 21 21 [pdr 1 9 [fromSide 1, ie 308 [4]] [farId 1, urrId 1], far 1 1, urr 1 2 [2, 0, 0]], does "mb-smf" (.wants .mbsUsage [1] []), goes "mb-upf" "mb-smf" (sessionMessage .sessionEstablishmentResponse 21 21 [ie 60 (nodeId 2), causeIs 1, seidIs 121 2, group 8 [pdrId 1, ie 308 [1, 0, 9, 10, 0, 0, 3]]]),
  opens "smf" "upf" 23 23 [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1, urrId 1], far 1 2, urr 1 2 [2, 0, 0]], does "smf" (.wants .multicastUsage [1] []), opened "smf" "upf" 23 23 123])
/-- What the MB-SMF provisions for an MBS session, and what the MB-UPF does. -/
def mbsSessions : Subject where
  title := "MBS sessions over N4mb"
  members := [⟨mbsSessionIsIdentified.watch⟩, ⟨mbsDataHasItsEntry.watch⟩, ⟨mbsFlowIsMarked.watch⟩, ⟨mbsDataIsForwarded.watch⟩,
    ⟨mbsFlagsMayBeSet.watch⟩, ⟨mbSmfEstablishesSessions.watch⟩, ⟨mbsFiltersAreForTheInnerLayer.watch⟩, ⟨mbUpfDelivers.watch⟩,
    ⟨mbUpfReturnsItsAddresses.watch⟩, ⟨mbsActivityMayBeWatched.watch⟩, ⟨mbsDeactivationStopsForwarding.watch⟩, ⟨mbsTunnelsMayBeDeleted.watch⟩,
    ⟨deletedTunnelsAreGivenAgain.watch⟩, ⟨activationMaySetTheTimer.watch⟩, ⟨mbUpfKeepsOrDropsTheTunnels.watch⟩, ⟨mbsUsageIsVolumeOnly.watch⟩,
    ⟨multicastUsageMayBeMeasured.watch⟩, ⟨mbSmfSupportsSessionCharging.watch⟩]
  scenario := mbsSessionsScenario
  together := Or.inr (by decide +kernel)

/-- Multicast MBS data in PDU sessions: all that the rules of `multicastToPduSessions` ask for and allow. -/
def multicastToPduSessionsScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.handles .allocatesOneMbsTunnel [.n19mbUnicast] true),
  does "upf" (.handles .joinsTheMulticastGroup [.n19mbMulticast] true),
  does "upf" (.handles .givesTheTunnelItHas [.n19mbUnicast, .tunnelExists] true),
  does "upf" (.handles .distributesToTheSessions [.mbsDataArrives] true),
  does "upf" (.handles .keepsTheMbsSequence [.mbsDataArrives] true),
  does "upf" (.handles .forgetsTheMbsSession [.multicastPdrsGone] true),
  does "upf" (.handles .joinsTheMulticastGroup [.newTransport] true),
  does "upf" (.handles .leavesTheOldGroup [.newTransport] true),
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 221 ([ie 60 (nodeId 1), seidIs 80 1] ++ [group 310 [ie 305 [1, 1], ie 314 [0, 1]], pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 314 [0, 1], ie 21 [5]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]])),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 80 221 [ie 60 (nodeId 2), causeIs 1, seidIs 81 2, group 311 [fteidIs 4, ie 312 [1]]]),
  does "upf" (.handles .setsNn19dt [.tunnelNew] true),
  does "upf" (.handles .setsJmti [.joinedWithTransport] true),
  does "upf" (.handles .setsN19dtr [.lastSessionOfTheTunnel] true),
  does "upf" (.handles .setsNn19dt [.tunnelOld] false),
  does "upf" (.handles .setsJmti [.notJoined] false),
  does "upf" (.handles .setsN19dtr [.otherSessionsOfTheTunnel] false),
  does "smf" (.handles .takesTheTunnelAsOld [.nn19dtMissing] true),
  does "smf" (.handles .hasTheCopiesStopped [.removalTold] true),
  does "smf" (.handles .hasTheCopiesStarted [.combinedTellsNewTunnel] true),
  does "upf" (.handles .findsItsMbsSession [.combinedMbUpf] true),
  does "upf" (.handles .choosesTunnelOrGroup [.combinedMbUpf] true),
  does "upf" (.handles .actsAsIfApart [.combinedMbUpf] true),
  opens "smf" "upf" 1 1 [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], does "smf" (.wants .multicastAssociated [1] [3]), does "smf" (.wants .multicastAssociated [1] [3]), does "smf" (.wants .multicastAssociated [1] [1]), does "smf" (.wants .multicastToTerminal [1] [3]), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [group 310 [ie 305 [1, 1], ie 314 [0, 1]], pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 314 [0, 1], ie 21 [5]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], does "smf" (.wants .multicastAssociated [1] [6]), goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 3 3 [ie 60 (nodeId 2), causeIs 1, seidIs 103 2, group 311 [fteidIs 4, ie 312 [1]]]),
  opens "smf" "upf" 5 5 [group 310 [ie 305 [1, 1]], pdr 1 9 [fromSide 1, ie 305 [1, 1], fteidIs 4] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], does "smf" (.wants .multicastAssociated [1] [8]), opened "smf" "upf" 5 5 105,
  opens "smf" "upf" 7 7 [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 1], does "smf" (.wants .multicastSuspended [1] []), opened "smf" "upf" 7 7 107,
  opens "smf" "upf" 9 9 [pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 124 [5]] [farId 1, qerId 1], far 1 2, qer 1 [ie 124 [7]]], does "smf" (.wants .multicastFlowRenamed [1] [5, 7]), opened "smf" "upf" 9 9 109,
  opens "smf" "upf" 11 11 [pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 124 [5]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 305 [1, 1], ie 124 [6]] [farId 1, qerId 2], far 1 2, qer 1 [ie 124 [7]], qer 2 [ie 124 [8]]], does "smf" (.wants .multicastFlows [1, 2] []), opened "smf" "upf" 11 11 111,
  opens "smf" "upf" 13 13 [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], opened "smf" "upf" 13 13 113, asks "smf" "upf" 14 113 [group 15 [pdrId 1]], does "smf" (.wants .multicastLeft [1] [0]), agrees "smf" "upf" 14 13,
  opens "smf" "upf" 15 15 [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], opened "smf" "upf" 15 15 115, asks "smf" "upf" 16 115 [group 10 [farId 1, ie 44 [1, 0]]], does "smf" (.wants .multicastLeft [1] [1]), agrees "smf" "upf" 16 15,
  opens "smf" "upf" 17 17 [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 1 [group 4 [towards 0, headerTo 1]]], opened "smf" "upf" 17 17 117, asks "smf" "upf" 18 117 [group 10 [farId 1, ie 44 [2, 0]]], does "smf" (.wants .multicastResumed [1] []), agrees "smf" "upf" 18 17,
  opens "smf" "upf" 19 19 [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]], opened "smf" "upf" 19 19 119, asks "smf" "upf" 20 119 [group 310 [ie 305 [1, 1], ie 306 [7, 8]]], does "smf" (.wants .multicastSourceReplaced [] [0, 7, 8]), agrees "smf" "upf" 20 19])
/-- What the SMF provisions to associate a PDU session with a multicast MBS session, and what the UPF does. -/
def multicastToPduSessions : Subject where
  title := "Multicast MBS data in PDU sessions"
  members := [⟨multicastSessionIsNamed.watch⟩, ⟨multicastPdrsHaveTheirEntry.watch⟩, ⟨transportMayBeGivenAgain.watch⟩, ⟨multicastMayBeForwardedOrSuspended.watch⟩,
    ⟨multicastFlowsMayDiffer.watch⟩, ⟨multicastPdrsAreRemovedOrDrop.watch⟩, ⟨keptPdrsForwardAgain.watch⟩, ⟨newTransportIsGiven.watch⟩,
    ⟨upfReceivesOneCopy.watch⟩, ⟨mbsTunnelIsReturned.watch⟩, ⟨mbsFlagsTellTheTunnel.watch⟩, ⟨smfFollowsTheMbsFlags.watch⟩,
    ⟨combinedMbUpfMayChoose.watch⟩, ⟨combinedActsAsIfApart.watch⟩]
  scenario := multicastToPduSessionsScenario
  together := Or.inr (by decide +kernel)

/-- Marking and measuring for extended reality: all that the rules of `extendedReality` ask for and allow. -/
def extendedRealityScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.handles .stopsL4s [.ranDoesNotReport] true),
  does "smf" (.handles .stopsL4s [.targetDoesNotReport] true),
  does "smf" (.handles .asksForL4s [.outside3gppAccess] false),
  does "smf" (.handles .asksForPduSets [.accessWithoutPduSets] false),
  does "smf" (.handles .stopsPduSets [.handoverLosesPduSets] true),
  does "smf" (.handles .asksForPduSets [.handoverGainsPduSets] true),
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 222 [ie 60 (nodeId 1), seidIs 90 1, ie 385 [3]]),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 90 222 [ie 60 (nodeId 2), causeIs 1, seidIs 91 2, group 386 [ie 387 [2, 10, 9, 0, 8]]]),
  does "upf" (.handles .measuresTheTraffic [.trafficAsked] true),
  does "upf" (.handles .usesTheGivenPeriodicity [.jitterAsked, .periodicityGiven] true),
  does "upf" (.handles .usesTheMeasuredPeriodicity [.jitterAsked, .periodicityNotGiven] true),
  does "upf" (.handles .readsTheCongestion [.l4sAsked] true),
  does "upf" (.handles .marksForL4s [.l4sAsked] true),
  does "upf" (.handles .identifiesPduSets [.pduSetsAsked] true),
  does "upf" (.handles .sendsPduSetInformation [.pduSetsAsked] true),
  does "upf" (.handles .givesTheUnmarkedImportance [.pduSetsAsked, .outsidePduSets] true),
  does "upf" (.handles .marksTheEndOfABurst [.burstEndAsked] true),
  does "upf" (.handles .sendsTheBurstSize [.burstSizeAsked] true),
  does "upf" (.handles .sendsTheNextBurst [.nextBurstAsked] true),
  does "upf" (.handles .detectsTheExpedited [.expeditedPdrs] true),
  does "upf" (.handles .takesMoqMetadata [.moqEnabled, .pduSetsAsked] true),
  does "upf" (.handles .findsUplinkByTheRelay [.moqEnabled] true),
  does "upf" (.handles .actsAsAnHttp3Client [.proxyAsked] true),
  does "upf" (.handles .keepsTheProxyMapping [.proxyAsked] true),
  does "upf" (.handles .measuresTheTraffic [.trafficStopped] false),
  does "upf" (.handles .marksForL4s [.l4sStopped] false),
  does "upf" (.handles .identifiesPduSets [.pduSetsStopped] false),
  does "upf" (.handles .sendsPduSetInformation [.pduSetsStopped] false),
  does "upf" (.handles .takesMediaInformationFromN6 [.encryptedMedia] true),
  opens "smf" "upf" 1 1 [srr 1 [group 323 [ie 124 [5], ie 328 [4], ie 64 [0, 0, 0, 9]]]], does "smf" (.wants .trafficMeasured [5] [1, 4]), does "smf" (.wants .trafficMeasured [5] [1, 4]), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [srr 1 [group 323 [ie 124 [5], ie 328 [4], ie 325 [1, 0, 9]]]], does "smf" (.wants .trafficMeasured [5] [0, 4]), opened "smf" "upf" 3 3 103,
  opens "smf" "upf" 5 5 [srr 1 [group 323 [ie 124 [5], ie 124 [6], ie 328 [4]]]], opened "smf" "upf" 5 5 105, asks "smf" "upf" 6 105 [group 213 [srrId 1, group 323 [ie 124 [6], ie 328 [4]]]], does "smf" (.wants .trafficNoLongerMeasured [5] []), agrees "smf" "upf" 6 5,
  opens "smf" "upf" 7 7 [srr 1 [group 323 [ie 124 [5], ie 328 [4]]]], opened "smf" "upf" 7 7 107, asks "smf" "upf" 8 107 [group 211 [srrId 1]], does "smf" (.wants .trafficNoLongerMeasured [5] []), agrees "smf" "upf" 8 7,
  opens "smf" "upf" 9 9 [srr 1 [group 323 [ie 124 [5], ie 328 [5], ie 326 [0, 0, 1, 0], ie 325 [1, 0, 9]]]], does "smf" (.wants .jitterMeasured [5] [2, 0, 0, 1, 0]), opened "smf" "upf" 9 9 109,
  opens "smf" "upf" 11 11 [srr 1 [group 323 [ie 124 [5], ie 328 [6], ie 325 [1, 0, 9]]]], does "smf" (.wants .jitterMeasured [5] [1]), opened "smf" "upf" 11 11 111,
  opens "smf" "upf" 13 13 [pdr 1 9 [fromSide 0] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [4]]], does "smf" (.wants .l4sMarking [1] [1]), opened "smf" "upf" 13 13 113,
  opens "smf" "upf" 15 15 [pdr 1 9 [fromSide 0] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [4]]], opened "smf" "upf" 15 15 115, asks "smf" "upf" 16 115 [group 14 [qerId 1, ie 319 [0]]], does "smf" (.wants .l4sMarking [1] [0]), agrees "smf" "upf" 16 15,
  opens "smf" "upf" 17 17 [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8]]], does "smf" (.wants .pduSetMarking [1] [1]), opened "smf" "upf" 17 17 117,
  opens "smf" "upf" 19 19 [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [2]]], does "smf" (.wants .burstEndMarking [1] [1]), opened "smf" "upf" 19 19 119,
  opens "smf" "upf" 21 21 [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [16]]], does "smf" (.wants .burstSizeMarking [1] [1]), opened "smf" "upf" 21 21 121,
  opens "smf" "upf" 23 23 [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [32]]], does "smf" (.wants .nextBurstMarking [1] [1]), opened "smf" "upf" 23 23 123,
  opens "smf" "upf" 25 25 [pdr 1 9 [fromSide 1] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8], ie 403 [3]]], does "smf" (.wants .unmarkedImportance [1] [3]), opened "smf" "upf" 25 25 125,
  opens "smf" "upf" 27 27 [pdr 1 9 [fromSide 1, group 334 [ie 339 [1]]] [farId 1], far 1 2], does "smf" (.wants .assistedDetection [1] []), opened "smf" "upf" 27 27 127,
  opens "smf" "upf" 29 29 [pdr 1 8 [fromSide 1, ie 395 [1]] [farId 1, qerId 1], pdr 2 9 [fromSide 1, ie 395 [2]] [farId 1, qerId 2], far 1 2, qer 1 [ie 123 [1]], qer 2 [ie 123 [1]]], does "smf" (.wants .expeditedData [1, 2] []), does "smf" (.wants .expeditedData [1, 2] []), opened "smf" "upf" 29 29 129,
  opens "smf" "upf" 31 31 [ie 385 [3], pdr 1 9 [fromSide 1, group 334 [ie 339 [3]]] [farId 1, qerId 1], far 1 2, qer 1 [ie 319 [8]]], does "smf" (.wants .moqRelaying [1] [1]), goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 31 31 [ie 60 (nodeId 2), causeIs 1, seidIs 131 2, group 386 [ie 387 [2, 10, 9, 0, 8]]]),
  opens "smf" "upf" 33 33 [pdr 1 9 [fromSide 0] [farId 1], pdr 2 9 [fromSide 1, group 334 [ie 388 [1]]] [farId 2, qerId 1], far 1 2 [group 4 [towards 1, ie 374 [0x11, 10, 9, 0, 7]]], far 2 2, qer 1 [ie 319 [8]]], does "smf" (.wants .proxiedMedia [1, 2] [1]), opened "smf" "upf" 33 33 133,
  opens "smf" "upf" 35 35 [pdr 1 9 [fromSide 0] [farId 1], pdr 2 9 [fromSide 1] [farId 2, qerId 1], far 1 2 [group 4 [towards 1, ie 374 [0x11, 10, 9, 0, 7]]], far 2 2, qer 1 [ie 319 [8]]], does "smf" (.wants .proxiedMedia [1, 2] [0]), opened "smf" "upf" 35 35 135])
/-- What the SMF asks for with QERs, SRRs and PDRs for extended reality, and what the UPF does. -/
def extendedReality : Subject where
  title := "Marking and measuring for extended reality"
  members := [⟨trafficParametersAreAskedInAnSrr.watch⟩, ⟨trafficParametersMayBeMeasured.watch⟩, ⟨trafficMeasurementMayBeStopped.watch⟩, ⟨jitterMeasurementSaysWhatIsKnown.watch⟩,
    ⟨markingIsAskedInTheQer.watch⟩, ⟨importanceIsPassedOn.watch⟩, ⟨protocolMayBeDescribed.watch⟩, ⟨l4sStopsWithoutReports.watch⟩,
    ⟨markingNeedsTheAccess.watch⟩, ⟨pduSetsMayFollowAHandover.watch⟩, ⟨expeditedDataHaveTwoPdrs.watch⟩, ⟨othersMayBeReflectiveToo.watch⟩,
    ⟨moqRelayIsEnabled.watch⟩, ⟨proxyIsReachedByConnectUdp.watch⟩, ⟨moqRelayAddressIsReturned.watch⟩, ⟨upfMarksAndMeasures.watch⟩,
    ⟨upfServesMediaOverN6.watch⟩, ⟨markingStopsWhenAsked.watch⟩, ⟨n6SignallingMayHelp.watch⟩]
  scenario := extendedRealityScenario
  together := Or.inr (by decide +kernel)

/-- QoS monitoring per QoS flow: all that the rules of `qosMonitoringRules` ask for and allow. -/
def qosMonitoringRulesScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 223 [ie 60 (nodeId 1), seidIs 60 1, srr 1 [group 295 [ie 296 [97]], group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]], group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9], ie 335 [0, 0, 0, 0, 7]], group 242 [ie 124 [6], ie 243 [0, 1], ie 244 [1], ie 246 [0, 0, 0, 5]]]]),
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 224 [ie 60 (nodeId 1), seidIs 61 1, srr 1 [group 242 [ie 124 [5], ie 243 [64], ie 244 [2], ie 64 [0, 0, 0, 9]]]]),
  does "smf" (.handles .separatesTheRequests [.severalRequesters] true),
  does "upf" (.handles .monitorsTheFlow [.newMonitoring] true),
  does "upf" (.handles .monitorsTheFlow [.monitoringOn] true),
  does "upf" (.handles .reportsTheAverageRate [.ratesAsked] true),
  does "upf" (.handles .takesTheFlowWindow [.ratesAsked, .guaranteedFlow] true),
  does "upf" (.handles .takesTheSessionWindow [.ratesAsked, .otherFlow] true),
  does "upf" (.handles .takesTwoSeconds [.ratesAsked, .otherFlow, .noWindowSet] true),
  does "upf" (.handles .sendsTheBitrate [.bitrateReceived] true),
  does "upf" (.handles .reportsToTheConsumer [.directConsumer] true),
  does "upf" (.handles .reportsToTheSmf [.directAndSmf] true),
  does "upf" (.handles .reportsToTheSmf [.noDirectConsumer] true),
  does "upf" (.handles .canReportCongestion [.bothDirectAndCongestion] true),
  does "upf" (.handles .canReportTheRate [.bothDirectAndRate] true),
  does "upf" (.handles .reportsTheRest [.restIsWanted] true),
  does "upf" (.handles .monitorsTheFlow [.monitoringOff] false),
  does "upf" (.handles .reportsToTheSmf [.directOnly] false),
  does "upf" (.handles .concatenatesReports [.delayTolerant] true),
  opens "smf" "upf" 1 1 [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]], group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]]]], does "smf" (.wants .flowsMonitored [5] [17]), does "smf" (.wants .parametersApart [5] []), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [srr 1 [group 295 [ie 296 [97], ie 298 [1]], group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]], does "smf" (.wants .directlyReported [1] [1, 97]), opened "smf" "upf" 3 3 103,
  opens "smf" "upf" 5 5 [srr 1 [group 295 [ie 296 [97], ie 297 [98]], group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]], does "smf" (.wants .correlatedReports [1] [98]), opened "smf" "upf" 5 5 105,
  opens "smf" "upf" 7 7 [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5], ie 394 [1]]]], does "smf" (.wants .remainingData [1] [1]), opened "smf" "upf" 7 7 107,
  opens "smf" "upf" 9 9 [srr 1 [group 242 [ie 124 [5], ie 243 [48], ie 244 [1], ie 348 [3, 50, 50], ie 246 [0, 0, 0, 5]]]], does "smf" (.wants .parametersTogether [5] []), opened "smf" "upf" 9 9 109,
  opens "smf" "upf" 11 11 [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]], opened "smf" "upf" 11 11 111, asks "smf" "upf" 12 111 [group 213 [srrId 1, group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]], does "smf" (.wants .monitoringChanged [1] (group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]])), does "smf" (.wants .monitoringChanged [1] (group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]])), agrees "smf" "upf" 12 11,
  opens "smf" "upf" 13 13 [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]], opened "smf" "upf" 13 13 113, asks "smf" "upf" 14 113 [group 211 [srrId 1]], does "smf" (.wants .monitoringEnds [1] []), agrees "smf" "upf" 14 13])
/-- What the SMF writes in the SRRs for QoS monitoring, and what the UPF does. -/
def qosMonitoringRules : Subject where
  title := "QoS monitoring per QoS flow"
  members := [⟨monitoringSaysWhatAndHow.watch⟩, ⟨eventReportsHaveThresholds.watch⟩, ⟨periodicReportsHaveAPeriod.watch⟩, ⟨delayTolerantReportsHaveATime.watch⟩,
    ⟨congestionIsReportedOnEvents.watch⟩, ⟨bitrateIsReportedDirectly.watch⟩, ⟨dataRateMayBeReportedBothWays.watch⟩, ⟨monitoringIsAskedInAnSrr.watch⟩,
    ⟨directReportsNameTheirConsumer.watch⟩, ⟨remainingDataIsSettled.watch⟩, ⟨parametersMayBeCombined.watch⟩, ⟨changedMonitoringIsComplete.watch⟩,
    ⟨monitoringMayBeChangedOrStopped.watch⟩, ⟨eachRequesterHasItsSrr.watch⟩, ⟨upfMonitorsQosFlows.watch⟩, ⟨stoppedMonitoringEnds.watch⟩,
    ⟨smfGetsNoDirectReports.watch⟩, ⟨monitoringReportsMayBeGrouped.watch⟩]
  scenario := qosMonitoringRulesScenario
  together := Or.inr (by decide +kernel)

/-- Handling payload headers: all that the rules of `payloadHeaders` ask for and allow. -/
def payloadHeadersScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 225 [ie 60 (nodeId 1), seidIs 55 1, far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]]),
  does "upf" (.handles .keepsTheActionOrder [.severalHeaderActions] true),
  does "upf" (.handles .prefersTheDataGiven [.referenceAndData] true),
  does "upf" (.handles .reportsHeaderActions [.headerEventsWanted] true),
  does "upf" (.handles .reportsTheLastHeaderActions [.sessionReleased] true),
  opens "smf" "upf" 1 1 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]], does "smf" (.wants .headerHandling [1] []), does "smf" (.wants .headerReports [1] [99]), opened "smf" "upf" 1 1 101,
  opens "smf" "upf" 3 3 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], group 363 [ie 372 [1]], group 362 [ie 366 [1], ie 246 [0, 9], ie 296 [99], ie 297 [5]]]]]], does "smf" (.wants .headerReportPause [1] [0, 9]), opened "smf" "upf" 3 3 103,
  opens "smf" "upf" 5 5 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]], opened "smf" "upf" 5 5 105, asks "smf" "upf" 6 105 [group 10 [farId 1, group 11 [group 361 [ie 373 [1]]]]], does "smf" (.wants .headerRuleDeleted [1] [1]), agrees "smf" "upf" 6 5,
  opens "smf" "upf" 7 7 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]], opened "smf" "upf" 7 7 107, asks "smf" "upf" 8 107 [group 10 [farId 1, group 11 [group 361 []]]], does "smf" (.wants .headerRulesAllDeleted [1] []), agrees "smf" "upf" 8 7,
  opens "smf" "upf" 9 9 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]], opened "smf" "upf" 9 9 109, asks "smf" "upf" 10 109 [group 10 [farId 1, group 11 [group 361 [ie 373 [1], ie 365 []]]]], does "smf" (.wants .headerRuleChanged [1] [1]), agrees "smf" "upf" 10 9,
  opens "smf" "upf" 11 11 [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]], opened "smf" "upf" 11 11 111, asks "smf" "upf" 12 111 [group 10 [farId 1, group 11 [group 361 [ie 373 [2], ie 364 [97], group 363 [ie 372 [1]]]]]], does "smf" (.wants .headerRuleAdded [1] [2]), agrees "smf" "upf" 12 11])
/-- What the SMF writes in Header Handling Control Rules, and what the UPF does with them. -/
def payloadHeaders : Subject where
  title := "Handling payload headers"
  members := [⟨newHeaderRuleIsComplete.watch⟩, ⟨headerControlIsComplete.watch⟩, ⟨headerReportingIsComplete.watch⟩, ⟨headerRuleMayHave.watch⟩,
    ⟨pdrHasItsHeaderRules.watch⟩, ⟨headerRulesAreDeletedByTheirId.watch⟩, ⟨headerRulesMayBeUpdated.watch⟩, ⟨headersAreHandledInOrder.watch⟩,
    ⟨lastHeaderActionsMayBeReported.watch⟩]
  scenario := payloadHeadersScenario
  together := Or.inr (by decide +kernel)

/-- Delivering and bundling messages: all that the rules of `reliableDelivery` ask for and allow. -/
def reliableDeliveryScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (nodeMessage .heartbeatRequest 230 [startedAt 1]),
  goes "smf" "upf" (nodeMessage .heartbeatRequest 230 [startedAt 1]),
  does "upf" (.handles .queuesForEachPeer [.requestToSend] true),
  does "upf" (.handles .holdsTheRequest [.requestWaits] true),
  does "upf" (.handles .startsT1 [.requestJustSent] true),
  does "upf" (.handles .takesTheRequestAsLost [.t1Expired] true),
  does "upf" (.handles .sendsItAgain [.t1Expired, .triesLeft] true),
  does "upf" (.handles .matchesTheResponse [.responseComes] true),
  does "upf" (.handles .discardsTheResponse [.responseTwice] true),
  does "upf" (.handles .discardsTheResponse [.noSuchRequest] true),
  does "upf" (.handles .sendsItAgain [.t1Expired, .noTriesLeft] false),
  does "upf" (.handles .answersAgain [.requestAnswered] false),
  does "upf" (.handles .tellsTheApplicationLayer [.transferFailed] true),
  does "upf" (.handles .hasOthersWaiting [.requestWaits] true),
  does "upf" (.handles .choosesT1AndN1 [] true),
  (fun n => Event.packet ⟨n, n * 1000, "pfcp", "smf", "upf", (compose 0x25 54 (some (octets 8 9)) (octets 3 231) 0).octets ++ (sessionMessage .sessionDeletionRequest 10 232 []).octets, none⟩),
  does "upf" (.handles .putsThemTogether [.differentPeers] false),
  does "upf" (.handles .treatsItAsAlone [.messageBundled] true),
  does "smf" (.writesField 258 [1, 2])])
/-- What a PFCP entity does so that its requests arrive, and how it bundles messages. -/
def reliableDelivery : Subject where
  title := "Delivering and bundling messages"
  members := [⟨retransmissionIsTheSame.watch⟩, ⟨numbersAreUnique.watch⟩, ⟨requestsAreHeldAndRepeated.watch⟩, ⟨requestsAreNotRepeatedForEver.watch⟩,
    ⟨requestHasOneResponse.watch⟩, ⟨failureShouldBeTold.watch⟩, ⟨severalRequestsMayWait.watch⟩, ⟨onlySessionMessagesAreBundled.watch⟩,
    ⟨sessionMessagesMayBeBundled.watch⟩, ⟨followedMessageIsFlagged.watch⟩, ⟨peersAreNotMixed.watch⟩, ⟨bundledMessagesAreOrdinary.watch⟩,
    ⟨mostSignificantOctetComesFirst.watch⟩]
  scenario := reliableDeliveryScenario
  together := Or.inr (by decide +kernel)

/-- Information elements in messages: all that the rules of `elementsInMessages` ask for and allow. -/
def elementsInMessagesScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 233 [ie 60 (nodeId 1), group 355 [ie 377 [0, 1], ie 375 [1]]]),
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 234 [ie 60 (nodeId 1)]),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 0 234 [ie 60 (nodeId 2), causeIs 66, ie 40 [0, 57]]),
  goes "smf" "upf" (sessionMessage .sessionModificationRequest 9 235 []),
  goes "upf" "smf" (sessionMessage .sessionModificationResponse 7 235 [causeIs 73, ie 114 [0, 0, 5]]),
  does "upf" (.takesPresence .mandatory .mandatory .mandatory),
  does "upf" (.takesPresence .conditional .mandatory .conditional),
  does "upf" (.takesPresence .conditionalOptional .conditional .conditionalOptional),
  does "upf" (.takesPresence .conditional .conditionalOptional .optional),
  does "upf" (.takesPresence .optional .mandatory .optional),
  does "upf" (.handles .givesConditionalOptional [.conditionMet] true),
  does "upf" (.handles .abortsTheProcedure [.mandatoryMissing] true),
  does "upf" (.handles .abortsTheProcedure [.conditionalMissing] true),
  does "upf" (.handles .takesItAsAnError [.conditionalOptionalAbsent] false),
  does "upf" (.handles .takesItAsAnError [.optionalAbsent] false),
  does "upf" (.handles .leavesOutTheOthers [.groupRefused] true)])
/-- How the elements of a message are written, and which ones a response that refuses its request has. -/
def elementsInMessages : Subject where
  title := "Information elements in messages"
  members := [⟨elementsHaveTheirLength.watch⟩, ⟨messagesMayHaveElements.watch⟩, ⟨refusalHasOnlyItsCause.watch⟩, ⟨refusalMayTellMore.watch⟩,
    ⟨missingElementIsNamed.watch⟩, ⟨presenceFollowsTheGroup.watch⟩, ⟨missingElementsStopTheProcedure.watch⟩, ⟨absenceIsNoError.watch⟩,
    ⟨refusedGroupMayBeShort.watch⟩]
  scenario := elementsInMessagesScenario
  together := Or.inr (by decide +kernel)

/-- Protocol errors: all that the rules of `protocolErrors` ask for and allow. -/
def protocolErrorsScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 240 [ie 60 (nodeId 1)]),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 0 240 [ie 60 (nodeId 2), causeIs 66, ie 40 [0, 57]]),
  goes "smf" "upf" (nodeMessage .associationReleaseRequest 241 [[0, 60, 0, 9, 0]]),
  goes "upf" "smf" (nodeMessage .associationReleaseResponse 241 [ie 60 (nodeId 2), causeIs 68, ie 40 [0, 60]]),
  does "upf" (.handles .discardsSilently [.unsupportedVersion] true),
  does "upf" (.handles .discardsSilently [.tooShort] true),
  does "upf" (.handles .discardsSilently [.unknownMessageType] true),
  does "upf" (.handles .discardsSilently [.unexpectedRequest] true),
  does "upf" (.handles .logsTheFault [.unexpectedRequest] true),
  does "upf" (.handles .dropsTheElement [.unknownElement] true),
  does "upf" (.handles .processesTheRest [.unknownElement] true),
  does "upf" (.handles .dropsTheElement [.unexpectedElement] true),
  does "upf" (.handles .logsTheFault [.unexpectedElement] true),
  does "upf" (.handles .processesTheRest [.unexpectedElement] true),
  does "upf" (.handles .dropsTheElement [.wrongOptional] true),
  does "upf" (.handles .processesTheRest [.wrongOptional] true),
  does "upf" (.handles .takesItAsInvalid [.reservedValue] true),
  does "upf" (.handles .processesTheRest [.spareValue] true),
  does "upf" (.handles .takesOnlyTheFirst [.repeatedUnforeseen] true),
  does "upf" (.handles .takesTheNumberSpecified [.repeatedTooOften] true),
  does "upf" (.handles .checksTheMandatory [.requestReceived] true),
  does "upf" (.handles .checksTheConditional [.requestReceived] true),
  does "upf" (.handles .checksTheMandatory [.acceptanceReceived] true),
  does "upf" (.handles .checksTheConditional [.acceptanceReceived] true),
  does "upf" (.handles .stopsRepeating [.wrongReply] true),
  does "upf" (.handles .notifiesTheUpperLayer [.wrongReply] true),
  does "upf" (.handles .notifiesTheUpperLayer [.incorrectReply] true),
  does "upf" (.handles .notifiesTheUpperLayer [.missingToldByPeer] true),
  does "upf" (.handles .answersConditionalMissing [.conditionalMissingInRequest] true),
  does "upf" (.handles .discardsTheRequest [.incorrectInRequest] true),
  does "upf" (.handles .answersIncorrect [.incorrectInRequest] true),
  does "upf" (.handles .checksTheSpare [.spareField] false),
  does "upf" (.handles .logsTheFault [.protocolErrorFound] true),
  does "upf" (.handles .logsTheFault [.incorrectInRequest] true),
  does "upf" (.handles .logsTheFault [.incorrectReply] true),
  does "upf" (.handles .logsTheFault [.reservedValue] true),
  does "upf" (.handles .logsTheFault [.wrongReply] true),
  does "upf" (.handles .logsTheFault [.conditionalMissingInRequest] true),
  does "upf" (.handles .countsTheFault [.protocolErrorFound] true),
  does "upf" (.handles .logsTheFault [.unexpectedResponse] true)])
/-- What a receiver does with messages and elements that are unknown, unexpected or wrong. -/
def protocolErrors : Subject where
  title := "Protocol errors"
  members := [⟨faultyRequestsAreRefused.watch⟩, ⟨messagesAreDiscarded.watch⟩, ⟨elementsAreDiscarded.watch⟩, ⟨presenceIsChecked.watch⟩,
    ⟨wrongRepliesEndTheRequest.watch⟩, ⟨wrongRequestsAreAnswered.watch⟩, ⟨spareIsNotChecked.watch⟩, ⟨protocolErrorsShouldBeLogged.watch⟩,
    ⟨errorsMayBeCounted.watch⟩]
  scenario := protocolErrorsScenario
  together := Or.inr (by decide +kernel)

/-- Using the features of the UP function: all that the rules of `featuresInUse` ask for and allow. -/
def featuresInUseScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "upf" "smf" (nodeMessage .associationSetupRequest 200 [ie 60 (nodeId 2), startedAt 2, ie 43 allUpFeatures]),
  opens "smf" "upf" 1 1 [pdr 1 9 [fromSide 1, ie 351 [9, 10, 9, 1, 2, 10, 9, 1, 1]] [farId 1], far 1 2], opened "smf" "upf" 1 1 101])
/-- What the CP function asks of a UP function that announced the features, over the clauses 5.33 to 5.39. -/
def featuresInUse : Subject where
  title := "Using the features of the UP function"
  members := [⟨elementsNeedTheirFeature.watch⟩, ⟨featuresMayBeUsed.watch⟩, ⟨bitrateComesWithDirectReports.watch⟩]
  scenario := featuresInUseScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
