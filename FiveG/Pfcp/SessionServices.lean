import FiveG.Pfcp.ServiceReading

/-! The downlink data delivery status, the Reliable Data Service, the Pause of Charging in the user plane and L2TP (5.28 to 5.31). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Downlink data delivery status and Reliable Data Service -/

/-- To be notified of the first downlink packet buffered, the CP function sets BUFF and BDPN in the FAR; of the first one discarded, BUFF and DDPN; to have the packets dropped at once with a notification, DROP and DDPN. -/
abbrev deliveryStatusHasItsFlags : Rule (AimSeen [.deliveryStatus]) where
  sources := [⟨"29.244", "5.28.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.supports .dropNotification = true ∧ x.eachPdr (fun p => (farsOf x.after p).any fun f => if x.value = [4] then acts f 1 1 && acts f 2 3 else acts f 1 3 && (!bitOf x.value 1 1 || acts f 2 2) && (!bitOf x.value 1 2 || acts f 2 3)) = true
  respected := { aim := .deliveryStatus, ids := [1], value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 64], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 2])]⟩] }
  broken := { aim := .deliveryStatus, ids := [1], value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 64], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliveryStatusHasItsFlags.watch : Watch deliveryStatusHasItsFlags where read := observe (aimsSeen [.deliveryStatus])

/-- The UP function reports the first downlink packet buffered, discarded or dropped for a service data flow in a PFCP Session Report Request, with a Downlink Data Report that identifies the PDR and whose DL Data Status says whether the packet was buffered or discarded; for packets that the CP function had dropped at once, the PDR is enough. -/
abbrev statusReportSaysWhy : Rule (AimSeen [.statusReported]) where
  sources := [⟨"29.244", "5.28.1"⟩, ⟨"23.501", "5.8.2.19.2"⟩, ⟨"23.501", "5.8.5.15"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.message = .sessionReportRequest ∧ x.request.bit 39 1 = true ∧ ((x.request.contents 83).map elementsOf).any (fun r => x.ids.all ((r.contents 56).map number).contains && (x.value == [0] || (r.first 260).any fun o => [1, 2].all fun b => !bitOf x.value 1 b || bitOf o 1 b)) = true
  respected := { aim := .statusReported, ids := [1], value := [2], message := .sessionReportRequest, request := [(39, [1]), (83, ie 56 [0, 1] ++ ie 260 [2])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 2])]⟩] }
  broken := { aim := .statusReported, ids := [1], value := [2], message := .sessionReportRequest, request := [(39, [1]), (83, ie 56 [0, 1])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusReportSaysWhy.watch : Watch statusReportSaysWhy where read := observe (aimsSeen [.statusReported])

/-- Each deed with the circumstances that call for it. -/
def reliableDataMayBeUsedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.usesReliableData, [[.unstructuredSession], [.nonIpConnection]]), (.asksForReliableData, [[.ueSaidReliableData, .reliableDataAnnounced]])]
/-- The Reliable Data Service may be used for a PDU session of type Unstructured or a PDN connection of type Non-IP. The CP function may ask the UP function for it, in the PFCP Session Establishment Request, when the UE said that it supports it and the UP function announced RDS. -/
abbrev reliableDataMayBeUsed : Rule (Service [.usesReliableData, .asksForReliableData]) where
  sources := [⟨"29.244", "5.29"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.calledFor reliableDataMayBeUsedCases = true
  demands x := x.done = true
  respected := ⟨.usesReliableData, [.unstructuredSession], true⟩
  broken := ⟨.usesReliableData, [.unstructuredSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reliableDataMayBeUsed.watch : Watch reliableDataMayBeUsed where read := observe (services [.usesReliableData, .asksForReliableData])

/-- The service is used only for these types, and the CP function asks for it only when the UE and the UP function both support it. -/
abbrev reliableDataNeedsBothSides : Rule (Service [.usesReliableData, .asksForReliableData]) where
  sources := [⟨"29.244", "5.29"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.done = true
  demands x := x.calledFor reliableDataMayBeUsedCases = true
  respected := ⟨.usesReliableData, [.unstructuredSession], true⟩
  broken := ⟨.usesReliableData, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reliableDataNeedsBothSides.watch : Watch reliableDataNeedsBothSides where read := observe (services [.usesReliableData, .asksForReliableData])

/-- Each deed with the circumstances that call for it. -/
def reliableDataShouldBeConfirmedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.confirmsReliableData, [[.reliableDataAccepted]]), (.wrapsInReliableData, [[.reliableDataAccepted]])]
/-- A UP function that accepts the service should confirm it with the flag RDS in the PFCP Session Establishment Response, and should carry the downlink data from N6 or SGi in the RDS protocol inside GTP-U, and the reverse for the uplink. -/
abbrev reliableDataShouldBeConfirmed : Rule (Service [.confirmsReliableData, .wrapsInReliableData]) where
  sources := [⟨"29.244", "5.29"⟩]
  strength := .should
  actors := ["UP function", "UPF"]
  applies x := x.calledFor reliableDataShouldBeConfirmedCases = true
  demands x := x.done = true
  respected := ⟨.confirmsReliableData, [.reliableDataAccepted], true⟩
  broken := ⟨.confirmsReliableData, [.reliableDataAccepted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reliableDataShouldBeConfirmed.watch : Watch reliableDataShouldBeConfirmed where read := observe (services [.confirmsReliableData, .wrapsInReliableData])

/-- Then the CP function should tell the UE, in the Protocol Configuration Options, that the service is used, if the configuration of the DNN and NSSAI, or of the APN, enables it. -/
abbrev ueShouldBeToldOfReliableData : Rule (Service [.tellsTheUeOfReliableData]) where
  sources := [⟨"29.244", "5.29"⟩]
  strength := .should
  actors := ["CP function", "SMF"]
  applies x := x.calledFor [(.tellsTheUeOfReliableData, [[.reliableDataAccepted, .reliableDataConfigured]])] = true
  demands x := x.done = true
  respected := ⟨.tellsTheUeOfReliableData, [.reliableDataAccepted, .reliableDataConfigured], true⟩
  broken := ⟨.tellsTheUeOfReliableData, [.reliableDataAccepted, .reliableDataConfigured], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueShouldBeToldOfReliableData.watch : Watch ueShouldBeToldOfReliableData where read := observe (services [.tellsTheUeOfReliableData])


/-! ## Pause of Charging in the user plane -/

/-- Each deed with the circumstances that call for it. -/
def pauseMayBeNotifiedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.asksToSendThePause, [[.bothPause, .peersPause, .droppedThresholdGiven]]), (.asksToObeyThePause, [[.bothPause, .chargingUrr]])]
/-- With NSPOC supported by both functions, the SGW-C or I/V-SMF may set SSPOC in a URR with a Dropped DL Traffic Threshold, if its peer CP and UP functions are known to support NSPOC too; and the PGW-C or H-SMF may set ASPOC in a URR for charging. -/
abbrev pauseMayBeNotified : Rule (Service [.asksToSendThePause, .asksToObeyThePause]) where
  sources := [⟨"29.244", "5.30"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩]
  strength := .may
  actors := ["CP function", "SMF", "SGW-C", "PGW-C"]
  applies x := x.calledFor pauseMayBeNotifiedCases = true
  demands x := x.done = true
  respected := ⟨.asksToSendThePause, [.bothPause, .peersPause, .droppedThresholdGiven], true⟩
  broken := ⟨.asksToSendThePause, [.bothPause, .peersPause, .droppedThresholdGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseMayBeNotified.watch : Watch pauseMayBeNotified where read := observe (services [.asksToSendThePause, .asksToObeyThePause])

/-- SSPOC and ASPOC are set only under these conditions. -/
abbrev pauseNotificationNeedsItsConditions : Rule (Service [.asksToSendThePause, .asksToObeyThePause]) where
  sources := [⟨"29.244", "5.30"⟩]
  strength := .must
  actors := ["CP function", "SMF", "SGW-C", "PGW-C"]
  applies x := x.done = true
  demands x := x.calledFor pauseMayBeNotifiedCases = true
  respected := ⟨.asksToSendThePause, [.bothPause, .peersPause, .droppedThresholdGiven], true⟩
  broken := ⟨.asksToSendThePause, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseNotificationNeedsItsConditions.watch : Watch pauseNotificationNeedsItsConditions where read := observe (services [.asksToSendThePause, .asksToObeyThePause])

/-- Each deed with the circumstances that call for it. -/
def pauseIsPassedOnAndObeyedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.sendsTheStartOfThePause, [[.droppedThresholdReached]]), (.stopsTheMeasurement, [[.obeysThePause, .pauseIndicated], [.obeysThePause, .sumpcReceived], [.obeysThePause, .updateWithInam, .ciamSet]]), (.resumesTheMeasurement, [[.obeysThePause, .rumucReceived], [.obeysThePause, .updateWithoutInam, .ciamSet]])]
/-- The UP function sends a Start Pause of Charging indication upstream when the Dropped DL Traffic Threshold is reached for a URR with SSPOC. For the URRs with ASPOC, it stops the measurement when such an indication comes from downstream, and stops or resumes it with SUMPC or RUMUC, whatever the value of INAM; for a single one, it does as INAM says in an Update URR with CIAM. -/
abbrev pauseIsPassedOnAndObeyed : Rule (Service [.sendsTheStartOfThePause, .stopsTheMeasurement, .resumesTheMeasurement]) where
  sources := [⟨"29.244", "5.30"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor pauseIsPassedOnAndObeyedCases = true
  demands x := x.done = true
  respected := ⟨.sendsTheStartOfThePause, [.droppedThresholdReached], true⟩
  broken := ⟨.sendsTheStartOfThePause, [.droppedThresholdReached], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseIsPassedOnAndObeyed.watch : Watch pauseIsPassedOnAndObeyed where read := observe (services [.sendsTheStartOfThePause, .stopsTheMeasurement, .resumesTheMeasurement])

/-- The UP function starts the measurement for a URR with ASPOC when a Create URR provisions it, unless it has both CIAM and INAM set, or the same message has SUMPC. -/
abbrev newUrrStartsItsMeasurement : Rule (Service [.startsTheMeasurement]) where
  sources := [⟨"29.244", "5.30"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor [(.startsTheMeasurement, [[.urrCreated, .obeysThePause]])] = true ∧ ¬ (.ciamSet ∈ x.known ∧ .createdWithInam ∈ x.known) ∧ .sumpcReceived ∉ x.known
  demands x := x.done = true
  respected := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause], true⟩
  broken := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newUrrStartsItsMeasurement.watch : Watch newUrrStartsItsMeasurement where read := observe (services [.startsTheMeasurement])

/-- It does not start the measurement for such a URR when the Create URR has both CIAM and INAM set, or the same message has SUMPC. -/
abbrev newUrrStaysInactive : Rule (Service [.startsTheMeasurement]) where
  sources := [⟨"29.244", "5.30"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor [(.startsTheMeasurement, [[.urrCreated, .obeysThePause, .ciamSet, .createdWithInam], [.urrCreated, .obeysThePause, .sumpcReceived]])] = true
  demands x := x.done = false
  respected := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause, .ciamSet, .createdWithInam], false⟩
  broken := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause, .ciamSet, .createdWithInam], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newUrrStaysInactive.watch : Watch newUrrStaysInactive where read := observe (services [.startsTheMeasurement])

/-- The UP function performs the measurement of a URR when INAM is 0 or there is no Measurement Information, in the Create URR or in the Update URR. The URRs with ASPOC have more to obey (5.30): a SUMPC that comes with their Create URR keeps the measurement stopped, and an Update URR counts for them only with CIAM, which the rules above judge. -/
abbrev measurementRunsWithoutInam : Rule (Service [.startsTheMeasurement, .resumesTheMeasurement]) where
  sources := [⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor [(.startsTheMeasurement, [[.urrCreated]]), (.resumesTheMeasurement, [[.updateWithoutInam], [.updateWithoutMeasurement]])] = true ∧ .createdWithInam ∉ x.known ∧ ¬ (.obeysThePause ∈ x.known ∧ (.sumpcReceived ∈ x.known ∨ x.deed = .resumesTheMeasurement))
  demands x := x.done = true
  respected := ⟨.resumesTheMeasurement, [.updateWithoutInam], true⟩
  broken := ⟨.resumesTheMeasurement, [.updateWithoutInam], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementRunsWithoutInam.watch : Watch measurementRunsWithoutInam where read := observe (services [.startsTheMeasurement, .resumesTheMeasurement])

/-- For a URR with ASPOC, the UP function ignores INAM in a Measurement Information that has CIAM at 0. -/
abbrev inactiveFlagIsIgnoredWithoutCiam : Rule (Service [.followsTheInactiveFlag]) where
  sources := [⟨"29.244", "5.30"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor [(.followsTheInactiveFlag, [[.obeysThePause, .ciamCleared]])] = true
  demands x := x.done = false
  respected := ⟨.followsTheInactiveFlag, [.obeysThePause, .ciamCleared], false⟩
  broken := ⟨.followsTheInactiveFlag, [.obeysThePause, .ciamCleared], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFlagIsIgnoredWithoutCiam.watch : Watch inactiveFlagIsIgnoredWithoutCiam where read := observe (services [.followsTheInactiveFlag])

/-- Each deed with the circumstances that call for it. -/
def controlPlaneStillPausesCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.instructsTheDroppedReport, [[.pauseOfChargingUsed]]), (.asksThePeerToPause, [[.pauseOfChargingUsed, .pauseStartsOrStops]]), (.setsTheMeasurement, [[.pauseOfChargingUsed, .pauseStartsOrStops]])]
/-- Whether NSPOC is used or not, the procedures of the Pause of Charging in the control plane are performed: the SGW-C or I/V-SMF has the UP function report when the Dropped DL Traffic Threshold is reached and asks the PGW-C or H-SMF to start or stop the pause, and the latter instructs its UP function to inactivate or activate the URRs for charging. -/
abbrev controlPlaneStillPauses : Rule (Service [.instructsTheDroppedReport, .asksThePeerToPause, .setsTheMeasurement]) where
  sources := [⟨"29.244", "5.30"⟩]
  strength := .must
  actors := ["CP function", "SMF", "SGW-C", "PGW-C"]
  applies x := x.calledFor controlPlaneStillPausesCases = true
  demands x := x.done = true
  respected := ⟨.instructsTheDroppedReport, [.pauseOfChargingUsed], true⟩
  broken := ⟨.instructsTheDroppedReport, [.pauseOfChargingUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneStillPauses.watch : Watch controlPlaneStillPauses where read := observe (services [.instructsTheDroppedReport, .asksThePeerToPause, .setsTheMeasurement])


/-! ## L2TP -/

/-- When a PDN connection or PDU session needs an L2TP session, and both functions support L2TP, the CP function puts one L2TP Session Information in the PFCP Session Establishment Request, with the L2TP Session Indications for the address, the DNS servers and the NBNS servers that the LNS is to give, and, if it has parameters for the tunnel, one or more L2TP Tunnel Information, each with the address of an LNS. -/
abbrev l2tpSessionIsAsked : Rule (AimSeen [.l2tpSession]) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.supports .l2tp = true
  demands x := x.message = .sessionEstablishmentRequest ∧ (x.request.contents 277).length = 1 ∧ [1, 2, 3].all (fun b => (x.request.inside 277).bit 284 b == bitOf x.value 1 b) = true ∧ (bitOf x.value 1 4 = true → x.request.has 276 = true) ∧ ∀ t ∈ x.request.contents 276, (elementsOf t).has 280 = true
  respected := { aim := .l2tpSession, value := [11], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 8], request := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0]), (276, ie 280 [10, 0, 0, 5] ++ ie 313 [9])], after := [] }
  broken := { aim := .l2tpSession, value := [11], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 8], request := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpSessionIsAsked.watch : Watch l2tpSessionIsAsked where read := observe (aimsSeen [.l2tpSession])

/-- The L2TP Session Information may have the Calling Number, the Called Number, the Maximum Receive Unit and the L2TP User Authentication; an L2TP Tunnel Information may have a Tunnel Password, and a Tunnel Preference when there are several. -/
abbrev l2tpParametersMayBeGiven : Rule (AimSeen [.l2tpSession]) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := [282, 283, 287, 278].any (x.request.inside 277).has = true ∨ ((x.request.contents 276).any fun t => (elementsOf t).has 313 || 2 ≤ (x.request.contents 276).length && (elementsOf t).has 281) = true
  respected := { aim := .l2tpSession, value := [11], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 8], request := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0]), (276, ie 280 [10, 0, 0, 5] ++ ie 313 [9])], after := [] }
  broken := { aim := .l2tpSession, value := [0], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 8], request := [(277, [])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpParametersMayBeGiven.watch : Watch l2tpParametersMayBeGiven where read := observe (aimsSeen [.l2tpSession])

/-- The CP function asks for an L2TP session only if the UP function announced L2TP. -/
abbrev l2tpNeedsItsFeature : Rule (Asked 277) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.allows .l2tp = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 8], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 1], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpNeedsItsFeature.watch : Watch l2tpNeedsItsFeature where read := observe (asked 277 (·.has 277))

/-- The UP function returns information on the L2TP session that it established in a Created L2TP Session. -/
abbrev createdL2tpSessionIsReturned : Rule (Answered 277) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.given.has 279 = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 8], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])], given := [(279, ie 280 [10, 0, 0, 5] ++ ie 285 [10, 0, 0, 6])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 8], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])], given := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdL2tpSessionIsReturned.watch : Watch createdL2tpSessionIsReturned where read := observe (answered 277 (·.has 277))

/-- If the CP function asked for them, the response may have the addresses of the DNS servers and of the NBNS servers. -/
abbrev serversOfTheLnsMayBeReturned : Rule (Answered 277) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies x := (x.asked.inside 277).bit 284 2 = true ∨ (x.asked.inside 277).bit 284 3 = true
  demands x := ((x.asked.inside 277).bit 284 2 && (x.given.inside 279).has 285 || (x.asked.inside 277).bit 284 3 && (x.given.inside 279).has 286) = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 8], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])], given := [(279, ie 280 [10, 0, 0, 5] ++ ie 285 [10, 0, 0, 6])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 8], asked := [(277, ie 282 [1] ++ ie 283 [2] ++ ie 287 [5, 220] ++ ie 284 [3] ++ ie 278 [0])], given := [(279, ie 280 [10, 0, 0, 5])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serversOfTheLnsMayBeReturned.watch : Watch serversOfTheLnsMayBeReturned where read := observe (answered 277 (·.has 277))

/-- The cause with which the UP function rejects a PFCP Session Establishment Request that asks for an L2TP session.
From: 29.244 5.31.2, 29.244 8.2.1
Differs: FiveG.Pfcp.PreparationAnswered, the answer to an association update that prepares the release; FiveG.Pfcp.TraceAnswered, the answer to a request to activate a trace -/
structure L2tpRefusal where
  cause : Nat
deriving DecidableEq
def l2tpRefusals (s : PfcpStep) : List L2tpRefusal := match s.happens with
  | .passes m (some q) => if q.message.is .sessionEstablishmentRequest && !m.message.accepts && q.message.all.has 277 then (m.message.cause.map L2tpRefusal.mk).toList else []
  | _ => []
/-- When the L2TP tunnel or the L2TP session could not be established, the cause of the response may be one of those for L2TP. -/
abbrev l2tpFailureMayBeNamed : Rule (L2tpRefusal) where
  sources := [⟨"29.244", "5.31.2"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.cause ∈ [82, 83, 87, 88, 89]
  respected := ⟨82⟩
  broken := ⟨64⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpFailureMayBeNamed.watch : Watch l2tpFailureMayBeNamed where read := observe l2tpRefusals

/-- The CP function may ask for an L2TP session between the UP function and the LNS. -/
abbrev l2tpMayBeAsked : Rule (Service [.asksForAnL2tpSession]) where
  sources := [⟨"29.244", "5.31.1"⟩, ⟨"23.501", "5.8.2.16"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.calledFor [(.asksForAnL2tpSession, [[.l2tpWanted]])] = true
  demands x := x.done = true
  respected := ⟨.asksForAnL2tpSession, [.l2tpWanted], true⟩
  broken := ⟨.asksForAnL2tpSession, [.l2tpWanted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpMayBeAsked.watch : Watch l2tpMayBeAsked where read := observe (services [.asksForAnL2tpSession])

/-- Each deed with the circumstances that call for it. -/
def l2tpTunnelMayBeSharedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.sharesTheL2tpTunnel, [[.sameInstanceAndParameters]])]
/-- One L2TP tunnel may serve several PDN connections or PDU sessions, created by the same CP function or by different ones, that use the same Network Instance and the same L2TP parameters. -/
abbrev l2tpTunnelMayBeShared : Rule (Service [.sharesTheL2tpTunnel]) where
  sources := [⟨"29.244", "5.31.1"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies x := x.calledFor l2tpTunnelMayBeSharedCases = true
  demands x := x.done = true
  respected := ⟨.sharesTheL2tpTunnel, [.sameInstanceAndParameters], true⟩
  broken := ⟨.sharesTheL2tpTunnel, [.sameInstanceAndParameters], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpTunnelMayBeShared.watch : Watch l2tpTunnelMayBeShared where read := observe (services [.sharesTheL2tpTunnel])

/-- An L2TP tunnel is shared only by PDN connections or PDU sessions with the same Network Instance and the same L2TP parameters. -/
abbrev sharingNeedsTheSameParameters : Rule (Service [.sharesTheL2tpTunnel]) where
  sources := [⟨"29.244", "5.31.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.done = true
  demands x := x.calledFor l2tpTunnelMayBeSharedCases = true
  respected := ⟨.sharesTheL2tpTunnel, [.sameInstanceAndParameters], true⟩
  broken := ⟨.sharesTheL2tpTunnel, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingNeedsTheSameParameters.watch : Watch sharingNeedsTheSameParameters where read := observe (services [.sharesTheL2tpTunnel])

/-- Each deed with the circumstances that call for it. -/
def upFunctionIsTheLacCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.actsAsTheLac, [[.l2tpUsed]]), (.setsUpTheL2tpSessionOnly, [[.existingL2tpTunnelTaken]]), (.setsUpTunnelAndSession, [[.noExistingL2tpTunnelTaken]]), (.forwardsThroughTheL2tpTunnel, [[.uplinkOfAnL2tpSession]])]
/-- The UP function is the L2TP Access Concentrator. Asked for an L2TP session, it sets up only this session when it uses an L2TP tunnel that is established already, and otherwise the tunnel and the session. It forwards the uplink traffic of the PFCP session through the tunnel towards the LNS. -/
abbrev upFunctionIsTheLac : Rule (Service [.actsAsTheLac, .setsUpTheL2tpSessionOnly, .setsUpTunnelAndSession, .forwardsThroughTheL2tpTunnel]) where
  sources := [⟨"29.244", "5.31.1"⟩, ⟨"29.244", "5.31.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor upFunctionIsTheLacCases = true
  demands x := x.done = true
  respected := ⟨.actsAsTheLac, [.l2tpUsed], true⟩
  broken := ⟨.actsAsTheLac, [.l2tpUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upFunctionIsTheLac.watch : Watch upFunctionIsTheLac where read := observe (services [.actsAsTheLac, .setsUpTheL2tpSessionOnly, .setsUpTunnelAndSession, .forwardsThroughTheL2tpTunnel])

/-- Each deed with the circumstances that call for it. -/
def l2tpSessionsEndTogetherCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.releasesTheL2tpSession, [[.l2tpSessionDeleted]]), (.endsTheAffectedSessions, [[.lnsEndsTheSession], [.lnsEndsTheTunnel], [.lnsIsLost]])]
/-- The UP function releases the L2TP session when the CP function deletes the PFCP session. When the LNS terminates the L2TP session or the L2TP tunnel, or the connectivity with the LNS is lost, it terminates every PFCP session concerned, and reports this to its CP function with a PFCP Session Report Request for each. -/
abbrev l2tpSessionsEndTogether : Rule (Service [.releasesTheL2tpSession, .endsTheAffectedSessions]) where
  sources := [⟨"29.244", "5.31.3"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor l2tpSessionsEndTogetherCases = true
  demands x := x.done = true
  respected := ⟨.releasesTheL2tpSession, [.l2tpSessionDeleted], true⟩
  broken := ⟨.releasesTheL2tpSession, [.l2tpSessionDeleted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpSessionsEndTogether.watch : Watch l2tpSessionsEndTogether where read := observe (services [.releasesTheL2tpSession, .endsTheAffectedSessions])

/-- Each deed with the circumstances that call for it. -/
def emptyL2tpTunnelMayBeReleasedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.releasesTheL2tpTunnel, [[.noL2tpSessionLeft]])]
/-- The UP function may release an L2TP tunnel that no other L2TP session uses. -/
abbrev emptyL2tpTunnelMayBeReleased : Rule (Service [.releasesTheL2tpTunnel]) where
  sources := [⟨"29.244", "5.31.3"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies x := x.calledFor emptyL2tpTunnelMayBeReleasedCases = true
  demands x := x.done = true
  respected := ⟨.releasesTheL2tpTunnel, [.noL2tpSessionLeft], true⟩
  broken := ⟨.releasesTheL2tpTunnel, [.noL2tpSessionLeft], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyL2tpTunnelMayBeReleased.watch : Watch emptyL2tpTunnelMayBeReleased where read := observe (services [.releasesTheL2tpTunnel])

/-- After the release of an L2TP session, the UP function releases the tunnel only if no other L2TP session uses it. -/
abbrev usedL2tpTunnelIsKept : Rule (Service [.releasesTheL2tpTunnel]) where
  sources := [⟨"29.244", "5.31.3"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.done = true
  demands x := x.calledFor emptyL2tpTunnelMayBeReleasedCases = true
  respected := ⟨.releasesTheL2tpTunnel, [.noL2tpSessionLeft], true⟩
  broken := ⟨.releasesTheL2tpTunnel, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedL2tpTunnelIsKept.watch : Watch usedL2tpTunnelIsKept where read := observe (services [.releasesTheL2tpTunnel])

/-- The PFCP Session Report Request for a PFCP session that ends with its L2TP session or tunnel, or with the loss of the LNS, says that the session is deleted, and has a cause that gives the reason. -/
abbrev endOfL2tpHasItsCause : Rule (AimSeen [.endedWithL2tp]) where
  sources := [⟨"29.244", "5.31.3"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.message = .sessionReportRequest ∧ x.request.bit 161 1 = true ∧ x.request.has 19 = true
  respected := { aim := .endedWithL2tp, message := .sessionReportRequest, request := [(39, [64]), (161, [1]), (19, [85])], after := [] }
  broken := { aim := .endedWithL2tp, message := .sessionReportRequest, request := [(39, [64]), (161, [1])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfL2tpHasItsCause.watch : Watch endOfL2tpHasItsCause where read := observe (aimsSeen [.endedWithL2tp])

end FiveG.Pfcp
