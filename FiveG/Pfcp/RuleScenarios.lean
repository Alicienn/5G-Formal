import FiveG.Pfcp.EthernetTraffic
import FiveG.Pfcp.RuleUse
import FiveG.Pfcp.SessionScenarios

/-! Courses of events for the subjects of the packet forwarding model, of policy and charging control and of Ethernet traffic: in each, many rules are at work and none is broken. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Writing rules -/

/-- All the features that a CP function, and that a UP function, can announce. -/
def allCpFeatures : Octets := [255, 255]
def allUpFeatures : Octets := List.replicate 12 255
/-- Two functions over one reference point, with an association and all the features. -/
def pair (cp up : String) (on : Interface) (n : UInt8) (cpFeatures : Octets := allCpFeatures) : List (Nat → Event) :=
  [does cp (.configured { smfConfig with nodeId := nodeId n, interfaces := [on], features := cpFeatures }), does up (.configured { upfConfig with nodeId := nodeId (n + 1), interfaces := [on], features := allUpFeatures }),
   does cp (.associated up (nodeId (n + 1)) cpFeatures allUpFeatures)]
/-- A PFCP Session Establishment Request between such functions. -/
def opens (cp up : String) (sequence cpSeid : Nat) (l : List Octets) : Nat → Event := goes cp up (sessionMessage .sessionEstablishmentRequest 0 sequence ([ie 60 (nodeId 1), seidIs cpSeid 1] ++ l))
def opened (cp up : String) (sequence cpSeid upSeid : Nat) : Nat → Event := goes up cp (sessionMessage .sessionEstablishmentResponse cpSeid sequence [ie 60 (nodeId 2), causeIs 1, seidIs upSeid 2])
def asks (cp up : String) (sequence upSeid : Nat) (l : List Octets) : Nat → Event := goes cp up (sessionMessage .sessionModificationRequest upSeid sequence l)
def agrees (cp up : String) (sequence cpSeid : Nat) : Nat → Event := goes up cp (sessionMessage .sessionModificationResponse cpSeid sequence [causeIs 1])
def barId (n : UInt8) : Octets := ie 88 [n]
def marId (n : UInt8) : Octets := ie 170 [0, n]
def srrId (n : UInt8) : Octets := ie 215 [n]
def endpointId (n : UInt8) : Octets := ie 131 [n]
def linkedTo (n : UInt8) : Octets := ie 82 [0, 0, 0, n]
def urr (n methods : UInt8) (triggers : Octets) (rest : List Octets := []) : Octets := group 6 ([urrId n, ie 62 [methods], ie 37 triggers] ++ rest)
def qer (n : UInt8) (rest : List Octets := []) : Octets := group 7 ([qerId n, ie 25 [0]] ++ rest)
def mar (n functionality mode : UInt8) (rest : List Octets) : Octets := group 165 ([marId n, ie 171 [functionality], ie 172 [mode]] ++ rest)
def srr (n : UInt8) (rest : List Octets) : Octets := group 212 (srrId n :: rest)
/-- A volume of n octets, as in a Volume Threshold or Volume Quota. -/
def volume (n : Nat) : Octets := [1] ++ octets 8 n
/-- An Application ID. -/
def anApplication : Octets := ie 24 [97]
def wants (g : RuleGoal) (ids : List Nat) (value : Octets := []) : Nat → Event := does "smf" (.wants g ids value)

/-! ## Packet detection -/

/-- An SDF Filter with a definition and its ID, and one with this ID alone. -/
def filterDefined : Octets := ie 23 [0x11, 0, 0, 2, 97, 98, 0, 0, 0, 1]
def filterNamed : Octets := ie 23 [0x10, 0, 0, 0, 0, 1]
/-- Two uplink PDRs with Traffic Endpoints, two downlink ones, and a bidirectional filter. -/
def detectionRules : List Octets := [
  pdr 1 9 [fromSide 0, endpointId 4, endpointId 5, ie 124 [1]] [ie 95 [0], farId 1, urrId 1, qerId 1], pdr 2 5 [fromSide 1, fromAddress 2, filterDefined] [farId 2], pdr 3 7 [fromSide 1, fromAddress 2, anApplication] [farId 2],
  pdr 4 8 [fromSide 0, endpointId 4, filterNamed] [ie 95 [0], farId 1], group 127 [endpointId 4, chosenAs 1], group 127 [endpointId 5, fromAddress 2], far 1 2 [group 4 [towards 1]], far 2 2 [group 4 [towards 0, headerTo 2]], countingRule, qer 1]

/-- Sessions, their PDRs, Traffic Endpoints and filters; then a session for the packets that match nothing. -/
def provisioningScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.supports .pdiOptimization true), establish 1 7 detectionRules, does "smf" (.sessionStandsFor false .pduSession), does "smf" (.handles .storesTheFteid [] true), does "smf" (.handles .namesAnUnconfirmedEndpoint [] false), established 1 7 9,
  does "smf" (.writesFilter { received := [97, 98], written := [97, 98], side := 0 }), does "smf" (.writesFilter { received := [97, 98], written := [97, 98], side := 3, towardsUe := false }), does "smf" (.writesFilter { received := [97, 98], written := [97, 98], side := 3, asDownlink := some true }),
  modify 2 9 [group 129 [endpointId 5, ie 22 [98]]], modified 2 7,
  establish 3 8 [pdr 1 255 [fromSide 1] [farId 1], far 1 1], wants .unmatchedPackets [1], established 3 8 10,
  does "smf" (.comparesSessions { overlap := false }), does "smf" (.comparesSessions { overlap := true, carryOn := true }), does "smf" (.correlatesQers { use := .apnAmbr, contents := [ie 26 [1], ie 26 [1]], concerned := [1, 2], linked := [1, 2] }), does "smf" (.correlatesQers { use := .apnRateControl, contents := [ie 94 [1, 0, 0, 9], ie 94 [1, 0, 0, 9]], concerned := [1, 2], linked := [1, 2] }), does "smf" (.correlatesQers { use := .apnAmbr, ueInEpc := false, mayMove := true, contents := [ie 26 [1]], concerned := [1], linked := [1] })])

/-- How a UPF finds the PDR of a packet, compares packets, filters and applications, and what it keeps apart. -/
def lookupScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.looksUpPdr ⟨9, 9, [[1, 200], [2, 100]], some 2⟩), does "upf" (.handles .looksFurther [.carryOn] true), does "upf" (.handles .ranksTheWildcardLast [] true), does "upf" (.handles .dropsTheUnmatched [.ethernetSession] true), does "upf" (.handles .keepsRuleIdsApart [] true), does "upf" (.handles .translatesBeforeTheFar [] true), does "upf" (.handles .appliesTheFilterChange [] true),
  does "upf" (.comparesPacket ⟨[⟨[[[10, 45, 0, 0], [255, 255, 0, 0]], [[10, 46, 0, 1], [255, 255, 255, 255]]], [10, 45, 0, 7]⟩, ⟨[[[17]]], [17]⟩], true⟩), does "upf" (.usesFilter ⟨0, true, true⟩), does "upf" (.looksForApplication ⟨[[[false, true], [true]], [[false]]], true⟩)])

/-! ## Usage reporting -/

/-- What the CP function writes in URRs: links, a number of reports, a pause of charging, queries, End Markers; and in EPC, envelopes and a credit pool. -/
def usageScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "pgw-c" "pgw-u" .sxb 3 ++ [
  establish 1 7 [pdr 1 9 [fromSide 1, fromAddress 2] [farId 1, urrId 1, urrId 2, urrId 9], far 1 2 [group 4 [towards 0, headerTo 1]],
    urr 1 2 [130, 0, 0] [ie 31 (volume 100), ie 182 [0, 3], linkedTo 9], urr 2 1 [128, 0, 0] [linkedTo 9], urr 9 2 [2, 0, 0] [ie 31 (volume 50)]],
  wants .usageMeasured [1] [2], wants .linkedReport [1, 2] [0, 0, 0, 9], established 1 7 9,
  modify 2 9 [ie 49 [8], group 77 [urrId 1]], modified 2 7, modify 3 9 [group 13 [urrId 1, ie 182 []]], wants .unlimitedReports [1], modified 3 7, does "smf" (.resumesUrr ⟨.reportsDone, .newNumber⟩),
  establish 4 8 [pdr 1 9 [fromSide 1, chosenAs 1] [farId 1], pdr 2 9 [fromSide 1, chosenAs 2] [farId 2, urrId 1], far 1 4, far 2 2 [group 4 [towards 0, headerTo 1]], urr 1 4 [0, 0, 1]], wants .endMarkerAtNewUpf [1, 2], established 4 8 10,
  modify 5 10 [group 10 [farId 1, ie 44 [2, 0], group 11 [towards 0, headerTo 1]]], wants .bufferedDataSent [1], modified 5 8,
  opens "pgw-c" "pgw-u" 1 7 [pdr 1 9 [fromSide 1, fromAddress 2] [farId 1, urrId 1, urrId 2], far 1 2 [group 4 [towards 0, headerTo 1]], urr 1 3 [1, 4, 0] [ie 36 [0, 0, 0, 9]], urr 2 2 [128, 0, 0] [linkedTo 9],
    urr 9 2 [0, 1, 0] [ie 73 (volume 250), group 118 [ie 120 [0, 0, 0, 2], ie 119 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]]]],
  does "pgw-c" (.wants .envelopeReporting [1] []), does "pgw-c" (.wants .creditPool [2] [0, 0, 0, 9]), does "pgw-c" (.givesPoolQuota ⟨[[100, 2], [50, 1]], 250⟩)])

/-- A usage report with its number, its triggers and the rest. -/
def usageOfUrr (type n sequence : UInt8) (trigger : Octets) (rest : List Octets := []) : Octets := group type.toNat ([urrId n, ie 104 [0, 0, 0, sequence], ie 63 trigger] ++ rest)
/-- The three counters of a Volume Measurement. -/
def measured : Octets := ie 66 ([7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5)

/-- Usage reports: for a threshold, around monitoring times, before and after QoS enforcement, for the start of traffic, on a query; then a deletion with reports that are not answered and others that do not fit. -/
def usageReportScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.supports .partialSuccess true), goes "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 (nodeId 1), startedAt 1, ie 89 allCpFeatures]),
  establish 1 7 [pdr 1 9 [fromSide 1, fromAddress 2] [farId 1, urrId 1, urrId 2, urrId 3], far 1 2 [group 4 [towards 0, headerTo 1]], urr 1 2 [2, 0, 0] [ie 31 (volume 9), ie 33 [1, 2, 3, 4]], urr 2 2 [2, 0, 0] [ie 31 (volume 9), ie 100 [1]], urr 3 4 [16, 0, 0]], established 1 7 9,
  report 2 7 [ie 39 [2], usageOfUrr 80 1 0 [2, 0, 0] [measured], usageOfUrr 80 2 0 [2, 0, 0] [measured, ie 90 [8]], usageOfUrr 80 2 1 [2, 0, 0] [measured, ie 90 [4]], usageOfUrr 80 3 0 [16, 0, 0]], reported 2 9,
  report 3 7 [ie 39 [2], usageOfUrr 80 1 1 [0, 16, 0] [measured, ie 90 [1]], usageOfUrr 80 1 2 [0, 16, 0] [measured, ie 90 [1]], usageOfUrr 80 1 3 [0, 16, 0] [measured, ie 90 [2]]], reported 3 9,
  modify 4 9 [group 77 [urrId 1], ie 125 [0, 0, 0, 5]], modified 4 7 [causeIs 1, usageOfUrr 78 1 4 [128, 0, 0] [measured, ie 125 [0, 0, 0, 5]]],
  report 4 7 [ie 39 [2], usageOfUrr 80 1 5 [2, 0, 0] [measured]], remove 5 9, does "upf" (.leavesReports 3), removed 5 7 [causeIs 2, ie 126 [0, 3], ie 318 [1]],
  does "smf" (.handles .deletesTheSession [.moreToCome, .lastReportSeen] true), does "smf" (.handles .waitsBeforeDeleting [.pendingTold] true), does "smf" (.handles .modifiesAfterTheReport [.urrReported] true), does "smf" (.handles .countsRedundantInTheQuota [] false), does "upf" (.sentRemaining { total := 3, announced := [128, 0], infos := [[128, 0], [0, 3]] }), does "upf" (.sentRemaining { deletion := true, total := 3, announced := [128, 0], infos := [[128, 0], [0, 3]], last := [false, true] })])

/-- How a UP function measures, when it reports, and what it goes on with. -/
def measuringScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.reachesLimit { measure := .volume, quota := true, other := true, reported := true }), does "upf" (.handlesWithoutQuota { event := .exhausted, quotaFar := true, fate := .quotaFar }), does "upf" (.takesLimit ⟨100, 10, 30, 90⟩), does "upf" (.movesThreshold ⟨100, 30, none, 70⟩), does "upf" (.metersTime ⟨.idle, 10, [0, 4, 30], 100, 24⟩),
  does "upf" (.handles .appliesTheNormalFar [.nonZeroQuota, .bufferedByQuotaFar] true), does "upf" (.handles .comparesAfterEnforcement [] true), does "upf" (.handles .startsTimeMetering [.firstPacket] true), does "upf" (.handles .reportsSoonAfterTheMonitoringTime [.monitoringTimePassed] true), does "upf" (.handles .discardsTheEndMarker [] true), does "upf" (.handles .continues [.urrReported] true), does "upf" (.handles .keepsTheUrr [.lastPdrRemoved] true), does "upf" (.handles .usesTheOldDefinition [] true), does "upf" (.handles .countsRedundantPackets [] false),
  does "upf" (.findsUsage { causes := [.holdingTime], inactive := true, reported := true, trigger := [8, 0, 0] }), does "upf" (.findsUsage { causes := [.linkedReport], reported := true, trigger := [0, 4, 0] }), does "upf" (.goesOnAfterReport { reported := 30, provisioned := some 100, running := 100, quota := some 200, count := 0, threshold := some 70, quotaAfter := some 170 }), does "upf" (.limitsReports { received := some 3, sent := 3, active := false }), does "upf" (.countsPool { counts := [[10, 2], [5, 1]], usage := 25 }), does "upf" (.countsPool { counts := [[10, 2], [5, 1]], usage := 25, quota := some 20, reported := true, stopped := true })])

/-! ## Forwarding, buffering, QoS and multi-access -/

/-- The uplink of a PDU session with redundant transmission: a PDR with the F-TEIDs of both tunnels, and a FAR that forwards and has EDRT. -/
def eliminationScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 7 [pdr 1 9 [fromSide 0, fteidIs 1, group 255 [fteidIs 2]] [farId 1], group 3 [farId 1, ie 44 [2, 1], group 4 [towards 1]]], established 1 7 9])

/-- FARs that forward, buffer and duplicate, all with one BAR; reports on downlink data; a change of the BAR in a response; a request accepted in part, and one refused to a CP function without PSUCC. -/
def forwardingModelScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "smf2" "upf2" .n4 3 [0xa4] ++ [
  establish 1 7 [pdr 1 9 [fromSide 0, chosenAs 1] [ie 95 [0], farId 1], pdr 2 9 [fromSide 1, fromAddress 2] [farId 2], far 1 18 [group 4 [towards 1], group 5 [towards 4, headerTo 5], barId 1],
    far 2 12 [group 4 [towards 0, headerTo 1], barId 1], group 85 [barId 1, ie 347 [1]]], established 1 7 9,
  does "upf" (.treatsPacket { asked := [18, 0], treatments := [.duplicates, .forwards], forwarding := true, duplicating := true }), does "upf" (.seesArrival { flag := .nocp, firstOfFar := false, firstOfFlow := true, firstOfService := true, notified := true }), does "upf" (.handles .enrichesTheHeader [] true),
  report 2 7 [ie 39 [1], group 83 [pdrId 2, ie 45 [6, 5, 0, 90]]], goes "smf" "upf" (sessionMessage .sessionReportResponse 9 2 [causeIs 1, group 12 [barId 1, ie 47 [33], ie 48 [9]]]),
  does "upf" (.delaysNotification ⟨100, 104⟩), does "upf" (.handles .discardsBeyondTheSuggestedCount [.moreThanTheSuggestedCount] true), does "upf" (.handles .ordersTheServiceInformation [.severalPdrsReported] true), does "upf" (.handles .copiesTheDscpIntoThePpi [.pagedByPolicy] true), does "upf" (.handles .stopsBuffering [.newInstruction] true), does "smf" (.handles .keepsTheBufferingTime [.upBuffersForLong, .longBufferingAsked, .wantsFurtherReports] true),
  modify 3 9 [pdr 3 9 [fromSide 1, fromAddress 3] [farId 2, ie 106 [97]]], does "upf" (.handled false), does "upf" (.couldNotApply 0 3), does "upf" (.couldAcceptPart true), modified 3 7 [causeIs 3, group 272 [ie 114 [0, 0, 3], causeIs 73]], does "smf" (.handles .findsTheFailedRules [] true),
  opens "smf2" "upf2" 1 7 [pdr 1 9 [fromSide 0, chosenAs 1] [farId 1], far 1 1], does "upf2" (.handled false), does "upf2" (.couldNotApply 0 1), goes "upf2" "smf2" (sessionMessage .sessionEstablishmentResponse 7 1 [ie 60 (nodeId 4), causeIs 73, ie 114 [0, 0, 1]])])

/-- An MA PDU session with two steering functionalities, Reflective QoS and QoS monitoring; then the end of Reflective QoS and of an event. And a combined SGW/PGW. -/
def steeringScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "sgw-pgw-c" "sgw-pgw-u" .sxb 3 ++ [
  does "upf" (.handles .supportsTheMar [.atsssSupported] true), does "upf" (.handles .distributesByTheMar [] true), does "upf" (.handles .choosesItsPercentages [.autonomousBalance] true), does "upf" (.handles .takesTheWeightsAsDefault [.autonomousBalance, .weightsGiven] true), does "ue" (.handles .tellsItsSplit [.ueAssistance] true),
  establish 1 7 [pdr 1 9 [fromSide 1, fromAddress 2, anApplication] [marId 1, qerId 1], pdr 2 10 [fromSide 1, fromAddress 2] [marId 2, qerId 1], pdr 3 9 [fromSide 0, chosenAs 1, ie 124 [1]] [ie 95 [0], farId 3],
    far 1 2 [group 4 [towards 0, headerTo 1]], far 2 2 [group 4 [towards 0, headerTo 2]], far 3 2 [group 4 [towards 1]], qer 1 [ie 124 [1], ie 123 [1]], urr 1 2 [2, 0, 0],
    mar 1 1 1 [group 166 [farId 1, urrId 1], group 167 [farId 2]], mar 2 0 2 [group 166 [farId 1, ie 173 [60]], group 167 [farId 2, ie 173 [40]]], srr 1 [ie 216 [1], ie 242 [1], ie 295 [1]], srr 2 [ie 242 [1], ie 389 [1]]],
  wants .qosEnforced [1, 2], wants .reflectiveQos [1, 2], wants .multiAccess [1, 2], wants .separateSteering [1, 2] [1, 0], wants .directReporting [1], wants .collectedMeasurements [2], established 1 7 9,
  modify 2 9 [group 14 [qerId 1, ie 123 [0]], group 213 [srrId 1, ie 242 []]], wants .noReflectiveQos [1, 2], wants .eventsStopped [1] [0, 242], modified 2 7,
  modify 3 9 [group 9 [pdrId 3, group 2 [fromSide 0, chosenAs 1]]], wants .noVerification [3], modified 3 7, does "upf" (.handles .detectsAStoppedEvent [] false), does "upf" (.handles .reportsToTheCpFunction [] true),
  does "sgw-pgw-c" (.handles .servesBothGateways [.combinedSxaSxb] true), does "sgw-pgw-u" (.handles .supportsBothGateways [.combinedSxaSxb] true)])

/-! ## Policy and charging control -/

/-- Service data flows with their QoS flow, gate, QoS, usage, redirection and steering in 5GC; the marking of downlink traffic by a TDF and a PGW. -/
def policyScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "tdf-c" "tdf-u" .sxc 3 ++ pair "pgw-c" "pgw-u" .sxb 5 ++ [
  establish 1 7 [pdr 1 1 [fromSide 1, fromAddress 2, anApplication] [farId 1, qerId 1, qerId 2, urrId 1], pdr 2 2 [fromSide 0, chosenAs 1, fromAddress 2, anApplication, ie 124 [5]] [ie 95 [0], farId 2, qerId 1, qerId 2, urrId 1],
    pdr 3 3 [fromSide 0, chosenAs 1, ie 24 [98]] [farId 3, qerId 2], pdr 4 4 [fromSide 0, chosenAs 1, ie 24 [99]] [farId 4, qerId 2], pdr 5 5 [fromSide 0, chosenAs 1, ie 24 [100]] [farId 5, qerId 2],
    pdr 6 6 [fromSide 0, chosenAs 1, ie 24 [101]] [farId 5, qerId 2], pdr 7 7 [fromSide 0, chosenAs 1, ie 24 [102]] [farId 6, qerId 2], pdr 8 8 [fromSide 2, fromAddress 2] [farId 2, qerId 2],
    far 1 2 [group 4 [towards 0, headerTo 1]], far 2 2 [group 4 [towards 1]], far 3 2 [group 4 [towards 0, ie 38 [2, 0, 1, 97]]], far 4 2 [group 4 [towards 1, ie 38 [0, 0, 1, 97]]], far 5 2 [group 4 [towards 2, ie 41 [2, 97, 98]]],
    far 6 2 [group 4 [towards 1, ie 84 [16, 0, 10, 9, 0, 1]]], qer 1 [ie 124 [5]], qer 2 [ie 26 (octets 5 100 ++ octets 5 100)], urr 1 2 [2, 0, 0] [ie 31 (volume 9)]],
  wants .serviceDetection [1, 2], wants .flowMapping [1] (5 :: endpoint 1), wants .flowVerified [2] [5], wants .gating [1, 2] [0], wants .sessionQos [1, 2, 3, 4, 5, 6, 7, 8], wants .sharedQos [1, 2], wants .usagePerKey [1, 2] [0, 0, 0, 1],
  wants .httpRedirection [3], wants .otherRedirection [4], wants .configuredRedirection [5] [2, 97, 98], wants .steeringByPolicy [6] [97, 98], wants .steeringByAddress [7] [10, 9, 0, 1], wants .fromServiceLan [8],
  does "smf" (.mapsPrecedences ⟨[[1, 100], [2, 200]]⟩), does "smf" (.measuresKeys ⟨[[1, 1], [2, 2]]⟩), established 1 7 9,
  does "upf" (.usesGate ⟨0, some 1, [[0], [4]], true⟩), does "upf" (.usesRate ⟨0, some 1, 100, 200, 100⟩), does "upf" (.handles .supportsTheRedirection [.redirectionNeeded] true), does "upf" (.handles .enforcesThePolicy [] true), does "upf" (.handles .dropsTheUnmatched [.ethernetSession] true),
  opens "tdf-c" "tdf-u" 1 7 [pdr 1 1 [fromSide 1, fromAddress 2, anApplication] [farId 1, qerId 1], far 1 2 [group 4 [towards 0]], qer 1 [ie 97 [1, 40, 252]]], does "tdf-c" (.wants .applicationMarking [1] [40, 252]), opened "tdf-c" "tdf-u" 1 7 9,
  does "tdf-u" (.handles .marksTheDscp [.markingProvisioned] true), does "tdf-u" (.handles .marksTheInnerHeader [.tunnelled] true), asks "tdf-c" "tdf-u" 2 9 [group 18 [qerId 1]], does "tdf-c" (.wants .noFlowMarking [1] []), agrees "tdf-c" "tdf-u" 2 7,
  opens "pgw-c" "pgw-u" 1 7 [pdr 1 1 [fromSide 1, fromAddress 2, ie 23 [2, 0, 40, 252]] [farId 1, qerId 1], far 1 2 [group 4 [towards 0, headerTo 1]], qer 1 [ie 97 [2, 1, 7]]],
  does "pgw-c" (.wants .serviceClassMarking [1] [1, 7]), does "pgw-c" (.wants .markedTraffic [1] [40, 252]), does "pgw-c" (.wants .bearerMapping [1] (endpoint 1))])

/-- Predefined rules, quotas, application reporting, transport level marking and a deferred rule in 5GC; unsolicited reporting by a TDF. -/
def ruleUseScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "tdf-c" "tdf-u" .sxc 3 ++ [
  establish 1 7 [pdr 1 1 [fromSide 1, fromAddress 2, anApplication] [farId 1, urrId 1], pdr 2 2 [fromSide 1, fromAddress 2, ie 24 [98]] [ie 108 [128, 0, 0, 1], ie 81 [128, 0, 0, 1]], pdr 3 3 [fromSide 1, fromAddress 2, ie 24 [99]] [farId 1, urrId 2, ie 163 [0, 0, 0, 9]],
    pdr 4 4 [fromSide 0, chosenAs 1] [farId 2, ie 106 [97]], far 1 2 [group 4 [towards 0, headerTo 1, ie 30 [40, 252]]], far 2 2 [group 4 [towards 1]], far 3 1, urr 1 2 [2, 1, 0] [ie 73 (volume 90), ie 31 (volume 80), ie 33 [1, 2, 3, 4]],
    urr 2 4 [48, 0, 0] [ie 148 [0, 0, 0, 0], farId 3]],
  wants .predefinedPccRule [1] [0, 0, 0, 1], wants .quotaCharging [1] [5], wants .tariffChange [1] [1, 2, 3, 4], wants .applicationReporting [3] [3], wants .transportMarking [1] [40, 252], wants .deferredRule [3] [0, 0, 0, 9, 0, 0, 0, 0], established 1 7 9,
  does "smf" (.handles .takesTheReport [] true), does "smf" (.handles .redirectsTheTraffic [.finalQuotaReached] true), does "smf" (.handles .followsTheSdfHandling [] true), does "smf" (.handles .asksForTheIncomingMarking [.anchorMarks] true), does "upf" (.handles .enforcesThePredefined [] true), does "upf" (.handles .keepsAnHttpPacket [.httpAtTheQuota] true), does "upf" (.handles .marksTheTransport [.markingProvisioned] true), does "upf" (.handles .keepsTheInactivePdr [] true),
  does "upf" (.statusOfPdr ⟨some 10, some 20, 15, true⟩), does "upf" (.reportsApplication { start := true, report := ie 81 [0, 0, 0, 1] ++ ie 63 [16, 0, 0] ++ ie 68 (ie 24 [97] ++ ie 91 [49] ++ ie 92 [1, 0, 1, 97]) }), report 2 7 [ie 39 [2], group 80 [ie 81 [128, 0, 0, 1], ie 104 [0, 0, 0, 0], ie 63 [2, 0, 0], measured]], reported 2 9,
  modify 3 9 [group 9 [pdrId 4, ie 107 [97]], group 17 [ie 81 [128, 0, 0, 1]], group 10 [farId 1, group 11 [ie 30 [48, 252]]]], wants .namedRulesOff [4] [97], wants .numberedRulesOff [2147483649] [6], modified 3 7,
  modify 4 9 [pdr 5 5 [fromSide 1, fromAddress 2, ie 24 [100]] [ie 106 [97], ie 108 [128, 0, 0, 2]]], modified 4 7 [causeIs 73, ie 114 [0, 0, 5]],
  does "tdf-c" (.handles .keepsTheChargingRequirements [] true), opens "tdf-c" "tdf-u" 1 7 [pdr 1 1 [fromSide 0, anApplication] [farId 1, urrId 1], far 1 2 [group 4 [towards 1]], urr 1 4 [48, 0, 0]], does "tdf-c" (.wants .unsolicitedReporting [1] [])])

/-- Rate controls in 5GC and in EPC, a move between them, the release of the session, and two QoS differentiations for IPsec child SAs. -/
def rateScenario : List Event := course (pair "smf" "upf" .n4 1 ++ pair "pgw-c" "pgw-u" .sxb 3 ++ [
  establish 1 7 [pdr 1 1 [fromSide 1, fromAddress 2] [farId 1, qerId 1, qerId 2], pdr 2 2 [fromSide 0, chosenAs 1] [farId 2, qerId 2], pdr 3 3 [fromSide 0, chosenAs 2] [farId 2], far 1 2 [group 4 [towards 0, headerTo 1]], far 2 2 [group 4 [towards 1]],
    qer 1 [ie 94 [2, 0, 0, 9]], qer 2 [ie 94 [3, 0, 0, 9, 0, 0, 9], ie 251 [1]]],
  wants .packetRate [1, 2], wants .servingPlmnRate [1] [0, 0, 9], wants .smallDataRate [1, 2], wants .bothRates [1], wants .interworkingTunnels [3] [0, 0, 0, 2], established 1 7 9,
  does "upf" (.limitsPacket ⟨10, some 2, 12, true⟩), does "upf" (.usesRateStatus ⟨some 3, true, true⟩), does "smf" (.handles .startsApnControl [.movedToEpc, .apnControlRequired] true), modify 2 9 [group 263 [qerId 2], group 14 [qerId 2, ie 94 [3, 0, 0, 5, 0, 0, 5]]], wants .sameQerAfterMove [1, 2], modified 2 7,
  remove 3 9, removed 3 7 [causeIs 1, group 252 [qerId 2, ie 193 [1, 0, 3, 0, 0, 0, 9]]],
  opens "pgw-c" "pgw-u" 1 7 [pdr 1 1 [fromSide 1, fromAddress 2] [farId 1, qerId 1], far 1 2 [group 4 [towards 0, headerTo 1]], qer 1 [ie 28 [0, 0, 0, 1], ie 94 [3, 0, 0, 9, 0, 0, 9], ie 251 [1]]], does "pgw-c" (.wants .apnRate [1] []),
  establish 4 8 [pdr 1 1 [fromSide 1, fromAddress 3, anApplication] [farId 1, qerId 1], pdr 2 2 [fromSide 1, fromAddress 3, ie 24 [98]] [farId 1, urrId 1], far 1 2 [group 4 [towards 0, headerTo 1, ie 30 [40, 252]]], qer 1, urr 1 4 [16, 0, 0]],
  wants .ipsecTraffic [1] [1], wants .ipsecTraffic [2] [0], established 4 8 10])

/-! ## Ethernet -/

def withEthertype (o : Octets) : Octets := group 132 [ie 136 o]
/-- Address resolution by the SMF and by the UPF, MAC addresses, VLAN tags, and the relocation of the anchor. -/
def ethernetScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 7 [ie 113 [5], pdr 1 1 [fromSide 0, chosenAs 1, withEthertype [8, 6]] [ie 95 [0], farId 1], pdr 2 2 [fromSide 0, chosenAs 1, anApplication] [ie 95 [0], farId 1], pdr 3 3 [fromSide 0, chosenAs 2, withEthertype [8, 6]] [ie 95 [0], farId 2],
    pdr 4 4 [fromSide 0, chosenAs 2, anApplication] [ie 95 [0], farId 2], pdr 5 5 [fromSide 0, chosenAs 1] [ie 95 [0], farId 3, urrId 1], pdr 6 6 [fromSide 1, ie 142 [1], group 132 [ie 134 [4, 0, 7]]] [farId 4],
    pdr 7 7 [fromSide 1, ie 142 [1], group 132 [ie 135 [4, 0, 9]]] [ie 95 [7], farId 4], pdr 8 8 [fromSide 1, ie 142 [1], group 132 [ie 134 [4, 0, 7], ie 135 [4, 0, 9]]] [ie 95 [7], farId 4],
    far 1 2 [group 4 [towards 3, headerTo 9]], far 2 2 [group 4 [towards 0, ie 137 [3]]], far 3 2 [group 4 [towards 1, ie 84 [128, 0, 4, 0, 9]]], far 4 2 [group 4 [towards 0, headerTo 1]], urr 1 4 [0, 8, 0] [ie 146 [0, 0, 0, 60]]],
  wants .ethernetSession [1], wants .arpToSmf [1], wants .neighbourToSmf [2], wants .arpByUpf [3], wants .neighbourByUpf [4], wants .macReporting [5], wants .allowedTags [6] [1], wants .vlanHandling [5, 7] [2], wants .vlanHandlingAndTags [8], established 1 7 9,
  does "upf" (.comparesSessionTraffic ⟨false, true, true, true⟩), does "upf" (.comparesTag ⟨[1, 5, 0], 5, true, 77, true⟩), does "upf" (.checksTag ⟨[7, 8], some 7, true⟩), does "upf" (.handles .forwardsAddressResolution [.redirectedToSmf] true), does "upf" (.handles .reportsMacAddresses [.newAddress] true), does "smf" (.handles .answersForTheCache [.redirectedToSmf] true),
  modify 2 9 [group 9 [pdrId 5, ie 81 []], group 254 [ie 144 [1]]], wants .macReportingOff [5], modified 2 7, does "upf" (.handles .associatesTheAddresses [] true), does "upf" (.handles .updatesTheSwitches [] true)])

end FiveG.Pfcp
