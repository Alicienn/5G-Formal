import FiveG.Pfcp.AssociationRelease
import FiveG.Pfcp.NodeReports
import FiveG.Pfcp.PfdManagement
import FiveG.Pfcp.Throttling

/-! Courses of events for the subjects of the PFCP node related procedures: in each, many rules are at work and none is broken. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Writing a course: one event each millisecond, numbered from 1 -/

/-- Differs: FiveG.Ngap.inOrder, which is in the scenarios of NGAP, that PFCP does not import -/
def course (l : List (Nat → Event)) : List Event := l.zipIdx.map fun (f, i) => f (i + 1)
def does (node : String) (a : PfcpAct) (n : Nat) : Event := say n (n * 1000) node a
def goes (source target : String) (m : Message) (n : Nat) : Event := passes n (n * 1000) source target m

/-- The Node ID with the IPv4 address 10.0.0.n. -/
def nodeId (n : UInt8) : Octets := [0, 10, 0, 0, n]
def startedAt (n : Nat) : Octets := ie 96 (octets 4 n)
def causeIs (n : UInt8) : Octets := ie 19 [n]
/-- EPFAR, MPAS and UIAUR; LOAD and OVRL besides; PAPFD besides. -/
def cpFeatures : Octets := [0xa4]
def cpFeaturesWithControl : Octets := [0xa7]
def cpFeaturesWithPfds : Octets := [0xa4, 0x04]
/-- PFDM, EPFAR, MPAS, RESPS, UN6DM; PAPFD besides. -/
def upFeatures : Octets := [0x20, 0x80, 0, 1, 0, 0x20, 0, 0, 0, 2]
def upFeaturesWithPfds : Octets := upFeatures ++ [0x40]
def smfConfig : PfcpConfig := { side := .cp, nodeId := nodeId 1, startTime := 1, features := cpFeatures }
def upfConfig : PfcpConfig := { side := .up, nodeId := nodeId 2, startTime := 2, features := upFeatures }

/-! ## Requests, responses and causes -/

/-- A heartbeat before any association; a setup in version 2, refused, then in version 1; a heartbeat of another entity of the SMF; an update for an unknown Node ID; a report; PFDs; the release. -/
def exchangeScenario : List Event := course [
  does "smf" (.configured smfConfig), does "smf-b" (.configured smfConfig), does "upf" (.configured upfConfig),
  goes "smf-b" "upf" (nodeMessage .heartbeatRequest 1 [startedAt 1]), goes "upf" "smf-b" (nodeMessage .heartbeatResponse 1 [startedAt 2]),
  goes "smf" "upf" (compose 0x40 5 none [0, 0, 1] 0 (ie 60 (nodeId 1) ++ startedAt 1)), goes "upf" "smf" (compose 0x20 11 none [0, 0, 1] 0),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 2 [ie 60 (nodeId 1), startedAt 1, ie 89 cpFeatures, ie 180 [0, 1, 97]]), does "smf" (.sentFor .setUpAssociation), does "upf" (.handled true),
  goes "upf" "smf" (nodeMessage .associationSetupResponse 2 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 upFeatures, ie 354 [1]]),
  goes "smf-b" "upf" (nodeMessage .heartbeatRequest 3 [startedAt 1]), goes "upf" "smf-b" (nodeMessage .heartbeatResponse 3 [startedAt 2]),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 4 [ie 60 (nodeId 9)]), does "smf" (.sentFor .modifyAssociation), does "upf" (.handled false),
  goes "upf" "smf" (nodeMessage .associationUpdateResponse 4 [ie 60 (nodeId 2), causeIs 72]),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 1 [ie 60 (nodeId 2), ie 101 [1], group 102 [ie 103 [2, 10, 0, 0, 7]]]), does "upf" (.sentFor .reportNodeInformation), does "smf" (.handled true),
  goes "smf" "upf" (nodeMessage .nodeReportResponse 1 [ie 60 (nodeId 1), causeIs 1]), does "upf" (.believesDone true),
  goes "smf" "upf" (nodeMessage .pfdManagementRequest 5 []), does "smf" (.sentFor .provisionPfds), does "upf" (.handled true), goes "upf" "smf" (nodeMessage .pfdManagementResponse 5 [causeIs 1]), does "smf" (.believesDone true),
  goes "smf" "upf" (nodeMessage .associationReleaseRequest 6 [ie 60 (nodeId 1)]), does "smf" (.sentFor .endAssociation), goes "upf" "smf" (nodeMessage .associationReleaseResponse 6 [ie 60 (nodeId 2), causeIs 1]),
  does "smf" .settled, does "upf" .settled]

/-! ## Associations -/

def driftControl : Octets := group 203 [ie 204 [1], ie 206 [5], ie 207 (octets 8 100)]

/-- A setup with clock drift reporting, a session, new N6 protocols and pools of the UPF, an end of the drift reports, and a second setup that keeps one of two sessions. -/
def associationScenario : List Event := course [
  does "smf" (.configured smfConfig), does "upf" (.configured { upfConfig with setsUpWith := ["smf"] }), does "upf" (.fact .ipups true),
  does "smf" (.learnsInterfaces .localConfiguration), does "smf" (.looksUp "upf" true),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 (nodeId 1), startedAt 1, ie 89 cpFeatures, ie 180 [0, 1, 97], driftControl]), does "smf" (.elementTrue 180 true), does "smf" (.sentFor .setUpAssociation),
  does "upf" (.storesIdentifier "smf" (nodeId 1)), does "upf" (.handled true),
  goes "upf" "smf" (nodeMessage .associationSetupResponse 1 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 upFeatures, ie 184 [2], ie 354 [1]]), does "smf" (.storesIdentifier "upf" (nodeId 2)),
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 2 [ie 60 (nodeId 1), ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], group 1 [ie 56 [0, 1], ie 29 [0, 0, 0, 1], group 2 [ie 20 [0]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [1, 0]]]),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 7 2 [ie 60 (nodeId 2), causeIs 1, ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 9, 10, 0, 0, 2]]),
  does "upf" (.sessionSet { id := 1, peer := "smf", cpSeid := 7, upSeid := 9, cpAddress := [10, 0, 0, 1] }), does "upf" (.sessionSet { id := 2, peer := "smf", cpSeid := 8, upSeid := 10, cpAddress := [10, 0, 0, 9] }),
  does "upf" (.fact .n6ProtocolsChanged true), does "upf" (.fact .poolsConfigured true),
  goes "upf" "smf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 2), group 233 [ie 177 [0, 1, 65], ie 177 [0, 1, 66]], ie 354 [3]]), does "smf" (.handled true),
  does "smf" (.holdsElement "upf" 354 [[3]]), goes "smf" "upf" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 1), causeIs 1]),
  does "smf" (.fact .clockDriftToModify true), goes "smf" "upf" (nodeMessage .associationUpdateRequest 3 [ie 60 (nodeId 1), ie 203 []]), does "smf" (.sentFor .modifyAssociation),
  does "upf" (.handled true), does "upf" (.measures 203 false), goes "upf" "smf" (nodeMessage .associationUpdateResponse 3 [ie 60 (nodeId 2), causeIs 1]),
  does "smf" (.looksUp "upf" true), goes "smf" "upf" (nodeMessage .associationSetupRequest 4 [ie 60 (nodeId 1), startedAt 1, ie 89 cpFeatures, ie 180 [0, 1, 97], group 183 [ie 185 [2, 10, 0, 0, 1]]]),
  does "upf" (.handled true), does "upf" (.sessionsHeld "smf" [1]), does "upf" (.sessionGone 2), does "upf" (.fact .sessionsRetained true),
  goes "upf" "smf" (nodeMessage .associationSetupResponse 4 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 upFeatures, ie 184 [3], ie 354 [3]]), does "upf" .settled]

/-- Three releases. The SMF prepares the one of `upf`, which reports its usage and says so; `upf2` asks for one with a graceful period, in which the SMF collects the last reports; the one that `upf3` asks for does not come, and it releases by itself. -/
def releaseScenario : List Event := course [
  does "smf" (.configured smfConfig), does "upf" (.configured upfConfig), does "upf2" (.configured { upfConfig with nodeId := nodeId 3 }), does "upf3" (.configured { upfConfig with nodeId := nodeId 4 }),
  does "smf" (.associated "upf" (nodeId 2) cpFeatures upFeatures), does "smf" (.associated "upf2" (nodeId 3) cpFeatures []), does "smf" (.associated "upf3" (nodeId 4) cpFeatures []),
  does "smf" (.sessionSet { id := 1, peer := "upf", cpSeid := 7, upSeid := 9 }), does "upf" (.sessionSet { id := 1, peer := "smf", cpSeid := 7, upSeid := 9, usageLeft := true }),
  does "smf" (.sessionSet { id := 2, peer := "upf2", cpSeid := 8, upSeid := 10, finalReportWanted := true }),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 1), ie 162 [1]]), does "upf" (.handled true), goes "upf" "smf" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 2), causeIs 1]),
  goes "upf" "smf" (sessionMessage .sessionReportRequest 7 1 [ie 39 [2]]), goes "smf" "upf" (sessionMessage .sessionReportResponse 9 1 [causeIs 1]),
  goes "upf" "smf" (nodeMessage .associationUpdateRequest 2 [ie 60 (nodeId 2), ie 111 [2]]), does "smf" (.handled true), goes "smf" "upf" (nodeMessage .associationUpdateResponse 2 [ie 60 (nodeId 1), causeIs 1]),
  does "upf" (.associationHeld "smf" true), does "upf" .settled,
  goes "smf" "upf" (nodeMessage .associationReleaseRequest 2 [ie 60 (nodeId 1)]), does "upf" (.associationHeld "smf" false), does "upf" (.sessionsHeld "smf" []), does "upf" (.sessionGone 1),
  goes "upf" "smf" (nodeMessage .associationReleaseResponse 2 [ie 60 (nodeId 2), causeIs 1]), does "smf" (.sessionsHeld "upf" []), does "smf" (.sessionGone 1),
  goes "upf2" "smf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 3), ie 111 [1], ie 112 [2]]), does "smf" (.handled true), goes "smf" "upf2" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 1), causeIs 1]),
  does "upf2" (.associationHeld "smf" true), does "upf2" (.releasesLocally "smf" false),
  goes "smf" "upf2" (sessionMessage .sessionDeletionRequest 10 3 []), goes "upf2" "smf" (sessionMessage .sessionDeletionResponse 8 3 [causeIs 1]),
  goes "smf" "upf2" (nodeMessage .associationReleaseRequest 4 [ie 60 (nodeId 1)]), goes "upf2" "smf" (nodeMessage .associationReleaseResponse 4 [ie 60 (nodeId 3), causeIs 1]),
  goes "upf3" "smf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 4), ie 111 [1], ie 112 [1]]), does "smf" (.handled true), goes "smf" "upf3" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 1), causeIs 1]),
  does "upf3" (.releaseExpires "smf"), does "upf3" (.releasesLocally "smf" true)]

/-! ## Load and overload control -/

def loadIs (number metric : UInt8) : List Octets := [ie 52 [0, 0, 0, number], ie 53 [metric]]
/-- For the Node ID, valid during four seconds. -/
def reductionIs (number metric : UInt8) : List Octets := [ie 52 [0, 0, 0, number], ie 53 [metric], ie 55 [2], ie 110 [1]]
def usageIs : List Octets := [ie 52 [0, 0, 0, 1], ie 53 [50], ie 268 [0, 0, 0, 100], ie 22 [97], ie 269 [0, 60]]

/-- An overloaded UPF tells its load and the reduction that it wants, then a new load with the same reduction, and the usage of its addresses; it restarts and counts from 1 again. -/
def controlScenario : List Event := course [
  does "smf" (.configured { smfConfig with features := cpFeaturesWithControl, loadControl := true, overloadControl := true }), does "upf" (.configured { upfConfig with loadControl := true, overloadControl := true }),
  does "upf2" (.configured { upfConfig with nodeId := nodeId 3, loadControl := true }), does "smf" (.associated "upf" (nodeId 2) cpFeaturesWithControl upFeatures),
  does "smf" (.supports .lossAlgorithm true), does "smf" (.supports .setupByCp true), does "smf" (.supports .setupByUp true), does "upf" (.supports .loadMetric true), does "upf" (.supports .periodOfValidity true), does "upf2" (.supports .overloadControl false),
  does "upf" (.computes .load 20), does "upf" (.overloadIs .present), does "upf" (.computes .overload 30), does "upf" (.fact .overloadForNode true), does "upf" (.includesWhen .load .everyMessage),
  goes "upf" "smf" (sessionMessage .sessionReportRequest 7 1 [ie 39 [1], group 83 [ie 56 [0, 1]], group 51 (loadIs 7 20), group 54 (reductionIs 3 30)]),
  does "upf" (.sentOnlyToCarry .load false), does "upf" (.sentOnlyToCarry .overload false), does "upf" (.calculationCosts .overload false false), does "upf" (.generatedAt .load 7), does "upf" (.elementTrue 53 true),
  does "upf" (.includesParameter .load false false true), does "upf" (.includesParameter .overload true true true),
  does "smf" (.holdsInformation .load (loadIs 7 20).flatten), does "smf" (.holdsInformation .overload (reductionIs 3 30).flatten), does "smf" (.linksTo .load .nodeId), does "smf" (.linksTo .overload .nodeId),
  does "smf" (.usesParameters .overload [53, 55, 110]), does "smf" (.actsOn .load true), does "smf" (.mitigatesFor .load false), does "smf" (.relies .overload "upf" true),
  goes "smf" "upf" (sessionMessage .sessionReportResponse 9 1 [causeIs 1]),
  does "upf" (.computes .load 60), does "upf" (.advertisesVariation .load false false), does "upf" (.enoughVariation .load true true), does "upf" (.adjustsReduction true),
  goes "upf" "smf" (sessionMessage .sessionReportRequest 7 2 [ie 39 [1], group 83 [ie 56 [0, 1]], group 51 (loadIs 8 60), group 54 (reductionIs 3 30)]), does "upf" (.propagates .load true),
  does "smf" (.takesAsChanged .load true), does "smf" (.takesAsChanged .overload false), does "smf" (.discards .overload true), does "smf" (.holdsInformation .load (loadIs 8 60).flatten), does "smf" (.holdsInformation .overload (reductionIs 3 30).flatten),
  goes "smf" "upf" (sessionMessage .sessionReportResponse 9 2 [causeIs 1]),
  does "upf" (.computes .addressUsage 50), does "upf" (.fact .usageReportingSupported true), goes "upf" "smf" (nodeMessage .associationUpdateRequest 3 [ie 60 (nodeId 2), group 267 usageIs]),
  does "smf" (.holdsInformation .addressUsage usageIs.flatten), does "smf" (.relies .addressUsage "upf" true), does "smf" (.handled true), goes "smf" "upf" (nodeMessage .associationUpdateResponse 3 [ie 60 (nodeId 1), causeIs 1]),
  does "upf" .settled, does "upf" (.restarted 9), does "smf" (.associated "upf" (nodeId 2) cpFeaturesWithControl upFeatures), does "upf" (.computes .load 10),
  goes "upf" "smf" (sessionMessage .sessionReportRequest 7 1 [ie 39 [1], group 83 [ie 56 [0, 1]], group 51 (loadIs 1 10)]), does "smf" (.holdsInformation .load (loadIs 1 10).flatten), goes "smf" "upf" (sessionMessage .sessionReportResponse 9 1 [causeIs 1])]

/-- A session related message with this priority in its header. -/
def withPriority (kind : MessageKind) (seid sequence priority : UInt8) (elements : List Octets) : Message :=
  compose 0x23 kind.value.toUInt8 (some [0, 0, 0, 0, 0, 0, 0, seid]) [0, 0, sequence] (priority * 16) elements.flatten

/-- An overloaded UPF asks for a tenth less; the SMF throttles. Both use the message priority; `smf2` and `upf2`, of another operator, do not. -/
def throttlingScenario : List Event := course [
  does "smf" (.configured { smfConfig with features := cpFeaturesWithControl, headerPriority := some true, overloadControl := true }), does "upf" (.configured { upfConfig with headerPriority := some true, overloadControl := true }),
  does "smf" (.associated "upf" (nodeId 2) cpFeaturesWithControl upFeatures), does "smf" (.associated "upf2" (nodeId 3) cpFeaturesWithControl upFeatures), does "smf2" (.associated "upf" (nodeId 2) cpFeaturesWithControl upFeatures),
  does "upf" (.overloadIs .present), does "upf" (.computes .overload 10), does "upf" (.adjustsReduction true),
  goes "upf" "smf" (withPriority .sessionReportRequest 7 1 2 [ie 39 [1], group 83 [ie 56 [0, 1]], group 54 (reductionIs 3 10)]), goes "smf" "upf" (withPriority .sessionReportResponse 9 1 2 [causeIs 1]), does "upf" .settled,
  does "smf" (.throttlesWithLoss true), does "smf" (.throttles {}), does "smf" (.throttles { alternative := true, fate := .redirected }), does "smf" (.throttles { related := .emergency, reachableWithout := false }),
  does "smf" (.reduces "upf" 50 5), does "smf" (.spares .priority true), does "smf" (.spares .emergency true), does "smf" (.derivesPriority .arp),
  does "upf" (.prioritizes .headerPriority), does "smf" (.ranks .emergency 0 .other 5), does "smf" (.ranksByBearer [9, 2, 5] 2), does "smf" (.supportsPriority true),
  goes "smf2" "upf" (sessionMessage .sessionModificationRequest 11 5 []), does "upf" (.appliesPriority 8 8), goes "upf" "smf2" (withPriority .sessionModificationResponse 12 5 8 [causeIs 1]),
  goes "smf" "upf2" (withPriority .sessionModificationRequest 13 6 2 []), goes "upf2" "smf" (sessionMessage .sessionModificationResponse 14 6 [causeIs 1]), does "smf" (.appliesPriority 2 8)]

/-! ## Packet Flow Descriptions -/

/-- The PFDs of an Application ID as an element, and as they are held; each PFD is one octet here. -/
def pfdsElement (application : UInt8) (l : Octets) : Octets := group 58 (ie 24 [application] :: l.map fun p => group 59 [ie 61 [p]])
def pfdsHeld (application : UInt8) (l : Octets) : PfdSet := ⟨[application], l.map fun p => ie 61 [p]⟩

/-- PFDs provisioned in the place of others, an application that stops by that; a request that fails, discarded; one that `upf2` accepts in part. -/
def pfdScenario : List Event := course [
  does "smf" (.configured { smfConfig with features := cpFeaturesWithPfds }), does "upf" (.configured upfConfig), does "upf2" (.configured { upfConfig with nodeId := nodeId 3, features := upFeaturesWithPfds }),
  does "smf" (.associated "upf2" (nodeId 3) cpFeaturesWithPfds upFeaturesWithPfds), does "upf" (.supports .pfdManagement true),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 (nodeId 1), startedAt 1, ie 89 cpFeaturesWithPfds, ie 180 [0, 1, 97]]), goes "upf" "smf" (nodeMessage .associationSetupResponse 1 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 upFeatures, ie 354 [1]]),
  does "upf" (.holdsPfds [pfdsHeld 1 [7], pfdsHeld 2 [8]]), does "smf" (.wantsPfds [pfdsHeld 1 [9, 10]]), does "smf" (.fact .pfdToProvision true),
  goes "smf" "upf" (nodeMessage .pfdManagementRequest 2 [pfdsElement 1 [9, 10]]), does "smf" (.sentFor .provisionPfds), does "upf" (.handled true), does "upf" (.holdsPfds [pfdsHeld 1 [9, 10], pfdsHeld 2 [8]]),
  does "upf" (.stopsDetecting true true), does "upf" (.reportsStop true), does "upf" (.appliesPfds "smf" "smf2" true),
  goes "upf" "smf" (nodeMessage .pfdManagementResponse 2 [causeIs 1]), does "smf" (.believesDone true),
  does "smf" (.wantsPfds [pfdsHeld 1 [11], pfdsHeld 3 [12]]), goes "smf" "upf" (nodeMessage .pfdManagementRequest 3 [pfdsElement 1 [11], pfdsElement 3 [12]]),
  does "upf" (.handled false), does "upf" (.holdsPfds [pfdsHeld 1 [9, 10], pfdsHeld 2 [8]]), goes "upf" "smf" (nodeMessage .pfdManagementResponse 3 [causeIs 69, ie 40 [0, 58]]),
  goes "smf" "upf2" (nodeMessage .pfdManagementRequest 4 [pfdsElement 1 [11], pfdsElement 3 [12]]), does "upf2" (.handled false), does "upf2" (.couldAcceptPart true),
  goes "upf2" "smf" (nodeMessage .pfdManagementResponse 4 [causeIs 3, group 397 [ie 24 [3], causeIs 69]]), does "smf" (.treatsAsPartial true)]

/-! ## Reports, and sets of sessions -/

def driftReport (nanoseconds : Nat) : Octets := group 205 [ie 206 [5], ie 209 (octets 8 nanoseconds)]
/-- An FQ-CSID of a PGW-C or SMF. -/
def smfCsid : Octets := ie 65 [1, 10, 0, 0, 1, 0, 5, 2]

/-- Two clock drifts further apart than the threshold; the failure of two paths; the reports of a group of sessions moved to another SMF; the sessions of a part of the SMF deleted. -/
def reportScenario : List Event := course [
  does "smf" (.configured smfConfig), does "upf" (.configured upfConfig), does "smf" (.associated "upf" (nodeId 2) cpFeatures upFeatures),
  does "upf" (.sessionSet { id := 1, peer := "smf", cpSeid := 7, upSeid := 9, groups := [[7]] }),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 1), driftControl]), does "upf" (.handled true), goes "upf" "smf" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 2), causeIs 1]),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 1 [ie 60 (nodeId 2), ie 101 [4], driftReport 50]), does "upf" (.sentFor .reportNodeInformation), does "upf" (.elementTrue 205 true), does "smf" (.handled true),
  goes "smf" "upf" (nodeMessage .nodeReportResponse 1 [ie 60 (nodeId 1), causeIs 1]), does "upf" (.believesDone true),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 2 [ie 60 (nodeId 2), ie 101 [4], driftReport (2 ^ 64 - 51)]), goes "smf" "upf" (nodeMessage .nodeReportResponse 2 [ie 60 (nodeId 1), causeIs 1]),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 3 [ie 60 (nodeId 2), ie 101 [1], group 102 [ie 103 [2, 10, 0, 0, 7], ie 103 [2, 10, 0, 0, 8]]]), goes "smf" "upf" (nodeMessage .nodeReportResponse 3 [ie 60 (nodeId 1), causeIs 1]),
  goes "smf" "upf" (nodeMessage .sessionSetModificationRequest 2 [ie 60 (nodeId 1), group 290 [ie 291 [7], ie 178 [2, 10, 0, 0, 9]]]), does "smf" (.sentFor .moveSessionReports), does "upf" (.reportsTo 1 [10, 0, 0, 9]),
  goes "upf" "smf" (nodeMessage .sessionSetModificationResponse 2 [ie 60 (nodeId 2), causeIs 1]),
  does "smf" (.fact .csidOfSmf true), goes "smf" "upf" (nodeMessage .sessionSetDeletionRequest 3 [ie 60 (nodeId 1), smfCsid]), does "smf" (.sentFor .deleteSessionsOfPartialFailure),
  goes "upf" "smf" (nodeMessage .sessionSetDeletionResponse 3 [ie 60 (nodeId 2), causeIs 1])]

end FiveG.Pfcp
