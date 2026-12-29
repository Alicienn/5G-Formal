import FiveG.Pfcp.NodeScenarios

/-! Courses of events for the subjects of the PFCP sessions: in each, many rules are at work and none is broken. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Writing requests and rules -/

/-- EPFAR, MPAS, UIAUR and PSUCC. -/
def sessionCpFeatures : Octets := [0xa4, 0x01]
/-- PFDM, FTUP; EPFAR, PFDE, FRRT, TRACE, PDIU, EMPU; ADPDP, UEIP; MPAS, IP6PL; QFQM; RESPS; per slice resources, UPIDP; UN6DM; ULM. -/
def sessionUpFeatures : Octets := [0x30, 0xf3, 0x06, 0x21, 0x02, 0x20, 0x24, 0, 0, 2, 4]
/-- An SMF and a UPF with an association. -/
def together : List (Nat → Event) :=
  [does "smf" (.configured { smfConfig with features := sessionCpFeatures }), does "upf" (.configured { upfConfig with features := sessionUpFeatures }), does "smf" (.associated "upf" (nodeId 2) sessionCpFeatures sessionUpFeatures)]
/-- An F-SEID with the address 10.0.0.n. -/
def seidIs (seid : Nat) (n : UInt8) : Octets := ie 57 ([2] ++ octets 8 seid ++ [10, 0, 0, n])
def establish (sequence cpSeid : Nat) (l : List Octets) : Nat → Event := goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 sequence ([ie 60 (nodeId 1), seidIs cpSeid 1] ++ l))
def established (sequence cpSeid upSeid : Nat) (l : List Octets := []) : Nat → Event := goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse cpSeid sequence ([ie 60 (nodeId 2), causeIs 1, seidIs upSeid 2] ++ l))
def modify (sequence upSeid : Nat) (l : List Octets) : Nat → Event := goes "smf" "upf" (sessionMessage .sessionModificationRequest upSeid sequence l)
def modified (sequence cpSeid : Nat) (l : List Octets := [causeIs 1]) : Nat → Event := goes "upf" "smf" (sessionMessage .sessionModificationResponse cpSeid sequence l)
def remove (sequence upSeid : Nat) : Nat → Event := goes "smf" "upf" (sessionMessage .sessionDeletionRequest upSeid sequence [])
def removed (sequence cpSeid : Nat) (l : List Octets := [causeIs 1]) : Nat → Event := goes "upf" "smf" (sessionMessage .sessionDeletionResponse cpSeid sequence l)
def report (sequence cpSeid : Nat) (l : List Octets) : Nat → Event := goes "upf" "smf" (sessionMessage .sessionReportRequest cpSeid sequence l)
def reported (sequence upSeid : Nat) : Nat → Event := goes "smf" "upf" (sessionMessage .sessionReportResponse upSeid sequence [causeIs 1])

def pdrId (n : UInt8) : Octets := ie 56 [0, n]
def farId (n : UInt8) : Octets := ie 108 [0, 0, 0, n]
def urrId (n : UInt8) : Octets := ie 81 [0, 0, 0, n]
def qerId (n : UInt8) : Octets := ie 109 [0, 0, 0, n]
/-- A Create PDR with this precedence, what it detects, and the rest. -/
def pdr (n precedence : UInt8) (detects rest : List Octets) : Octets := group 1 ([pdrId n, ie 29 [0, 0, 0, precedence], group 2 detects] ++ rest)
/-- A Create FAR with the first octet of its Apply Action: 1 drops, 2 forwards, 4 buffers, 16 duplicates. -/
def far (n action : UInt8) (rest : List Octets := []) : Octets := group 3 ([farId n, ie 44 [action, 0]] ++ rest)
def fromSide (n : UInt8) : Octets := ie 20 [n]
def towards (n : UInt8) : Octets := ie 42 [n]
/-- An Outer Header Creation for GTP-U/UDP/IPv4, and the F-TEID in it: TEID n, address 10.0.1.n. -/
def endpoint (n : UInt8) : Octets := [0, 0, 0, n, 10, 0, 1, n]
def headerTo (n : UInt8) : Octets := ie 84 ([1, 0] ++ endpoint n)
/-- An F-TEID that the UP function is to choose, with this CHOOSE ID, and one that it gives. -/
def chosenAs (n : UInt8) : Octets := ie 21 [0x0d, n]
def fteidIs (n : UInt8) : Octets := ie 21 ([1] ++ endpoint n)
def fromAddress (n : UInt8) : Octets := ie 93 [2, 10, 45, 0, n]

/-! ## The life of a session -/

def uplinkRules : List Octets := [pdr 1 9 [fromSide 0, chosenAs 1] [ie 95 [0], farId 1, urrId 1], far 1 2 [group 4 [towards 1]]]
def countingRule : Octets := group 6 [urrId 1, ie 62 [2], ie 37 [2, 0, 0]]
/-- The first rules after the measurement was removed and the forwarding stopped. -/
def rulesLater : List Octets := [pdr 1 9 [fromSide 0, chosenAs 1] [ie 95 [0], farId 1], far 1 4 [group 4 [towards 1]]]
def usageReport (type trigger : UInt8) : Octets := group type.toNat [urrId 1, ie 104 [0, 0, 0, 1], ie 63 [0, 0, trigger]]

/-- A session with a measurement, which a modification removes; one modification refused, one accepted in part, one for a rule that is not there; two establishments that fail, wholly and in part; reports; a deletion by the SMF, and one by the UPF. -/
def sessionScenario : List Event := course (together ++ [
  establish 1 7 ([ie 96 (octets 4 1)] ++ uplinkRules ++ [countingRule]), does "smf" (.sentFor .establishSession), does "upf" (.handled true), established 1 7 9 [group 8 [pdrId 1, fteidIs 1]], does "upf" (.holdsRules (some (uplinkRules ++ [countingRule]))), does "smf" (.did .goesOn true), does "smf" (.believesDone true),
  does "smf" (.wantsRules rulesLater), modify 2 9 [group 9 [pdrId 1, ie 81 []], group 10 [farId 1, ie 44 [4, 0]], group 17 [urrId 1]], does "smf" (.sentFor .modifySession), does "upf" (.handled true), modified 2 7, does "upf" (.holdsRules (some rulesLater)),
  does "smf" (.did .goesOn true), does "smf" (.holdsRules (some rulesLater)),
  modify 3 9 [pdr 5 1 [fromSide 1] [farId 1]], does "upf" (.handled false), does "upf" (.couldNotApply 0 5), does "upf" (.couldAcceptPart false), modified 3 7 [causeIs 73, ie 114 [0, 0, 5]], does "upf" (.holdsRules (some rulesLater)),
  modify 4 9 [group 10 [farId 6, ie 44 [2, 0]]], does "upf" (.handled false), modified 4 7 [causeIs 73, ie 114 [1, 0, 0, 0, 6]],
  modify 5 9 [pdr 5 1 [fromSide 1] [farId 1], far 2 1], does "upf" (.handled false), does "upf" (.couldNotApply 0 5), does "upf" (.couldAcceptPart true), modified 5 7 [causeIs 3, group 272 [ie 114 [0, 0, 5], causeIs 73]],
  establish 6 8 uplinkRules, does "upf" (.handled false), does "upf" (.couldNotApply 0 1), goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 8 6 [ie 60 (nodeId 2), causeIs 73, ie 114 [0, 0, 1]]), does "upf" (.holdsRules none),
  establish 7 8 (uplinkRules ++ [pdr 2 1 [fromSide 1] [farId 1]]), does "upf" (.handled false), does "upf" (.couldNotApply 0 2), does "upf" (.couldAcceptPart true),
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 8 7 [ie 60 (nodeId 2), causeIs 3, seidIs 10 2, group 272 [ie 114 [0, 0, 2], causeIs 73]]),
  does "upf" (.sessionSet { id := 1, peer := "smf", cpSeid := 7, upSeid := 9, usageLeft := true }), does "upf" (.sessionSet { id := 2, peer := "smf", cpSeid := 8, upSeid := 10 }),
  does "upf" (.mustReport .downlinkData 7 []), report 1 7 [ie 39 [1], group 83 [pdrId 1]], does "upf" (.sentFor .reportSession), does "smf" (.handled true), does "smf" (.did .keepsSession true), reported 1 9,
  remove 8 9, does "smf" (.sentFor .deleteSession), does "upf" (.handled true), removed 8 7 [causeIs 1, usageReport 79 2], does "upf" (.holdsRules none), does "upf" (.sessionGone 1), does "smf" (.did .goesOn true), does "smf" (.releasesSeid true),
  report 2 8 [ie 39 [0x40], ie 161 [1]], does "smf" (.handled true), does "smf" (.did .keepsSession false), reported 2 10, does "upf" .settled])

/-- What a UPF refuses: a session without an association, an F-TEID that the SMF allocated, though not in a session to restore, and a change of a rule that is not there. -/
def refusalScenario : List Event := course (together ++ [
  goes "smf2" "upf" (sessionMessage .sessionEstablishmentRequest 0 1 ([ie 60 (nodeId 4), seidIs 7 4] ++ uplinkRules)), goes "upf" "smf2" (sessionMessage .sessionEstablishmentResponse 7 1 [ie 60 (nodeId 2), causeIs 72]),
  establish 2 7 [pdr 1 9 [fromSide 0, fteidIs 1] [farId 1], far 1 2], goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 7 2 [ie 60 (nodeId 2), causeIs 71]),
  establish 3 7 [pdr 1 9 [fromSide 0, fteidIs 1] [farId 1], far 1 2, ie 186 [1]], established 3 7 9,
  modify 4 9 [group 17 [urrId 3]], modified 4 7 [causeIs 73, ie 114 [3, 0, 0, 0, 3]]])

/-! ## User plane data -/

/-- Forwarding for the uses of 5.3, 5.7 and 5.17.3, one PDR for each; then the packets. -/
def forwardingRules : List Octets := [
  pdr 1 1 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 3, headerTo 1]],
  pdr 2 1 [fromSide 1] [ie 95 [0], farId 2], far 2 2 [group 4 [towards 3, headerTo 2]],
  pdr 3 1 [fromSide 3, chosenAs 1] [ie 95 [0], farId 3, urrId 1], far 3 2 [group 4 [towards 0, headerTo 3]], countingRule,
  pdr 4 1 [fromSide 3, chosenAs 2] [ie 95 [0], farId 4], far 4 2 [group 4 [towards 0]],
  pdr 6 1 [fromSide 0, ie 124 [1], ie 124 [2]] [ie 95 [0, 1], farId 6], far 6 2 [group 4 [towards 0, headerTo 6]],
  pdr 7 1 [fromSide 0] [ie 95 [0], farId 7, qerId 1], group 7 [qerId 1, ie 25 [0], ie 124 [3]], far 7 2 [group 4 [towards 0, headerTo 7]]]
/-- For lawful interception in EPC. -/
def interceptionRules : List Octets := [pdr 5 1 [fromSide 0] [farId 5], far 5 18 [group 4 [towards 1], group 5 [towards 4, headerTo 5]]]
/-- Two uplink and two downlink PDRs. -/
def classifierRules : List Octets := [
  pdr 1 1 [fromSide 0] [farId 1], pdr 2 2 [fromSide 0] [farId 2], pdr 3 1 [fromSide 1] [farId 3], pdr 4 2 [fromSide 1] [farId 3],
  far 1 2 [group 4 [towards 1]], far 2 2 [group 4 [towards 1, headerTo 2]], far 3 2 [group 4 [towards 0, headerTo 3]]]

def forwardingScenario : List Event := course (together ++ [
  establish 1 7 forwardingRules,
  does "smf" (.provisionsFor { use := .uePackets, target := endpoint 1 } [1]), does "smf" (.provisionsFor { use := .toBuffer, target := endpoint 2 } [2]), does "smf" (.provisionsFor { use := .bufferedBack } [3]),
  does "smf" (.provisionsFor { use := .endMarkers } [4]), does "smf" (.provisionsFor { use := .toEps, target := endpoint 6, qfis := [1, 2] } [6]),
  does "smf" (.provisionsFor { use := .fromEps, target := endpoint 7, qfis := [3, 4] } [7]), established 1 7 9 [group 8 [pdrId 3, fteidIs 8], group 8 [pdrId 4, fteidIs 9]],
  does "smf" (.setsTunnel { scenario := 3, per := .pduSession }), does "smf" (.setsTunnel { epc := true, scenario := 2, per := .upFunction }),
  does "upf" (.forwards { leg := .upToCp, scenario := 3, fteid := endpoint 2, assigned := endpoint 2, toKeep := [133], extensions := [133] }), does "smf" (.forwards { leg := .cpToUp, scenario := 3, fteid := endpoint 8, assigned := endpoint 8, toKeep := [133], extensions := [133] }),
  does "smf" (.forwards { leg := .cpToUp, scenario := 1, sharedTunnel := true, fteid := endpoint 8, assigned := endpoint 8, gPdu := true, innerFteid := endpoint 4, bearerFteid := endpoint 4 }),
  does "smf" (.identifies { what := .forwardedData, given := endpoint 2, used := endpoint 2 }),
  modify 2 9 [group 10 [farId 3, group 11 [headerTo 10, ie 49 [2]]]], does "smf" (.sentFor .requestEndMarkers), does "upf" (.handled true), does "upf" (.fact .fteidsSwitched true), modified 2 7,
  does "smf" (.endMarkersBuiltBy .up .up), does "smf" (.setsMarkerSession false false), does "smf" (.sendsEndMarker { destination := endpoint 3, oldFteid := endpoint 3, source := [10, 0, 0, 2], upAddress := [10, 0, 0, 2], sentTo := endpoint 9, assigned := endpoint 9 }),
  establish 3 8 (ie 113 [1] :: classifierRules), does "smf" (.changesClassifier .uplinkClassifier true true), established 3 8 10,
  modify 4 10 [group 15 [pdrId 2], group 15 [pdrId 4], group 16 [farId 2]], does "smf" (.changesClassifier .uplinkClassifier false true), modified 4 8,
  does "smf" (.handsOver true false),
  does "sgw-c" (.configured { smfConfig with nodeId := nodeId 5, interfaces := [.sxa] }), does "sgw-u" (.configured { upfConfig with nodeId := nodeId 6, interfaces := [.sxa] }), does "sgw-c" (.associated "sgw-u" (nodeId 6) cpFeatures upFeatures),
  goes "sgw-c" "sgw-u" (sessionMessage .sessionEstablishmentRequest 0 1 ([ie 60 (nodeId 5), seidIs 7 5] ++ interceptionRules)), does "sgw-c" (.provisionsFor { use := .interception, target := endpoint 5 } [5])])

/-! ## Allocation -/

/-- UE IP Address IEs: an IPv4 address to choose; an IPv6 prefix /56 to choose, for delegation by the prefix length; an IPv6 prefix /60 to choose, and one with this fifth octet that the UPF gives. -/
def chooseAddress : Octets := ie 93 [0x10]
def chooseDelegated : Octets := ie 93 [0x60, 56]
def prefixIs (n : UInt8) : Octets := [0x20, 1, 0x0d, 0xb8, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def usageOf (number metric : UInt8) : Octets := group 267 [ie 52 [0, 0, 0, number], ie 53 [metric], ie 268 [0, 0, 0, 100], ie 22 [97], ie 269 [0, 60], ie 257 [1]]

/-- F-TEIDs chosen by the UPF for two PDRs together and for a Traffic Endpoint; UE IP addresses from the UPF, then a prefix for delegation, then addresses from the SMF; what is freed; leases; the usage of the addresses. -/
def allocationScenario : List Event := course (together ++ [
  does "upf" (.fact .perSliceEnabled true), does "upf" (.fact .allocatesAddresses true), does "upf" (.fact .usageReportingSupported true),
  establish 1 7 [pdr 1 1 [fromSide 0, chosenAs 1] [farId 1], pdr 2 2 [fromSide 0, chosenAs 1] [farId 1], pdr 3 1 [fromSide 1, ie 131 [4]] [farId 1], far 1 2, group 127 [ie 131 [4], ie 22 [97], ie 177 [0, 1, 65], chooseAddress], ie 257 [1]],
  does "smf" (.allocatorIs .up .up), does "upf" (.hasAssigned [[10, 45, 0, 2]]), does "upf" (.did .usesSnssai true),
  established 1 7 9 [group 8 [pdrId 1, fteidIs 1], group 8 [pdrId 2, fteidIs 1], group 128 [ie 131 [4], fromAddress 2]],
  modify 2 9 [pdr 4 1 [fromSide 1, ie 22 [97], chooseDelegated] [farId 1]], does "smf" (.wantsPrefix { delegation := true, byUp := true, length := some 56 }), modified 2 7 [causeIs 1, group 8 [pdrId 4, ie 93 ([1] ++ prefixIs 1)]],
  modify 3 9 [pdr 5 1 [fromSide 1, ie 22 [97], ie 93 [0x60, 60]] [farId 1]], does "smf" (.wantsPrefix { delegation := false, byUp := true, length := some 60 }), modified 3 7 [causeIs 1, group 8 [pdrId 5, ie 93 ([1] ++ prefixIs 2)]],
  does "smf" (.hasAssigned [[10, 45, 0, 3], [10, 45, 0, 4]]), establish 4 8 [pdr 1 1 [fromSide 1, fromAddress 3, fromAddress 4] [farId 1], far 1 2], does "smf" (.allocatorIs .up .cp), established 4 8 10,
  does "upf" (.frees { what := .fteid, assignedTo := .pdr, stillUsed := true, freed := false }), does "upf" (.frees { what := .ueAddress, assignedTo := .session, freed := true }), does "upf" (.poolHas ["upf"]),
  does "smf" (.leases { servers := 2, action := .requests, longTime := true }), does "smf" (.leases { action := .renews, sameSmf := false, nearExpiry := true }),
  does "upf" (.usageThreshold 80), does "upf" (.computes .addressUsage 85), goes "upf" "smf" (nodeMessage .associationUpdateRequest 5 [ie 60 (nodeId 2), usageOf 1 85]), goes "smf" "upf" (nodeMessage .associationUpdateResponse 5 [ie 60 (nodeId 1), causeIs 1]),
  does "upf" (.computes .addressUsage 90), goes "upf" "smf" (nodeMessage .associationUpdateRequest 6 [ie 60 (nodeId 2), usageOf 2 90]), goes "smf" "upf" (nodeMessage .associationUpdateResponse 6 [ie 60 (nodeId 1), causeIs 1]), does "upf" .settled])

/-! ## Associations and reports -/

/-- The Node ID `smf`, a name; LOAD and OVRL are announced besides. -/
def smfName : Octets := [2, 3, 115, 109, 102]
def dutyFeatures : Octets := [0x87]
/-- `upFeatures` without MPAS. -/
def plainFeatures : Octets := [0x30, 0x81, 0, 0, 0, 0, 0, 0, 0, 2]
def beats (a b : String) (sequence n m : Nat) : List (Nat → Event) := [goes a b (nodeMessage .heartbeatRequest sequence [startedAt n]), goes b a (nodeMessage .heartbeatResponse sequence [startedAt m])]
def twoFars : List Octets := [far 1 2 [group 4 [towards 1]], far 2 2 [group 4 [towards 0, headerTo 2]]]

/-- An SMF with a name and several addresses sets up associations with two UPFs. Both sides do what they owe; a session gets an Error Indication, is suspended and resumed; a path fails and recovers; at the end the UPF tells that it shuts down, and that it fails. -/
def dutyScenario : List Event := course ([
  does "smf" (.configured { smfConfig with nodeId := smfName, features := dutyFeatures, loadControl := true, overloadControl := true }), does "upf" (.configured { upfConfig with features := plainFeatures, loadControl := true, overloadControl := true }), does "upf2" (.configured { upfConfig with nodeId := nodeId 3, features := plainFeatures }),
  does "smf" (.fact .exposesSeveralAddresses true), does "smf" (.finds "upf" [[10, 0, 0, 2], [10, 0, 0, 5]]), does "smf" (.looksUp "upf" true),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 smfName, startedAt 1, ie 89 dutyFeatures, ie 32769 [0, 1, 2]]), does "smf" (.sendsTo [10, 0, 0, 5]), does "upf" (.did .ignoresVendorElement true),
  goes "upf" "smf" (nodeMessage .associationSetupResponse 1 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 plainFeatures, ie 354 [1]]),
  does "smf" (.looksUp "upf2" true), goes "smf" "upf2" (nodeMessage .associationSetupRequest 2 [ie 60 smfName, startedAt 1, ie 89 dutyFeatures]), goes "upf2" "smf" (nodeMessage .associationSetupResponse 2 [ie 60 (nodeId 3), causeIs 1, startedAt 2, ie 43 plainFeatures, ie 354 [1]])]
  ++ beats "smf" "upf" 3 1 2 ++ beats "smf" "upf2" 4 1 2 ++ beats "upf" "smf" 1 2 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionEstablishmentRequest 0 5 ([ie 60 smfName, seidIs 7 7, pdr 1 1 [fromSide 0] [farId 1], pdr 2 1 [fromSide 1] [farId 2]] ++ twoFars)), does "smf" (.sendsTo [10, 0, 0, 2]), does "upf" (.did .refusesAddress false),
  established 5 7 9, does "upf" (.computes .load 20), does "upf" (.overloadIs .present), does "upf" (.computes .overload 10), does "upf" (.fact .overloadForNode true),
  report 2 7 [ie 39 [4], group 99 [fteidIs 2], group 51 (loadIs 1 20), group 54 (reductionIs 1 10)], does "smf" (.did .followsRestoration true), does "smf" (.losesBearer .nothing), reported 2 9,
  modify 6 9 [group 10 [farId 2, ie 44 [4, 0]]], modified 6 7, does "smf" (.suspends true), modify 7 9 [group 10 [farId 1, ie 44 [1, 0]], group 10 [farId 2, ie 44 [1, 0]]], modified 7 7,
  does "smf" (.suspends false), modify 8 9 [group 10 [farId 1, ie 44 [2, 0]], group 10 [farId 2, ie 44 [2, 0]]], modified 8 7,
  does "upf" (.pathChanges false [10, 0, 1, 2]), goes "upf" "smf" (nodeMessage .nodeReportRequest 3 [ie 60 (nodeId 2), ie 101 [1], group 102 [ie 103 [2, 10, 0, 1, 2]]]), does "smf" (.did .followsRestoration true), goes "smf" "upf" (nodeMessage .nodeReportResponse 3 [ie 60 smfName, causeIs 1]),
  does "smf" .settled, does "upf" (.fact .shutsDown true), goes "upf" "smf" (nodeMessage .associationUpdateRequest 4 [ie 60 (nodeId 2), ie 111 [1], ie 112 [1]]), goes "smf" "upf" (nodeMessage .associationUpdateResponse 4 [ie 60 smfName, causeIs 1]),
  does "upf" .settled, remove 9 9, removed 9 7, does "upf" (.fact .outOfService true), does "upf" (.did .tellsFailure true)])

/-- A UPF asks for a release; the SMF prepares it, and the UPF deletes its sessions by itself, one with usage to report and one without. Another SMF, of a set that keeps an association, releases without preparation. -/
def preparedReleaseScenario : List Event := course [
  does "smf" (.configured smfConfig), does "upf" (.configured upfConfig), does "smf2" (.configured { smfConfig with nodeId := nodeId 4 }), does "upf2" (.configured { upfConfig with nodeId := nodeId 3 }),
  does "smf" (.associated "upf" (nodeId 2) cpFeatures upFeatures), does "smf2" (.associated "upf2" (nodeId 3) cpFeatures upFeatures),
  does "upf" (.sessionSet { id := 1, peer := "smf", cpSeid := 7, upSeid := 9, usageLeft := true }), does "upf" (.sessionSet { id := 2, peer := "smf", cpSeid := 8, upSeid := 10 }), does "upf" (.sessionSet { id := 3, peer := "smf", cpSeid := 6, upSeid := 11 }),
  does "smf" (.fact .releaseDetermined true), goes "smf" "upf" (nodeMessage .associationUpdateRequest 1 [ie 60 (nodeId 1), ie 162 [1]]), does "upf" (.handled true), goes "upf" "smf" (nodeMessage .associationUpdateResponse 1 [ie 60 (nodeId 2), causeIs 1]),
  remove 2 11, removed 2 6, does "upf" (.sessionGone 3),
  does "upf" (.endsSession 1), report 1 7 [ie 39 [2], usageReport 80 2], reported 1 9, report 2 7 [ie 39 [2], usageReport 80 2, ie 161 [1]], does "smf" (.did .keepsSession false), reported 2 9, does "upf" (.sessionGone 1),
  does "upf" (.endsSession 2), report 3 8 [ie 39 [0x40], ie 161 [1]], does "smf" (.did .keepsSession false), reported 3 10, does "upf" (.sessionGone 2),
  goes "smf" "upf" (nodeMessage .associationReleaseRequest 3 [ie 60 (nodeId 1)]), goes "upf" "smf" (nodeMessage .associationReleaseResponse 3 [ie 60 (nodeId 2), causeIs 1]),
  does "smf2" (.fact .releaseDetermined true), does "smf2" (.fact .otherSmfOfSetAssociated true), goes "smf2" "upf2" (nodeMessage .associationReleaseRequest 1 [ie 60 (nodeId 4)]), goes "upf2" "smf2" (nodeMessage .associationReleaseResponse 1 [ie 60 (nodeId 3), causeIs 1])]

/-! ## Inactivity, traces, routes, pre-defined PDRs -/

def lasting (seconds : Nat) : Octets := ie 117 (octets 4 seconds)
/-- A Trace Information with these events and interfaces, for the collector 10.0.2.1. -/
def traceOf (events interfaces : Octets) : Octets := ie 152 ([0x02, 0xf8, 0x01, 0, 0, 1, events.length.toUInt8] ++ events ++ [1, interfaces.length.toUInt8] ++ interfaces ++ [4, 10, 0, 2, 1])
def bothMeasured : Octets := ie 353 [2, 2, 1, 2, 0, 0, 60]
def onlyMeasured : Octets := ie 353 [1, 2, 1, 2, 0, 0, 60]
/-- The packet delays of one QoS flow, downlink and uplink, each 30 seconds, for UE level measurements. -/
def delayReports : Octets := group 212 [ie 215 [1], ie 389 [1], group 242 [ie 124 [1], ie 243 [3], ie 244 [2], ie 64 (octets 4 30)]]
/-- 192.168.4.0/24 -/
def routeText : Octets := [49, 57, 50, 46, 49, 54, 56, 46, 52, 46, 48, 47, 50, 52]

def featureScenario : List Event := course (together ++ [
  does "upf" (.knowsPredefined [[1], [2]]), does "smf" (.wantsMeasurements [1, 2] 60),
  establish 1 7 [ie 113 [1], pdr 1 1 [fromSide 0, fromAddress 2, ie 153 routeText] [farId 1, urrId 2, ie 106 [2]], far 1 2, group 6 [urrId 2, ie 62 [2], ie 37 [0, 0, 0x20], lasting 20], lasting 60, traceOf [1] [1], bothMeasured, delayReports, ie 352 [97]],
  does "upf" (.measuresUe [1, 2] [1, 2]), established 1 7 9, does "upf" (.did .reportsToCollector true),
  does "upf" (.matchesRoutes { pdr := 1, uplink := true, source := [192, 168, 4, 9], destination := [8, 8, 8, 8], matched := true }), does "upf" (.matchesPredefined { endpoint := true, predefined := true, matched := true }),
  does "upf" (.appliesPredefined { far := some 1, ownFar := some 9, others := [2], ownOthers := [8], appliedFar := some 1, applied := [2, 8] }),
  does "upf" (.idleFor 9 0 75), report 1 7 [ie 39 [8]], does "upf" (.did .keepsForwarding true), reported 1 9, does "upf" (.idleFor 9 2 25), report 2 7 [ie 39 [2], usageReport 80 0x20], reported 2 9,
  does "smf" (.sliceTimerIs 120), modify 2 9 [lasting 120, group 9 [pdrId 1, ie 107 [2], ie 106 [1]], ie 353 []], modified 2 7,
  modify 3 9 [traceOf [1] [1], bothMeasured], modified 3 7, modify 4 9 [traceOf [] [], onlyMeasured], modified 4 7,
  does "smf" (.wantsMeasurements [] 0), modify 5 9 [ie 152 [], group 211 [ie 215 [1]]], modified 5 7, does "upf" .settled])

/-! ## Notes under the tables -/

/-- A setup in which the Recovery Time Stamps are ignored; the UPF tells no packet inspection; path control, PFDs with several values, and reports. -/
def noteScenario : List Event := course [
  does "smf" (.configured { smfConfig with features := sessionCpFeatures }), does "upf" (.configured { upfConfig with features := sessionUpFeatures }), does "upf" (.fact .severalNwTts true), does "upf" (.fact .networkInstanceAvailable true), does "upf" (.fact .dnnAvailable true),
  does "smf" (.looksUp "upf" true), goes "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 (nodeId 1), startedAt 1, ie 89 sessionCpFeatures, ie 180 [0, 1, 97], group 238 [ie 241 [1], ie 237 [1], ie 64 (octets 4 60)]]), does "upf" (.did .usesStartTime false),
  goes "upf" "smf" (nodeMessage .associationSetupResponse 1 [ie 60 (nodeId 2), causeIs 1, startedAt 2, ie 43 sessionUpFeatures, ie 354 [1]]), does "smf" (.did .usesStartTime false), does "upf" (.inspects true), does "smf" (.learnsInspection .allRequired),
  goes "smf" "upf" (nodeMessage .pfdManagementRequest 2 [group 58 [ie 24 [1], group 59 [ie 61 [0x21, 0, 0, 1, 97, 0, 4, 0, 1, 98]]]]), goes "upf" "smf" (nodeMessage .pfdManagementResponse 2 [causeIs 1]),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 1 [ie 60 (nodeId 2), ie 101 [4], group 205 [ie 206 [5], ie 209 (octets 8 50), ie 22 [97], ie 159 [97]]]), goes "smf" "upf" (nodeMessage .nodeReportResponse 1 [ie 60 (nodeId 1), causeIs 1]),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 2 [ie 60 (nodeId 2), ie 101 [0x40], group 356 [ie 358 [2, 10, 0, 3, 1], ie 22 [97], ie 375 [1], ie 156 [0, 0, 0, 9], ie 376 [1]]]), goes "smf" "upf" (nodeMessage .nodeReportResponse 2 [ie 60 (nodeId 1), causeIs 1])]

end FiveG.Pfcp
