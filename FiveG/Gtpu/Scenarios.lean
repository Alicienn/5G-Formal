import FiveG.Gtpu.SetFrames

/-! Courses of events for the subjects of GTP-U: in each, many rules are at work and none is broken. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets)

/-- Acts in a row from this number and this time in microseconds. -/
def storyAt (first time : Nat) (node : String) (acts : List GtpuAct) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (time + i) node a

/-- The IPv4 address 10.0.0.n. -/
def ip (n : UInt8) : Octets := [10, 0, 0, n]
/-- From 10.0.0.a to 10.0.0.b. -/
def between (a b : UInt8) (payload : Octets) : Datagram := { source := ip a, target := ip b, payload := payload }

/-! ## Paths -/

def privateElement : Octets := element 255 [0, 9, 1]
def startElement : Octets := element 231 [0xee, 0, 0, 1]
def upfConfig : NodeConfig := { kind := .upf, addresses := [ip 1], attempts := some 5, startTime := some 0xee000001 }

/-- A UPF probes the path to a gNB: a request sent five times without response, then one that gets its response twice; a response to nothing; requests of peers, one of them repeated. -/
def pathScenario : List Event :=
  let first := between 1 2 (echoRequest 1 (startElement ++ privateElement)); let second := between 1 2 (echoRequest 2); let asked := toNode (echoRequest 5)
  let answer := fromNode (echoResponse 5 (startElement ++ privateElement)) 40000
  storyAt 1 1 "UPF" ([.configured upfConfig, .peerIs { address := ip 2 }, .tunnelSet { id := 1, interface := .n3, here := some ⟨ip 1, 7, 2152⟩, there := some ⟨ip 2, 9, 2152⟩, peerKind := some .gnb },
    .sends first, .balancesLoad true false, .enterpriseRegistered true, .holdsRequest (ip 2) 1 true, .startsT3 (ip 2) 1 true, .t3Expires (ip 2) 1, .tellsFailure (ip 2) 1 false, .sends first, .t3Expires (ip 2) 1, .sends first,
    .t3Expires (ip 2) 1, .sends first, .t3Expires (ip 2) 1, .sends first, .t3Expires (ip 2) 1, .tellsFailure (ip 2) 1 true, .settled])
  ++ storyAt 40 60000100 "UPF" [.sends second, .holdsRequest (ip 2) 2 true, .receives (between 2 1 (echoResponse 2)), .uses .sequenceNumber true, .uses .restartCounter false, .uses .elementSpare false, .uses .spareBit false, .uses .npduNumber false, .holdsRequest (ip 2) 2 false,
    .receives (between 2 1 (echoResponse 2)), .discards true, .receives (between 2 1 (echoResponse 77)), .discards true, .receives asked, .sends answer, .enterpriseRegistered true, .receives asked, .sends answer, .startsT3 (ip 2) 5 false, .settled]

/-! ## What a node is -/

def capabilityScenario : List Event :=
  storyAt 1 1 "UPF" [.configured upfConfig, .listens 2152, .supports .fallbackToV0 .n3 false, .supports .ipv4 .n3 true, .supports .ipv6 .n3 true, .supports .udp .n3 true, .supports .gtpu .n3 true, .supports .ipFragmentation .n3 true, .supports .ipReassembly .n3 true, .supports .codePointMarking .n3 true,
    .supports .severalSources .n9 true, .supports .pduSessionProtocol .n9 true, .supports .removesFutureExtension .n3 true, .follows .innerFragmentation4 .n3 791, .follows .innerFragmentation6 .n3 8200, .follows .transmissionOrder .n3 29060, .follows .elementPresence .n3 29060,
    .follows .protocolErrors .n3 29060, .follows .pathFailure .n3 23007, .follows .recoveryTimeStamp .n3 23527, .follows .errorIndication .n3 23527, .follows .security .n3 33401, .reassemblyBuffer 1544 1500 44, .entitiesPerAddress 1, .instanceServes 1,
    .handlesInner false false false, .handlesInner true true false, .adds { header := some 0x40, element := some 231 }, .canConfigure .t3Response true, .canConfigure .n3Requests true, .canConfigure .codePoints true, .signalsAddress ⟨160, ip 1 ++ octets 16 1, some (ip 1), some (octets 16 1)⟩,
    .receives { between 9 1 ([0x1e, 1, 0, 0] ++ octets 16 0) with targetPort := 3386 }, .discards true]
  ++ storyAt 51 51 "gNB" [.configured { kind := .gnb, addresses := [ip 2], mbs := true }, .follows .ipTransport .n3 38300, .follows .groupMembership .n3mb 4604, .follows .groupMembership .n3mb 4607, .signalsAddress ⟨32, ip 2, some (ip 2), none⟩]
  ++ storyAt 61 61 "GGSN" [.configured { kind := .ggsn, addresses := [ip 3] }, .supports .givenSequenceNumbers .gn true, .gatewayTraffic .ggsn false]
  ++ storyAt 71 71 "PGW" [.configured { kind := .pgw, addresses := [ip 4] }, .gatewayTraffic .pgw false]

/-! ## Tunnels and what cannot be treated -/

def n3Tunnel : Tunnel := { id := 1, interface := .n3, here := some ⟨ip 1, 7, 2152⟩, there := some ⟨ip 2, 0, 2152⟩, peerKind := some .gnb, firstMtu := some 100, pathMtu := some 80 }
/-- A UPF at the end of a tunnel whose peer has the TEID 0: T-PDUs whole, fragmented and absent; G-PDUs from two peers, in fragments, without context, with a header that it does not know; a peer that does not know one of its headers. -/
def tunnelScenario : List Event :=
  let large : Octets := List.replicate 60 7; let unknown := toNode (gpdu 7 [5] [uplinkContainer 9, (0xc5, [0, 0])]); let lost := toNode (gpdu 99 [6] [uplinkContainer 9])
  storyAt 1 1 "UPF" [.configured { upfConfig with codePoints := [⟨{ quality := 9 }, 46⟩] }, .peerIs { address := ip 2 }, .tunnelSet n3Tunnel, .accepts 1 true, .allocates 1 true, .signals 1 true,
    .tpduFromAbove 1 [1] { quality := some { quality := 9 } }, .sends { between 1 2 (gpdu 0 [1] [downlinkContainer 9]) with dscp := 46 }, .balancesLoad true false, .tpduFromAbove 1 large {}, .sends { between 1 2 (gpdu 0 large [downlinkContainer 9]) with fragments := [76, 48] }, .emptyGpduDue 1, .sends (between 1 2 (gpdu 0 [] [downlinkContainer 9])),
    .receives (between 2 1 (gpdu 7 [2] [uplinkContainer 9])), .uses .nextExtension true, .uses .sequenceNumber false, .delivers 1 [2] none, .receives { between 3 1 (gpdu 7 [3] [uplinkContainer 9]) with fragments := [30, 27] }, .reassembles true, .delivers 1 [3] none, .receivesPartOf (between 2 1 (gpdu 7 [4])), .reassembles false,
    .receives lost, .discards true, .sends (fromNode (errorIndication 99 (ip 1) [udpPortHeader 40000] 0 (startElement ++ privateElement))), .enterpriseRegistered true, .receives (toNode (gpdu 0 [6] [uplinkContainer 9])), .discards true,
    .receives unknown, .discards true, .logsError true, .sends (fromNode (supportedHeaders upfConfig.extensions)), .receives (between 2 1 (endMarkerMessage 98)), .discards true, .receives (between 2 1 (tunnelStatus 7 true)), .discards true,
    .receives (between 2 1 (gpdu 7 [2] [(0x25, [0, 0]), uplinkContainer 9])), .uses .nextExtension true, .delivers 1 [2] none, .receives (between 2 1 (endMarkerMessage 7)), .receives (between 2 1 (gpdu 7 [2] [uplinkContainer 9])), .discards true,
    .receives (between 2 1 (supportedHeaders [0x85, 0x40])), .marksPeer (ip 2) true, .uses .sequenceNumber false, .tpduFromAbove 1 [1] {}, .sends (between 1 2 (gpdu 0 [1] [downlinkContainer 9, (0xc0, [0, 1])])), .tpduFromAbove 1 [1] {}, .sends (between 1 2 (gpdu 0 [1] [downlinkContainer 9])), .settled]
  ++ storyAt 101 101 "PGW" [.configured { kind := .pgw, addresses := [ip 4, octets 16 4] }, .tunnelSet { id := 1, interface := .s8, here := some ⟨ip 4, 70, 2152⟩, there := some ⟨ip 5, 90, 2152⟩, peerKind := some .sgw }, .allocates 1 true, .predictable 1 false, .tunnelSet { id := 2, interface := .s5, here := some ⟨octets 16 4, 71, 2152⟩, there := some ⟨octets 16 5, 91, 2152⟩, peerKind := some .sgw }, .tpduFromAbove 2 [1] {},
    .sends { source := octets 16 4, target := octets 16 5, payload := gpdu 91 [1] }]

/-- An intermediate UPF: dummy G-PDUs for QoS monitoring, unknown extension headers, an End Marker and a Tunnel Status go through. The PSA UPF keeps the Tunnel Status. -/
def relayScenario : List Event :=
  let status := element 230 [1]
  storyAt 1 1 "I-UPF" [.configured { upfConfig with tunnelStatus := true }, .tunnelSet { id := 1, interface := .n9, here := some ⟨ip 1, 7, 2152⟩, there := some ⟨ip 2, 9, 2152⟩, peerKind := some .upf, onward := some 2 }, .tunnelSet { id := 2, interface := .n3, here := some ⟨ip 1, 8, 2152⟩, there := some ⟨ip 3, 6, 2152⟩, peerKind := some .gnb, onward := some 1 },
    .receives (between 2 1 (gpdu 7 [] [downlinkContainer 9])), .relays (between 1 3 (gpdu 6 [] [downlinkContainer 9])),
    .receives (between 2 1 (gpdu 7 [1] [downlinkContainer 9, (0x25, [1, 2]), (0x45, [3, 4]), (0xa5, [5, 6])] (some 3))), .uses .nextExtension true, .relays (between 1 3 (gpdu 6 [1] [downlinkContainer 9, (0x25, [1, 2]), (0xa5, [5, 6])] (some 3))),
    .receives (between 3 1 (gtpMessage 253 8 status)), .stopsMeasurement 2 true, .relays (between 1 2 (gtpMessage 253 9 status)), .receives (between 2 1 (endMarkerMessage 7)), .relays (between 1 3 (endMarkerMessage 6)), .settled]
  ++ storyAt 31 31 "PSA UPF" [.configured { kind := .upf, addresses := [ip 2], tunnelStatus := true, anchor := true }, .tunnelSet { id := 1, interface := .n9, here := some ⟨ip 2, 9, 2152⟩, there := some ⟨ip 1, 7, 2152⟩, peerKind := some .upf },
    .tpduFromAbove 1 [1] {}, .sends (between 2 1 (gpdu 7 [1] [downlinkContainer 9])), .receives (between 1 2 (gtpMessage 253 9 status)), .stopsMeasurement 1 true, .relaysNothing, .sends (between 2 1 (tunnelStatus 7 false privateElement)), .enterpriseRegistered true, .settled]

/-! ## IP multicast -/

def groupEnd : TunnelEnd := ⟨[232, 0, 0, 1], 50, 2152⟩
def shared : MbsDelivery := ⟨false, true⟩
def multicastScenario : List Event :=
  let tunnel : Tunnel := { id := 1, interface := .n3mb, there := some groupEnd, peerKind := some .gnb, multicast := true, session := some 1, mbs := some shared }
  let data : Datagram := { source := ip 1, target := groupEnd.address, payload := gpdu 50 [1] [downlinkContainer 9] }
  storyAt 1 1 "MB-UPF" [.configured { kind := .mbUpf, addresses := [ip 1] }, .tunnelSet tunnel, .allocates 1 true, .signals 1 true, .cteidServes 1, .tpduFromAbove 1 [1] {}, .sends data,
    .tunnelSet { id := 2, interface := .n19mb, here := some ⟨ip 1, 7, 2152⟩, there := some ⟨ip 3, 8, 2152⟩, peerKind := some .upf, session := some 2, mbs := some ⟨true, false⟩ }, .tpduFromAbove 2 [2] {}, .sends (between 1 3 (gpdu 8 [2] [downlinkContainer 9])), .noMoreGpdus 1, .settled]
  ++ storyAt 21 21 "gNB" [.configured { kind := .gnb, addresses := [ip 2], mbs := true }, .tunnelSet { tunnel with there := none, here := some groupEnd, peerKind := some .mbUpf }, .joins groupEnd.address true, .allocates 1 false, .receives data, .delivers 1 [1] none]
  ++ storyAt 31 31 "gNB without MBS" [.configured { kind := .gnb, addresses := [ip 4] }, .joins groupEnd.address false]

/-! ## Order and sequence numbers -/

def orderedTunnel (kind : UserInterface) (here there : UInt8) (utran : Bool := false) : Tunnel := { id := 1, interface := kind, here := some ⟨ip here, 7, 2152⟩, there := some ⟨ip there, 9, 2152⟩, inOrder := true, utran := utran }
def orderScenario : List Event :=
  storyAt 1 1 "RNC" [.configured { kind := .rnc, addresses := [ip 1] }, .tunnelSet (orderedTunnel .iu 1 2), .tpduFromAbove 1 [1] { sequence := some 65535 }, .sends (between 1 2 (gpdu 9 [1] [] (some 65535))), .tpduFromAbove 1 [2] { sequence := some 0 }, .sends (between 1 2 (gpdu 9 [2] [] (some 0))),
    .receives (between 2 1 (gpdu 7 [3] [] (some 4))), .delivers 1 [3] (some 4), .receives (between 2 1 (gpdu 7 [6] [] (some 6))), .receives (between 2 1 (gpdu 7 [5] [] (some 5))), .delivers 1 [5] (some 5), .resumes (between 2 1 (gpdu 7 [6] [] (some 6))), .delivers 1 [6] (some 6)]
  ++ storyAt 21 21 "GGSN" [.configured { kind := .ggsn, addresses := [ip 3] }, .tunnelSet (orderedTunnel .gn 3 2), .tpduFromAbove 1 [1] {}, .sends (between 3 2 (gpdu 9 [1] [] (some 1))), .receives (between 2 3 (gpdu 7 [3] [] (some 4))), .delivers 1 [3] none, .receives (between 2 3 (gpdu 7 [3] [] (some 5))), .delivers 1 [3] none]
  ++ storyAt 31 31 "SGSN" [.configured { kind := .sgsn, addresses := [ip 2] }, .tunnelSet (orderedTunnel .iu 2 1 true), .receives (between 1 2 (gpdu 7 [3] [] (some 4))), .delivers 1 [3] (some 4), .receives (between 1 2 (gpdu 7 [4] [] (some 5))), .delivers 1 [4] (some 5)]
  ++ storyAt 41 41 "SGW" [.configured { kind := .sgw, addresses := [ip 4] }, .tunnelSet { id := 1, interface := .s1u, here := some ⟨ip 4, 7, 2152⟩, there := some ⟨ip 5, 9, 2152⟩, peerKind := some .enb, onward := some 2 },
    .tunnelSet { id := 2, interface := .s12, there := some ⟨ip 1, 3, 2152⟩, peerKind := some .rnc, use := .indirectForwarding, procedure := .interRatHandover }, .receives (between 5 4 (gpdu 7 [1] [] (some 8))), .relays (between 4 1 (gpdu 3 [1] [] (some 8)))]
  ++ storyAt 51 51 "eNB" [.configured { kind := .enb, addresses := [ip 5] }, .tunnelSet { id := 1, interface := .s1u, here := some ⟨ip 5, 9, 2152⟩, there := some ⟨ip 4, 7, 2152⟩, peerKind := some .sgw, onward := some 2 },
    .tunnelSet { id := 2, interface := .x2, there := some ⟨ip 6, 3, 2152⟩, peerKind := some .enb, use := .directForwarding, procedure := .x2Handover }, .receives (between 4 5 (gpdu 9 [1] [] (some 8))), .relays (between 5 6 (gpdu 3 [1] [(0xc0, [0x7f, 0xff])])), .tpduFromAbove 1 [2] {}, .sends (between 5 4 (gpdu 7 [2]))]

/-! ## End Markers and forwarding -/

def markerScenario : List Event :=
  storyAt 1 1 "SGW" [.configured { kind := .sgw, addresses := [ip 1] }, .tunnelSet { id := 1, interface := .s1u, here := some ⟨ip 1, 1, 2152⟩, there := some ⟨ip 2, 11, 2152⟩, peerKind := some .enb }, .tunnelSet { id := 2, interface := .s1u, here := some ⟨ip 1, 2, 2152⟩, there := some ⟨ip 2, 12, 2152⟩, peerKind := some .enb },
    .tunnelSet { id := 3, interface := .s1u, there := some ⟨ip 6, 13, 2152⟩, peerKind := some .enb, use := .indirectForwarding, procedure := .tauRauSgwChange }, .tunnelSet { id := 4, interface := .other, there := some ⟨ip 7, 14, 2152⟩, peerKind := some .sgw, use := .indirectForwarding, procedure := .tauRauSgwChange },
    .tpduFromAbove 1 [1] {}, .sends (between 1 2 (gpdu 11 [1])), .bearersModified [⟨1, ⟨ip 3, 21, 2152⟩⟩, ⟨2, ⟨ip 2, 12, 2152⟩⟩], .sends (between 1 2 (endMarkerMessage 11 [] privateElement)), .enterpriseRegistered true, .tunnelSet { id := 1, interface := .s1u, here := some ⟨ip 1, 1, 2152⟩, there := some ⟨ip 3, 21, 2152⟩, peerKind := some .enb },
    .tpduFromAbove 1 [2] {}, .sends (between 1 3 (gpdu 21 [2])), .settled, .tunnelReleased 4]
  ++ storyAt 31 31 "gNB" [.configured { kind := .gnb, addresses := [ip 2] }, .tunnelSet { id := 1, interface := .n3, there := some ⟨ip 1, 1, 2152⟩, peerKind := some .upf, use := .indirectForwarding, procedure := .betweenSystems, flows := [{ flow := 5, erab := some 1 }, { flow := 6, erab := some 1 }] },
    .tunnelSet { id := 2, interface := .n3, there := some ⟨ip 1, 2, 2152⟩, peerKind := some .upf }, .tunnelSet { id := 3, interface := .xn, there := some ⟨ip 3, 3, 2152⟩, peerKind := some .gnb, use := .directForwarding, procedure := .xnHandover },
    .tpduFromAbove 1 [1] {}, .sends (between 2 1 (gpdu 1 [1] [downlinkContainer 5])), .noMoreGpdus 1, .sends (between 2 1 (endMarkerMessage 1 [downlinkContainer 5])), .tpduFromAbove 2 [1] {}, .sends (between 2 1 (gpdu 2 [1] [uplinkContainer 5])), .flowsMoved 2, .sends (between 2 1 (endMarkerMessage 2)), .tpduFromAbove 2 [1] {}, .sends (between 2 1 (gpdu 2 [1] [uplinkContainer 6])),
    .tpduFromAbove 3 [1] {}, .sends (between 2 3 (gpdu 3 [1] [downlinkContainer 5, (0xc0, [0x0f, 0xff])])), .sends (between 2 3 (gpdu 3 [1] [downlinkContainer 5, (0x03, [3, 0xff, 0xff, 0, 0, 0])])), .settled]
  ++ storyAt 61 61 "UPF" [.configured { kind := .upf, addresses := [ip 1] }, .tunnelSet { id := 1, interface := .n19, there := some ⟨ip 4, 4, 2152⟩, peerKind := some .upf }, .noMoreGpdus 1, .settled]
  ++ storyAt 71 71 "MME" [.configured { kind := .mme, addresses := [ip 5] }, .tunnelSet { id := 1, interface := .s11u, here := some ⟨ip 5, 1, 2152⟩, peerKind := some .sgw }, .receives (between 1 5 (endMarkerMessage 1)), .discards true, .releasesResources 1]
  ++ storyAt 81 81 "SGSN" [.configured { kind := .sgsn, addresses := [ip 6] }, .tunnelSet { id := 1, interface := .gn, here := some ⟨ip 6, 1, 2152⟩, peerKind := some .ggsn }, .tunnelSet { id := 2, interface := .gn, there := some ⟨ip 7, 2, 2152⟩, peerKind := some .sgsn, use := .directForwarding, procedure := .interSgsnRau },
    .contextMoved 1 2 [[1], [2]], .sends (between 6 7 (gpdu 2 [1])), .sends (between 6 7 (gpdu 2 [2])), .receives (between 8 6 (gpdu 1 [3])), .relays (between 6 7 (gpdu 2 [3])), .settled]

/-- A PGW marks the T-PDUs of two applications of the same kind on S5; the SGW sends the mark on to an eNodeB, which does not use it. -/
def serviceClassScenario : List Event :=
  let marked (teid : Nat) (o : Octets) : Octets := gpdu teid o [(0x20, [3, 0])]
  storyAt 1 1 "PGW" [.configured { kind := .pgw, addresses := [ip 1] }, .tunnelSet { id := 1, interface := .s5, there := some ⟨ip 2, 2, 2152⟩, peerKind := some .sgw }, .tpduFromAbove 1 [1] { treatment := some 1 }, .sends (between 1 2 (marked 2 [1])), .tpduFromAbove 1 [2] { treatment := some 1 }, .sends (between 1 2 (marked 2 [2]))]
  ++ storyAt 11 11 "eNB" [.configured { kind := .enb, addresses := [ip 3] }, .tunnelSet { id := 1, interface := .s1u, here := some ⟨ip 3, 3, 2152⟩, peerKind := some .sgw }, .receives (between 2 3 (marked 3 [1])), .uses .serviceClass false, .delivers 1 [1] none]

/-! ## Frames -/

def downFrame (number : Nat) : Octets := padded ([0x0e, 0xc5, 0x63] ++ octets 8 1000 ++ octets 3 number ++ octets 4 8 ++ octets 3 7 ++ octets 2 6)
def upFrame : Octets := padded ([0x1f, 0x45] ++ octets 8 1000 ++ octets 8 2000 ++ octets 8 3000 ++ octets 4 11 ++ octets 4 12 ++ octets 3 9 ++ [0x1f, 1] ++ octets 2 9574 ++ octets 2 10000 ++ octets 4 4000000000 ++ octets 4 5)
def richFlow : FlowSetup := { flow := 5, reflective := true, monitoring := true, redundant := true, congestion := true, bitrate := true }
def sessionScenario : List Event :=
  let down (teid number : Nat) := gpdu teid [1] [(0x85, downFrame number)]
  let up := gpdu 7 [2] [(0x85, upFrame)]
  let n3 : Tunnel := { id := 1, interface := .n3, here := some ⟨ip 1, 7, 2152⟩, there := some ⟨ip 2, 9, 2152⟩, peerKind := some .gnb, session := some 1, flows := [richFlow], ipType := some true }
  storyAt 1 1 "UPF" [.configured { kind := .upf, addresses := [ip 1] }, .tunnelSet n3, .tpduFromAbove 1 [1] {}, .sends (between 1 2 (down 9 9)), .frameIsAbout { fullDownlink.facts with flow := some 5 },
    .receives (between 2 1 up), .treatsAsFlow 5, .uses .flowSequence true, .uses .delays true, .uses .congestion true, .uses .bitrate true, .uses .frameSpare false, .delivers 1 [2] none, .receives (between 2 1 up), .discards true,
    .receives (between 2 1 (gpdu 7 [2] [(0x85, padded [0x10, 0x45, 1, 1])])), .uses .d1Indication false]
  ++ storyAt 31 31 "gNB" [.configured { kind := .gnb, addresses := [ip 2] }, .tunnelSet { n3 with here := n3.there, there := n3.here, peerKind := some .upf }, .tunnelSet { id := 2, interface := .xn, there := some ⟨ip 3, 5, 2152⟩, peerKind := some .gnb },
    .receives (between 1 2 (down 9 9)), .treatsAsFlow 5, .uses .rqi true, .uses .ppi true, .uses .qmp true, .uses .flowSequence true, .uses .frameSpare false, .uses .mbsSequence true, .neededByPeer true, .relays (between 2 3 (down 5 9)), .receives (between 1 2 (down 9 9)), .discards true,
    .tpduFromAbove 1 [2] {}, .sends (between 2 1 up), .frameIsAbout fullUplink.facts,
    .tpduFromAbove 1 [2] {}, .sends (between 2 1 (gpdu 7 [2] [(0x85, [0x10, 0x46, 0x80, 1, 9, 0])])), .frameIsAbout { flow := some 6 }]
  ++ storyAt 51 51 "R-UPF" [.configured { kind := .upf, addresses := [ip 5] }, .tunnelSet { id := 1, interface := .n3, here := some ⟨ip 5, 3, 2152⟩, peerKind := some .gnb, onward := some 2 }, .tunnelSet { id := 2, interface := .n9, there := some ⟨ip 1, 8, 2152⟩, peerKind := some .upf, flows := [richFlow] },
    .receives (between 2 5 (gpdu 3 [2] [(0x85, upFrame)])), .relays (between 5 1 (gpdu 8 [2] [(0x85, upFrame)]))]
  ++ storyAt 61 61 "I-UPF" [.configured { kind := .upf, addresses := [ip 4] }, .tunnelSet { id := 1, interface := .n9, there := some ⟨ip 1, 8, 2152⟩, peerKind := some .upf, flows := [{ flow := 5, delayReporting := true }] }, .tpduFromAbove 1 [3] {}, .sends (between 4 1 (gpdu 8 [3] [(0x85, padded ([0x10, 0x85] ++ octets 4 13))])), .frameIsAbout { flow := some 5, n3n9Delay := some 13 }]

def setScenario : List Event :=
  let packet (o : Octets) (number position : Nat) (last burst : Bool) := between 1 2 (gpdu 9 o [downlinkContainer 5, setContainer 5 number position 3 last burst (some 4000)])
  let facts (set position : Nat) (last burst : Bool) : GtpuAct := .frameIsAbout { flow := some 5, pduSet := some { set := set, position := position, last := last, endOfBurst := burst, importance := some 3, size := some 4000 } }
  storyAt 1 1 "UPF" [.configured { kind := .upf, addresses := [ip 1] }, .tunnelSet { id := 1, interface := .n3, there := some ⟨ip 2, 9, 2152⟩, peerKind := some .gnb }, .tpduFromAbove 1 [1] {}, .sends (packet [1] 700 0 false false), facts 1 0 false false, .tpduFromAbove 1 [2] {}, .sends (packet [2] 700 1 true false), facts 1 1 true false,
    .tpduFromAbove 1 [3] {}, .sends (packet [3] 701 0 true true), facts 2 0 true true]
  ++ storyAt 21 21 "gNB" [.configured { kind := .gnb, addresses := [ip 2] }, .tunnelSet { id := 1, interface := .n3, here := some ⟨ip 2, 9, 2152⟩, peerKind := some .upf }, .receives (packet [1] 700 0 false false), .treatsAsFlow 5, .uses .setSpare false, .delivers 1 [1] none]

end FiveG.Gtpu
