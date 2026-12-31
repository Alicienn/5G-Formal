import FiveG.Gtpu.Header

/-! The outer IP and UDP headers of GTP-U messages, fragmentation and Diffserv marking (29.281 4.2.2 to 4.2.5, 4.4; 38.414 5). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- A datagram that a node sends, as the IP layer sees it. `size`: of the outer IP packet before fragmentation, in octets. `fragments`: the sizes of the IP packets sent, `[]` when it is whole. `peerTakesZero`: it is ensured that the peer and the path support a UDP checksum of zero.
`marking`: the DSCP that the configured mapping gives for the packet; `none` when it gives none, or when what decides it is not known.
From: 29.281 4.2.4, 29.281 4.4 -/
structure OuterPacket where
  core : Bool
  protocol : Nat
  ipv6 : Bool
  size : Nat
  fragments : List Nat := []
  firstMtu : Option Nat := none
  pathMtu : Option Nat := none
  zeroChecksum : Bool := false
  peerTakesZero : Bool := false
  dscp : Nat := 0
  marking : Option Nat := none
deriving DecidableEq
def outerPackets (s : GtpuStep) : List OuterPacket := match s.act with
  | .sends d | .relays d =>
    let ipv6 := d.source.length == 16; let t := (readMessage d.payload).bind fun m => s.before.tunnelTo d m s.cause
    let quality := match s.cause with | .tpduFromAbove _ _ g => g.quality | _ => none
    [⟨s.before.config.kind.inCore, d.protocol, ipv6, (if ipv6 then 40 else 20) + 8 + d.payload.length, d.fragments, t.bind (·.firstMtu), t.bind (·.pathMtu), d.zeroChecksum, (s.before.peers.get? (addressKey d.target)).any (·.zeroChecksum),
      d.dscp, quality.bind fun q => (s.before.config.codePoints.find? (·.traffic == q)).map (·.dscp)⟩]
  | _ => []

/-- UDP over IP is the only path protocol for GTP-U messages. -/
abbrev udpIsThePath : Rule OuterPacket where
  sources := [⟨"29.281", "4.4.1"⟩, ⟨"29.281", "4.4.0"⟩, ⟨"38.414", "5.1"⟩, ⟨"38.414", "5.2"⟩, ⟨"38.414", "5.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.protocol = 17
  respected := ⟨true, 17, true, 1000, [], some 1500, some 1400, true, true, 46, some 46⟩
  broken := ⟨true, 6, true, 1000, [], some 1500, some 1400, true, true, 46, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udpIsThePath.watch : Watch udpIsThePath where read := observe outerPackets

/-- With IPv6, the UDP checksum is not set to zero unless it is ensured that the peer and the path to it support this. -/
abbrev zeroChecksumOnlyIfSupported : Rule OuterPacket where
  sources := [⟨"29.281", "4.4.2.0"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.ipv6 = true ∧ x.peerTakesZero = false
  demands x := x.zeroChecksum = false
  respected := ⟨true, 17, true, 1000, [], some 1500, some 1400, false, false, 46, some 46⟩
  broken := ⟨true, 17, true, 1000, [], some 1500, some 1400, true, false, 46, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroChecksumOnlyIfSupported.watch : Watch zeroChecksumOnlyIfSupported where read := observe outerPackets

/-- At a core network endpoint, if the outer IP packet is larger than the MTU of the first link towards the destination, the sender fragments it. -/
abbrev fragmentsForFirstLink : Rule OuterPacket where
  sources := [⟨"29.281", "4.2.4"⟩, ⟨"29.281", "4.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.core = true ∧ ∃ m ∈ x.firstMtu, m < x.size
  demands x := 2 ≤ x.fragments.length ∧ ∀ m ∈ x.firstMtu, ∀ n ∈ x.fragments, n ≤ m
  respected := ⟨true, 17, true, 2000, [1400, 640], some 1500, some 1400, false, false, 46, some 46⟩
  broken := ⟨true, 17, true, 2000, [], some 1500, some 1400, false, false, 46, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fragmentsForFirstLink.watch : Watch fragmentsForFirstLink where read := observe outerPackets

/-- When the outer IP packet of a core network endpoint is larger than the smallest MTU of any link up to the receiver, the sender should preferably fragment it to that size. It is also asked of a packet that fits the first link and would otherwise be sent whole. -/
abbrev fragmentsForSmallestLink : Rule OuterPacket where
  sources := [⟨"29.281", "4.2.4"⟩, ⟨"29.281", "4.2.3"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.core = true ∧ ∃ m ∈ x.pathMtu, m < x.size
  demands x := 2 ≤ x.fragments.length ∧ ∀ m ∈ x.pathMtu, ∀ n ∈ x.fragments, n ≤ m
  respected := ⟨true, 17, true, 2000, [1400, 640], some 1500, some 1400, false, false, 46, some 46⟩
  broken := ⟨true, 17, true, 1450, [], some 1500, some 1400, false, false, 46, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fragmentsForSmallestLink.watch : Watch fragmentsForSmallestLink where read := observe outerPackets

/-- Unnecessary fragmentation should be avoided: a packet that fits every link is sent whole. -/
abbrev avoidsFragmentation : Rule OuterPacket where
  sources := [⟨"29.281", "4.2.2"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := (x.pathMtu.isSome = true ∨ x.firstMtu.isSome = true) ∧ (∀ m ∈ x.pathMtu, x.size ≤ m) ∧ ∀ m ∈ x.firstMtu, x.size ≤ m
  demands x := x.fragments = []
  respected := ⟨true, 17, true, 1000, [], some 1500, some 1400, false, false, 46, some 46⟩
  broken := ⟨true, 17, true, 1000, [600, 440], some 1500, some 1400, false, false, 46, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def avoidsFragmentation.watch : Watch avoidsFragmentation where read := observe outerPackets

/-- The DSCP is the one that the configured mapping gives: for an EPS bearer from its QCI and optionally its ARP priority level, for a QoS flow from its 5QI, its Priority Level if explicitly signalled, and optionally its ARP priority level. -/
abbrev marksAsMapped : Rule OuterPacket where
  sources := [⟨"29.281", "4.4.1"⟩, ⟨"38.414", "5.4"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.marking.isSome = true
  demands x := ∀ m ∈ x.marking, x.dscp = m
  respected := ⟨true, 17, true, 1000, [], some 1500, some 1400, false, false, 46, some 46⟩
  broken := ⟨true, 17, true, 1000, [], some 1500, some 1400, false, false, 0, some 46⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksAsMapped.watch : Watch marksAsMapped where read := observe outerPackets

/-- What is chosen dynamically for a message, to balance the load: the UDP source port or the flow label. `type`: of the message.
From: 29.281 4.4.2.0 -/
structure LoadBalancing where
  type : Nat
  port : Bool
  label : Bool
deriving DecidableEq
def loadBalancings (s : GtpuStep) : List LoadBalancing := s.sent.flatMap fun x => s.notes.filterMap fun | .balancesLoad p l => some ⟨x.message.type, p, l⟩ | _ => none

/-- For every message except the Echo Response, the sending entity should set the UDP source port or the flow label dynamically, to help balancing the load. -/
abbrev balancesTheLoad : Rule LoadBalancing where
  sources := [⟨"29.281", "4.4.2.0"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.type ≠ 2
  demands x := x.port = true ∨ x.label = true
  respected := ⟨255, true, false⟩
  broken := ⟨255, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def balancesTheLoad.watch : Watch balancesTheLoad where read := observe loadBalancings

/-- An IP packet received in fragments. `complete`: all of them arrived. `passed`: the reassembled packet is passed to the IP, UDP and GTP-U layers.
From: 29.281 4.2.5 -/
structure Reassembly where
  core : Bool
  complete : Bool
  passed : Bool
deriving DecidableEq
def reassemblies (s : GtpuStep) : List Reassembly := match s.act, s.cause with
  | .reassembles b, .receives d => if d.fragments.isEmpty then [] else [⟨s.start.config.kind.inCore, true, b⟩]
  | .reassembles b, .receivesPartOf _ => [⟨s.start.config.kind.inCore, false, b⟩]
  | _, _ => []

/-- A core network receiving endpoint reassembles the fragments of a datagram, and passes the packet to the IP, UDP and GTP-U layers once it is complete, not before. -/
abbrev reassemblesFragments : Rule Reassembly where
  sources := [⟨"29.281", "4.2.5"⟩, ⟨"29.281", "4.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.core = true
  demands x := x.passed = x.complete
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reassemblesFragments.watch : Watch reassemblesFragments where read := observe reassemblies

/-- The IP reassembly buffer of a node, in octets. `headers`: the outer IP, UDP and GTP headers with the extension headers.
From: 29.281 4.2.5 -/
structure ReassemblyBuffer where
  core : Bool
  size : Nat
  innerMtu : Nat
  headers : Nat
deriving DecidableEq
def reassemblyBuffers (s : GtpuStep) : List ReassemblyBuffer := match s.act with | .reassemblyBuffer a b c => [⟨s.before.config.kind.inCore, a, b, c⟩] | _ => []

/-- At a core network endpoint, the reassembly buffer is at least the inner MTU plus the size of the tunnel headers. -/
abbrev bufferIsLargeEnough : Rule ReassemblyBuffer where
  sources := [⟨"29.281", "4.2.5"⟩, ⟨"29.281", "4.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.core = true
  demands x := x.innerMtu + x.headers ≤ x.size
  respected := ⟨true, 1544, 1500, 44⟩
  broken := ⟨true, 1500, 1500, 44⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferIsLargeEnough.watch : Watch bufferIsLargeEnough where read := observe reassemblyBuffers

/-- What is done to an inner IP packet between tunnels. `together`: by another function in the same node, not by the tunnel endpoint. `ttlChanged`: the hopcount or TTL is changed. `dropped`: the packet is discarded or rejected.
From: 29.281 4.2.3 -/
structure InnerPacketFate where
  core : Bool
  together : Bool
  ttlChanged : Bool
  dropped : Bool
deriving DecidableEq
def innerPacketFates (s : GtpuStep) : List InnerPacketFate := match s.act with | .handlesInner a b c => [⟨s.before.config.kind.inCore, a, b, c⟩] | _ => []

/-- A core network tunnel endpoint does not need to change the hopcount or TTL of an inner IP packet. -/
abbrev mayLeaveTtl : Rule InnerPacketFate where
  sources := [⟨"29.281", "4.2.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.core = true ∧ x.together = false
  demands x := x.ttlChanged = false
  respected := ⟨true, false, false, false⟩
  broken := ⟨true, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveTtl.watch : Watch mayLeaveTtl where read := observe innerPacketFates

/-- A co-located function may change it, and may discard or reject the packet. -/
abbrev coLocatedMayActOnInner : Rule InnerPacketFate where
  sources := [⟨"29.281", "4.2.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.core = true ∧ x.together = true
  demands x := x.ttlChanged = true ∨ x.dropped = true
  respected := ⟨true, true, true, false⟩
  broken := ⟨true, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coLocatedMayActOnInner.watch : Watch coLocatedMayActOnInner where read := observe innerPacketFates

/-! ## Addresses -/

/-- The source address of a message, and the addresses of the node that sends it.
From: 29.281 4.4.3 -/
structure MessageOrigin where
  type : Nat
  source : Octets
  own : List Octets
deriving DecidableEq
def messageOrigins (s : GtpuStep) : List MessageOrigin := if s.before.config.addresses.isEmpty then [] else s.sent.map fun x => ⟨x.message.type, x.datagram.source, s.before.config.addresses⟩

/-- The source address of an Echo Request, a G-PDU, an Error Indication, an End Marker and a Tunnel Status is one of the entity that sends it. -/
abbrev sourceIsOwnAddress : Rule MessageOrigin where
  sources := [⟨"29.281", "4.4.3.1"⟩, ⟨"29.281", "4.4.3.3"⟩, ⟨"29.281", "4.4.3.4"⟩, ⟨"29.281", "4.4.3.6"⟩, ⟨"29.281", "4.4.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type ∈ [1, 255, 26, 254, 253]
  demands x := x.source ∈ x.own
  respected := ⟨255, [10, 0, 0, 1], [[10, 0, 0, 1], [10, 0, 0, 3]]⟩
  broken := ⟨255, [10, 0, 0, 2], [[10, 0, 0, 1], [10, 0, 0, 3]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceIsOwnAddress.watch : Watch sourceIsOwnAddress where read := observe messageOrigins

/-- The destination address of an Echo Request, and the addresses known to be of GTP-U entities.
From: 29.281 4.4.3.1 -/
structure EchoTarget where
  target : Octets
  known : List Octets
deriving DecidableEq
def echoTargets (s : GtpuStep) : List EchoTarget := s.sent.flatMap fun x => if x.message.type = 1 && !s.before.peers.isEmpty then
    let k := addressKey x.datagram.target; [⟨x.datagram.target, ((s.before.peers.get? k).map (·.address)).toList⟩] else []

/-- The destination address of an Echo Request is one of the destination GTP-U entity. -/
abbrev echoGoesToAPeer : Rule EchoTarget where
  sources := [⟨"29.281", "4.4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.target ∈ x.known
  respected := ⟨[10, 0, 0, 2], [[10, 0, 0, 2]]⟩
  broken := ⟨[10, 0, 0, 2], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoGoesToAPeer.watch : Watch echoGoesToAPeer where read := observe echoTargets

/-- A message that a node sends on a tunnel that is known without looking at the message: the T-PDU was given for it, the End Marker is asked for it, or it is where a message received is relayed. `tunnel`: the end that the control plane gave.
From: 29.281 4.2.1, 29.281 4.4.3 -/
structure TunnelledMessage where
  type : Nat
  tunnel : TunnelEnd
  teid : Nat
  target : Octets
deriving DecidableEq
def tunnelledMessages (s : GtpuStep) : List TunnelledMessage := s.sent.flatMap fun x => if x.message.type ∈ [255, 254, 253] then ((s.asked x).bind (·.there)).toList.map fun e => ⟨x.message.type, e, x.message.header.teid, x.datagram.target⟩ else []

/-- The TEID of a G-PDU, an End Marker or a Tunnel Status is the one of its tunnel, as the control plane gave it, also when this value is all zeros; for IP multicast, it is the C-TEID. -/
abbrev teidTellsTheTunnel : Rule TunnelledMessage where
  sources := [⟨"29.281", "4.2.1"⟩, ⟨"29.281", "4.2.6.2"⟩, ⟨"29.281", "5.1"⟩, ⟨"29.281", "7.1"⟩, ⟨"29.281", "7.3.2.2"⟩, ⟨"29.281", "8.7"⟩, ⟨"38.414", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.teid = x.tunnel.teid
  respected := ⟨255, ⟨[10, 0, 0, 2], 9, 2152⟩, 9, [10, 0, 0, 2]⟩
  broken := ⟨255, ⟨[10, 0, 0, 2], 9, 2152⟩, 0, [10, 0, 0, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def teidTellsTheTunnel.watch : Watch teidTellsTheTunnel where read := observe tunnelledMessages

/-- Its destination address is the one of its tunnel: the address of the destination entity, received with NGAP for a PDU session on the NG interface. -/
abbrev goesToTheTunnelEnd : Rule TunnelledMessage where
  sources := [⟨"29.281", "4.4.3.3"⟩, ⟨"29.281", "4.4.3.6"⟩, ⟨"29.281", "4.4.3.7"⟩, ⟨"38.414", "5.3"⟩, ⟨"38.414", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies _ := True
  demands x := x.target = x.tunnel.address
  respected := ⟨255, ⟨[10, 0, 0, 2], 9, 2152⟩, 9, [10, 0, 0, 2]⟩
  broken := ⟨255, ⟨[10, 0, 0, 2], 9, 2152⟩, 9, [10, 0, 0, 3]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def goesToTheTunnelEnd.watch : Watch goesToTheTunnelEnd where read := observe tunnelledMessages

/-- Where an End Marker or a Tunnel Status is sent from, when G-PDUs were sent on its tunnel. `sameAddress`, `samePort`: one of these G-PDUs had the same source address, the same source address and port.
From: 29.281 4.4.2.6, 29.281 4.4.3.6, 29.281 4.4.3.7 -/
structure MarkerOrigin where
  type : Nat
  sameAddress : Bool
  samePort : Bool
deriving DecidableEq
def markerOrigins (s : GtpuStep) : List MarkerOrigin := s.sent.flatMap fun x => if x.message.type ∉ [254, 253] then [] else match x.tunnel with
  | some t => let o := (s.before.stream t.id).origins; if o.isEmpty then [] else [⟨x.message.type, o.contains (keyOf [addressKey x.datagram.source]), o.contains (keyOf [addressKey x.datagram.source, x.datagram.sourcePort])⟩]
  | none => []

/-- The source address of an End Marker or a Tunnel Status is the one used for the G-PDUs of its tunnel. -/
abbrev markerAddressIsTheTunnels : Rule MarkerOrigin where
  sources := [⟨"29.281", "4.4.3.6"⟩, ⟨"29.281", "4.4.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type ∈ [254, 253]
  demands x := x.sameAddress = true
  respected := ⟨254, true, true⟩
  broken := ⟨254, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerAddressIsTheTunnels.watch : Watch markerAddressIsTheTunnels where read := observe markerOrigins

/-- The UDP source port of an End Marker is one used for the G-PDUs of its tunnel. -/
abbrev markerPortIsTheTunnels : Rule MarkerOrigin where
  sources := [⟨"29.281", "4.4.2.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 254
  demands x := x.samePort = true
  respected := ⟨254, true, true⟩
  broken := ⟨254, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerPortIsTheTunnels.watch : Watch markerPortIsTheTunnels where read := observe markerOrigins

/-- The UDP destination port of an End Marker. `ofTunnel`: the one to which the node sends on the tunnel that the End Marker is for.
From: 29.281 4.4.2.6 -/
structure MarkerTarget where
  port : Nat
  ofTunnel : Nat
deriving DecidableEq
def markerTargets (s : GtpuStep) : List MarkerTarget := s.sent.flatMap fun x => if x.message.type != 254 then [] else ((x.tunnel.or (s.asked x)).bind (·.there)).toList.map fun e => ⟨x.datagram.targetPort, e.port⟩

/-- The UDP destination port of an End Marker is the one of its tunnel. -/
abbrev markerGoesToTheTunnelsPort : Rule MarkerTarget where
  sources := [⟨"29.281", "4.4.2.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.port = x.ofTunnel
  respected := ⟨2152, 2152⟩
  broken := ⟨2153, 2152⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerGoesToTheTunnelsPort.watch : Watch markerGoesToTheTunnelsPort where read := observe markerTargets

/-- A Transport Layer Address in an NGAP message.
From: 38.414 5.3 -/
structure AddressInNgap where
  address : SignalledAddress
deriving DecidableEq
def addressesInNgap (s : GtpuStep) : List AddressInNgap := match s.act with | .signalsAddress a => [⟨a⟩] | _ => []

/-- The Transport Layer Address signalled in NGAP has 32 bits for an IPv4 address, 128 bits for an IPv6 address, 160 bits for both, with the IPv4 address first. -/
abbrev ngapAddressLength : Rule AddressInNgap where
  sources := [⟨"38.414", "5.3"⟩]
  strength := .must
  actors := ["NG-RAN node", "5GC"]
  applies x := x.address.ipv4.isSome = true ∨ x.address.ipv6.isSome = true
  demands x := x.address.value = x.address.ipv4.getD [] ++ x.address.ipv6.getD [] ∧ x.address.bits = (if x.address.ipv4.isSome then 32 else 0) + (if x.address.ipv6.isSome then 128 else 0)
  respected := ⟨⟨32, [10, 0, 0, 1], some [10, 0, 0, 1], none⟩⟩
  broken := ⟨⟨128, [10, 0, 0, 1], some [10, 0, 0, 1], none⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngapAddressLength.watch : Watch ngapAddressLength where read := observe addressesInNgap

/-- Whether an operator can set a parameter of a node.
From: 29.281 12.1, 38.414 5.4 -/
structure ParameterSetting where
  parameter : GtpParameter
  configurable : Bool
deriving DecidableEq
def parameterSettings (s : GtpuStep) : List ParameterSetting := match s.act with | .canConfigure p b => [⟨p, b⟩] | _ => []

/-- T3-RESPONSE and N3-REQUESTS are not fixed: they can be configured. -/
abbrev timersCanBeConfigured : Rule ParameterSetting where
  sources := [⟨"29.281", "12.1"⟩, ⟨"29.281", "12.2"⟩, ⟨"29.281", "12.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.parameter = .t3Response ∨ x.parameter = .n3Requests
  demands x := x.configurable = true
  respected := ⟨.t3Response, true⟩
  broken := ⟨.t3Response, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersCanBeConfigured.watch : Watch timersCanBeConfigured where read := observe parameterSettings

/-- O&M can configure the mapping between traffic categories and Diffserv code points. -/
abbrev markingCanBeConfigured : Rule ParameterSetting where
  sources := [⟨"38.414", "5.4"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies x := x.parameter = .codePoints
  demands x := x.configurable = true
  respected := ⟨.codePoints, true⟩
  broken := ⟨.codePoints, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markingCanBeConfigured.watch : Watch markingCanBeConfigured where read := observe parameterSettings

end FiveG.Gtpu
