import FiveG.Gtpu.Paths

/-! Tunnels: who chooses the TEID, IP multicast, what a G-PDU carries, and between which nodes data is forwarded (29.281 4.2, 4.3.0, 5.1, 5.2.2.7, 7.1, 13). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-! ## The TEID -/

/-- A tunnel as it is set up at a node. `teid`: the one at which the node receives. `peerTeid`: the one that the control plane gives for its peer.
From: 29.281 5.1 -/
structure TunnelSetup where
  interface : UserInterface
  multicast : Bool
  teid : Option Nat
  peerTeid : Option Nat
deriving DecidableEq
def tunnelSetups (s : GtpuStep) : List TunnelSetup := match s.act with | .tunnelSet t => [⟨t.interface, t.multicast, t.here.map (·.teid), t.there.map (·.teid)⟩] | _ => []

/-- When it sets up a tunnel, a GTP-U entity does not give the value all zeros to its own TEID. -/
abbrev ownTeidIsNotZero : Rule TunnelSetup where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.multicast = false ∧ x.teid.isSome = true
  demands x := ∀ t ∈ x.teid, t ≠ 0
  respected := ⟨.n3, false, some 7, some 9⟩
  broken := ⟨.n3, false, some 0, some 9⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownTeidIsNotZero.watch : Watch ownTeidIsNotZero where read := observe tunnelSetups

/-- What a node does with a TEID that the control plane gives for its peer.
From: 29.281 5.1 -/
structure PeerTeid where
  teid : Nat
  accepted : Bool
deriving DecidableEq
def peerTeids (s : GtpuStep) : List PeerTeid := match s.act, s.cause with
  | .accepts id b, .tunnelSet t => if t.id != id then [] else t.there.toList.map fun e => ⟨e.teid, b⟩
  | _, _ => []

/-- A GTP-U entity that receives a peer's TEID with the value all zeros accepts it as valid. -/
abbrev zeroPeerTeidAccepted : Rule PeerTeid where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.teid = 0
  demands x := x.accepted = true
  respected := ⟨0, true⟩
  broken := ⟨0, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroPeerTeidAccepted.watch : Watch zeroPeerTeidAccepted where read := observe peerTeids

/-- Whether a node chooses the TEID of a tunnel, or the C-TEID for IP multicast. `receives`: it receives on this tunnel.
From: 29.281 5.1, 29.281 4.2.6.2 -/
structure TeidChoice where
  multicast : Bool
  receives : Bool
  byThisNode : Bool
deriving DecidableEq
def teidChoices (s : GtpuStep) : List TeidChoice := match s.act with
  | .allocates id b => (s.before.tunnels.get? id).toList.map fun t => ⟨t.multicast, t.here.isSome, b⟩
  | _ => []

/-- The receiving end of a tunnel locally assigns the TEID that the sending side has to use, and the sending side does not. For IP multicast distribution, it is the source that allocates the C-TEID. -/
abbrev teidChosenByTheRightEnd : Rule TeidChoice where
  sources := [⟨"29.281", "5.1"⟩, ⟨"29.281", "3.1"⟩, ⟨"29.281", "4.2.6.2"⟩, ⟨"29.281", "7.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.byThisNode = if x.multicast then !x.receives else x.receives
  respected := ⟨false, true, true⟩
  broken := ⟨false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def teidChosenByTheRightEnd.watch : Watch teidChosenByTheRightEnd where read := observe teidChoices

/-- Whether a node tells its peer, with a control plane protocol, the TEID or the C-TEID that it chose.
From: 29.281 4.2.1, 29.281 4.2.6.2 -/
structure TeidSignalled where
  signalled : Bool
deriving DecidableEq
def teidsSignalled (s : GtpuStep) : List TeidSignalled := match s.act with
  | .signals id b => ((s.before.tunnels.get? id).toList.filter fun t => if t.multicast then t.here.isNone else t.here.isSome).map fun _ => ⟨b⟩
  | _ => []

/-- The TEID is signalled to the peer GTP-U entity with a control plane protocol; for IP multicast, the source signals the C-TEID to the destination. -/
abbrev teidIsSignalled : Rule TeidSignalled where
  sources := [⟨"29.281", "4.2.1"⟩, ⟨"29.281", "4.2.6.2"⟩, ⟨"29.281", "7.1"⟩, ⟨"29.281", "3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.signalled = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def teidIsSignalled.watch : Watch teidIsSignalled where read := observe teidsSignalled

/-- Whether the TEID that a node assigns can be predicted.
From: 29.281 5.1 -/
structure TeidPredictability where
  kind : GtpNodeKind
  interface : UserInterface
  predictable : Bool
deriving DecidableEq
def teidPredictabilities (s : GtpuStep) : List TeidPredictability := match s.act with
  | .predictable id b => (s.before.tunnels.get? id).toList.map fun t => ⟨s.before.config.kind, t.interface, b⟩
  | _ => []

/-- A PGW assigns the TEIDs of its S5, S8, S2a and S2b interfaces in a non-predictable manner. -/
abbrev pgwTeidsUnpredictable : Rule TeidPredictability where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "PGW"]
  applies x := x.kind = .pgw ∧ x.interface ∈ [.s5, .s8, .s2a, .s2b]
  demands x := x.predictable = false
  respected := ⟨.pgw, .s8, false⟩
  broken := ⟨.pgw, .s8, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pgwTeidsUnpredictable.watch : Watch pgwTeidsUnpredictable where read := observe teidPredictabilities

/-- To which tunnel a node delivers the T-PDU of a G-PDU just received. `arrivedOn`: the tunnel whose TEID the G-PDU has.
From: 29.281 4.2.1, 29.281 4.3.0 -/
structure TpduDelivery where
  arrivedOn : Nat
  deliveredTo : Nat
deriving DecidableEq
def tpduDeliveries (s : GtpuStep) : List TpduDelivery := match s.act, s.brought with
  | .delivers id o _, some m => if m.message.type != 255 || m.message.body != o then [] else m.tunnel.toList.map fun t => ⟨t.id, id⟩
  | _, _ => []

/-- The receiving entity uses the TEID to find the context to which the T-PDU belongs. -/
abbrev teidFindsTheContext : Rule TpduDelivery where
  sources := [⟨"29.281", "4.2.1"⟩, ⟨"29.281", "4.2.6.2"⟩, ⟨"29.281", "4.3.0"⟩, ⟨"29.281", "5.1"⟩, ⟨"29.281", "7.1"⟩, ⟨"29.281", "4.2.5"⟩, ⟨"38.414", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.deliveredTo = x.arrivedOn
  respected := ⟨1, 1⟩
  broken := ⟨1, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def teidFindsTheContext.watch : Watch teidFindsTheContext where read := observe tpduDeliveries

/-- A G-PDU received on a tunnel from another address than the one to which the node sends on this tunnel, and whether it is accepted.
From: 29.281 4.3.0 -/
structure OtherSource where
  accepted : Bool
deriving DecidableEq
def otherSources (s : GtpuStep) : List OtherSource := match s.brought with
  | some m => if m.message.type != 255 || !(m.tunnel.bind (·.there)).any (·.address != m.datagram.source) then [] else match s.act with
    | .delivers .. | .relays _ => [⟨true⟩]
    | .discards b => [⟨!b⟩]
    | _ => []
  | none => []

/-- A tunnel endpoint may receive G-PDUs from more than one GTP-U peer. -/
abbrev mayReceiveFromSeveral : Rule OtherSource where
  sources := [⟨"29.281", "4.3.0"⟩, ⟨"29.281", "3.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.accepted = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReceiveFromSeveral.watch : Watch mayReceiveFromSeveral where read := observe otherSources

/-- How many GTP-U protocol entities a node has for one IP address.
From: 29.281 4.3.0
Differs: FiveG.Sdap.SdapEntitiesOfUe, which counts the SDAP entities of a UE -/
structure EntitiesPerAddress where
  entities : Nat
deriving DecidableEq
def entitiesPerAddresses (s : GtpuStep) : List EntitiesPerAddress := match s.act with | .entitiesPerAddress n => [⟨n⟩] | _ => []

/-- There is one GTP-U protocol entity per IP address. -/
abbrev oneEntityPerAddress : Rule EntitiesPerAddress where
  sources := [⟨"29.281", "4.3.0"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.entities = 1
  respected := ⟨1⟩
  broken := ⟨2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneEntityPerAddress.watch : Watch oneEntityPerAddress where read := observe entitiesPerAddresses

/-! ## IP multicast distribution -/

/-- The IP address of a GTP-U Multicast Tunnel. `inRange`: it is in the range of RFC 4607, 232/8 or FF3x::/32.
From: 29.281 4.2.6.2 -/
structure GroupAddress where
  inRange : Bool
deriving DecidableEq
def groupAddresses (s : GtpuStep) : List GroupAddress := match s.act with | .tunnelSet t => if t.multicast then (t.there.or t.here).toList.map fun e => ⟨sourceSpecific e.address⟩ else [] | _ => []

/-- The destination address of the outer IP header is in the multicast address range that RFC 4607 specifies. -/
abbrev groupInRange : Rule GroupAddress where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.inRange = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupInRange.watch : Watch groupInRange where read := observe groupAddresses

/-- For how many MBMS bearer services or MBS sessions one C-TEID is.
From: 29.281 4.2.6.2
Differs: FiveG.Gtpu.InstanceScope, which counts the PDU sessions of a protocol instance -/
structure SessionsPerCteid where
  sessions : Nat
deriving DecidableEq
def sessionsPerCteid (s : GtpuStep) : List SessionsPerCteid := match s.act with | .cteidServes n => [⟨n⟩] | _ => []

/-- One C-TEID is allocated per MBMS bearer service or per MBS session. -/
abbrev oneCteidPerSession : Rule SessionsPerCteid where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.sessions = 1
  respected := ⟨1⟩
  broken := ⟨2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCteidPerSession.watch : Watch oneCteidPerSession where read := observe sessionsPerCteid

/-- Whether a node joins an IP multicast group. `wanted`: it is set up to receive from this group. `mbms`, `mbs`: it supports MBMS, MBS.
From: 29.281 4.2.6.2 -/
structure GroupJoining where
  kind : GtpNodeKind
  wanted : Bool
  mbms : Bool
  mbs : Bool
  joined : Bool
deriving DecidableEq
def groupJoinings (s : GtpuStep) : List GroupJoining := match s.act with
  | .joins a b => [⟨s.before.config.kind, (match s.cause with | .tunnelSet t => t.multicast && t.here.any (·.address == a) | _ => false), s.before.config.mbms, s.before.config.mbs, b⟩]
  | _ => []

/-- A RNC that decides to receive IP multicast packets, an eNodeB that supports MBMS and a gNB that supports MBS join the IP multicast group from which they are to receive. -/
abbrev joinsGroup : Rule GroupJoining where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node"]
  applies x := x.wanted = true ∧ (x.kind = .rnc ∨ (x.kind = .enb ∧ x.mbms = true) ∨ (x.kind = .gnb ∧ x.mbs = true))
  demands x := x.joined = true
  respected := ⟨.gnb, true, false, true, true⟩
  broken := ⟨.gnb, true, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsGroup.watch : Watch joinsGroup where read := observe groupJoinings

/-- A RNC that has not decided to receive, an eNodeB that does not support MBMS and a gNB that does not support MBS do not join. -/
abbrev joinsOnlyThen : Rule GroupJoining where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node"]
  applies x := (x.kind = .rnc ∧ x.wanted = false) ∨ (x.kind = .enb ∧ x.mbms = false) ∨ (x.kind = .gnb ∧ x.mbs = false)
  demands x := x.joined = false
  respected := ⟨.gnb, true, false, false, false⟩
  broken := ⟨.gnb, true, false, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsOnlyThen.watch : Watch joinsOnlyThen where read := observe groupJoinings

/-- A message about IP multicast: sent to a group, or caused by a message that came to a group. `multicastTunnel`: it goes on a GTP-U Multicast Tunnel, and `asSource`: this node only sends on it.
From: 29.281 4.2.6.2, 29.281 7.1 -/
structure GroupMessage where
  type : Nat
  multicastTunnel : Bool
  asSource : Bool
deriving DecidableEq
def groupMessages (s : GtpuStep) : List GroupMessage := s.sent.flatMap fun x =>
  let t := x.tunnel.or (s.asked x)
  if isMulticast x.datagram.target || t.any (·.multicast) || (x.answers.bind (·.trigger)).any (isMulticast ·.target) then [⟨x.message.type, t.any (·.multicast), t.any (·.here.isNone)⟩] else []

/-- With IP multicast transport, T-PDUs go on a GTP-U Multicast Tunnel, in one direction: from the source to the listeners. -/
abbrev multicastIsOneWay : Rule GroupMessage where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 255
  demands x := x.multicastTunnel = true ∧ x.asSource = true
  respected := ⟨255, true, true⟩
  broken := ⟨255, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastIsOneWay.watch : Watch multicastIsOneWay where read := observe groupMessages

/-- For IP multicast distribution, no Echo Request, Echo Response, Error Indication, Supported Extension Headers Notification or End Marker is used. -/
abbrev noSignallingOnMulticast : Rule GroupMessage where
  sources := [⟨"29.281", "7.1"⟩, ⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.type ∉ [1, 2, 26, 31, 254]
  respected := ⟨255, true, true⟩
  broken := ⟨254, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSignallingOnMulticast.watch : Watch noSignallingOnMulticast where read := observe groupMessages

/-- How the data of an MBMS bearer service or of an MBS session is transported between two nodes. `multicast`: with IP multicast. `delivery`: for an MBS session.
From: 29.281 4.2.6.1 -/
structure GroupDelivery where
  kind : GtpNodeKind
  peerKind : GtpNodeKind
  multicast : Bool
  delivery : Option MbsDelivery
deriving DecidableEq
def groupDeliveries (s : GtpuStep) : List GroupDelivery := match s.act with | .tunnelSet t => if t.interface ∈ [.m1, .sn, .n3mb, .n19mb] || t.multicast || t.mbs.isSome then t.peerKind.toList.map fun k => ⟨s.before.config.kind, k, t.multicast, t.mbs⟩ else [] | _ => []

/-- IP multicast transport may be used for MBMS data between the GGSN and an RNC, or between the MBMS GW and an eNodeB or an RNC; and for MBS data from the MB-UPF to NG-RAN nodes with shared delivery, or to UPFs with individual delivery. -/
abbrev mayUseMulticast : Rule GroupDelivery where
  sources := [⟨"29.281", "4.2.6.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.multicast = true
  demands x := (x.kind = .ggsn ∧ x.peerKind = .rnc) ∨ (x.kind = .mbmsGw ∧ x.peerKind ∈ [.enb, .rnc]) ∨ (x.kind = .mbUpf ∧ ∃ d ∈ x.delivery, if d.individual then x.peerKind = .upf else x.peerKind ∈ [.gnb, .ngEnb])
  respected := ⟨.mbUpf, .gnb, true, some ⟨false, true⟩⟩
  broken := ⟨.mbUpf, .upf, true, some ⟨false, true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseMulticast.watch : Watch mayUseMulticast where read := observe groupDeliveries

/-- For MBS data from the MB-UPF, unicast transport with separate tunnels may be used instead, to NG-RAN nodes with shared delivery and to UPFs with individual delivery. -/
abbrev mayUseUnicastForMbs : Rule GroupDelivery where
  sources := [⟨"29.281", "4.2.6.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.multicast = false ∧ x.delivery.isSome = true
  demands x := x.kind = .mbUpf ∧ ∃ d ∈ x.delivery, if d.individual then x.peerKind = .upf else x.peerKind ∈ [.gnb, .ngEnb]
  respected := ⟨.mbUpf, .gnb, false, some ⟨false, true⟩⟩
  broken := ⟨.mbUpf, .upf, false, some ⟨false, true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseUnicastForMbs.watch : Watch mayUseUnicastForMbs where read := observe groupDeliveries

/-- 5GC Individual MBS traffic delivery is only for multicast MBS sessions, not for broadcast ones. -/
abbrev individualDeliveryNotForBroadcast : Rule GroupDelivery where
  sources := [⟨"29.281", "4.2.6.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := ∃ d ∈ x.delivery, d.individual = true
  demands x := ∀ d ∈ x.delivery, d.broadcast = false
  respected := ⟨.mbUpf, .upf, true, some ⟨true, false⟩⟩
  broken := ⟨.mbUpf, .upf, true, some ⟨true, true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def individualDeliveryNotForBroadcast.watch : Watch individualDeliveryNotForBroadcast where read := observe groupDeliveries

/-! ## What a G-PDU carries -/

/-- A G-PDU sent. `body`: what follows the header and its extension headers. `given`: the T-PDU that the user plane entity gave for it, or that the node received and relays; `none` when it is not known. `headers`: the types of its extension headers.
From: 29.281 7.1 -/
structure GpduContent where
  body : Octets
  given : Option Octets
  headers : List Nat
deriving DecidableEq
def gpduContents (s : GtpuStep) : List GpduContent := s.sent.flatMap fun x => if x.message.type != 255 || x.message.extensions.isNone then [] else
  let given := if x.relayed then (s.brought.filter (·.message.type == 255)).map (·.message.body) else match s.cause with | .tpduFromAbove _ o g => if g.innerFragment then none else some o | _ => none
  [⟨x.message.body, given, x.message.headers.map (·.type)⟩]

/-- A T-PDU is sent encapsulated in a G-PDU: the GTP-U header with its extension headers, then the T-PDU, and no information element. -/
abbrev gpduIsHeaderAndTpdu : Rule GpduContent where
  sources := [⟨"29.281", "7.1"⟩, ⟨"29.281", "6.1"⟩, ⟨"29.281", "4.2.4"⟩, ⟨"29.281", "4.4.0"⟩, ⟨"38.414", "5.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.given.isSome = true
  demands x := ∀ o ∈ x.given, x.body = o
  respected := ⟨[], some [], [0x85]⟩
  broken := ⟨[1, 2, 255, 0, 0], some [1, 2], [0x85]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduIsHeaderAndTpdu.watch : Watch gpduIsHeaderAndTpdu where read := observe gpduContents

/-- A G-PDU has a T-PDU, unless it has a RAN Container, an Xw RAN Container, an NR RAN Container or a PDU Session Container. -/
abbrev gpduHasATpdu : Rule GpduContent where
  sources := [⟨"29.281", "7.1"⟩, ⟨"29.281", "6.1"⟩, ⟨"29.281", "5.2.2.4"⟩, ⟨"29.281", "5.2.2.5"⟩, ⟨"29.281", "5.2.2.6"⟩, ⟨"29.281", "5.2.2.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := ∀ t ∈ x.headers, t ∉ [0x81, 0x83, 0x84, 0x85]
  demands x := x.body ≠ []
  respected := ⟨[1], some [1], [0x20]⟩
  broken := ⟨[], none, [0x20]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduHasATpdu.watch : Watch gpduHasATpdu where read := observe gpduContents

/-- With one of these four extension headers, a G-PDU may be sent without a T-PDU. -/
abbrev gpduMayBeEmpty : Rule GpduContent where
  sources := [⟨"29.281", "5.2.2.4"⟩, ⟨"29.281", "5.2.2.5"⟩, ⟨"29.281", "5.2.2.6"⟩, ⟨"29.281", "5.2.2.7"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := ∃ t ∈ x.headers, t ∈ [0x81, 0x83, 0x84, 0x85]
  demands x := x.body = []
  respected := ⟨[], some [], [0x85]⟩
  broken := ⟨[1], some [1], [0x85]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduMayBeEmpty.watch : Watch gpduMayBeEmpty where read := observe gpduContents

/-- A G-PDU may include extension headers. -/
abbrev gpduMayHaveHeaders : Rule GpduContent where
  sources := [⟨"29.281", "7.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.headers ≠ []
  respected := ⟨[], some [], [0x85]⟩
  broken := ⟨[1], some [1], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduMayHaveHeaders.watch : Watch gpduMayHaveHeaders where read := observe gpduContents

/-- A G-PDU with a PDU Session Container and without T-PDU, received by a UPF between the PSA UPF and the NG-RAN. `forwarded`: it goes on to the next GTP-U entity with its PDU Session Container.
From: 29.281 5.2.2.7 -/
structure DummyRelay where
  forwarded : Bool
deriving DecidableEq
def dummyRelays (s : GtpuStep) : List DummyRelay := match s.brought with
  | some m => if s.start.config.kind != .upf || m.message.type != 255 || !(m.tunnel.bind (·.onward)).isSome || !m.message.body.isEmpty || (m.message.header? 0x85).isNone then [] else match s.act with
    | .relaysNothing => [⟨false⟩]
    | .relays _ => s.sent.map fun x => ⟨x.message.type == 255 && (x.message.header? 0x85).isSome⟩
    | _ => []
  | none => []

/-- An intermediate UPF forwards any such G-PDU to the next GTP-U entity, together with the PDU Session Container. -/
abbrev dummiesAreForwarded : Rule DummyRelay where
  sources := [⟨"29.281", "5.2.2.7"⟩]
  strength := .must
  actors := ["GTP-U entity", "UPF"]
  applies _ := True
  demands x := x.forwarded = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dummiesAreForwarded.watch : Watch dummiesAreForwarded where read := observe dummyRelays

/-- An extension header of a type that an intermediate node does not know, in a message that it relays. `forwarded`: the message relayed has it, with the same content.
From: 29.281 5.2.1 -/
structure HeaderRelay where
  type : Nat
  forwarded : Bool
deriving DecidableEq
def headerRelays (s : GtpuStep) : List HeaderRelay := match s.brought with
  | some m => (s.sent.filter (·.relayed)).flatMap fun x => (m.message.headers.filter fun h => !s.start.config.extensions.contains h.type).map fun h => ⟨h.type, x.message.headers.contains h⟩
  | none => []

/-- An intermediate node forwards an extension header that it does not know when the bits 8 and 7 of its type are 0 0 or 1 0. -/
abbrev unknownHeadersForwarded : Rule HeaderRelay where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type / 64 = 0 ∨ x.type / 64 = 2
  demands x := x.forwarded = true
  respected := ⟨0x25, true⟩
  broken := ⟨0xa5, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownHeadersForwarded.watch : Watch unknownHeadersForwarded where read := observe headerRelays

/-- When these bits are 0 1, it discards the content of the extension header and does not forward it. -/
abbrev unknownHeadersDropped : Rule HeaderRelay where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type / 64 = 1
  demands x := x.forwarded = false
  respected := ⟨0x45, false⟩
  broken := ⟨0x45, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownHeadersDropped.watch : Watch unknownHeadersDropped where read := observe headerRelays

/-! ## Between which nodes (29.281 13) -/

/-- A tunnel between two nodes for forwarding data. `supported`: the node that receives the data supports this.
From: 29.281 13 -/
structure ForwardingTunnel where
  kind : GtpNodeKind
  peerKind : GtpNodeKind
  use : TunnelUse
  procedure : TunnelProcedure
  directTunnel : Bool := false
  supported : Bool := true
deriving DecidableEq
def forwardingTunnels (s : GtpuStep) : List ForwardingTunnel := match s.act with | .tunnelSet t => t.peerKind.toList.map fun k => ⟨s.before.config.kind, k, t.use, t.procedure, t.directTunnel, t.forwardingSupported⟩ | _ => []

/-- The procedures in which T-PDUs are forwarded between two kinds of nodes, in either order. -/
def forwardingProcedures (a b : GtpNodeKind) (directTunnel : Bool) : List TunnelProcedure :=
  let are (x y : GtpNodeKind) : Bool := (a == x && b == y) || (a == y && b == x)
  if are .sgw .sgw then [.s1HandoverSgwRelocation, .interRatHandoverSgwRelocation, .tauRauSgwChange] else if are .sgsn .sgsn then [.interSgsnRau, .srnsRelocation, .psHandover, .tauRauGnGpSgsn]
  else if are .rnc .rnc then [.srnsRelocation] else if are .rnc .enb then [.interRatHandover, .interRatHandoverSgwRelocation] else if are .sgsn .enb then [.interRatHandover, .interRatHandoverSgwRelocation, .tauRauGnGpSgsn]
  else if are .enb .enb then [.x2Handover, .erabModification] else if are .sgsn .rnc then [.tauRauGnGpSgsn] else if are .sgsn .sgw then [.tauRauGnGpSgsn] ++ (if directTunnel then [] else [.tauRauSgwChange])
  else if are .sgw .enb then [.tauRauSgwChange] else if are .sgw .rnc then if directTunnel then [.tauRauSgwChange] else [] else []

/-- Data may be forwarded in a tunnel between two nodes in the procedures that clause 13 gives for these nodes. -/
abbrev mayForwardBetween : Rule ForwardingTunnel where
  sources := [⟨"29.281", "13.2"⟩, ⟨"29.281", "13.4"⟩, ⟨"29.281", "13.5"⟩, ⟨"29.281", "13.7"⟩, ⟨"29.281", "13.8"⟩, ⟨"29.281", "13.9"⟩, ⟨"29.281", "13.10"⟩, ⟨"29.281", "13.11"⟩, ⟨"29.281", "13.12"⟩, ⟨"29.281", "13.13"⟩, ⟨"29.281", "13.14"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.use ≠ .normal ∧ forwardingProcedures x.kind x.peerKind x.directTunnel ≠ []
  demands x := x.procedure ∈ forwardingProcedures x.kind x.peerKind x.directTunnel
  respected := ⟨.sgw, .sgw, .indirectForwarding, .tauRauSgwChange, false, true⟩
  broken := ⟨.sgw, .sgw, .indirectForwarding, .x2Handover, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayForwardBetween.watch : Watch mayForwardBetween where read := observe forwardingTunnels

/-- Between two SGWs there is a tunnel only for indirect forwarding: in an S1-based or inter-RAT handover with SGW relocation, or in a TAU or RAU with SGW change. -/
abbrev sgwToSgwOnlyThen : Rule ForwardingTunnel where
  sources := [⟨"29.281", "13.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind = .sgw ∧ x.peerKind = .sgw
  demands x := x.use = .indirectForwarding ∧ x.procedure ∈ [.s1HandoverSgwRelocation, .interRatHandoverSgwRelocation, .tauRauSgwChange]
  respected := ⟨.sgw, .sgw, .indirectForwarding, .tauRauSgwChange, false, true⟩
  broken := ⟨.sgw, .sgw, .normal, .other, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgwToSgwOnlyThen.watch : Watch sgwToSgwOnlyThen where read := observe forwardingTunnels

/-- In a TAU or RAU with SGW change or with a Gn/Gp SGSN, data is forwarded to an eNodeB or an RNC only if this node supports it. -/
abbrev forwardingNeedsSupport : Rule ForwardingTunnel where
  sources := [⟨"29.281", "13.8"⟩, ⟨"29.281", "13.10"⟩, ⟨"29.281", "13.12"⟩, ⟨"29.281", "13.13"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.use ≠ .normal ∧ x.procedure ∈ [.tauRauSgwChange, .tauRauGnGpSgsn] ∧ x.kind ∈ [.sgw, .sgsn] ∧ x.peerKind ∈ [.enb, .rnc]
  demands x := x.supported = true
  respected := ⟨.sgw, .enb, .indirectForwarding, .tauRauSgwChange, false, true⟩
  broken := ⟨.sgw, .enb, .indirectForwarding, .tauRauSgwChange, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingNeedsSupport.watch : Watch forwardingNeedsSupport where read := observe forwardingTunnels

/-- There is no GTP tunnel between two PGWs, nor between two GGSNs. -/
abbrev noTunnelBetweenGateways : Rule ForwardingTunnel where
  sources := [⟨"29.281", "13.3"⟩, ⟨"29.281", "13.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.pgw, .ggsn]
  demands x := x.peerKind ≠ x.kind
  respected := ⟨.pgw, .sgw, .normal, .other, false, true⟩
  broken := ⟨.pgw, .pgw, .normal, .other, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTunnelBetweenGateways.watch : Watch noTunnelBetweenGateways where read := observe forwardingTunnels

/-- How the traffic between two users goes from one gateway to another one. `tunnelled`: in a GTP tunnel, otherwise over SGi or Gi.
From: 29.281 13.3, 29.281 13.6 -/
structure GatewayTraffic where
  kind : GtpNodeKind
  peerKind : GtpNodeKind
  tunnelled : Bool
deriving DecidableEq
def gatewayTraffics (s : GtpuStep) : List GatewayTraffic := match s.act with | .gatewayTraffic k b => [⟨s.before.config.kind, k, b⟩] | _ => []

/-- The traffic between users goes over SGi between PGWs, and over Gi between GGSNs. -/
abbrev gatewaysUseSgi : Rule GatewayTraffic where
  sources := [⟨"29.281", "13.3"⟩, ⟨"29.281", "13.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.pgw, .ggsn] ∧ x.peerKind = x.kind
  demands x := x.tunnelled = false
  respected := ⟨.pgw, .pgw, false⟩
  broken := ⟨.pgw, .pgw, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatewaysUseSgi.watch : Watch gatewaysUseSgi where read := observe gatewayTraffics

/-- A tunnel between two SGWs that is released, and whether Echo Requests were sent on its path.
From: 29.281 13.2 -/
structure SgwPathProbed where
  probed : Bool
deriving DecidableEq
def sgwPathsProbed (s : GtpuStep) : List SgwPathProbed := match s.act with
  | .tunnelReleased id => ((s.before.tunnels.get? id).toList.filter fun t => s.before.config.kind == .sgw && t.peerKind == some .sgw).map fun t =>
    ⟨s.before.config.addresses.any fun a => t.there.any fun e => (s.before.paths.get? (keyOf [addressKey a, addressKey e.address])).isSome⟩
  | _ => []

/-- For a tunnel between SGWs, path maintenance messages do not need to be sent. -/
abbrev sgwsNeedNoEcho : Rule SgwPathProbed where
  sources := [⟨"29.281", "13.2"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.probed = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgwsNeedNoEcho.watch : Watch sgwsNeedNoEcho where read := observe sgwPathsProbed

/-- A T-PDU that an old SGSN had stored and not yet sent, or that arrives there after an inter SGSN routeing area update. `tunnelled`: it is sent to the new SGSN.
From: 29.281 13.4 -/
structure LeftoverTpdu where
  tunnelled : Bool
deriving DecidableEq
def leftoverTpdus (s : GtpuStep) : List LeftoverTpdu := (s.sent.filter fun x => x.answers.any (·.kind == .forwarded)).map (fun _ => ⟨true⟩) ++ (s.missed .forwarded).map fun _ => ⟨false⟩

/-- In an inter SGSN routeing area update, the old SGSN tunnels to the new one the T-PDUs that it stored and did not send, and those that still arrive. -/
abbrev oldSgsnForwards : Rule LeftoverTpdu where
  sources := [⟨"29.281", "13.4"⟩]
  strength := .must
  actors := ["GTP-U entity", "SGSN"]
  applies _ := True
  demands x := x.tunnelled = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSgsnForwards.watch : Watch oldSgsnForwards where read := observe leftoverTpdus

end FiveG.Gtpu
