import FiveG.NrRlc.Pdu

/-! What can happen to a node that speaks GTP-U (29.281), on NG in particular (38.414), with the PDU session and PDU Set information that it carries (38.415), and how to write it down.
Every rule about these three specifications reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one node**, given by its name: any name that stands for one GTP-U entity, such as `"UPF 1"` or `"gNB"`.
Judge only the nodes that you mean to judge: a node without `configured` is never judged, so the peer of a tester needs none.

    say 1 0 "UPF" (GtpuAct.configured { kind := .upf, addresses := [[10, 0, 0, 1]] }),
    say 2 10 "UPF" (GtpuAct.tunnelSet { id := 1, interface := .n3, here := some ⟨[10, 0, 0, 1], 7, 2152⟩, there := some ⟨[10, 0, 0, 2], 9, 2152⟩ }),
    say 3 20 "UPF" (GtpuAct.receives { source := [10, 0, 0, 2], target := [10, 0, 0, 1], payload := echoRequest 5 }),
    say 4 30 "UPF" (GtpuAct.sends { source := [10, 0, 0, 1], target := [10, 0, 0, 2], payload := echoResponse 5 }),
    say 5 900 "UPF" GtpuAct.settled

`say number time node act` is the event. Numbers increase. **The time is in microseconds.** `GtpuAct` lists all that can be said, with its meaning.
`story first node [act, act, ...]` writes several of them in a row for one node, with numbers from `first`; the time is then the number.

A datagram seen on its way is the event `passes number time sender receiver datagram`: `sender` sends it and `receiver` receives it. Never write the same datagram both ways.
`Datagram` is one UDP datagram with the parts of its IP header that matter; its payload is the GTP-U message, octet by octet. `gtpMessage`, `gpdu`, `echoRequest` and the others at the end of this file write well-formed messages; write the octets yourself for a malformed one.

## Order

A node is described by causes (`GtpuAct.isCause`): a datagram arrives, the control plane sets up a tunnel, a timer expires...
**What the node does because of a cause is written after it, and before the next cause of the same node.** What is written after `sends` or `relays`, before the next of these or the next cause, may also be about this datagram: `frameIsAbout`, `balancesLoad`, `enterpriseRegistered` always are.

* Start with `configured`, then the tunnels that exist, with `tunnelSet`, and the addresses of the peers, with `peerIs`.
* **Answers may come later**: an Echo Response, an Error Indication, a Supported Extension Headers Notification, an End Marker, a retransmission or a T-PDU forwarded is found by its content, whatever was written in between.
* **Say `settled` when the node has had all the time that it needs**: whatever it had to answer or to send because of what came before, and did not, it will not. Without it, a message that never comes is never missed. Put it where a test checks that something was sent, and at the end.
* Write each expiry of T3-RESPONSE that you know of. Nothing is deduced from the time of the events, except how often Echo Requests are sent.

## What a node remembers, and what changes it

* `configured`: the first one makes the node exist, with no tunnel and nothing pending. A later one replaces the whole configuration, and nothing else: tunnels, peers, requests waiting for a response, answers due and sequence numbers stay.
* `restarted`: the GTP-U entity starts again. It forgets everything except its configuration and its peers: no tunnel, no request pending, no answer due, no number used.
* `peerIs p`: replaces what was said of the same address. The other peers stay.
* `tunnelSet t`: if no tunnel has this `id`, there is one more. If one has it, it is modified: `t` replaces all that was said of it, also what `t` leaves by default. Its sequence numbers go on, and so do the messages due; an End Marker sent or received before no longer counts if the end it was sent to, or received at, has changed.
* `tunnelReleased id`: the tunnel and its context are gone, with its sequence numbers. An End Marker that was due on it is no longer due. A tunnel set up later with the same `id` is a new one.
* `noMoreGpdus`, `bearersModified`, `flowsMoved`: an End Marker becomes due. They do not modify the tunnel: write `tunnelSet` after them, when the End Markers are sent, if its end changes.
* `contextMoved`: the T-PDUs stored are due on the new tunnel. From then on, what arrives on the old one goes to the new one too. Both tunnels stay.
* `settled`: whatever was due is no longer waited for. Nothing else changes: requests that wait for a response still do.
* `sends`, `receives`, `relays`: what they carry changes the requests pending, the answers due, the numbers used, and what the peer said that it supports. A Supported Extension Headers Notification replaces the one that the same address sent before.
* `delivers`: the T-PDU delivered is the last one of its tunnel.
* No other act changes anything.

## What is not written

* **The datagrams sent and received are complete**: if one is not written, it did not happen. The course begins when no answer is due.
* **The causes are complete** for what the node sends because of them: an End Marker needs its `noMoreGpdus`, `bearersModified` or `flowsMoved` before it, a retransmission its `t3Expires`. Without it, the End Marker is judged as sent for no reason.
* **The tunnels are complete**: a G-PDU with the TEID and the address of no tunnel has no context. If the control plane is not seen, say `tunnelsWritten := false` in the configuration: nothing is then concluded from an unknown TEID.
* **All the rest is optional**: what is discarded, delivered, used, held, started, supported. What is not written is unknown, and no rule is judged on it. What is written is taken as it is, right or wrong. To say that something was *not* done, use the act with `false`, or `relaysNothing`.

## Other protocols of the user plane

Another protocol has its own acts: define a type for them, with an instance of `Said`, and use the same `say`, `story` and `Datagram`. A datagram of its own on its way is a packet with another protocol than `gtpu`.
The words of an act are what tells the vocabularies apart: here they all begin with `GTP-U`. A reader skips the words that it does not know, so acts of several protocols can be mixed in one course, and the rules of each see only their own.
A field added at the end of a structure, with a default value, is read as this default in what was written before. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets placeIn)

/-! ## Values as octets

An act becomes a line of a capture: `inside` as protocol, the node as source, `Said.words` as destination, and `Said.data` as payload. A datagram on its way is a packet of protocol `gtpu` whose payload is the `Datagram` packed.
A number takes eight octets, the most significant first. A structure, a list, or the arguments of an act are their parts one after the other, each after its length in four octets. A part that is not there is read as the default value. -/

/-- How a value is written as octets and read back. Reading never fails: what is missing has its default value.
From: none, how a course of events is stored -/
class Packs (α : Type) where
  pack : α → Octets
  unpack : Octets → α
export Packs (pack unpack)

def valueOf (o : Octets) : Nat := o.foldl (fun n x => n * 256 + x.toNat) 0
def join (parts : List Octets) : Octets := parts.flatMap fun p => octets 4 p.length ++ p
/-- `fuel` is any number not below the number of octets. -/
def splitParts : Nat → Octets → List Octets
  | 0, _ => []
  | _, [] => []
  | fuel + 1, o => let n := valueOf (o.take 4); let r := o.drop 4; r.take n :: splitParts fuel (r.drop n)
def partsOf (o : Octets) : List Octets := splitParts o.length o
/-- The part at this place. -/
def part {α : Type} [Packs α] (l : List Octets) (i : Nat) : α := unpack (l.getD i [])

instance : Packs Nat := ⟨octets 8, valueOf⟩
instance : Packs Bool := ⟨fun b => [if b then 1 else 0], fun o => o == [1]⟩
instance : Packs Octets := ⟨id, id⟩
instance {α : Type} [Packs α] : Packs (Option α) := ⟨fun | none => [] | some a => 1 :: pack a, fun | [] => none | _ :: r => some (unpack r)⟩
instance {α : Type} [Packs α] : Packs (List α) := ⟨fun l => join (l.map pack), fun o => (partsOf o).map unpack⟩

/-- An enumeration, written as the place of the value in the list of all; `d` for a place that does not exist. -/
@[reducible] def packsIn {α : Type} [DecidableEq α] (all : List α) (d : α) : Packs α := ⟨fun a => [(placeIn all a).toUInt8], fun o => (all[valueOf o]?).getD d⟩

/-- A vocabulary of acts: the words of each act, the octets that say the rest, and how to read them back. `none`: they are not of this vocabulary.
From: none, how a course of events is stored
Differs: FiveG.Nas.Said and FiveG.Ngap.Said, what one event says once it is read: this one is a way to store acts -/
class Said (α : Type) where
  words : α → String
  data : α → Octets
  ofWords : String → Octets → Option α

/-- The event that says this act of this node. The time is in microseconds. -/
def say {α : Type} [Said α] (number time : Nat) (node : String) (a : α) : Event := .inside number time node (Said.words a) (Said.data a)
/-- Several acts of one node in a row, numbered from `first`. The time is the number. -/
def story {α : Type} [Said α] (first : Nat) (node : String) (acts : List α) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (first + i) node a

/-! ## What acts are about -/

/-- A UDP datagram and what matters of the IP packet that carries it. `source`, `target`: the IP addresses, of 4 or 16 octets. `protocol`: what the IP header announces, 17 for UDP. `dscp`: the Diffserv code point. `flowLabel`: only for IPv6. `zeroChecksum`: the UDP checksum is 0.
`fragments`: the sizes in octets, IP header included, of the IP packets in which it travels when it is fragmented; `[]` when it is whole.
From: 29.281 4.4
Also: outer IP packet, UDP/IP -/
structure Datagram where
  source : Octets
  target : Octets
  payload : Octets
  sourcePort : Nat := 2152
  targetPort : Nat := 2152
  protocol : Nat := 17
  dscp : Nat := 0
  flowLabel : Nat := 0
  zeroChecksum : Bool := false
  fragments : List Nat := []
deriving DecidableEq

/-- What a node is. `wlanTermination`: the WT of Xw. `mbmsGw`: the MBMS GW. A NG-RAN node is a `gnb` or a `ngEnb`; the 5G access network has also the `n3iwf`.
From: 29.281 3.1, 29.281 4.3.0
Also: GTP-U peer -/
inductive GtpNodeKind where
  | rnc
  | sgsn
  | ggsn
  | enb
  | sgw
  | epdg
  | pgw
  | twan
  | mme
  | gnb
  | ngEnb
  | n3iwf
  | upf
  | mbUpf
  | mbmsGw
  | wlanTermination
  | other
deriving DecidableEq

/-- The interface that a tunnel is for.
From: 29.281 1, 29.281 5.2.2.5 -/
inductive UserInterface where
  | gn
  | gp
  | iu
  | s1u
  | s11u
  | s2a
  | s2b
  | x2
  | s4
  | s5
  | s8
  | s12
  | m1
  | sn
  | xw
  | f1u
  | xn
  | w1u
  | n3
  | n9
  | n19
  | n3mb
  | n19mb
  | other
deriving DecidableEq

/-- What a tunnel is for: the usual traffic, or forwarding data during a change of node, directly between the two nodes or through others.
From: 29.281 5.1, 29.281 7.2.1 -/
inductive TunnelUse where
  | normal
  | directForwarding
  | indirectForwarding
deriving DecidableEq

/-- The procedure for which a tunnel was set up. `interRatHandover`: between E-UTRAN and UTRAN or GERAN. The two with `SgwRelocation`: the SGW changes. `tauRauSgwChange`: a tracking or routeing area update that changes the SGW. `tauRauGnGpSgsn`: one that interacts with a Gn/Gp SGSN.
`betweenSystems`: between 5GS and EPS. `other`: none of these, or not known.
From: 29.281 13 -/
inductive TunnelProcedure where
  | s1Handover
  | s1HandoverSgwRelocation
  | interRatHandover
  | interRatHandoverSgwRelocation
  | tauRauSgwChange
  | tauRauGnGpSgsn
  | interSgsnRau
  | srnsRelocation
  | psHandover
  | x2Handover
  | erabModification
  | xnHandover
  | n2Handover
  | betweenSystems
  | other
deriving DecidableEq

/-- One end of a tunnel: where G-PDUs are sent to.
From: 29.281 3.1
Also: F-TEID, GTP-U Tunnel Endpoint
Differs: FiveG.X2ap.TunnelEndpoint, which is as X2AP writes it: bits, and no port -/
structure TunnelEnd where
  address : Octets
  teid : Nat
  port : Nat := 2152
deriving DecidableEq

/-- What is configured or requested for a QoS flow, by its QFI. `reflective`: RQA is configured. `monitoring`: QoS monitoring is configured or requested. `delayReporting`: QoS monitoring with N3/N9 delay reporting is requested. `redundant`: it is eligible for redundant transport bearers.
`congestion`: ECN marking or congestion information reporting is active. `bitrate`: monitoring of the available bitrate is requested. `erab`: a number for the E-RAB to which it is mapped, when data is forwarded between 5GS and EPS.
From: 38.415 5.4.1.1, 38.415 5.4.2.1, 29.281 7.3.2.3 -/
structure FlowSetup where
  flow : Nat
  reflective : Bool := false
  monitoring : Bool := false
  delayReporting : Bool := false
  redundant : Bool := false
  congestion : Bool := false
  bitrate : Bool := false
  erab : Option Nat := none
deriving DecidableEq

/-- How the data of a multicast or broadcast session goes: with 5GC Individual MBS traffic delivery, or else with 5GC Shared MBS traffic delivery; `broadcast`: it is a broadcast session.
From: 29.281 4.2.6.1 -/
structure MbsDelivery where
  individual : Bool
  broadcast : Bool
deriving DecidableEq

/-- A tunnel, as one node sees it. `id`: a number of your choice, different for each tunnel of the node.
* `here`: the end where this node receives. `there`: the end to which it sends. `none` when it does not receive, or does not send. For IP multicast (`multicast`), the end is the same for all: the address of the group and the C-TEID; it is `there` for the source and `here` for a listener.
* `peerKind`: what the node at the other end is. `use`, `procedure`: what the tunnel is for. `directTunnel`: Direct Tunnel is used at the target side. `forwardingSupported`: the node that receives forwarded data supports it.
* `onward`: the tunnel of the same node on which it sends what comes from this one, when it is an intermediate node for it. `none`: the node is the end.
* `session`: a number for the bearer, PDP context, PDU session, MBMS bearer service or MBS session. Two tunnels of the same one have the same number. `mbs`: for an MBS session.
* `inOrder`: in-sequence delivery is required, or the transmission order must be preserved. `utran`: at an SGSN, it is for UTRAN access.
* `flows`: what is configured for its QoS flows.
* `firstMtu`: the MTU of the first link towards the other end. `pathMtu`: the smallest one of all links on the way.
* `ipType`: the PDU session is of an IP type; `none`: not known.
From: 29.281 3.1, 29.281 4.2
Also: GTP-U Tunnel, user plane context, multicast tunnel -/
structure Tunnel where
  id : Nat
  interface : UserInterface
  here : Option TunnelEnd := none
  there : Option TunnelEnd := none
  peerKind : Option GtpNodeKind := none
  use : TunnelUse := .normal
  procedure : TunnelProcedure := .other
  directTunnel : Bool := false
  forwardingSupported : Bool := true
  onward : Option Nat := none
  multicast : Bool := false
  session : Option Nat := none
  mbs : Option MbsDelivery := none
  inOrder : Bool := false
  utran : Bool := false
  flows : List FlowSetup := []
  firstMtu : Option Nat := none
  pathMtu : Option Nat := none
  ipType : Option Bool := none
deriving DecidableEq

/-- What decides the Diffserv code point of a packet. `eps`: it is of an EPS bearer, and `quality` is its QCI; otherwise it is of a QoS flow, and `quality` is its 5QI. `priority`: the Priority Level, if it is explicitly signalled. `arp`: the ARP priority level, if the operator uses it.
From: 29.281 4.4.1, 38.414 5.4
Also: QCI, 5QI, ARP -/
structure PacketQuality where
  eps : Bool := false
  quality : Nat
  priority : Option Nat := none
  arp : Option Nat := none
deriving DecidableEq

/-- One line of the mapping between traffic and Diffserv code points that O&M configured.
From: 38.414 5.4
Also: DSCP mapping -/
structure CodePoint where
  traffic : PacketQuality
  dscp : Nat
deriving DecidableEq

/-- What a receiver can use, or not, of what it receives.
* Of the GTP-U header: its spare bit, the Sequence Number, the N-PDU Number, the Next Extension Header Type. Of the information elements: the restart counter, spare bits. Of the extension headers: the Service Class Indicator.
* Of a PDU SESSION INFORMATION frame: its spare bits, `qfi`, `rqi`, `ppi` (for paging policy differentiation), `qmp` (for delay measurement and QoS monitoring), `delays` (time stamps and delay results, to calculate a delay), `d1Indication`, `flowSequence` (to find duplicates), `mbsSequence` (for the PDCP COUNT), `congestion` (for ECN marking or exposure), `bitrate` (for exposure).
* Of a PDU SET INFORMATION frame: `setSpare`, `setQfi`.
From: 29.281 5.1, 38.415 5.5.3 -/
inductive UsedField where
  | spareBit
  | sequenceNumber
  | npduNumber
  | nextExtension
  | restartCounter
  | elementSpare
  | serviceClass
  | frameSpare
  | qfi
  | rqi
  | ppi
  | qmp
  | delays
  | d1Indication
  | flowSequence
  | mbsSequence
  | congestion
  | bitrate
  | setSpare
  | setQfi
deriving DecidableEq

/-- How a node is configured.
* `addresses`: all its IP addresses for GTP-U. `extensions`: the extension header types that it supports, by their numbers. `tunnelStatus`: it supports the Tunnel Status message. `mbms`, `mbs`: an eNodeB supports MBMS, a gNB supports MBS.
* `attempts`: N3-REQUESTS. `anchor`: a PSA UPF or a PGW-U connected to N6 or SGi. `codePoints`: the DSCP mapping.
* `startTime`: when the GTP-U entity started, in seconds since 1900 in UTC. `tunnelsWritten`: see "What is not written".
* `canUse`: at a UPF, which of the optional uses of an UL PDU SESSION INFORMATION frame it supports: `delays` to calculate a delay, `congestion` for ECN marking or exposure, `bitrate` for exposure.
From: 29.281 4.3.0, 29.281 12 -/
structure NodeConfig where
  kind : GtpNodeKind
  addresses : List Octets := []
  extensions : List Nat := [0x03, 0x04, 0x20, 0x40, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0xc0]
  tunnelStatus : Bool := false
  mbms : Bool := false
  mbs : Bool := false
  attempts : Option Nat := none
  anchor : Bool := false
  codePoints : List CodePoint := []
  startTime : Option Nat := none
  tunnelsWritten : Bool := true
  canUse : List UsedField := [.delays, .congestion, .bitrate]
deriving DecidableEq

/-- What a node knows of an IP address that belongs to another GTP-U entity. `zeroChecksum`: it is ensured that this entity and the path to it support a UDP checksum of zero.
From: 29.281 4.4.2.0, 29.281 4.4.3 -/
structure PeerFacts where
  address : Octets
  zeroChecksum : Bool := false
deriving DecidableEq

/-- What the user plane entity says of a T-PDU that it gives. `sequence`: the sequence number that it provides. `quality`: what decides the DSCP. `treatment`: a number for the radio resource management treatment in GERAN that the application needs; the same number for a similar treatment.
`innerFragment`: the inner datagram is fragmented, and what the G-PDUs carry are its fragments.
From: 29.281 4.3.1, 29.281 4.4.1, 29.281 5.2.2.3 -/
structure TpduFacts where
  sequence : Option Nat := none
  quality : Option PacketQuality := none
  treatment : Option Nat := none
  innerFragment : Bool := false
deriving DecidableEq

/-- The place of a packet in its PDU Set. `set`: a number of your choice for the PDU Set. `position`: how many PDUs of the set were sent before this one. `last`: it is the last PDU of the set. `endOfBurst`: it is the last PDU of a data burst. `importance`: 1 for the most important sets to 15 for the least; `none` when the sender cannot tell. `size`: of all the PDUs of the set, in octets.
From: 38.415 6.5.3 -/
structure PduSetFacts where
  set : Nat
  position : Nat
  last : Bool := false
  endOfBurst : Bool := false
  importance : Option Nat := none
  size : Option Nat := none
deriving DecidableEq

/-- What is true of a packet when the node sends it with a PDU SESSION INFORMATION or a PDU SET INFORMATION frame, whatever the frame says. `none`: not known.
* `flow`: the QoS flow, by its QFI. `reflective`: reflective QoS is to be activated for it. `pagingPolicy`: the PPI. `sequence`: the QFI sequence number that the node assigned to it; `mbsSequence`: the same for an MBS QoS flow.
* `sentAt`: when the frame is sent. `requestReceivedAt`: when the DL frame for QoS monitoring that it answers was received. Both in the 64-bit format of RFC 5905.
* `dlDelayRan`, `dlDelayUu`: the parts of the downlink delay, in NG-RAN and over Uu. `ulDelayRan`, `ulDelayUu`, `ulDelayUe`: those of the uplink, the last one in the UE. `n3n9Delay`: accumulated on N3 and N9. All in milliseconds. `pdcpDelayIncluded`: the UL delay includes the D1 UL PDCP Packet Average Delay.
* `ulCongestion`, `dlCongestion`: percentages, in hundredths of a percent. `ulBitrate`, `dlBitrate`: available bitrates, in kbps.
* `burstSize`: total size of the burst. `nextBurst`: approximate time to the next burst, in tenths of a millisecond. `pduSet`: its place in a PDU Set.
From: 38.415 5.5.3, 38.415 6.5.3 -/
structure FrameFacts where
  flow : Option Nat := none
  reflective : Option Bool := none
  pagingPolicy : Option Nat := none
  sequence : Option Nat := none
  mbsSequence : Option Nat := none
  sentAt : Option Nat := none
  requestReceivedAt : Option Nat := none
  dlDelayRan : Option Nat := none
  dlDelayUu : Option Nat := none
  ulDelayRan : Option Nat := none
  ulDelayUu : Option Nat := none
  ulDelayUe : Option Nat := none
  n3n9Delay : Option Nat := none
  pdcpDelayIncluded : Option Bool := none
  ulCongestion : Option Nat := none
  dlCongestion : Option Nat := none
  ulBitrate : Option Nat := none
  dlBitrate : Option Nat := none
  burstSize : Option Nat := none
  nextBurst : Option Nat := none
  pduSet : Option PduSetFacts := none
deriving DecidableEq

/-- A tunnel for which another node gives, in a Modify Bearer Request or a Modify Access Bearers Request, the end that the SGW must send to from then on.
From: 29.281 7.3.2.2 -/
structure GivenEnd where
  tunnel : Nat
  given : TunnelEnd
deriving DecidableEq

/-- What a node can do on an interface, or for all of them.
* `ipv4`, `ipv6`, `udp`: for the outer packets. `gtpu`: GTP-U over UDP over IP. `ipFragmentation`, `ipReassembly`: of GTP packets at the IP layer. `codePointMarking`: Diffserv code point marking.
* `pduSessionProtocol`: the PDU session user plane protocol. `removesFutureExtension`: it can remove a Future Extension field from a frame. `fallbackToV0`: fallback from GTPv1-U to GTPv0-U. `severalSources`: one tunnel endpoint receives packets from several remote ones. `givenSequenceNumbers`: a GGSN can use the sequence numbers that the user plane entity provides.
From: 29.281 1, 29.281 4.2.3, 29.281 4.4.1, 38.414 5 -/
inductive GtpuFeature where
  | ipv4
  | ipv6
  | udp
  | gtpu
  | ipFragmentation
  | ipReassembly
  | codePointMarking
  | pduSessionProtocol
  | removesFutureExtension
  | fallbackToV0
  | severalSources
  | givenSequenceNumbers
deriving DecidableEq

/-- What a node does as another document says. `ipTransport`: IP transport and fragmentation on an interface. `innerFragmentation4`, `innerFragmentation6`: fragmentation of an inner IPv4 or IPv6 datagram. `transmissionOrder`: order of octets and bits. `elementPresence`: presence requirements of information elements. `protocolErrors`, `pathFailure`: how they are handled.
`recoveryTimeStamp`: what is done with a Recovery Time Stamp. `errorIndication`: what is done with an Error Indication received. `security`: network domain security. `groupMembership`: how it joins an IP multicast group.
From: 29.281 4.2.3, 29.281 6.2, 29.281 9 -/
inductive FollowedTopic where
  | ipTransport
  | innerFragmentation4
  | innerFragmentation6
  | transmissionOrder
  | elementPresence
  | protocolErrors
  | pathFailure
  | recoveryTimeStamp
  | errorIndication
  | security
  | groupMembership
deriving DecidableEq

/-- A parameter of a node that an operator can set, or not: T3-RESPONSE, N3-REQUESTS, the mapping of traffic to Diffserv code points.
From: 29.281 12, 38.414 5.4
Also: T3-RESPONSE, N3-REQUESTS -/
inductive GtpParameter where
  | t3Response
  | n3Requests
  | codePoints
deriving DecidableEq

/-- A function that a node adds to GTP-U with regard to the releases before Release 8. `header`: the type of the extension header that carries it. `element`: the type of the information element that carries it, and `optional`: this element is optional. `worksWithOld`: a node of an earlier release that receives it still works as TS 29.060 says.
From: 29.281 4.6 -/
structure NewFunction where
  header : Option Nat := none
  element : Option Nat := none
  optional : Bool := true
  worksWithOld : Bool := true
deriving DecidableEq

/-- A Transport Layer Address in an NGAP message: `bits` is its length, `value` its octets. `ipv4`, `ipv6`: the addresses that the node means.
From: 38.414 5.3 -/
structure SignalledAddress where
  bits : Nat
  value : Octets
  ipv4 : Option Octets := none
  ipv6 : Option Octets := none
deriving DecidableEq

/-- All that can be said about a node. A `tunnel` is the `id` of a `Tunnel`. A `target` is an IP address, and with a `sequence` number it names a request that the node sent there.

Causes, from outside, from a timer, or decided by the functions above GTP-U:
* `configured`, `restarted startTime`, `peerIs`, `tunnelSet`, `tunnelReleased`: see "What a node remembers". For IP multicast, `tunnelSet` at a listener means that the node has decided to receive.
* `receives d`: a datagram arrives, whole or with all its fragments. `receivesPartOf d`: only some fragments of it arrive, and the others never will. `resumes d`: the node goes on with a G-PDU that it received earlier and had kept: nothing arrives now.
* `tpduFromAbove tunnel tpdu facts`: the user plane entity gives a T-PDU to send on this tunnel. The G-PDUs that carry it follow. `emptyGpduDue tunnel`: it asks for a G-PDU without T-PDU, such as a dummy one for QoS monitoring.
* `t3Expires target sequence`: T3-RESPONSE expires for this request.
* `noMoreGpdus tunnel`: the last G-PDU that needs to be sent on this tunnel has been sent, or an End Marker Indication was received for it. `bearersModified ends`: at an SGW, an E-UTRAN initiated E-RAB modification gives these ends. `flowsMoved tunnel`: QoS flows of this old tunnel are transferred to or from a secondary RAN node.
* `contextMoved old new stored`: at an old SGSN, an inter SGSN routeing area update moves the context; `stored`: the T-PDUs kept and not yet sent.
* `settled`: see "Order".

What it does:
* `sends d`: this datagram leaves the node. `relays d`: the same, and it carries on the message that the cause brought, on another tunnel. `relaysNothing`: the node does not carry it on.
* `frameIsAbout facts`: what is true of the packet just sent. `balancesLoad port label`: for the datagram just sent, the UDP source port, or the flow label, was chosen dynamically to balance the load. `enterpriseRegistered b`: the Extension Identifier of its Private Extension is in the list of private enterprise numbers.
* `delivers tunnel tpdu sequence`: it gives a T-PDU to the user plane entity, with the sequence number that it notifies. `discards b`: it discards what the cause brought. `logsError b`. `reassembles b`: it passes a reassembled packet to the IP, UDP and GTP-U layers.
* `uses field b`: it uses this field of what it received, or not. `treatsAsFlow qfi`: it handles the packet received as one of this QoS flow. `countsFrom n`: it determines the PDCP COUNT from the sequence number `n`. `neededByPeer b`: the frame received is needed by a peer NG-RAN node.
* `accepts tunnel b`: it accepts the tunnel as the control plane gives it. `allocates tunnel b`: it is this node that chooses the TEID or the C-TEID of the tunnel. `predictable tunnel b`: the TEID that it chooses can be predicted. `signals tunnel b`: it tells its peer the TEID with a control plane protocol. `joins group b`: the IP multicast group.
* `holdsRequest target sequence b`: the request is kept until a response comes. `startsT3 target sequence b`. `tellsFailure target sequence b`: it tells the upper layer that the message was not transferred. `marksPeer target b`: the peer is marked as not enabled to support some extension headers.
* `stopsMeasurement tunnel b`: it stops usage measurement for the URRs concerned by the pause of charging. `releasesResources tunnel`.

What it is:
* `listens port`. `supports feature interface b`. `canConfigure parameter b`. `follows topic interface document`: a TS as five digits, 29060 for TS 29.060, an RFC as its number.
* `reassemblyBuffer size innerMtu headers`: all in octets, `headers` for the outer IP, UDP and GTP headers with their extension headers. `entitiesPerAddress n`: how many GTP-U protocol entities it has for one IP address. `instanceServes n`: a PDU Session or PDU Set Information user plane protocol instance is for so many PDU sessions. `cteidServes n`: one C-TEID is for so many MBMS bearer services or MBS sessions.
* `handlesInner together ttlChanged dropped`: what is done to an inner IP packet between tunnels; `together`: by another function in the same node, not by the tunnel endpoint. `gatewayTraffic kind tunnelled`: traffic between users goes from this gateway to another one of this kind, in a GTP tunnel or else over SGi or Gi.
* `adds function`: a new function. `signalsAddress a`: it writes a Transport Layer Address in an NGAP message.

From: none, it gathers in one place what 29.281, 38.414 and 38.415 say can happen to a node
Also: GTP-U event -/
inductive GtpuAct where
  | configured (config : NodeConfig)
  | restarted (startTime : Option Nat)
  | peerIs (p : PeerFacts)
  | tunnelSet (t : Tunnel)
  | tunnelReleased (tunnel : Nat)
  | receives (d : Datagram)
  | receivesPartOf (d : Datagram)
  | resumes (d : Datagram)
  | tpduFromAbove (tunnel : Nat) (tpdu : Octets) (facts : TpduFacts)
  | emptyGpduDue (tunnel : Nat)
  | t3Expires (target : Octets) (sequence : Nat)
  | noMoreGpdus (tunnel : Nat)
  | bearersModified (ends : List GivenEnd)
  | flowsMoved (tunnel : Nat)
  | contextMoved (old new : Nat) (stored : List Octets)
  | settled
  | sends (d : Datagram)
  | relays (d : Datagram)
  | relaysNothing
  | frameIsAbout (facts : FrameFacts)
  | balancesLoad (port label : Bool)
  | enterpriseRegistered (b : Bool)
  | delivers (tunnel : Nat) (tpdu : Octets) (sequence : Option Nat)
  | discards (b : Bool)
  | logsError (b : Bool)
  | reassembles (b : Bool)
  | uses (field : UsedField) (b : Bool)
  | treatsAsFlow (qfi : Nat)
  | countsFrom (n : Nat)
  | neededByPeer (b : Bool)
  | accepts (tunnel : Nat) (b : Bool)
  | allocates (tunnel : Nat) (b : Bool)
  | predictable (tunnel : Nat) (b : Bool)
  | signals (tunnel : Nat) (b : Bool)
  | joins (group : Octets) (b : Bool)
  | holdsRequest (target : Octets) (sequence : Nat) (b : Bool)
  | startsT3 (target : Octets) (sequence : Nat) (b : Bool)
  | tellsFailure (target : Octets) (sequence : Nat) (b : Bool)
  | marksPeer (target : Octets) (b : Bool)
  | stopsMeasurement (tunnel : Nat) (b : Bool)
  | releasesResources (tunnel : Nat)
  | listens (port : Nat)
  | supports (feature : GtpuFeature) (interface : UserInterface) (b : Bool)
  | canConfigure (parameter : GtpParameter) (b : Bool)
  | follows (topic : FollowedTopic) (interface : UserInterface) (document : Nat)
  | reassemblyBuffer (size innerMtu headers : Nat)
  | entitiesPerAddress (n : Nat)
  | instanceServes (sessions : Nat)
  | cteidServes (sessions : Nat)
  | handlesInner (together ttlChanged dropped : Bool)
  | gatewayTraffic (kind : GtpNodeKind) (tunnelled : Bool)
  | adds (f : NewFunction)
  | signalsAddress (a : SignalledAddress)
deriving DecidableEq

/-- The acts that come from outside GTP-U or open something new. All the others are what the node does or is, and belong to the last cause. -/
def GtpuAct.isCause : GtpuAct → Bool
  | .configured _ | .restarted _ | .peerIs _ | .tunnelSet _ | .tunnelReleased _ | .receives _ | .receivesPartOf _ | .resumes _ | .tpduFromAbove .. | .emptyGpduDue _
  | .t3Expires .. | .noMoreGpdus _ | .bearersModified _ | .flowsMoved _ | .contextMoved .. | .settled => true
  | _ => false

/-! ## Acts as lines of a capture -/

def GtpNodeKind.all : List GtpNodeKind := [.rnc, .sgsn, .ggsn, .enb, .sgw, .epdg, .pgw, .twan, .mme, .gnb, .ngEnb, .n3iwf, .upf, .mbUpf, .mbmsGw, .wlanTermination, .other]
def UserInterface.all : List UserInterface := [.gn, .gp, .iu, .s1u, .s11u, .s2a, .s2b, .x2, .s4, .s5, .s8, .s12, .m1, .sn, .xw, .f1u, .xn, .w1u, .n3, .n9, .n19, .n3mb, .n19mb, .other]
def TunnelUse.all : List TunnelUse := [.normal, .directForwarding, .indirectForwarding]
def TunnelProcedure.all : List TunnelProcedure := [.s1Handover, .s1HandoverSgwRelocation, .interRatHandover, .interRatHandoverSgwRelocation, .tauRauSgwChange, .tauRauGnGpSgsn, .interSgsnRau, .srnsRelocation, .psHandover, .x2Handover, .erabModification, .xnHandover, .n2Handover, .betweenSystems, .other]
def UsedField.all : List UsedField := [.spareBit, .sequenceNumber, .npduNumber, .nextExtension, .restartCounter, .elementSpare, .serviceClass, .frameSpare, .qfi, .rqi, .ppi, .qmp, .delays, .d1Indication, .flowSequence, .mbsSequence, .congestion, .bitrate, .setSpare, .setQfi]
def GtpuFeature.all : List GtpuFeature := [.ipv4, .ipv6, .udp, .gtpu, .ipFragmentation, .ipReassembly, .codePointMarking, .pduSessionProtocol, .removesFutureExtension, .fallbackToV0, .severalSources, .givenSequenceNumbers]
def FollowedTopic.all : List FollowedTopic := [.ipTransport, .innerFragmentation4, .innerFragmentation6, .transmissionOrder, .elementPresence, .protocolErrors, .pathFailure, .recoveryTimeStamp, .errorIndication, .security, .groupMembership]
def GtpParameter.all : List GtpParameter := [.t3Response, .n3Requests, .codePoints]

instance : Packs GtpNodeKind := packsIn GtpNodeKind.all .other
instance : Packs UserInterface := packsIn UserInterface.all .other
instance : Packs TunnelUse := packsIn TunnelUse.all .normal
instance : Packs TunnelProcedure := packsIn TunnelProcedure.all .other
instance : Packs UsedField := packsIn UsedField.all .spareBit
instance : Packs GtpuFeature := packsIn GtpuFeature.all .ipv4
instance : Packs FollowedTopic := packsIn FollowedTopic.all .ipTransport
instance : Packs GtpParameter := packsIn GtpParameter.all .t3Response

instance : Packs Datagram where
  pack d := join [pack d.source, pack d.target, pack d.payload, pack d.sourcePort, pack d.targetPort, pack d.protocol, pack d.dscp, pack d.flowLabel, pack d.zeroChecksum, pack d.fragments]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9⟩
instance : Packs TunnelEnd where
  pack e := join [pack e.address, pack e.teid, pack e.port]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs FlowSetup where
  pack f := join [pack f.flow, pack f.reflective, pack f.monitoring, pack f.delayReporting, pack f.redundant, pack f.congestion, pack f.bitrate, pack f.erab]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
instance : Packs MbsDelivery where
  pack m := join [pack m.individual, pack m.broadcast]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs Tunnel where
  pack t := join [pack t.id, pack t.interface, pack t.here, pack t.there, pack t.peerKind, pack t.use, pack t.procedure, pack t.directTunnel, pack t.forwardingSupported, pack t.onward, pack t.multicast, pack t.session, pack t.mbs, pack t.inOrder, pack t.utran, pack t.flows, pack t.firstMtu, pack t.pathMtu, pack t.ipType]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11, part l 12, part l 13, part l 14, part l 15, part l 16, part l 17, part l 18⟩
instance : Packs PacketQuality where
  pack q := join [pack q.eps, pack q.quality, pack q.priority, pack q.arp]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs CodePoint where
  pack c := join [pack c.traffic, pack c.dscp]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs NodeConfig where
  pack c := join [pack c.kind, pack c.addresses, pack c.extensions, pack c.tunnelStatus, pack c.mbms, pack c.mbs, pack c.attempts, pack c.anchor, pack c.codePoints, pack c.startTime, pack c.tunnelsWritten, pack c.canUse]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11⟩
instance : Packs PeerFacts where
  pack p := join [pack p.address, pack p.zeroChecksum]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs TpduFacts where
  pack f := join [pack f.sequence, pack f.quality, pack f.treatment, pack f.innerFragment]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs PduSetFacts where
  pack f := join [pack f.set, pack f.position, pack f.last, pack f.endOfBurst, pack f.importance, pack f.size]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs FrameFacts where
  pack f := join [pack f.flow, pack f.reflective, pack f.pagingPolicy, pack f.sequence, pack f.mbsSequence, pack f.sentAt, pack f.requestReceivedAt, pack f.dlDelayRan, pack f.dlDelayUu, pack f.ulDelayRan, pack f.ulDelayUu, pack f.ulDelayUe, pack f.n3n9Delay, pack f.pdcpDelayIncluded,
    pack f.ulCongestion, pack f.dlCongestion, pack f.ulBitrate, pack f.dlBitrate, pack f.burstSize, pack f.nextBurst, pack f.pduSet]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11, part l 12, part l 13, part l 14, part l 15, part l 16, part l 17, part l 18, part l 19, part l 20⟩
instance : Packs GivenEnd where
  pack g := join [pack g.tunnel, pack g.given]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs NewFunction where
  pack f := join [pack f.header, pack f.element, pack f.optional, pack f.worksWithOld]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SignalledAddress where
  pack a := join [pack a.bits, pack a.value, pack a.ipv4, pack a.ipv6]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

def GtpuAct.words : GtpuAct → String
  | .configured _ => "GTP-U is configured"
  | .restarted _ => "GTP-U restarts"
  | .peerIs _ => "GTP-U knows peer"
  | .tunnelSet _ => "GTP-U tunnel set"
  | .tunnelReleased _ => "GTP-U tunnel released"
  | .receives _ => "GTP-U receives"
  | .receivesPartOf _ => "GTP-U receives part of"
  | .resumes _ => "GTP-U resumes"
  | .tpduFromAbove .. => "GTP-U is given a T-PDU"
  | .emptyGpduDue _ => "GTP-U is asked: G-PDU without T-PDU"
  | .t3Expires .. => "GTP-U T3-RESPONSE expires"
  | .noMoreGpdus _ => "GTP-U no more G-PDUs"
  | .bearersModified _ => "GTP-U bearers modified"
  | .flowsMoved _ => "GTP-U flows moved"
  | .contextMoved .. => "GTP-U context moved"
  | .settled => "GTP-U settled"
  | .sends _ => "GTP-U sends"
  | .relays _ => "GTP-U relays"
  | .relaysNothing => "GTP-U relays nothing"
  | .frameIsAbout _ => "GTP-U frame is about"
  | .balancesLoad .. => "GTP-U balances load"
  | .enterpriseRegistered _ => "GTP-U enterprise registered"
  | .delivers .. => "GTP-U delivers"
  | .discards _ => "GTP-U discards"
  | .logsError _ => "GTP-U logs error"
  | .reassembles _ => "GTP-U reassembles"
  | .uses .. => "GTP-U uses"
  | .treatsAsFlow _ => "GTP-U treats as flow"
  | .countsFrom _ => "GTP-U counts from"
  | .neededByPeer _ => "GTP-U needed by peer"
  | .accepts .. => "GTP-U accepts tunnel"
  | .allocates .. => "GTP-U allocates TEID"
  | .predictable .. => "GTP-U TEID predictable"
  | .signals .. => "GTP-U signals TEID"
  | .joins .. => "GTP-U joins"
  | .holdsRequest .. => "GTP-U holds request"
  | .startsT3 .. => "GTP-U starts T3-RESPONSE"
  | .tellsFailure .. => "GTP-U tells failure"
  | .marksPeer .. => "GTP-U marks peer"
  | .stopsMeasurement .. => "GTP-U stops measurement"
  | .releasesResources _ => "GTP-U releases resources"
  | .listens _ => "GTP-U listens"
  | .supports .. => "GTP-U supports"
  | .canConfigure .. => "GTP-U can configure"
  | .follows .. => "GTP-U follows"
  | .reassemblyBuffer .. => "GTP-U reassembly buffer"
  | .entitiesPerAddress _ => "GTP-U entities per address"
  | .instanceServes _ => "GTP-U instance serves"
  | .cteidServes _ => "GTP-U C-TEID serves"
  | .handlesInner .. => "GTP-U handles inner packet"
  | .gatewayTraffic .. => "GTP-U gateway traffic"
  | .adds _ => "GTP-U adds function"
  | .signalsAddress _ => "GTP-U signals address"

def GtpuAct.data : GtpuAct → Octets
  | .configured c => pack c
  | .restarted t => pack t
  | .peerIs p => pack p
  | .tunnelSet t => pack t
  | .receives d | .receivesPartOf d | .resumes d | .sends d | .relays d => pack d
  | .tpduFromAbove t o f => join [pack t, o, pack f]
  | .tunnelReleased n | .emptyGpduDue n | .noMoreGpdus n | .flowsMoved n | .treatsAsFlow n | .countsFrom n | .releasesResources n | .listens n | .entitiesPerAddress n | .instanceServes n | .cteidServes n => pack n
  | .t3Expires a n => join [a, pack n]
  | .bearersModified l => pack l
  | .contextMoved a b l => join [pack a, pack b, pack l]
  | .settled | .relaysNothing => []
  | .frameIsAbout f => pack f
  | .balancesLoad a b => join [pack a, pack b]
  | .enterpriseRegistered b | .discards b | .logsError b | .reassembles b | .neededByPeer b => pack b
  | .delivers t o s => join [pack t, o, pack s]
  | .uses f b => join [pack f, pack b]
  | .accepts t b | .allocates t b | .predictable t b | .signals t b | .stopsMeasurement t b => join [pack t, pack b]
  | .joins a b | .marksPeer a b => join [a, pack b]
  | .holdsRequest a n b | .startsT3 a n b | .tellsFailure a n b => join [a, pack n, pack b]
  | .supports f i b => join [pack f, pack i, pack b]
  | .canConfigure p b => join [pack p, pack b]
  | .follows t i d => join [pack t, pack i, pack d]
  | .reassemblyBuffer a b c => join [pack a, pack b, pack c]
  | .handlesInner a b c => join [pack a, pack b, pack c]
  | .gatewayTraffic k b => join [pack k, pack b]
  | .adds f => pack f
  | .signalsAddress a => pack a

/-- An act with these words and this payload. `none`: they are not of this vocabulary. -/
def GtpuAct.ofWords (words : String) (o : Octets) : Option GtpuAct :=
  let l (_ : Unit) := partsOf o
  match words with
  | "GTP-U receives" => some (.receives (unpack o))
  | "GTP-U sends" => some (.sends (unpack o))
  | "GTP-U relays" => some (.relays (unpack o))
  | "GTP-U is given a T-PDU" => let l := l (); some (.tpduFromAbove (part l 0) (part l 1) (part l 2))
  | "GTP-U delivers" => let l := l (); some (.delivers (part l 0) (part l 1) (part l 2))
  | "GTP-U frame is about" => some (.frameIsAbout (unpack o))
  | "GTP-U uses" => let l := l (); some (.uses (part l 0) (part l 1))
  | "GTP-U discards" => some (.discards (unpack o))
  | "GTP-U relays nothing" => some .relaysNothing
  | "GTP-U resumes" => some (.resumes (unpack o))
  | "GTP-U receives part of" => some (.receivesPartOf (unpack o))
  | "GTP-U settled" => some .settled
  | "GTP-U is configured" => some (.configured (unpack o))
  | "GTP-U restarts" => some (.restarted (unpack o))
  | "GTP-U knows peer" => some (.peerIs (unpack o))
  | "GTP-U tunnel set" => some (.tunnelSet (unpack o))
  | "GTP-U tunnel released" => some (.tunnelReleased (unpack o))
  | "GTP-U is asked: G-PDU without T-PDU" => some (.emptyGpduDue (unpack o))
  | "GTP-U T3-RESPONSE expires" => let l := l (); some (.t3Expires (part l 0) (part l 1))
  | "GTP-U no more G-PDUs" => some (.noMoreGpdus (unpack o))
  | "GTP-U bearers modified" => some (.bearersModified (unpack o))
  | "GTP-U flows moved" => some (.flowsMoved (unpack o))
  | "GTP-U context moved" => let l := l (); some (.contextMoved (part l 0) (part l 1) (part l 2))
  | "GTP-U balances load" => let l := l (); some (.balancesLoad (part l 0) (part l 1))
  | "GTP-U enterprise registered" => some (.enterpriseRegistered (unpack o))
  | "GTP-U logs error" => some (.logsError (unpack o))
  | "GTP-U reassembles" => some (.reassembles (unpack o))
  | "GTP-U treats as flow" => some (.treatsAsFlow (unpack o))
  | "GTP-U counts from" => some (.countsFrom (unpack o))
  | "GTP-U needed by peer" => some (.neededByPeer (unpack o))
  | "GTP-U accepts tunnel" => let l := l (); some (.accepts (part l 0) (part l 1))
  | "GTP-U allocates TEID" => let l := l (); some (.allocates (part l 0) (part l 1))
  | "GTP-U TEID predictable" => let l := l (); some (.predictable (part l 0) (part l 1))
  | "GTP-U signals TEID" => let l := l (); some (.signals (part l 0) (part l 1))
  | "GTP-U joins" => let l := l (); some (.joins (part l 0) (part l 1))
  | "GTP-U holds request" => let l := l (); some (.holdsRequest (part l 0) (part l 1) (part l 2))
  | "GTP-U starts T3-RESPONSE" => let l := l (); some (.startsT3 (part l 0) (part l 1) (part l 2))
  | "GTP-U tells failure" => let l := l (); some (.tellsFailure (part l 0) (part l 1) (part l 2))
  | "GTP-U marks peer" => let l := l (); some (.marksPeer (part l 0) (part l 1))
  | "GTP-U stops measurement" => let l := l (); some (.stopsMeasurement (part l 0) (part l 1))
  | "GTP-U releases resources" => some (.releasesResources (unpack o))
  | "GTP-U listens" => some (.listens (unpack o))
  | "GTP-U supports" => let l := l (); some (.supports (part l 0) (part l 1) (part l 2))
  | "GTP-U can configure" => let l := l (); some (.canConfigure (part l 0) (part l 1))
  | "GTP-U follows" => let l := l (); some (.follows (part l 0) (part l 1) (part l 2))
  | "GTP-U reassembly buffer" => let l := l (); some (.reassemblyBuffer (part l 0) (part l 1) (part l 2))
  | "GTP-U entities per address" => some (.entitiesPerAddress (unpack o))
  | "GTP-U instance serves" => some (.instanceServes (unpack o))
  | "GTP-U C-TEID serves" => some (.cteidServes (unpack o))
  | "GTP-U handles inner packet" => let l := l (); some (.handlesInner (part l 0) (part l 1) (part l 2))
  | "GTP-U gateway traffic" => let l := l (); some (.gatewayTraffic (part l 0) (part l 1))
  | "GTP-U adds function" => some (.adds (unpack o))
  | "GTP-U signals address" => some (.signalsAddress (unpack o))
  | _ => none

instance : Said GtpuAct := ⟨GtpuAct.words, GtpuAct.data, GtpuAct.ofWords⟩

/-- A datagram on its way: `sender` sends it and `receiver` receives it. The time is in microseconds. -/
def passes (number time : Nat) (sender receiver : String) (d : Datagram) : Event := .packet ⟨number, time, "gtpu", sender, receiver, pack d, none⟩

/-- What an event says about a node, with its number and its time. -/
def GtpuAct.of (node : String) : Event → Option (Nat × Nat × GtpuAct)
  | .inside n t who words o => if who == node then (GtpuAct.ofWords words o).map (n, t, ·) else none
  | .packet p => if p.src == node then (if p.proto == "gtpu" then some (p.number, p.time, .sends (unpack p.data)) else none)
    else if p.dst == node then (if p.proto == "gtpu" then some (p.number, p.time, .receives (unpack p.data)) else none) else none

/-! ## Writing well-formed messages (29.281 5, 7, 8) -/

/-- An extension header before it is written: its type and its content, whose length is 2 more than a multiple of 4.
From: 29.281 5.2.1 -/
abbrev HeaderToWrite := Nat × Octets

/-- The type of the first of these headers, 0 if there is none. -/
def firstType : List HeaderToWrite → Nat
  | [] => 0
  | (t, _) :: _ => t

/-- The extension headers in a row, each with its length, its content and the type of the next one. -/
def writeHeaders : List HeaderToWrite → Octets
  | [] => []
  | (_, content) :: r => ((content.length + 2) / 4).toUInt8 :: content ++ [(firstType r).toUInt8] ++ writeHeaders r

/-- A GTP-U message. `sequence`, `npdu`: the fields and their flags are there if given. The E flag is set if there are extension headers. -/
def gtpMessage (type teid : Nat) (body : Octets) (sequence : Option Nat := none) (headers : List HeaderToWrite := []) (npdu : Option Nat := none) : Octets :=
  let flags := (if headers.isEmpty then 0 else 4) + (if sequence.isSome then 2 else 0) + if npdu.isSome then 1 else 0
  let fields := if flags = 0 then [] else octets 2 (sequence.getD 0) ++ [(npdu.getD 0).toUInt8, (firstType headers).toUInt8]
  let rest := fields ++ writeHeaders headers ++ body
  [(0x30 + flags).toUInt8, type.toUInt8] ++ octets 2 rest.length ++ octets 4 teid ++ rest

/-- A G-PDU with this T-PDU. -/
def gpdu (teid : Nat) (tpdu : Octets) (headers : List HeaderToWrite := []) (sequence : Option Nat := none) : Octets := gtpMessage 255 teid tpdu sequence headers
/-- An information element in the TLV format. -/
def element (type : Nat) (value : Octets) : Octets := type.toUInt8 :: octets 2 value.length ++ value
def echoRequest (sequence : Nat) (elements : Octets := []) : Octets := gtpMessage 1 0 elements (some sequence)
/-- With the Recovery element, whose restart counter is 0. -/
def echoResponse (sequence : Nat) (elements : Octets := []) : Octets := gtpMessage 2 0 ([14, 0] ++ elements) (some sequence)
/-- For a G-PDU received with this TEID at this address. -/
def errorIndication (teid : Nat) (address : Octets) (headers : List HeaderToWrite := []) (sequence : Nat := 0) (elements : Octets := []) : Octets :=
  gtpMessage 26 0 ([16] ++ octets 4 teid ++ element 133 address ++ elements) (some sequence) headers
/-- With the list of the types supported. Its length takes one octet. -/
def supportedHeaders (types : List Nat) (sequence : Nat := 0) : Octets := gtpMessage 31 0 ([141, types.length.toUInt8] ++ types.map (·.toUInt8)) (some sequence)
def tunnelStatus (teid : Nat) (startPause : Bool) (elements : Octets := []) : Octets := gtpMessage 253 teid (element 230 [if startPause then 1 else 0] ++ elements)
def endMarkerMessage (teid : Nat) (headers : List HeaderToWrite := []) (elements : Octets := []) : Octets := gtpMessage 254 teid elements none headers
/-- The UDP Port extension header. -/
def udpPortHeader (port : Nat) : HeaderToWrite := (0x40, octets 2 port)

/-- A frame with the padding that makes it fit in an extension header. -/
def padded (frame : Octets) : Octets := frame ++ List.replicate ((6 - frame.length % 4) % 4) 0
/-- The PDU Session Container with a DL PDU SESSION INFORMATION frame that has only a QFI and an RQI, or with a UL one that has only a QFI. -/
def downlinkContainer (qfi : Nat) (rqi : Bool := false) : HeaderToWrite := (0x85, [0, (qfi + if rqi then 64 else 0).toUInt8])
def uplinkContainer (qfi : Nat) : HeaderToWrite := (0x85, [16, qfi.toUInt8])
/-- The PDU Set Information Container. -/
def setContainer (qfi setNumber position importance : Nat) (last endOfBurst : Bool := false) (size : Option Nat := none) : HeaderToWrite :=
  (0x04, padded ([((if endOfBurst then 8 else 0) + (if last then 4 else 0) + if size.isSome then 2 else 0).toUInt8] ++ octets 2 (qfi * 1024 + setNumber) ++ [importance.toUInt8, position.toUInt8] ++ (size.map (octets 3)).getD []))

/-! What is said is read back as it was said. -/

def someTunnel : Tunnel := { id := 3, interface := .n9, here := some ⟨[1, 2, 3, 4], 5, 6⟩, there := some ⟨[], 7, 8⟩, peerKind := some .upf, use := .indirectForwarding, procedure := .betweenSystems, directTunnel := true, forwardingSupported := false, onward := some 4, multicast := true, session := some 9, mbs := some ⟨true, false⟩, inOrder := true, utran := true, flows := [{ flow := 1, erab := some 0 }, { flow := 2, reflective := true, monitoring := true, delayReporting := true, redundant := true, congestion := true, bitrate := true }], firstMtu := some 1500, pathMtu := some 1400, ipType := some false }
def someDatagram : Datagram := { source := [1, 2, 3, 4], target := [5, 6, 7, 8], payload := echoRequest 9, sourcePort := 10, targetPort := 11, protocol := 6, dscp := 46, flowLabel := 99999, zeroChecksum := true, fragments := [1500, 20] }
def someConfig : NodeConfig := { kind := .mbUpf, addresses := [[1, 2, 3, 4], []], extensions := [1, 2], tunnelStatus := true, mbms := true, mbs := true, attempts := some 5, anchor := true, codePoints := [⟨{ eps := true, quality := 9, priority := some 1, arp := some 0 }, 46⟩], startTime := some 4000000000, tunnelsWritten := false, canUse := [.bitrate] }
def someFacts : FrameFacts := ⟨some 1, some false, some 3, some 4, some 5, some 0xfedcba9876543210, some 7, some 8, some 9, some 10, some 11, some 12, some 13, some true, some 15, some 16, some 17, some 18, some 19, some 20, some ⟨1, 2, true, true, some 5, some 6⟩⟩

example : ∀ a ∈ ([.configured someConfig, .configured { kind := .gnb }, .restarted none, .restarted (some 5), .peerIs ⟨[1], true⟩, .tunnelSet someTunnel, .tunnelSet { id := 1, interface := .gn }, .tunnelReleased 5, .receives someDatagram, .receivesPartOf someDatagram,
    .resumes someDatagram, .tpduFromAbove 1 [2, 3] { sequence := some 4, quality := some { quality := 5 }, treatment := some 6, innerFragment := true }, .emptyGpduDue 4, .t3Expires [1, 2] 3, .noMoreGpdus 4, .bearersModified [⟨1, ⟨[2], 3, 4⟩⟩, ⟨5, ⟨[], 6, 7⟩⟩],
    .flowsMoved 5, .contextMoved 1 2 [[3, 4], [], [5]], .settled] : List GtpuAct), GtpuAct.of "n" (say 7 8 "n" a) = some (7, 8, a) ∧ a.isCause = true := by decide +kernel
example : ∀ a ∈ ([.sends someDatagram, .relays someDatagram, .relaysNothing, .frameIsAbout someFacts, .frameIsAbout {}, .balancesLoad true false, .enterpriseRegistered true, .delivers 1 [2] (some 3), .delivers 1 [] none, .discards true, .logsError false, .reassembles true, .uses .setQfi true,
    .treatsAsFlow 9, .countsFrom 8, .neededByPeer true, .accepts 1 false, .allocates 1 true, .predictable 1 true, .signals 2 true, .joins [1] true, .holdsRequest [1] 2 true, .startsT3 [1] 2 true, .tellsFailure [1] 2 true, .marksPeer [1] true, .stopsMeasurement 1 true,
    .releasesResources 3, .listens 3386, .supports .givenSequenceNumbers .n19mb true, .canConfigure .codePoints true, .follows .groupMembership .other 4604, .reassemblyBuffer 1 2 3, .entitiesPerAddress 1, .instanceServes 2, .cteidServes 3, .handlesInner true false true,
    .gatewayTraffic .pgw true, .adds ⟨some 1, some 2, false, false⟩, .signalsAddress ⟨32, [1], some [2], none⟩] : List GtpuAct), GtpuAct.of "n" (say 7 8 "n" a) = some (7, 8, a) ∧ a.isCause = false := by decide +kernel
example : GtpuAct.of "a" (passes 1 2 "a" "b" someDatagram) = some (1, 2, .sends someDatagram) ∧ GtpuAct.of "b" (passes 1 2 "a" "b" someDatagram) = some (1, 2, .receives someDatagram) := by decide +kernel

end FiveG.Gtpu
