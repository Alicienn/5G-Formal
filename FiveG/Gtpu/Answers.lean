import FiveG.Gtpu.Transport

/-! Messages that answer another one: Echo Response, Error Indication and Supported Extension Headers Notification (29.281 4.4.2, 4.4.3, 5.2, 7.2, 7.3.1); what a node does with a message that it cannot treat. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- A message that answers another. `type`: of the answer. `asked`: the message that calls for it; `none` when nothing does. `given`: the answer; `none` when it never came. `supported`: the extension header types that the node supports.
From: 29.281 7.2.2, 29.281 7.2.3, 29.281 7.3.1 -/
structure Answer where
  type : Nat
  asked : Option Datagram
  given : Option Datagram
  supported : List Nat := []
deriving DecidableEq
def answersGiven (s : GtpuStep) : List Answer :=
  (s.sent.flatMap fun x => if x.message.type ∈ [2, 26, 31] && !x.relayed && (x.message.type != 26 || x.answers.isSome || s.before.config.tunnelsWritten) then [⟨x.message.type, x.answers.bind (·.trigger), some x.datagram, s.before.config.extensions⟩] else [])
    ++ (s.missed .echoResponse).map (⟨2, ·.trigger, none, s.before.config.extensions⟩) ++ (s.missed .errorIndication).map (⟨26, ·.trigger, none, s.before.config.extensions⟩) ++ (s.missed .supportedHeaders).map (⟨31, ·.trigger, none, s.before.config.extensions⟩)

/-- An element, the Sequence Number, the TEID and the port of the UDP Port extension header of a datagram. -/
def Datagram.sequence (d : Datagram) : Option Nat := d.message.bind (·.sequence)
def Datagram.teid (d : Datagram) : Option Nat := d.message.map (·.header.teid)
def Datagram.teidDataI (d : Datagram) : Option Nat := d.message.bind (·.teidDataI)
def Datagram.peerAddress (d : Datagram) : Option Octets := d.message.bind (·.peerAddress)
def Datagram.typeList (d : Datagram) : Option (List Nat) := d.message.bind (·.typeList)
def Datagram.udpPort (d : Datagram) : Option Nat := (d.message.bind (·.header? 0x40)).map fun h => valueOf h.content

/-- From a peer at 10.0.0.2, port 40000, to a node at 10.0.0.1, and back. -/
def toNode (payload : Octets) : Datagram := { source := [10, 0, 0, 2], target := [10, 0, 0, 1], sourcePort := 40000, payload := payload }
def fromNode (payload : Octets) (port : Nat := 2152) : Datagram := { source := [10, 0, 0, 1], target := [10, 0, 0, 2], targetPort := port, payload := payload }

/-! ## Echo Response -/

/-- Every Echo Request received is answered with an Echo Response, at any time, even if no path is in use. -/
abbrev echoIsAnswered : Rule Answer where
  sources := [⟨"29.281", "7.2.1"⟩, ⟨"29.281", "7.2.2"⟩, ⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 2 ∧ x.asked.isSome = true
  demands x := x.given.isSome = true
  respected := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5) 40000), []⟩
  broken := ⟨2, some (toNode (echoRequest 5)), none, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoIsAnswered.watch : Watch echoIsAnswered where read := observe answersGiven

/-- An Echo Response is sent only as a response to an Echo Request received. -/
abbrev echoResponseOnlyThen : Rule Answer where
  sources := [⟨"29.281", "7.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 2 ∧ x.given.isSome = true
  demands x := x.asked.isSome = true
  respected := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5) 40000), []⟩
  broken := ⟨2, none, some (fromNode (echoResponse 5)), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoResponseOnlyThen.watch : Watch echoResponseOnlyThen where read := observe answersGiven

/-- The UDP destination port of an Echo Response is the source port of the request, and its source port the destination port of the request. -/
abbrev echoResponsePorts : Rule Answer where
  sources := [⟨"29.281", "4.4.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 2 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.targetPort = q.sourcePort ∧ a.sourcePort = q.targetPort
  respected := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5) 40000), []⟩
  broken := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5)), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoResponsePorts.watch : Watch echoResponsePorts where read := observe answersGiven

/-- The source address of an Echo Response is the destination address of the request, and its destination address the source address of the request. -/
abbrev echoResponseAddresses : Rule Answer where
  sources := [⟨"29.281", "4.4.3.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 2 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.source = q.target ∧ a.target = q.source
  respected := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5) 40000), []⟩
  broken := ⟨2, some (toNode (echoRequest 5)), some { fromNode (echoResponse 5) 40000 with source := [10, 0, 0, 3] }, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoResponseAddresses.watch : Watch echoResponseAddresses where read := observe answersGiven

/-- The Sequence Number of a response is copied from the request. -/
abbrev responseCopiesSequence : Rule Answer where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 2 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.sequence = q.sequence
  respected := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 5) 40000), []⟩
  broken := ⟨2, some (toNode (echoRequest 5)), some (fromNode (echoResponse 6) 40000), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseCopiesSequence.watch : Watch responseCopiesSequence where read := observe answersGiven

/-! ## Error Indication -/

/-- A G-PDU for which no context exists, with a TEID other than all zeros, is answered with an Error Indication to the originating node. -/
abbrev errorIsIndicated : Rule Answer where
  sources := [⟨"29.281", "7.3.1"⟩, ⟨"23.527", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.asked.isSome = true
  demands x := x.given.isSome = true
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), none, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIsIndicated.watch : Watch errorIsIndicated where read := observe answersGiven

/-- An Error Indication is sent only because of such a G-PDU: not when the context exists, nor when the TEID is all zeros. -/
abbrev errorIndicationOnlyThen : Rule Answer where
  sources := [⟨"29.281", "7.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.given.isSome = true
  demands x := x.asked.isSome = true
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, none, some (fromNode (errorIndication 7 [10, 0, 0, 1])), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationOnlyThen.watch : Watch errorIndicationOnlyThen where read := observe answersGiven

/-- Its destination address is the source address of the G-PDU that causes it. -/
abbrev errorIndicationTarget : Rule Answer where
  sources := [⟨"29.281", "4.4.3.4"⟩, ⟨"29.281", "7.3.1"⟩, ⟨"23.527", "4.4.2.1"⟩, ⟨"23.527", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.target = q.source
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), some { fromNode (errorIndication 7 [10, 0, 0, 1]) with target := [10, 0, 0, 3] }, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationTarget.watch : Watch errorIndicationTarget where read := observe answersGiven

/-- Its Tunnel Endpoint Identifier Data I is the TEID of that G-PDU. -/
abbrev errorIndicationTeid : Rule Answer where
  sources := [⟨"29.281", "7.3.1"⟩, ⟨"29.281", "8.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.teidDataI = q.teid
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 8 [10, 0, 0, 1])), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationTeid.watch : Watch errorIndicationTeid where read := observe answersGiven

/-- Its GTP-U Peer Address is the destination address of that G-PDU. -/
abbrev errorIndicationAddress : Rule Answer where
  sources := [⟨"29.281", "7.3.1"⟩, ⟨"29.281", "8.4"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.peerAddress = some q.target
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 2])), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationAddress.watch : Watch errorIndicationAddress where read := observe answersGiven

/-- An Error Indication may have the UDP Port extension header. -/
abbrev errorIndicationMayGivePort : Rule Answer where
  sources := [⟨"29.281", "5.2.2.1"⟩, ⟨"29.281", "7.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.given.isSome = true
  demands x := ∀ a ∈ x.given, a.udpPort.isSome = true
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1])), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIndicationMayGivePort.watch : Watch errorIndicationMayGivePort where read := observe answersGiven

/-- The UDP Port extension header of an Error Indication gives the UDP source port of the G-PDU that causes it. -/
abbrev udpPortIsTheTriggers : Rule Answer where
  sources := [⟨"29.281", "5.2.2.1"⟩, ⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 26 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, ∀ p ∈ a.udpPort, p = q.sourcePort
  respected := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 40000])), []⟩
  broken := ⟨26, some (toNode (gpdu 7 [1])), some (fromNode (errorIndication 7 [10, 0, 0, 1] [udpPortHeader 2152])), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udpPortIsTheTriggers.watch : Watch udpPortIsTheTriggers where read := observe answersGiven

/-! ## Supported Extension Headers Notification -/

/-- A request or a G-PDU with an extension header of a type that the node does not know and must understand is answered with a Supported Extension Headers Notification to the originator. -/
abbrev unknownHeaderIsNotified : Rule Answer where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 31 ∧ x.asked.isSome = true
  demands x := x.given.isSome = true
  respected := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some (fromNode (supportedHeaders [0x85, 0x40])), [0x85, 0x40]⟩
  broken := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), none, [0x85, 0x40]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownHeaderIsNotified.watch : Watch unknownHeaderIsNotified where read := observe answersGiven

/-- A Supported Extension Headers Notification is sent only then. -/
abbrev notificationOnlyThen : Rule Answer where
  sources := [⟨"29.281", "7.2.3"⟩, ⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 31 ∧ x.given.isSome = true
  demands x := x.asked.isSome = true
  respected := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some (fromNode (supportedHeaders [0x85, 0x40])), [0x85, 0x40]⟩
  broken := ⟨31, none, some (fromNode (supportedHeaders [0x85, 0x40])), [0x85, 0x40]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationOnlyThen.watch : Watch notificationOnlyThen where read := observe answersGiven

/-- Its source address is the destination address of the message that causes it, and its destination address the source address of this message. -/
abbrev notificationAddresses : Rule Answer where
  sources := [⟨"29.281", "4.4.3.5"⟩, ⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 31 ∧ x.asked.isSome = true ∧ x.given.isSome = true
  demands x := ∀ q ∈ x.asked, ∀ a ∈ x.given, a.source = q.target ∧ a.target = q.source
  respected := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some (fromNode (supportedHeaders [0x85, 0x40])), [0x85, 0x40]⟩
  broken := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some { fromNode (supportedHeaders [0x85, 0x40]) with source := [10, 0, 0, 3] }, [0x85, 0x40]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationAddresses.watch : Watch notificationAddresses where read := observe answersGiven

/-- It lists the extension header types that the node supports. -/
abbrev notificationListsTheSupported : Rule Answer where
  sources := [⟨"29.281", "7.2.3"⟩, ⟨"29.281", "8.5"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 31 ∧ x.given.isSome = true
  demands x := ∀ a ∈ x.given, ∃ l ∈ a.typeList, (∀ t ∈ l, t ∈ x.supported) ∧ ∀ t ∈ x.supported, t ∈ l
  respected := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some (fromNode (supportedHeaders [0x85, 0x40])), [0x85, 0x40]⟩
  broken := ⟨31, some (toNode (gpdu 7 [1] [(0xc5, [0, 0])])), some (fromNode (supportedHeaders [0x85])), [0x85, 0x40]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationListsTheSupported.watch : Watch notificationListsTheSupported where read := observe answersGiven

/-! ## What becomes of the message received -/

/-- A message received, and what the node says that it does with it. `context`: a tunnel has its TEID, when it is a message of a tunnel. `refused`: it is a request or a G-PDU with an extension header of a type that the node does not know and must understand. `supported`: the node supports this message. `multicast`: it was sent to an IP multicast group.
`discarded`, `logged`: it is discarded, an error is logged; `none`: the course does not say. `afterMarker`: an End Marker came before on this tunnel.
From: 29.281 5.2.1, 29.281 7.3 -/
structure MessageFate where
  kind : GtpNodeKind
  type : Nat
  teid : Nat
  interface : Option UserInterface
  context : Bool
  refused : Bool
  supported : Bool := true
  afterMarker : Bool := false
  discarded : Option Bool
  logged : Option Bool := none
deriving DecidableEq
def messageFates (s : GtpuStep) : List MessageFate :=
  let see (d l : Option Bool) : List MessageFate := match s.brought with
    | some m => let h := m.message.header
      [⟨s.start.config.kind, h.type, h.teid, m.tunnel.map (·.interface), !s.start.noContext m.datagram m.message, (h.type == 1 || h.type == 255) && !(s.start.notUnderstood m.datagram m.message).isEmpty, h.type != 253 || s.start.config.tunnelStatus, m.tunnel.any fun t => (s.start.stream t.id).markerReceived, d, l⟩]
    | none => []
  match s.act with
  | .discards b => see (some b) none
  | .logsError b => see none (some b)
  | .delivers .. | .relays _ => see (some false) none
  | _ => []

/-- A request or a G-PDU with an extension header of a type that the node does not know and must understand is discarded. -/
abbrev unknownHeaderIsDiscarded : Rule MessageFate where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.refused = true ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.upf, 255, 7, some .n3, false, true, true, false, some true, none⟩
  broken := ⟨.upf, 255, 7, some .n3, true, true, true, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownHeaderIsDiscarded.watch : Watch unknownHeaderIsDiscarded where read := observe messageFates

/-- An error is then logged. -/
abbrev unknownHeaderIsLogged : Rule MessageFate where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.refused = true ∧ x.logged.isSome = true
  demands x := x.logged = some true
  respected := ⟨.upf, 255, 7, some .n3, true, true, true, false, none, some true⟩
  broken := ⟨.upf, 255, 7, some .n3, true, true, true, false, none, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownHeaderIsLogged.watch : Watch unknownHeaderIsLogged where read := observe messageFates

/-- A G-PDU for which no context exists is discarded, whatever its TEID. -/
abbrev gpduWithoutContextDiscarded : Rule MessageFate where
  sources := [⟨"29.281", "7.3.1"⟩, ⟨"23.527", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 255 ∧ x.context = false ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.upf, 255, 7, some .n3, false, true, true, false, some true, none⟩
  broken := ⟨.upf, 255, 7, none, false, false, true, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduWithoutContextDiscarded.watch : Watch gpduWithoutContextDiscarded where read := observe messageFates

/-- An End Marker with a TEID for which there is no context is ignored. -/
abbrev markerWithoutContextIgnored : Rule MessageFate where
  sources := [⟨"29.281", "7.3.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 254 ∧ x.context = false ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.upf, 254, 7, none, false, false, true, false, some true, none⟩
  broken := ⟨.upf, 254, 7, none, false, false, true, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerWithoutContextIgnored.watch : Watch markerWithoutContextIgnored where read := observe messageFates

/-- A Tunnel Status with a TEID for which there is no context, or at a node that does not support this message, is ignored. -/
abbrev tunnelStatusIgnored : Rule MessageFate where
  sources := [⟨"29.281", "7.3.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 253 ∧ (x.context = false ∨ x.supported = false) ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.upf, 253, 7, some .n9, true, false, false, false, some true, none⟩
  broken := ⟨.upf, 253, 7, some .n9, true, false, false, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelStatusIgnored.watch : Watch tunnelStatusIgnored where read := observe messageFates

/-- A G-PDU that arrives after an End Marker on the same tunnel may be silently discarded. -/
abbrev gpduAfterMarkerMayGo : Rule MessageFate where
  sources := [⟨"29.281", "7.3.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.type = 255 ∧ x.afterMarker = true ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.upf, 255, 7, some .n3, true, false, true, true, some true, none⟩
  broken := ⟨.upf, 255, 7, some .n3, true, false, true, true, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduAfterMarkerMayGo.watch : Watch gpduAfterMarkerMayGo where read := observe messageFates

/-- A MME discards the End Marker packets that it receives over an S11-U tunnel. -/
abbrev mmeDiscardsMarkers : Rule MessageFate where
  sources := [⟨"29.281", "7.3.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "MME"]
  applies x := x.kind = .mme ∧ x.type = 254 ∧ x.interface = some .s11u ∧ x.discarded.isSome = true
  demands x := x.discarded = some true
  respected := ⟨.mme, 254, 7, some .s11u, true, false, true, false, some true, none⟩
  broken := ⟨.mme, 254, 7, some .s11u, true, false, true, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeDiscardsMarkers.watch : Watch mmeDiscardsMarkers where read := observe messageFates

/-- What a MME does with the S11-U resources when it receives an End Marker on them.
From: 29.281 7.3.2.2 -/
structure MarkerAtMme where
  released : Bool
deriving DecidableEq
def markersAtMme (s : GtpuStep) : List MarkerAtMme := match s.act, received? s.before s.act with
  | .receives _, some m => if s.before.config.kind == .mme && m.message.type == 254 then (m.tunnel.toList.filter (·.interface == .s11u)).map fun t => ⟨s.notes.contains (.releasesResources t.id)⟩ else []
  | _, _ => []

/-- The MME may also initiate the release of the corresponding S11-U resources. -/
abbrev mmeMayRelease : Rule MarkerAtMme where
  sources := [⟨"29.281", "7.3.2.2"⟩]
  strength := .may
  actors := ["GTP-U entity", "MME"]
  applies _ := True
  demands x := x.released = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeMayRelease.watch : Watch mmeMayRelease where read := observe markersAtMme

/-! ## After a Supported Extension Headers Notification -/

/-- What a node does when it receives a Supported Extension Headers Notification. `marked`: it marks its sender as not enabled to support some extension headers.
From: 29.281 7.2.3 -/
structure PeerMarking where
  marked : Bool
deriving DecidableEq
def peerMarkings (s : GtpuStep) : List PeerMarking := match s.act, s.brought with
  | .marksPeer a b, some m => if m.message.type == 31 && m.datagram.source == a then [⟨b⟩] else []
  | _, _ => []

/-- The endpoint that sends this message is marked as not enabled to support some extension headers. -/
abbrev notifierIsMarked : Rule PeerMarking where
  sources := [⟨"29.281", "7.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.marked = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifierIsMarked.watch : Watch notifierIsMarked where read := observe peerMarkings

/-- A G-PDU sent to an endpoint that said which extension headers it supports. `unsupported`: it has one that must be understood and that this endpoint did not list. `tries`: how many such G-PDUs were sent to it since then.
From: 29.281 7.2.3 -/
structure TriedHeaders where
  unsupported : Bool
  tries : Nat
deriving DecidableEq
def triedHeaders (s : GtpuStep) : List TriedHeaders := s.sent.flatMap fun x => if x.message.type != 255 then [] else match s.before.refusals.get? (addressKey x.datagram.target) with
  | some p => [⟨x.message.headers.any fun h => h.type / 128 == 1 && !p.types.contains h.type, p.tries⟩]
  | none => []

/-- The peer may try again all the extension headers with this endpoint, to verify whether it has been upgraded. -/
abbrev mayTryAgain : Rule TriedHeaders where
  sources := [⟨"29.281", "7.2.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.tries = 0
  demands x := x.unsupported = true
  respected := ⟨true, 0⟩
  broken := ⟨false, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryAgain.watch : Watch mayTryAgain where read := observe triedHeaders

/-- It should not attempt this repeatedly. -/
abbrev shouldNotInsist : Rule TriedHeaders where
  sources := [⟨"29.281", "7.2.3"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := 1 ≤ x.tries
  demands x := x.unsupported = false
  respected := ⟨false, 1⟩
  broken := ⟨true, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldNotInsist.watch : Watch shouldNotInsist where read := observe triedHeaders

end FiveG.Gtpu
