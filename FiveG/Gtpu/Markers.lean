import FiveG.Gtpu.Sequence

/-! End Marker and Tunnel Status (29.281 5.2.2.7, 7.3.2, 7.3.3, 8.7). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- A tunnel on which no G-PDU is to follow, and whether an End Marker is sent on it.
From: 29.281 7.3.2.2, 29.281 7.3.2.3 -/
structure StreamEnd where
  reason : EndReason
  marked : Bool
deriving DecidableEq
def streamEnds (s : GtpuStep) : List StreamEnd :=
  let see (t : Option Tunnel) (b : Bool) : List StreamEnd := (t.bind fun t => (s.before.stream t.id).ended).toList.map (⟨·, b⟩)
  (s.sent.flatMap fun x => if x.message.type == 254 && x.answers.isSome then see x.tunnel true else []) ++ (s.missed .endMarker).flatMap fun d => see d.tunnel false

/-- An End Marker is sent on a tunnel after the last G-PDU that needs to be sent on it or an End Marker Indication received; in an E-UTRAN initiated E-RAB modification, by the SGW on each old S1-U tunnel that is switched; and over the old tunnel of QoS flows transferred to or from a secondary RAN node. -/
abbrev endMarkerIsSent : Rule StreamEnd where
  sources := [⟨"29.281", "7.3.2.2"⟩, ⟨"29.281", "7.3.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.reason ∈ [.last, .switched, .flows]
  demands x := x.marked = true
  respected := ⟨.switched, true⟩
  broken := ⟨.switched, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerIsSent.watch : Watch endMarkerIsSent where read := observe streamEnds

/-- An End Marker that a node sends by itself. `reason`: why no G-PDU follows on its tunnel, `none` when nothing says so. `betweenSystems`: the tunnel forwards data in 5GS, between 5GS and EPS. `mapped`: the QoS flows of the tunnel that are mapped to an E-RAB. `qfi`: the one in its PDU Session Container.
From: 29.281 7.3.2, 29.281 5.2.2.7 -/
structure MarkerSent where
  interface : UserInterface
  reason : Option EndReason
  betweenSystems : Bool := false
  mapped : List Nat := []
  qfi : Option Nat := none
deriving DecidableEq
def markersSent (s : GtpuStep) : List MarkerSent := s.sent.flatMap fun x => if x.message.type != 254 || x.relayed then [] else match x.tunnel.or (s.asked x) with
  | some t => [⟨t.interface, (s.before.stream t.id).ended, t.use != .normal && t.procedure == .betweenSystems && t.interface ∈ [.n3, .n9, .xn], (t.flows.filter (·.erab.isSome)).map (·.flow), x.message.sessionFrame.map (·.qfi)⟩]
  | none => []

/-- An End Marker is sent on a tunnel only when no more G-PDU is to be sent on it: in an E-RAB modification, only on the tunnels that are switched. -/
abbrev endMarkerOnlyThen : Rule MarkerSent where
  sources := [⟨"29.281", "7.3.2.1"⟩, ⟨"29.281", "7.3.2.2"⟩, ⟨"29.281", "7.3.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.reason.isSome = true
  respected := ⟨.n3, some .last, true, [5, 6], some 5⟩
  broken := ⟨.s1u, none, false, [], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerOnlyThen.watch : Watch endMarkerOnlyThen where read := observe markersSent

/-- No End Marker is sent over the N19 interface. -/
abbrev noEndMarkerOnN19 : Rule MarkerSent where
  sources := [⟨"29.281", "7.3.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.interface ≠ .n19
  respected := ⟨.n3, some .last, true, [5, 6], some 5⟩
  broken := ⟨.n19, some .last, false, [], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEndMarkerOnN19.watch : Watch noEndMarkerOnN19 where read := observe markersSent

/-- In 5GS, an End Marker over a tunnel that forwards data between 5GS and EPS has the PDU Session Container, with the QFI of one of the QoS flows mapped to the same E-RAB. -/
abbrev forwardingMarkerHasQfi : Rule MarkerSent where
  sources := [⟨"29.281", "7.3.2.3"⟩, ⟨"29.281", "5.2.2.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.betweenSystems = true
  demands x := ∃ q ∈ x.qfi, q ∈ x.mapped
  respected := ⟨.n3, some .last, true, [5, 6], some 5⟩
  broken := ⟨.n3, some .last, true, [5, 6], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingMarkerHasQfi.watch : Watch forwardingMarkerHasQfi where read := observe markersSent

/-- For QoS flows transferred to or from a secondary RAN node, the End Marker over the old tunnel has no QFI. -/
abbrev transferMarkerHasNoQfi : Rule MarkerSent where
  sources := [⟨"29.281", "7.3.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.reason = some .flows ∧ x.betweenSystems = false
  demands x := x.qfi = none
  respected := ⟨.n3, some .flows, false, [], none⟩
  broken := ⟨.n3, some .flows, false, [], some 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferMarkerHasNoQfi.watch : Watch transferMarkerHasNoQfi where read := observe markersSent

/-- A G-PDU sent on a tunnel. `ended`: why no G-PDU is to follow on it, if so. `marked`: an End Marker was sent on it since then.
From: 29.281 7.3.2.2, 29.281 7.3.2.3 -/
structure GpduAtTheEnd where
  ended : Option EndReason
  marked : Bool
deriving DecidableEq
def gpdusAtTheEnd (s : GtpuStep) : List GpduAtTheEnd := s.sent.flatMap fun x => if x.message.type != 255 then [] else x.tunnel.toList.map fun t => let m := s.before.stream t.id; ⟨m.ended, m.markerSent⟩

/-- The End Marker comes after the last G-PDU: no G-PDU follows it on the tunnel, unless it was sent for the transfer of some QoS flows only. -/
abbrev noGpduAfterMarker : Rule GpduAtTheEnd where
  sources := [⟨"29.281", "7.3.2.1"⟩, ⟨"29.281", "7.3.2.2"⟩, ⟨"29.281", "7.3.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.ended ≠ some .flows
  demands x := x.marked = false
  respected := ⟨some .last, false⟩
  broken := ⟨some .last, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noGpduAfterMarker.watch : Watch noGpduAfterMarker where read := observe gpdusAtTheEnd

/-- A Tunnel Status message that a node sends by itself. `supported`: it supports this message. `onTunnel`: a tunnel of the node goes to its destination and TEID.
From: 29.281 7.3.3 -/
structure StatusSent where
  supported : Bool
  onTunnel : Bool
deriving DecidableEq
def statusesSent (s : GtpuStep) : List StatusSent := s.sent.flatMap fun x => if x.message.type == 253 && !x.relayed then [⟨s.before.config.tunnelStatus, x.tunnel.isSome⟩] else []

/-- A GTP-U entity that supports the Tunnel Status message may send one or more of them to its peer, for a tunnel between them. -/
abbrev maySendStatus : Rule StatusSent where
  sources := [⟨"29.281", "7.3.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.supported = true
  demands x := x.onTunnel = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySendStatus.watch : Watch maySendStatus where read := observe statusesSent

/-- A GTP-U entity that does not support the Tunnel Status message does not send it. -/
abbrev statusOnlyIfSupported : Rule StatusSent where
  sources := [⟨"29.281", "7.3.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.supported = true
  respected := ⟨true, true⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOnlyIfSupported.watch : Watch statusOnlyIfSupported where read := observe statusesSent

/-- A Tunnel Status received for a tunnel by a node that supports it. `pause`: its SPOC bit is 1. `anchor`: the node is a PSA UPF or a PGW-U connected to N6 or SGi. `stopped`: it stops the usage measurement for the URRs concerned. `forwarded`: it sends the message on to the upstream GTP-U entity. `none`: the course does not say.
From: 29.281 8.7 -/
structure StatusReceived where
  pause : Bool
  anchor : Bool
  stopped : Option Bool := none
  forwarded : Option Bool := none
deriving DecidableEq
def statusesReceived (s : GtpuStep) : List StatusReceived := match s.brought with
  | some m => if m.message.type != 253 || !s.start.config.tunnelStatus then [] else match m.tunnel with
    | some t =>
      let see (a b : Option Bool) : List StatusReceived := [⟨m.message.pausesCharging, s.start.config.anchor, a, b⟩]
      match s.act with
      | .stopsMeasurement id b => if id == t.id then see (some b) none else []
      | .relaysNothing => see none (some false)
      | .relays _ => s.sent.flatMap fun x => see none (some (x.message.type == 253 && x.message.pausesCharging == m.message.pausesCharging))
      | _ => []
    | none => []
  | none => []

/-- With the SPOC bit at 1, the receiving entity stops the usage measurement for the URRs of the PFCP session that have the Applicable for Start of Pause of Charging flag. -/
abbrev pauseStopsMeasurement : Rule StatusReceived where
  sources := [⟨"29.281", "8.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.pause = true ∧ x.stopped.isSome = true
  demands x := x.stopped = some true
  respected := ⟨true, false, some true, some true⟩
  broken := ⟨true, false, some false, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseStopsMeasurement.watch : Watch pauseStopsMeasurement where read := observe statusesReceived

/-- The GTP-U entity forwards the Tunnel Status to the upstream GTP-U entity if it is not a PSA UPF or a PGW-U connected to N6 or SGi, and only then. -/
abbrev statusGoesUpstream : Rule StatusReceived where
  sources := [⟨"29.281", "8.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.forwarded.isSome = true
  demands x := x.forwarded = some (!x.anchor)
  respected := ⟨true, false, some true, some true⟩
  broken := ⟨true, false, some true, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusGoesUpstream.watch : Watch statusGoesUpstream where read := observe statusesReceived

end FiveG.Gtpu
