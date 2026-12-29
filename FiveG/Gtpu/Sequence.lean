import FiveG.Gtpu.Tunnels

/-! Sequence numbers of G-PDUs and delivery in sequence (29.281 4.3.1, 5.1). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- The numbering of a G-PDU that a node sends. `relayed`: it carries on a G-PDU received, whose sequence number was `received`; `none` when it had none. `given`: the number that the user plane entity gave with the T-PDU. `sent`: the number of the G-PDU sent.
`withPdcpNumbers`: it has a PDCP PDU Number or a Long PDCP PDU Number extension header. `inOrder`: the transmission order must be preserved. `previous`: the last number sent on this tunnel.
From: 29.281 4.3.1, 29.281 5.1 -/
structure GpduNumbering where
  kind : GtpNodeKind
  relayed : Bool := false
  received : Option Nat := none
  given : Option Nat := none
  sent : Option Nat := none
  withPdcpNumbers : Bool := false
  use : TunnelUse := .normal
  procedure : TunnelProcedure := .other
  inOrder : Bool := false
  previous : Option Nat := none
deriving DecidableEq
def gpduNumberings (s : GtpuStep) : List GpduNumbering := s.sent.flatMap fun x => if x.message.type != 255 then [] else
  let t := x.tunnel.or (s.asked x)
  [{ kind := s.before.config.kind, relayed := x.relayed, received := if x.relayed then s.brought.bind (·.message.sequence) else none, given := if x.relayed then none else match s.cause with | .tpduFromAbove _ _ g => g.sequence | _ => none,
     sent := x.message.sequence, withPdcpNumbers := x.message.headers.any (·.type ∈ [0x03, 0x82, 0xc0]), use := (t.map (·.use)).getD .normal, procedure := (t.map (·.procedure)).getD .other, inOrder := t.any (·.inOrder), previous := t.bind fun t => (s.before.stream t.id).sent }]

/-- The nodes for which the use of sequence numbers in G-PDUs is optional. -/
def GtpNodeKind.numbersOptional (k : GtpNodeKind) : Bool := k ∈ [.pgw, .sgw, .epdg, .enb, .twan, .mme, .gnb, .n3iwf, .upf]
/-- The relocations and handovers in which a source node forwards packets to a target node. -/
def TunnelProcedure.isHandover (p : TunnelProcedure) : Bool := p ∈ [.s1Handover, .s1HandoverSgwRelocation, .interRatHandover, .interRatHandoverSgwRelocation, .srnsRelocation, .psHandover, .x2Handover, .xnHandover, .n2Handover, .betweenSystems]
/-- The relay of a G-PDU in indirect data forwarding for an inter RAT handover. -/
def GpduNumbering.betweenRats (x : GpduNumbering) : Bool := x.relayed && x.use == .indirectForwarding && x.procedure ∈ [.interRatHandover, .interRatHandoverSgwRelocation]
/-- A packet forwarded to the target of a relocation or handover with a PDCP PDU number extension header, otherwise than by this relay. -/
def GpduNumbering.withPdcpToTarget (x : GpduNumbering) : Bool := x.relayed && x.withPdcpNumbers && x.procedure.isHandover && !x.betweenRats
/-- The number is after this one, when numbers go from 65535 to 0. -/
def isAfter (n previous : Nat) : Bool := let d := (n + 65536 - previous) % 65536; 0 < d && d < 32768

/-- A node that relays a G-PDU relays its sequence number as well, except when a packet is forwarded in a relocation or handover with a PDCP PDU number extension header. -/
abbrev relaysTheNumber : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.relayed = true ∧ x.received.isSome = true ∧ x.withPdcpToTarget = false
  demands x := x.sent = x.received
  respected := { kind := .sgw, relayed := true, received := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover }
  broken := { kind := .sgw, relayed := true, received := some 7, sent := some 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysTheNumber.watch : Watch relaysTheNumber where read := observe gpduNumberings

/-- In a relocation or handover, a packet forwarded to the target with a PDCP PDU number extension header may go without the sequence number. -/
abbrev mayLeaveOutTheNumber : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.withPdcpToTarget = true ∧ x.received.isSome = true
  demands x := x.sent = none
  respected := { kind := .enb, relayed := true, received := some 7, withPdcpNumbers := true, use := .directForwarding, procedure := .x2Handover }
  broken := { kind := .enb, relayed := true, received := some 7, sent := some 7, withPdcpNumbers := true, use := .directForwarding, procedure := .x2Handover }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveOutTheNumber.watch : Watch mayLeaveOutTheNumber where read := observe gpduNumberings

/-- In indirect data forwarding for an inter RAT handover, if the G-PDU received has the S flag set to 1, the relaying entity sets the S flag to 1. -/
abbrev indirectForwardingKeepsFlag : Rule GpduNumbering where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.betweenRats = true ∧ x.received.isSome = true
  demands x := x.sent.isSome = true
  respected := { kind := .sgw, relayed := true, received := some 7, sent := some 7, use := .indirectForwarding, procedure := .interRatHandover }
  broken := { kind := .sgw, relayed := true, received := some 7, use := .indirectForwarding, procedure := .interRatHandover }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectForwardingKeepsFlag.watch : Watch indirectForwardingKeepsFlag where read := observe gpduNumberings

/-- When it does not relay a sequence number, a PGW, SGW, ePDG, eNodeB, TWAN, MME, gNB, N3IWF or UPF should set the S flag of a G-PDU to 0. -/
abbrev shouldNotNumber : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩, ⟨"29.281", "5.1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.kind.numbersOptional = true ∧ x.received = none
  demands x := x.sent = none
  respected := { kind := .upf }
  broken := { kind := .upf, sent := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldNotNumber.watch : Watch shouldNotNumber where read := observe gpduNumberings

/-- Outside a GGSN, the user plane entity gives a sequence number with each T-PDU that has to be sent in sequence. -/
abbrev givesNumbersInOrder : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ≠ .ggsn ∧ x.relayed = false ∧ x.inOrder = true
  demands x := x.given.isSome = true
  respected := { kind := .rnc, given := some 5, sent := some 5, inOrder := true, previous := some 4 }
  broken := { kind := .rnc, sent := some 5, inOrder := true, previous := some 4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNumbersInOrder.watch : Watch givesNumbersInOrder where read := observe gpduNumberings

/-- The sequence number sent is the one that the user plane entity gives with the T-PDU: it relays the numbers of PDCP or SNDCP. A GGSN may generate its own. -/
abbrev sendsTheNumberGiven : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ≠ .ggsn ∧ x.given.isSome = true
  demands x := ∀ n ∈ x.sent, x.given = some n
  respected := { kind := .rnc, given := some 5, sent := some 5, inOrder := true, previous := some 4 }
  broken := { kind := .rnc, given := some 5, sent := some 6, inOrder := true, previous := some 4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsTheNumberGiven.watch : Watch sendsTheNumberGiven where read := observe gpduNumberings

/-- The GTP-U entity at a GGSN may generate the sequence number by itself. -/
abbrev ggsnMayGenerateNumbers : Rule GpduNumbering where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "GGSN"]
  applies x := x.kind = .ggsn ∧ x.relayed = false ∧ x.given = none
  demands x := x.sent.isSome = true
  respected := { kind := .ggsn, sent := some 5, inOrder := true, previous := some 4 }
  broken := { kind := .ggsn }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ggsnMayGenerateNumbers.watch : Watch ggsnMayGenerateNumbers where read := observe gpduNumberings

/-- When the transmission order must be preserved and sequence numbers are used, they increase from one T-PDU of the tunnel to the next. -/
abbrev numbersIncrease : Rule GpduNumbering where
  sources := [⟨"29.281", "5.1"⟩, ⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.inOrder = true ∧ x.previous.isSome = true
  demands x := ∀ n ∈ x.sent, ∀ p ∈ x.previous, isAfter n p = true
  respected := { kind := .rnc, given := some 0, sent := some 0, inOrder := true, previous := some 65535 }
  broken := { kind := .rnc, given := some 4, sent := some 4, inOrder := true, previous := some 4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersIncrease.watch : Watch numbersIncrease where read := observe gpduNumberings

/-- A T-PDU that a node delivers to its user plane entity, on a tunnel for which in-sequence delivery is required. `utran`: it is for UTRAN access. `number`: the sequence number of the G-PDU that brought it. `notified`: the one told to the user plane entity. `previous`: the number of the T-PDU delivered before it on this tunnel.
From: 29.281 4.3.1 -/
structure OrderedDelivery where
  kind : GtpNodeKind
  utran : Bool := false
  number : Nat
  notified : Option Nat
  previous : Option Nat
deriving DecidableEq
def orderedDeliveries (s : GtpuStep) : List OrderedDelivery := match s.act with
  | .delivers id o n => match s.before.tunnels.get? id, numberOf s.cause o none with
    | some t, some k => if t.inOrder then [⟨s.before.config.kind, t.utran, k, n, (s.before.stream id).delivered⟩] else []
    | _, _ => []
  | _ => []

/-- When in-sequence delivery is required, a RNC, SGSN or GGSN puts the T-PDUs of a tunnel back in order: it delivers to the user plane entity only T-PDUs in sequence. For UTRAN access, a SGSN need not. -/
abbrev deliversInSequence : Rule OrderedDelivery where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.rnc, .sgsn, .ggsn] ∧ ¬ (x.kind = .sgsn ∧ x.utran = true)
  demands x := ∀ p ∈ x.previous, isAfter x.number p = true
  respected := ⟨.rnc, false, 5, some 5, some 4⟩
  broken := ⟨.rnc, false, 3, some 3, some 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversInSequence.watch : Watch deliversInSequence where read := observe orderedDeliveries

/-- A SGSN may do this for UTRAN access. -/
abbrev sgsnMayReorderForUtran : Rule OrderedDelivery where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "SGSN"]
  applies x := x.kind = .sgsn ∧ x.utran = true ∧ x.previous.isSome = true
  demands x := ∀ p ∈ x.previous, isAfter x.number p = true
  respected := ⟨.sgsn, true, 5, some 5, some 4⟩
  broken := ⟨.sgsn, true, 3, some 3, some 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgsnMayReorderForUtran.watch : Watch sgsnMayReorderForUtran where read := observe orderedDeliveries

/-- The GTP-U entity of a SGSN or a RNC notifies the sequence number of each T-PDU that it delivers. -/
abbrev notifiesTheNumber : Rule OrderedDelivery where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.sgsn, .rnc]
  demands x := x.notified = some x.number
  respected := ⟨.rnc, false, 5, some 5, some 4⟩
  broken := ⟨.rnc, false, 5, none, some 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesTheNumber.watch : Watch notifiesTheNumber where read := observe orderedDeliveries

/-- At a GGSN, this notification is not necessary. -/
abbrev ggsnNeedNotNotify : Rule OrderedDelivery where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "GGSN"]
  applies x := x.kind = .ggsn
  demands x := x.notified = none
  respected := ⟨.ggsn, false, 5, none, some 4⟩
  broken := ⟨.ggsn, false, 5, some 5, some 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ggsnNeedNotNotify.watch : Watch ggsnNeedNotNotify where read := observe orderedDeliveries

end FiveG.Gtpu
