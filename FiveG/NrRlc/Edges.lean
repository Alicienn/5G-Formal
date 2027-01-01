import FiveG.NrRlc.Exclusions

/-! What an NR RLC entity (38.322) takes from upper layers whatever its size, what it leaves alone after a discard indication, when it says that an SDU was retransmitted too often, and the limits of a STATUS PDU: its room, and what its sets may name. -/
namespace FiveG.NrRlc

/-! ## RLC SDUs of any size -/

/-- An RLC SDU given by upper layers. `size`: its octets. `limit`: the largest that they may give, the maximum size of a PDCP PDU or what replaces it. `accepted`: the entity has it, or makes a PDU from it.
From: 38.322 4.2.1 -/
structure SizedSdu where
  kind : EntityKind
  size : Nat
  limit : Nat
  accepted : Bool
deriving DecidableEq

/-- Only when the course says, with the arrival of the SDU, whether the entity keeps it or what PDU it makes from it. -/
def Beat.sizedSdu (b : Beat) : Option SizedSdu := match b.act with
  | .sduFromAbove id sdu _ => (b.notes.findSome? fun | .keepsSdu i k => if i = id then some k else none | .constructs i _ => if i = id then some true else none | _ => none).map fun k => ⟨b.before.config.kind, sdu.length, b.before.config.maxDataField, k⟩
  | _ => none

/-- An entity of any mode takes RLC SDUs of any number of octets: none is turned away for its size. -/
abbrev takesAnySize : Rule SizedSdu where
  sources := [⟨"38.322", "4.2.1"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity", "transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := (x.kind = .tmTransmitting ∨ x.kind = .umTransmitting ∨ x.kind = .am) ∧ 0 < x.size ∧ x.size ≤ x.limit
  demands x := x.accepted = true
  respected := ⟨.umTransmitting, 1, 9007, true⟩
  broken := ⟨.tmTransmitting, 3, 9007, false⟩
  respected_ok := by decide
  broken_ok := by decide
def takesAnySize.watch : Watch takesAnySize where read := look (one Beat.sizedSdu)

/-! ## A negative acknowledgement after a discard indication -/

/-- With stopReTxDiscardedSDU configured, a negative acknowledgement has nothing considered for retransmission of an RLC SDU that upper layers have already indicated to discard. -/
abbrev nackOfDiscardedIgnored : Rule NackedSdu where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.stopConfigured = true ∧ x.discardAsked = true
  demands x := x.considered = false
  respected := { sn := 5, nextAck := 4, highest := some 6, stopConfigured := true, discardAsked := true, considered := false }
  broken := { sn := 5, nextAck := 4, highest := some 6, stopConfigured := true, discardAsked := true, considered := true }
  respected_ok := by decide
  broken_ok := by decide
def nackOfDiscardedIgnored.watch : Watch nackOfDiscardedIgnored where read := look nackedAny

theorem considersNacked_apart_nackOfDiscardedIgnored : Apart considersNacked nackOfDiscardedIgnored := ⟨fun x h k => by
  rcases h.2 with h | h
  · exact Bool.noConfusion (h.2.symm.trans k.2)
  · exact Bool.noConfusion (h.symm.trans k.1)⟩
/-- An RLC SDU to discard, reported lost after all that was sent was acknowledged. -/
def nackOutsideIgnored_with_nackOfDiscardedIgnored : Agree nackOutsideIgnored nackOfDiscardedIgnored :=
  ⟨{ sn := 3, nextAck := 4, highest := some 6, stopConfigured := true, discardAsked := true, considered := false }, by decide⟩

/-! ## Only the RLC SDU considered says that the retransmissions have run out -/

/-- An AM entity indicates to upper layers that max retransmission has been reached. `threshold`: maxRetxThreshold. `counts`: the RETX_COUNT of each RLC SDU that the entity considers for retransmission because of the same event, once it is up to date.
From: 38.322 5.3.2
Differs: FiveG.NrRlc.MaxRetxIndicated, which has the highest count of all the SDUs of the entity, considered or not -/
structure MaxRetxOccasion where
  threshold : Nat
  counts : List Nat
deriving DecidableEq

/-- No situation when the SDUs are not known, nor when t-PollRetransmit expires and the course does not say which SDU is considered.
An SDU is also considered when the course says so after another event, or when it is submitted again although nothing had it pending, which changes its count. -/
def Beat.maxRetxOccasion (b : Beat) : Option MaxRetxOccasion :=
  let c := b.before.config
  if !b.notes.contains .indicatesMaxRetransmission || c.kind != .am || b.before.blind || b.newLife then none else
  if b.act == .expires .pollRetransmit && !b.notes.any (fun | .considers .. => true | _ => false) then none else
  let count (e : Entity) (id : Nat) : Option Nat := (e.tx.sdus.find id).bind (·.count)
  let said := b.notes.filterMap fun | .considers i .. => count b.after i | _ => none
  let again := (b.carried.toList.filter fun p => count b.before p.id != count b.after p.id).filterMap fun p => count b.after p.id
  some ⟨c.maxRetxThreshold, (b.consideredSdus false).map (·.after_) ++ said ++ again⟩

/-- It indicates it only if it considers an RLC SDU for retransmission and the RETX_COUNT of this very SDU is then maxRetxThreshold: neither below it, nor above it, nor because of another SDU that reached it before. -/
abbrev indicatesMaxRetxOfConsidered : Rule MaxRetxOccasion where
  sources := [⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.threshold ∈ x.counts
  respected := ⟨4, [1, 4]⟩
  broken := ⟨4, [5]⟩
  respected_ok := by decide
  broken_ok := by decide
def indicatesMaxRetxOfConsidered.watch : Watch indicatesMaxRetxOfConsidered where read := look (one Beat.maxRetxOccasion)

/-! ## The limits of a STATUS PDU -/

/-- A STATUS PDU is not longer than what the transmission opportunity has left for it: it stops reporting before that. -/
abbrev statusFitsRoom : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := x.length ≤ x.room
  respected := { room := 10, length := 9, next := 4, highestStatus := 7, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩], ack := 6, nacks := [{ sn := 4, so := some (2, 3) }] }
  broken := { room := 8, length := 9, next := 4, highestStatus := 7, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩], ack := 6, nacks := [{ sn := 4, so := some (2, 3) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusFitsRoom.watch : Watch statusFitsRoom where read := look (one Beat.constructedStatus)

/-- What a set of the STATUS PDU reports lost of this SDU is all missing, in one sequence of bytes, and the SDU is from RX_Next on and below RX_Highest_Status. -/
def ConstructedStatus.onlyMissing (x : ConstructedStatus) (n : NackSet) (sn : Nat) : Bool :=
  x.missing.any fun p => p.sn == sn && decide (p.first ≤ (n.portion x.modulus sn).1 ∧ (n.portion x.modulus sn).2 ≤ p.last)

/-- The sets of a STATUS PDU report only bytes not received of RLC SDUs with RX_Next <= SN < RX_Highest_Status: no RLC SDU received whole, no byte received of another, none outside of these SNs. It goes for each SN that a NACK range covers. -/
abbrev reportsOnlyMissing : Rule ConstructedStatus where
  sources := [⟨"38.322", "5.3.4"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := x.nacks ≠ []
  demands x := ∀ n ∈ x.nacks, ∀ i ∈ List.range (n.range.getD 1), x.onlyMissing n ((n.sn + i) % x.modulus) = true
  respected := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (2, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  broken := { length := 20, next := 4, highestStatus := 11, buffer := [⟨4, 0, [1, 2], false⟩, ⟨4, 4, [3], true⟩, ⟨5, 0, [7], true⟩, ⟨8, 0, [8], true⟩, ⟨9, 0, [9, 9], false⟩, ⟨12, 0, [1], true⟩], ack := 11, nacks := [{ sn := 4, so := some (1, 3) }, { sn := 6, range := some 2 }, { sn := 9, range := some 2, so := some (2, 65535) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsOnlyMissing.watch : Watch reportsOnlyMissing where read := look (one Beat.constructedStatus)

/-! ## Scenarios -/

/-- An RLC SDU of one octet and one of five are taken, both are sent, the second is to be discarded and is then reported lost with the first: only the first goes again. In a second entity, an SDU is retransmitted as often as it may be. On the other side, a STATUS PDU that reports what it has room for. -/
def edgesScenario : List Event :=
  course 1 "UE DRB1" [.configured { kind := .am, channel := .dtch, stopReTxDiscardedSdu := true }, .sduFromAbove 1 [1], .keepsSdu 1 true, .sduFromAbove 2 [2, 3, 4, 5, 6], .keepsSdu 2 true,
    .opportunity 20, .submits (amdPdu 12 false .whole 0 0 [1]), .submits (amdPdu 12 true .whole 1 0 [2, 3, 4, 5, 6]), .discardAsked 2,
    .receives (statusPdu 12 2 [{ sn := 0, range := some 2 }]), .considers 1 0 1, .considersNot 2, .opportunity 20, .submits (amdPdu 12 true .whole 0 0 [1])]
  ++ course 11 "UE DRB2" [.configured { kind := .am, channel := .dtch, maxRetxThreshold := 1 }, .sduFromAbove 1 [1], .keepsSdu 1 true, .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 [{ sn := 0 }]), .retxCount 1 0,
    .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 [{ sn := 0 }]), .indicatesMaxRetransmission]
  ++ course 31 "gNB DRB1" [.configured { kind := .am, channel := .dtch }, .receives (amdPdu 12 false .firstSegment 0 0 [1, 2]), .receives (amdPdu 12 false .whole 3 0 [6]), .delivers [6],
    .expires .reassembly, .has .rxHighestStatus 4, .triggersReport true, .opportunity 12, .submits (statusPdu 12 4 [{ sn := 0, range := some 3, so := some (2, 65535) }])]

def edges : Subject where
  title := "NR RLC: SDUs of any size, to discard or retransmitted too often, and the limits of a STATUS PDU"
  members := [⟨takesAnySize.watch⟩, ⟨nackOfDiscardedIgnored.watch⟩, ⟨considersNacked.watch⟩, ⟨indicatesMaxRetxOfConsidered.watch⟩, ⟨statusFitsRoom.watch⟩, ⟨reportsOnlyMissing.watch⟩]
  scenario := edgesScenario
  together := Or.inr (by decide +kernel)

example : takesAnySize.watch.judge (course 1 "e" [.configured { kind := .tmTransmitting, channel := .ccch }, .sduFromAbove 1 [1, 2], .keepsSdu 1 false]) = [(2, false)] := by decide +kernel
-- discarded, then reported lost and sent again all the same
example : nackOfDiscardedIgnored.watch.judge (course 1 "e" [.configured { kind := .am, channel := .dtch, stopReTxDiscardedSdu := true }, .sduFromAbove 1 [1], .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .discardAsked 1,
  .receives (statusPdu 12 1 [{ sn := 0 }]), .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1])]) = [(6, false)] := by decide +kernel
/-- The first two octets of an RLC SDU are received, then a STATUS PDU goes out. -/
def partReported (room : Nat) (nacks : List NackSet) : List Event := course 1 "e" [.configured { kind := .am, channel := .dtch }, .receives (amdPdu 12 true .firstSegment 0 0 [1, 2]), .expires .reassembly, .has .rxHighestStatus 1,
  .opportunity room, .submits (statusPdu 12 1 nacks)]
example : statusFitsRoom.watch.judge (partReported 8 [{ sn := 0, so := some (2, 65535) }]) = [(6, false)] := by decide +kernel
-- without SOstart and SOend, the set also names the octets received
example : reportsOnlyMissing.watch.judge (partReported 20 [{ sn := 0 }]) = [(6, false)] := by decide +kernel
example : reportsOnlyMissing.watch.judge (partReported 20 [{ sn := 0, so := some (2, 65535) }]) = [(6, true)] := by decide +kernel
/-- An RLC SDU whose RETX_COUNT goes past maxRetxThreshold is no longer an occasion to say that it was reached. -/
example : indicatesMaxRetxOfConsidered.watch.judge (course 1 "e" [.configured { kind := .am, channel := .dtch, maxRetxThreshold := 1 }, .sduFromAbove 1 [1], .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]),
  .receives (statusPdu 12 1 [{ sn := 0 }]), .retxCount 1 0, .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 [{ sn := 0 }]), .indicatesMaxRetransmission,
  .opportunity 3, .submits (amdPdu 12 true .whole 0 0 [1]), .receives (statusPdu 12 1 [{ sn := 0 }]), .indicatesMaxRetransmission]) = [(9, true), (13, false)] := by decide +kernel

end FiveG.NrRlc
