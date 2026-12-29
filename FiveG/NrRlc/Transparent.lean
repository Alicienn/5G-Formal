import FiveG.NrRlc.Formats

/-! Transparent mode (38.322 4.2.1.1, 5.2.1): the PDU is the SDU. -/
namespace FiveG.NrRlc

/-- A TMD PDU submitted by a transmitting TM RLC entity, and the RLC SDUs that it had not submitted yet. When the PDU is one of them, `waiting` gives this one only.
From: 38.322 4.2.1.1.2, 38.322 6.2.2.2
Also: TMD PDU -/
structure SubmittedTmd where
  waiting : List Octets
  pdu : Octets
deriving DecidableEq

def Beat.submittedTmd (b : Beat) : Option SubmittedTmd :=
  if b.before.config.kind = .tmTransmitting ∧ b.before.blind = false then b.dataPdu?.map fun p =>
    let t := b.before.tx.sdus
    ⟨if (t.firstIn t.unsent (·.sdu == p)).isSome then [p] else t.unsent.toList.filterMap fun q => (t.at_ q).map (·.sdu), p⟩ else none

/-- `x` is a part of `s`, but not all of it. -/
def properPart (x s : Octets) : Bool := !x.isEmpty && decide (x.length < s.length) && (List.range (s.length - x.length + 1)).any fun i => (s.drop i).take x.length == x

/-- The entity does not segment the RLC SDUs. -/
abbrev tmNotSegmented : Rule SubmittedTmd where
  sources := [⟨"38.322", "4.2.1.1.2"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity"]
  applies x := x.waiting ≠ []
  demands x := x.pdu ∈ x.waiting ∨ ∀ s ∈ x.waiting, properPart x.pdu s = false
  respected := ⟨[[1, 2, 3], [4]], [1, 2, 3]⟩
  broken := ⟨[[1, 2, 3], [4]], [1, 2]⟩
  respected_ok := by decide
  broken_ok := by decide
def tmNotSegmented.watch : Watch tmNotSegmented where read := look (one Beat.submittedTmd)

/-- It puts no RLC header before the RLC SDU. -/
abbrev tmWithoutHeader : Rule SubmittedTmd where
  sources := [⟨"38.322", "4.2.1.1.2"⟩, ⟨"38.322", "6.2.2.2"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity"]
  applies x := x.waiting ≠ []
  demands x := x.pdu ∈ x.waiting ∨ ∀ s ∈ x.waiting, ¬ (s.length < x.pdu.length ∧ x.pdu.drop (x.pdu.length - s.length) = s)
  respected := ⟨[[1, 2, 3], [4]], [1, 2, 3]⟩
  broken := ⟨[[1, 2, 3], [4]], [0, 1, 2, 3]⟩
  respected_ok := by decide
  broken_ok := by decide
def tmWithoutHeader.watch : Watch tmWithoutHeader where read := look (one Beat.submittedTmd)

/-- It submits an RLC SDU without any modification. -/
abbrev tmUnmodified : Rule SubmittedTmd where
  sources := [⟨"38.322", "5.2.1.1.1"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity"]
  applies _ := True
  demands x := x.pdu ∈ x.waiting
  respected := ⟨[[1, 2, 3], [4]], [1, 2, 3]⟩
  broken := ⟨[[1, 2, 3], [4]], [3, 2, 1]⟩
  respected_ok := by decide
  broken_ok := by decide
def tmUnmodified.watch : Watch tmUnmodified where read := look (one Beat.submittedTmd)

/-- Only one RLC SDU is mapped to the Data field of one TMD PDU. -/
abbrev tmOneSdu : Rule SubmittedTmd where
  sources := [⟨"38.322", "6.2.3.2"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity"]
  applies x := x.waiting ≠ []
  demands x := x.pdu ∈ x.waiting ∨ ∀ s ∈ x.waiting, ∀ t ∈ x.waiting, x.pdu.take (s.length + t.length) ≠ s ++ t
  respected := ⟨[[1, 2, 3], [4]], [1, 2, 3]⟩
  broken := ⟨[[1, 2, 3], [4]], [1, 2, 3, 4]⟩
  respected_ok := by decide
  broken_ok := by decide
def tmOneSdu.watch : Watch tmOneSdu where read := look (one Beat.submittedTmd)

/-- A TMD PDU received by a receiving TM RLC entity, and what it then delivers to upper layers.
From: 38.322 4.2.1.1.3, 38.322 5.2.1.2.1 -/
structure ReceivedTmd where
  pdu : Octets
  delivered : List Octets
deriving DecidableEq

def Beat.receivedTmd (b : Beat) : Option ReceivedTmd := match b.act with
  | .receives p => if b.before.config.kind = .tmReceiving ∧ (b.before.hidden = false ∨ b.delivered ≠ []) then some ⟨p, b.delivered⟩ else none
  | _ => none

/-- The entity delivers the TMD PDUs, which are just RLC SDUs, to upper layers. -/
abbrev tmDeliversPdu : Rule ReceivedTmd where
  sources := [⟨"38.322", "4.2.1.1.3"⟩]
  strength := .must
  actors := ["receiving TM RLC entity"]
  applies _ := True
  demands x := x.pdu ∈ x.delivered
  respected := ⟨[1, 2, 3], [[1, 2, 3]]⟩
  broken := ⟨[1, 2, 3], []⟩
  respected_ok := by decide
  broken_ok := by decide
def tmDeliversPdu.watch : Watch tmDeliversPdu where read := look (one Beat.receivedTmd)

/-- It delivers them without any modification: what it delivers for a PDU is this PDU, once. -/
abbrev tmDeliversUnmodified : Rule ReceivedTmd where
  sources := [⟨"38.322", "5.2.1.2.1"⟩]
  strength := .must
  actors := ["receiving TM RLC entity"]
  applies _ := True
  demands x := x.delivered = [x.pdu]
  respected := ⟨[1, 2, 3], [[1, 2, 3]]⟩
  broken := ⟨[1, 2, 3], [[1, 2]]⟩
  respected_ok := by decide
  broken_ok := by decide
def tmDeliversUnmodified.watch : Watch tmDeliversUnmodified where read := look (one Beat.receivedTmd)

end FiveG.NrRlc
