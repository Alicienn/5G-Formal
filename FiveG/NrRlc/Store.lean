import Std.Data.TreeMap
import Std.Data.TreeSet
import FiveG.NrRlc.Pdu

/-! The RLC SDUs that an entity has to send or has sent. They are kept in the order in which the entity got them, in such a way that a long course of events is read in a time that grows like its length:
an SDU is found and changed in a few steps, and what does not change is shared between one moment and the next. -/
namespace FiveG.NrRlc

/-! ## Things in a row -/

/-- Things at places 0, 1, 2... with the number of them under each fork. With `d` levels, there are `2 ^ d` places.
From: none, a way to keep many things -/
inductive Shelf (α : Type) where
  | empty
  | item (a : α)
  | fork (count : Nat) (low high : Shelf α)

def Shelf.count {α : Type} : Shelf α → Nat
  | .empty => 0
  | .item _ => 1
  | .fork n _ _ => n

/-- The number of levels: enough for a million SDUs. -/
def shelfLevels : Nat := 20

def Shelf.get {α : Type} : Nat → Nat → Shelf α → Option α
  | d + 1, p, .fork _ l h => if p < 2 ^ d then l.get d p else h.get d (p - 2 ^ d)
  | 0, _, .item a => some a
  | _, _, _ => none

/-- Puts something at a place, or takes away what is there. -/
def Shelf.put {α : Type} : Nat → Nat → Option α → Shelf α → Shelf α
  | 0, _, some a, _ => .item a
  | 0, _, none, _ => .empty
  | d + 1, p, x, s =>
    let (l, h) := match s with | .fork _ l h => (l, h) | _ => (.empty, .empty)
    let (l, h) := if p < 2 ^ d then (l.put d p x, h) else (l, h.put d (p - 2 ^ d) x)
    .fork (l.count + h.count) l h

/-- How many things are at this place and after it. -/
def Shelf.from_ {α : Type} : Nat → Nat → Shelf α → Nat
  | d + 1, p, .fork _ l h => if p < 2 ^ d then l.from_ d p + h.count else h.from_ d (p - 2 ^ d)
  | 0, _, .item _ => 1
  | _, _, _ => 0

/-- The place of the `k`-th thing, `k` from 0. -/
def Shelf.nth {α : Type} : Nat → Nat → Shelf α → Option Nat
  | d + 1, k, .fork _ l h => if k < l.count then l.nth d k else (h.nth d (k - l.count)).map (· + 2 ^ d)
  | 0, 0, .item _ => some 0
  | _, _, _ => none

/-- All the things, in their order, before those of a list. -/
def Shelf.toListWith {α : Type} : Shelf α → List α → List α
  | .empty, r => r
  | .item a, r => a :: r
  | .fork _ l h, r => l.toListWith (h.toListWith r)

/-- Places, in increasing order.
From: none, a way to keep many things -/
abbrev Places := Std.TreeSet Nat

def Places.mark (s : Places) (p : Nat) (x : Bool) : Places := if s.contains p == x then s else if x then s.insert p else s.erase p

/-- The first answer that `f` gives, from a place on. At most `n` places are tried. -/
def Places.seek {β : Type} (s : Places) (f : Nat → Option β) : Nat → Nat → Option β
  | 0, _ => none
  | n + 1, p => match s.getGE? p with
    | none => none
    | some q => match f q with | some x => some x | none => s.seek f n (q + 1)

/-! ## An SDU to send -/

/-- Octets of an SDU: from the first, up to but not including the second. -/
def inRanges (l : List (Nat × Nat)) (i : Nat) : Bool := l.any fun (a, b) => decide (a ≤ i ∧ i < b)
def octetsOf (l : List (Nat × Nat)) (size : Nat) : List Nat := (List.range size).filter (inRanges l)
def withoutRange (l : List (Nat × Nat)) (a b : Nat) : List (Nat × Nat) := (l.flatMap fun (x, y) => [(x, min y a), (max x b, y)]).filter fun (x, y) => x < y

/-- An RLC SDU that an entity has to send, or has sent. `number`: its SN, only in AM, once it is fixed: when something of the SDU is submitted. Before, a discard of an SDU before it can still change it (38.322 5.4), and `Outgoing.snAt` gives it.
`sent`: the octets of each different PDU submitted with something of it. `again`: the octets considered for retransmission and not sent again yet.
`count`: RETX_COUNT, `none` before it was ever considered for retransmission. `acked`: positively acknowledged. `discardAsked`: upper layers have indicated to discard it, after something of it was submitted.
`thresholds`: the DSR-ReportingThresholds, from 1, of its DSR data indications.
From: 38.322 5.2.2.1, 38.322 5.2.3.1, 38.322 5.3.2 -/
structure OutgoingSdu where
  id : Nat
  number : Option Nat := none
  sdu : Octets
  critical : Bool := false
  thresholds : List Nat := []
  sent : List (Nat × Nat) := []
  again : List (Nat × Nat) := []
  count : Option Nat := none
  acked : Bool := false
  discardAsked : Bool := false
deriving DecidableEq

/-- Something of it was never submitted. -/
def OutgoingSdu.unsent (o : OutgoingSdu) : Bool := (List.range o.sdu.length).any fun i => !inRanges o.sent i

/-- Considers octets for retransmission, and keeps RETX_COUNT (38.322 5.3.2). -/
def OutgoingSdu.consider (o : OutgoingSdu) (l : List (Nat × Nat)) : OutgoingSdu :=
  if (octetsOf l o.sdu.length).all (inRanges o.again) then o else { o with again := o.again ++ l, count := some (match o.count with | none => 0 | some n => n + 1) }

/-- These octets of it were submitted. -/
def OutgoingSdu.submit (o : OutgoingSdu) (a b : Nat) : OutgoingSdu := if o.sent.contains (a, b) then o else { o with sent := o.sent ++ [(a, b)] }

/-- Its retransmission, and the transmission of what is left of it, are stopped (38.322 5.2.3.1.1). -/
def OutgoingSdu.stopped (o : OutgoingSdu) (c : EntityConfig) : Bool := c.stopReTxDiscardedSdu && o.discardAsked

/-! ## All of them -/

/-- The SDUs of an entity, each at a place, in the order in which it got them. `end_`: the next place. `ids`: the place of each SDU by its number in the course. `sns`: the places by SN, for the SNs that are fixed.
`unsent`, `again`, `awaiting`: the places of the SDUs of which something was never submitted, of those with something to submit again, of those not positively acknowledged. `sentEnd`: after the last place of which something was submitted.
`turned`: TX_Next or TX_Next_Ack was said to have a value that does not follow from the SDUs, so that their SNs may not be in order: then nothing may be left out because of its place. `fixedEnd`: after the last place of which the SN is fixed.
From: 38.322 5.2.2.1, 38.322 5.2.3.1 -/
structure Outgoing where
  shelf : Shelf OutgoingSdu := .empty
  end_ : Nat := 0
  ids : Std.TreeMap Nat Nat := ∅
  sns : Std.TreeMap Nat (List Nat) := ∅
  unsent : Places := ∅
  again : Places := ∅
  awaiting : Places := ∅
  sentEnd : Nat := 0
  turned : Bool := false
  fixedEnd : Nat := 0

namespace Outgoing

def at_ (s : Outgoing) (p : Nat) : Option OutgoingSdu := s.shelf.get shelfLevels p
def isEmpty (s : Outgoing) : Bool := s.shelf.count == 0
def toList (s : Outgoing) : List OutgoingSdu := s.shelf.toListWith []
def place (s : Outgoing) (id : Nat) : Option Nat := s.ids[id]?
def find (s : Outgoing) (id : Nat) : Option OutgoingSdu := (s.place id).bind s.at_

/-- Puts an SDU at a place. -/
def put (s : Outgoing) (p : Nat) (o : OutgoingSdu) : Outgoing :=
  { s with shelf := s.shelf.put shelfLevels p (some o), unsent := s.unsent.mark p o.unsent, again := s.again.mark p (!o.again.isEmpty), awaiting := s.awaiting.mark p (!o.acked), sentEnd := if o.sent.isEmpty then s.sentEnd else max s.sentEnd (p + 1) }

def add (s : Outgoing) (o : OutgoingSdu) : Outgoing := { s with end_ := s.end_ + 1, ids := s.ids.insertIfNew o.id s.end_ }.put s.end_ o

def change (s : Outgoing) (id : Nat) (f : OutgoingSdu → OutgoingSdu) : Outgoing := match s.place id with
  | some p => match s.at_ p with | some o => s.put p (f o) | none => s
  | none => s

def remove (s : Outgoing) (p : Nat) : Outgoing := match s.at_ p with
  | some o => { s with shelf := s.shelf.put shelfLevels p none, ids := s.ids.erase o.id, unsent := s.unsent.erase p, again := s.again.erase p, awaiting := s.awaiting.erase p }
  | none => s

/-- The SN of the SDU at a place, in AM: the one that is fixed, or TX_Next less the number of SDUs from this one on. -/
def snAt (s : Outgoing) (m next p : Nat) : Nat := match (s.at_ p).bind (·.number) with
  | some n => n
  | none => (next + m - s.shelf.from_ shelfLevels p % m) % m

/-- Gives this SN for good to the SDU at a place. -/
def number (s : Outgoing) (p n : Nat) : Outgoing := match s.at_ p with
  | some o => { s.put p { o with number := some n } with sns := s.sns.insert n (((s.sns[n]?).getD []).filter (· != p) ++ [p]), fixedEnd := max s.fixedEnd (p + 1) }
  | none => s

/-- Fixes the SN that the SDU at a place has now. -/
def fix (s : Outgoing) (m next p : Nat) : Outgoing := if (s.at_ p).any (·.number.isNone) then s.number p (s.snAt m next p) else s

/-- Fixes the SNs of all the SDUs, when TX_Next no longer follows from them. -/
def fixAll (s : Outgoing) (m next : Nat) : Outgoing := (s.awaiting.toList.map fun p => (p, s.snAt m next p)).foldl (fun t (p, n) => if (t.at_ p).any (·.number.isNone) then t.number p n else t) s

/-- Takes away an SDU, and leaves the SNs of the others as they are. -/
def without (s : Outgoing) (m next p : Nat) : Outgoing :=
  let before := (s.awaiting.seek (fun q => if p < q then some false else if (s.at_ q).any (·.number.isNone) then some true else none) s.awaiting.size 0).getD false
  (if before then s.fixAll m next else s).remove p

/-- Takes away an SDU after which nothing was submitted, and gives those after it the SNs before theirs. Only the SNs that are fixed have to be changed: `snAt` counts the others. -/
def close (s : Outgoing) (m p : Nat) : Outgoing :=
  ((List.range (s.fixedEnd - (p + 1))).map (· + (p + 1))).foldl (fun t q => match (t.at_ q).bind (·.number) with | some k => t.number q ((k + m - 1) % m) | none => t) (s.remove p)

/-- The places with this SN: more than one only when more SDUs wait than there are SNs. -/
def withSn (s : Outgoing) (m next sn : Nat) : List Nat :=
  let total := s.shelf.count; let k := after m sn next; let k := if k = 0 then m else k
  let free := (List.range (total / m + 1)).filterMap fun i => if k + i * m ≤ total then (s.shelf.nth shelfLevels (total - k - i * m)).filter fun p => (s.at_ p).any (·.number.isNone) else none
  ((s.sns[sn]?).getD []).filter (fun p => (s.at_ p).any (·.number == some sn)) ++ free.reverse

/-- The first place, in order, of those of a set where `p` holds. -/
def firstIn (s : Outgoing) (set : Places) (p : OutgoingSdu → Bool) : Option Nat := set.seek (fun q => if (s.at_ q).any p then some q else none) set.size 0

/-- The first SDU, from a place on, with something never submitted: the front of the transmission buffer, without what is stopped. When there is none from there on, the first of all. -/
def waiting (s : Outgoing) (c : EntityConfig) (start : Nat := 0) : Option Nat :=
  let ask (p : Nat) : Option Nat := s.unsent.seek (fun q => if (s.at_ q).any (!·.stopped c) then some q else none) s.unsent.size p
  ask start <|> ask 0
/-- All the SDUs with something never submitted, without what is stopped. -/
def allWaiting (s : Outgoing) (c : EntityConfig) : List Nat := s.unsent.toList.filter fun q => (s.at_ q).any (!·.stopped c)
/-- All those with something to submit again. -/
def allRepeating (s : Outgoing) (c : EntityConfig) : List Nat := s.again.toList.filter fun q => (s.at_ q).any (!·.stopped c)
/-- The first SDU with something to submit again: the front of the retransmission buffer, without what is stopped. -/
def repeating (s : Outgoing) (c : EntityConfig) : Option Nat := s.firstIn s.again fun o => !o.stopped c

end Outgoing
end FiveG.NrRlc
