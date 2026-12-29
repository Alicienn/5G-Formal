import Std.Data.TreeMap
import Std.Data.TreeSet
import FiveG.NrRlc.Entity
import FiveG.NrPdcp.Pdu

/-! What a PDCP entity knows, as 38.323 prescribes it, after a course of events. The watches need it to know the situation in which the entity acts, whatever the course leaves unsaid.
No rule demands that an entity agrees with this file: rules state the text by themselves, on the values found here before and after an event.
What the course says about the inside of the entity always replaces what is computed here. -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets bitsAt)

/-- The entry with the smallest number, and the one with the greatest: no COUNT reaches 2^40. -/
def least {α : Type} (m : Std.TreeMap Nat α) : Option (Nat × α) := m.getEntryGE? 0
def greatest {α : Type} (m : Std.TreeMap Nat α) : Option Nat := (m.getEntryLE? (2 ^ 40)).map (·.1)

/-! ## COUNT -/

/-- Window_Size: half of the SNs (38.323 7.2). -/
def windowSize (bits : Nat) : Nat := 2 ^ (bits - 1)
def hfnOf (bits count : Nat) : Nat := count / 2 ^ bits
def snOf (bits count : Nat) : Nat := count % 2 ^ bits

/-- RCVD_COUNT, for a PDU with this SN (38.323 5.2.2.1). It is below 0 when the PDU would be older than the first of all. -/
def rcvdCount (bits deliv sn : Nat) : Int :=
  let base : Int := hfnOf bits deliv * 2 ^ bits + sn
  if (sn : Int) < snOf bits deliv - windowSize bits then base + 2 ^ bits else if sn ≥ snOf bits deliv + windowSize bits then base - 2 ^ bits else base

/-! ## The receiving side -/

/-- A PDCP SDU in the reception buffer. `sdu`: its octets after decompression, `none` when they are not known. `handed`: it was delivered to upper layers already, because outOfOrderDelivery is configured. `failed`: its decompression failed.
From: 38.323 5.2.2.1 -/
structure StoredSdu where
  sdu : Option Octets
  handed : Bool := false
  failed : Bool := false
deriving DecidableEq

/-- What the receiving side holds. `next`, `deliv`, `reord`: RX_NEXT, RX_DELIV, RX_REORD. `running`: t-Reordering runs. `stored`: the SDUs received with COUNT >= RX_DELIV, by COUNT.
`gone`: the COUNTs from RX_DELIV on that are considered as discarded because of an SN gap report. `fresh`: no PDU was received yet, when the variables have to start from the first one. `asNext`, `asDeliv`: the initial values that the course gives for them.
`contexts`: the EHC contexts of the decompressor, by CID.
From: 38.323 5.2.2, 38.323 5.16.2 -/
structure ReceptionMemory where
  next : Nat := 0
  deliv : Nat := 0
  reord : Nat := 0
  running : Bool := false
  stored : Std.TreeMap Nat StoredSdu := ∅
  gone : Std.TreeSet Nat := ∅
  fresh : Bool := false
  asNext : Option Nat := none
  asDeliv : Option Nat := none
  contexts : Std.TreeMap Nat Octets := ∅

/-- The first number from `start` on for which `p` does not hold. At most `fuel` are tried. -/
def firstWithout (p : Nat → Bool) : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if p n then firstWithout p f (n + 1) else n

namespace ReceptionMemory

def known (r : ReceptionMemory) (count : Nat) : Bool := r.stored.contains count || r.gone.contains count
def fuel (r : ReceptionMemory) : Nat := r.stored.size + r.gone.size
/-- The COUNT of the first SDU, from `start` on, neither stored nor considered as discarded. -/
def missingFrom (r : ReceptionMemory) (start : Nat) : Nat := firstWithout r.known r.fuel start

/-- Forgets what is below this COUNT. -/
def forgetBelow (r : ReceptionMemory) (low : Nat) : ReceptionMemory :=
  let rec stored (m : Std.TreeMap Nat StoredSdu compare) : Nat → Std.TreeMap Nat StoredSdu compare
    | 0 => m
    | f + 1 => match least m with | some (k, _) => if k < low then stored (m.erase k) f else m | none => m
  let rec gone (m : Std.TreeSet Nat compare) : Nat → Std.TreeSet Nat compare
    | 0 => m
    | f + 1 => match m.getGE? 0 with | some k => if k < low then gone (m.erase k) f else m | none => m
  { r with stored := stored r.stored r.stored.size, gone := gone r.gone r.gone.size }

/-- All before this COUNT is delivered, or given up. -/
def moveTo (r : ReceptionMemory) (count : Nat) : ReceptionMemory := { r with deliv := count }.forgetBelow count

/-- t-Reordering, once the variables are up to date (38.323 5.2.2.1). -/
def time (r : ReceptionMemory) : ReceptionMemory :=
  let on := r.running && r.deliv < r.reord
  if !on && r.deliv < r.next then { r with running := true, reord := r.next } else { r with running := on }

/-- An SDU is stored (38.323 5.2.2.1). -/
def store (r : ReceptionMemory) (count : Nat) (s : StoredSdu) : ReceptionMemory :=
  let r := { r with stored := r.stored.insert count s, next := max r.next (count + 1) }
  (if count = r.deliv then r.moveTo (r.missingFrom count) else r).time

/-- t-Reordering expires (38.323 5.2.2.2). -/
def expire (r : ReceptionMemory) : ReceptionMemory := let r := r.moveTo (r.missingFrom r.reord); if r.deliv < r.next then { r with running := true, reord := r.next } else { r with running := false }

/-- An SN gap report is received (38.323 5.16.2). `counts` is in ascending order. -/
def giveUp (r : ReceptionMemory) (counts : List Nat) : ReceptionMemory := match counts.getLast? with
  | none => r
  | some last =>
    let r := { r with gone := counts.foldl (fun g n => if n < r.deliv then g else g.insert n) r.gone }
    if last < r.deliv then r else
    let r := { r with next := max r.next (last + 1) }
    (if counts.contains r.deliv then r.moveTo (r.missingFrom r.deliv) else r).time

/-- t-Reordering is stopped and all the stored SDUs are delivered. That they were received is not forgotten. -/
def handAll (r : ReceptionMemory) : ReceptionMemory := if r.running then { r with running := false, stored := r.stored.map fun _ s => { s with handed := true } } else r

/-- With the first PDU, the variables that start from it get their values (38.323 7.1). The HFN is free: it is taken as 1, unless the course gives the values. -/
def start (r : ReceptionMemory) (c : PdcpConfig) (sn : Nat) : ReceptionMemory :=
  if !r.fresh then r else
  let m := 2 ^ c.receiveBits; let next := r.asNext.getD (m + sn + 1)
  { r with fresh := false, next := next, deliv := r.asDeliv.getD (c.initialDeliv.getD (next - 1 - m / 4)) }

/-- The stored SDUs from a COUNT on, as far as they follow each other with those considered as discarded. -/
def runFrom (r : ReceptionMemory) (start : Nat) : List (Nat × StoredSdu) := (List.range (r.missingFrom start - start)).filterMap fun i => (r.stored[start + i]?).map (start + i, ·)

end ReceptionMemory

/-! ## The transmitting side -/

/-- Why an entity no longer has an SDU: its delivery was confirmed by a status report, or by lower layers; its discard timer, or the one of its PDU Set, expired; upper layers asked; the entity was re-established, suspended or released.
From: 38.323 5.3, 38.323 5.1 -/
inductive DropReason where
  | reported
  | confirmed
  | expired
  | asked
  | reset
deriving DecidableEq

/-- An SDU given by upper layers. `count`: the COUNT associated with it, once it is known. `pdu`: its PDU as it was last submitted. `links`: the links through which it was submitted. `confirmedBy`: those that confirmed its delivery.
`remaining`: the remaining time till its discard timer expires. `dropped`: why the entity no longer has it. `renewed`: it had a COUNT, and is considered as received again because of a re-establishment.
From: 38.323 5.2.1, 38.323 5.3 -/
structure GivenSdu where
  id : Nat
  sdu : Octets
  facts : SduFacts := {}
  count : Option Nat := none
  pdu : Option Octets := none
  links : List Nat := []
  confirmedBy : List Nat := []
  remaining : Option Nat := none
  dropped : Option DropReason := none
  renewed : Bool := false
deriving DecidableEq

/-- What makes an entity submit again what it submitted before.
From: 38.323 5.1.2, 38.323 5.5, 38.323 5.13 -/
inductive ResubmissionCause where
  | reestablishment
  | recovery
  | switching
deriving DecidableEq

/-- The compression buffer of UDC, as the octets that went through it: `total` of them, in pieces that begin at the places given. The buffer is the last `size` octets.
From: 38.323 5.14.2 -/
structure UdcStream where
  size : Nat
  total : Nat
  pieces : Std.TreeMap Nat Octets

def UdcStream.of (content : Octets) : UdcStream := ⟨content.length, content.length, Std.TreeMap.empty.insert 0 content⟩
def UdcStream.push (u : UdcStream) (o : Octets) : UdcStream := if o.isEmpty then u else { u with total := u.total + o.length, pieces := u.pieces.insert u.total o }
/-- `n` octets from a place on. -/
def UdcStream.read (u : UdcStream) : Nat → Nat → Octets
  | 0, _ => []
  | n + 1, p => match u.pieces.getEntryLE? p with
    | some (k, o) => match o[p - k]? with | some x => x :: u.read n (p + 1) | none => []
    | none => []
/-- The first four octets of the buffer, then its last four: what the checksum is made of. -/
def UdcStream.ends (u : UdcStream) : Octets := u.read 4 (u.total - u.size) ++ u.read 4 (u.total - 4)

/-- The buffer just after UDC is configured: zeros, with the end of the dictionary in its tail (38.323 5.14.2 and 5.14.6). -/
def UdcSetup.filled (u : UdcSetup) : Octets := let d := u.dictionary.getD []; let d := d.drop (d.length - u.bufferSize); List.replicate (u.bufferSize - d.length) 0 ++ d

/-- What the transmitting side holds. `next`: TX_NEXT, as far as COUNTs are known to be associated.
`waiting`: the SDUs for which the COUNT is not known yet, in the order in which they came, by a number `arrivals` that increases; those discarded meanwhile stay, because they may have taken a COUNT. `held`: the others, by COUNT. `lost`: those that the entity no longer has, by COUNT.
`places`: where each SDU is, by its id: `true` and its arrival, or `false` and its COUNT. `sets`: the PDU Sets discarded. `reasons`: why SDUs were dropped until now.
`due`: the COUNTs still to be submitted again, in ascending order; `why`: because of what. `renewed`: something had to be submitted again since the last `settled`. `last`: the last PDU submitted since the last cause, its SDU and the links through which it went.
`contexts`: the EHC contexts of the compressor, by CID, and whether feedback was received for them. `udc`: the UDC buffer; `udcReset`: the UDC buffer reset procedure was done and nothing was compressed since. `udcRenewed`: a re-establishment reset it, and nothing was compressed since.
From: 38.323 5.2.1, 38.323 5.3 -/
structure TransmissionMemory where
  next : Nat := 0
  arrivals : Nat := 0
  waiting : Std.TreeMap Nat GivenSdu := ∅
  held : Std.TreeMap Nat GivenSdu := ∅
  lost : Std.TreeMap Nat GivenSdu := ∅
  places : Std.TreeMap Nat (Bool × Nat) := ∅
  sets : Std.TreeSet Nat := ∅
  reasons : List DropReason := []
  due : List Nat := []
  why : ResubmissionCause := .reestablishment
  renewed : Bool := false
  last : Option (Octets × Nat × List Nat) := none
  contexts : Std.TreeMap Nat (Octets × Bool) := ∅
  udc : Option UdcStream := none
  udcReset : Bool := false
  udcRenewed : Bool := false

namespace TransmissionMemory

def find (t : TransmissionMemory) (id : Nat) : Option GivenSdu := match t.places[id]? with
  | some (true, a) => t.waiting[a]?
  | some (false, n) => t.held[n]? <|> t.lost[n]?
  | none => none

/-- The SDU, if the entity still has it. -/
def has (t : TransmissionMemory) (id : Nat) : Option GivenSdu := (t.find id).filter (·.dropped.isNone)

def change (t : TransmissionMemory) (id : Nat) (f : GivenSdu → GivenSdu) : TransmissionMemory := match t.places[id]? with
  | some (true, a) => match t.waiting[a]? with | some g => { t with waiting := t.waiting.insert a (f g) } | none => t
  | some (false, n) => match t.held[n]? with | some g => { t with held := t.held.insert n (f g) } | none => t
  | none => t

/-- The entity no longer has this SDU. -/
def drop (t : TransmissionMemory) (id : Nat) (why : DropReason) : TransmissionMemory :=
  let t := if t.reasons.contains why then t else { t with reasons := why :: t.reasons }
  match t.places[id]? with
  | some (true, _) => t.change id fun g => { g with dropped := g.dropped <|> some why }
  | some (false, n) => match t.held[n]? with
    | some g => { t with held := t.held.erase n, lost := t.lost.insert n { g with dropped := some why }, due := if t.due.contains n then t.due.erase n else t.due }
    | none => t
  | none => t

/-- The SDUs that the entity still has: first those with a COUNT, then the others. -/
def having (t : TransmissionMemory) : List GivenSdu := t.held.values ++ t.waiting.values.filter (·.dropped.isNone)

def dropAll (t : TransmissionMemory) (why : DropReason) : TransmissionMemory := t.having.foldl (fun t g => t.drop g.id why) t

def add (t : TransmissionMemory) (g : GivenSdu) : TransmissionMemory := { t with arrivals := t.arrivals + 1, waiting := t.waiting.insert t.arrivals g, places := t.places.insert g.id (true, t.arrivals) }

/-- The first waiting SDUs, up to the arrival `stop`, with their arrivals. -/
def ahead (t : TransmissionMemory) (stop : Nat) : List (Nat × GivenSdu) :=
  let rec go : Nat → Nat → List (Nat × GivenSdu)
    | 0, _ => []
    | f + 1, a => match t.waiting.getEntryGE? a with | some (k, g) => if k < stop then (k, g) :: go f (k + 1) else [] | none => []
  go t.waiting.size 0

/-- The `n` first waiting SDUs, with their arrivals. -/
def firstWaiting (t : TransmissionMemory) (n : Nat) : List (Nat × GivenSdu) :=
  let rec go : Nat → Nat → List (Nat × GivenSdu)
    | 0, _ => []
    | f + 1, a => match t.waiting.getEntryGE? a with | some (k, g) => (k, g) :: go f (k + 1) | none => []
  go n 0

/-- Associates the first waiting SDUs, up to and including the arrival `a`, the last of them with `count`. Those before it have the COUNTs before; one discarded before took one only if there is one for it. -/
def associate (t : TransmissionMemory) (a count : Nat) : TransmissionMemory :=
  let before := t.ahead a; let all := count - t.next == before.length
  let settle (t : TransmissionMemory) (k : Nat) (g : GivenSdu) (n : Nat) : TransmissionMemory :=
    let g := { g with count := some n }; let t := { t with waiting := t.waiting.erase k, places := t.places.insert g.id (false, n) }
    if g.dropped.isSome then { t with lost := t.lost.insert n g } else { t with held := t.held.insert n g }
  let (t, _) := before.foldl (fun (t, n) (k, g) => if g.dropped.isSome && !all then ({ t with waiting := t.waiting.erase k }, n) else (settle t k g n, n + 1)) (t, t.next)
  let t := match t.waiting[a]? with | some g => settle t a g count | none => t
  { t with next := count + 1 }

/-- TX_NEXT is said to have this value: as many waiting SDUs have been associated with a COUNT. -/
def setNext (t : TransmissionMemory) (n : Nat) : TransmissionMemory :=
  if n = t.next then t else
  let here := (t.ahead t.arrivals).filter (·.2.dropped.isNone); let all := t.ahead t.arrivals
  let pick := if n - t.next ≤ here.length then here[n - t.next - 1]? else all[n - t.next - 1]?
  match (if t.next < n then pick else none) with
  | some (a, _) => { t.associate a (n - 1) with next := n }
  | none => { t with next := n }

/-- The COUNTs from the first SDU whose delivery was not confirmed: by a link for which `p` holds. -/
def fromUnconfirmed (t : TransmissionMemory) (p : Nat → Bool) : List Nat := (t.held.toList.dropWhile fun (_, g) => g.confirmedBy.any p).map (·.1)

/-- SDUs that already have a COUNT are taken as just received from upper layers (38.323 5.1.2): they wait again, before the others. -/
def renew (t : TransmissionMemory) (p : GivenSdu → Bool) : TransmissionMemory :=
  let again := t.held.values.filter p
  let rest := t.waiting.values.filter (·.dropped.isNone)
  (again ++ rest).foldl (fun t g => t.add { g with count := none, pdu := none, links := [], confirmedBy := [], renewed := g.renewed || g.count.isSome })
    { t with waiting := ∅, held := t.held.filter fun _ g => !p g, due := [] }

/-- The remaining time makes the SDU delay-critical: its own or, with pdu-SetDiscard, the one of an SDU of its PDU Set (38.323 3.1). `none`: no time is known. -/
def shortest (t : TransmissionMemory) (c : PdcpConfig) (g : GivenSdu) : Option Nat :=
  if !c.pduSetDiscard || g.facts.pduSet.isNone then g.remaining else
  (t.having.filter fun x => x.facts.pduSet == g.facts.pduSet).foldl (fun r x => match r, x.remaining with | some a, some b => some (min a b) | a, b => a <|> b) none

end TransmissionMemory

/-! ## The entity -/

/-- A PDCP entity. `hidden`: nobody sees what passes between it and the upper layers. `given`: the course gives SDUs from upper layers. `suspended`: it was suspended and not re-established since.
`duplicating`, `active`: PDCP duplication is activated for the RB, and for these links besides the primary one. `switched`: uplink data switching was requested. `lowImportance`: PSI based SDU discard is activated.
`ciphering`, `integrity`: the security functions are active. `rekeyed`: it was re-established, maybe with new keys. `statusDue`: a status report was triggered and is not submitted yet; `overtaken`: another PDU was submitted since; `moved`: a PDU was received since. `gapSaid`: the course says that an SN gap report is triggered, and none was submitted since.
`feedback`: the feedback generated and not submitted yet, with the cell of its protocol. `established`: the CIDs of the EHC full header packets received since the last EHC feedback for them.
`gaps`: the COUNTs of the SDUs discarded for which an SN gap report is triggered and not submitted, one list for each trigger. `session`: the KNRP-sess ID, when the course gives it.
From: 38.323 4.2.2 -/
structure PdcpEntity where
  config : PdcpConfig := { bearer := .drb }
  exists_ : Bool := false
  receiving : Bool := false
  hidden : Bool := false
  given : Bool := false
  suspended : Bool := false
  tx : TransmissionMemory := {}
  rx : ReceptionMemory := {}
  duplicating : Bool := false
  active : List Nat := []
  switched : Bool := false
  lowImportance : Bool := false
  ciphering : Bool := false
  integrity : Bool := false
  rekeyed : Bool := false
  statusDue : Bool := false
  overtaken : Bool := false
  moved : Bool := false
  gapSaid : Bool := false
  feedback : List (ControlKind × Bool × Octets) := []
  established : List Nat := []
  gaps : List (List Nat) := []
  session : Option Nat := none

/-- The links for which duplication can be active, besides the primary one. -/
def PdcpConfig.others (c : PdcpConfig) : List Nat := c.sendingLinks.filter (· != c.primary)

/-- RRC gives the state of PDCP duplication anew: the links, pdcp-Duplication or duplicationState are not as before. The state is then the one of these fields "at the time of receiving this IE" (38.331 6.3.2, PDCP-Config). -/
def PdcpConfig.newDuplication (old new : PdcpConfig) : Bool := new.links != old.links || new.primary != old.primary || new.duplication != old.duplication || new.duplicationState != old.duplicationState

/-- PDCP duplication as the configuration sets it: always for an SRB, or as pdcp-Duplication and duplicationState say for a DRB. -/
def PdcpEntity.withDuplication (e : PdcpEntity) (c : PdcpConfig) : PdcpEntity :=
  if c.sidelinkDuplication then { e with duplicating := true, active := c.others } else if !c.duplication then { e with duplicating := false, active := [] } else
  if c.bearer.isSrb then { e with duplicating := true, active := c.others } else { e with duplicating := !c.duplicationState.isEmpty, active := c.duplicationState }

/-- The initial values of the state variables (38.323 7.1). -/
def ReceptionMemory.initial (c : PdcpConfig) : ReceptionMemory := match c.continuation with
  | some k => if c.bearer.isSrb then { next := k.rxNext, deliv := k.rxDeliv, reord := k.rxReord } else {}
  | none => { fresh := c.startsFromFirst, deliv := if c.bearer = .mrb then c.initialDeliv.getD 0 else 0 }
def initialNext (c : PdcpConfig) : Nat := match c.continuation with | some k => if c.bearer.isSrb then k.txNext else 0 | none => 0

/-- An entity just established. -/
def PdcpEntity.new (e : PdcpEntity) (c : PdcpConfig) : PdcpEntity :=
  { ({ config := c, exists_ := true, receiving := !c.establishedByPdu, hidden := e.hidden, given := e.given } : PdcpEntity).withDuplication c with
    ciphering := c.security.ciphering.isSome, integrity := c.security.integrity.isSome, rx := .initial c, tx := { next := initialNext c, udc := c.udc.map fun u => .of u.filled } }

/-- Whether this side of UDC is the one that compresses: only a UE does. -/
def PdcpConfig.compressesUdc (c : PdcpConfig) : Bool := c.atUe && c.udc.isSome

/-- 38.323 5.1.2. -/
def PdcpEntity.reestablish (e : PdcpEntity) (c : PdcpConfig) : PdcpEntity :=
  let t := { e.tx with last := none, contexts := if c.continueEhcSend then e.tx.contexts else ∅ }
  let t := if c.amDrb && c.compressesUdc && !c.continueUdc then { t with udc := c.udc.map fun u => .of u.filled, udcRenewed := true } else t
  let t := if c.bearer.isSrb then { t.dropAll .reset with next := initialNext c, due := [] } else
    if c.umDrb then { t.renew (·.links.isEmpty) with next := 0 } else
    if c.amDrb && !e.suspended then { t with due := t.fromUnconfirmed (fun _ => true), why := .reestablishment, renewed := true } else t
  let r := { e.rx with contexts := if c.continueEhcReceive then e.rx.contexts else ∅ }
  let r := if c.bearer.isSrb || c.umDrb then .initial c else
    if c.bearer = .mrb then
      let r := if c.am then r else r.handAll
      if c.initialDeliv.isSome then { ReceptionMemory.initial c with stored := r.stored, gone := r.gone, running := r.running, reord := r.reord } else r
    else r
  let due := (c.amDrb && (c.statusReport || c.bearer.isSidelink)) || (c.amMrb && c.statusReport)
  let e := if e.config.newDuplication c then e.withDuplication c else e
  { e with
    config := c, tx := t, rx := r, rekeyed := true, suspended := false, statusDue := e.statusDue || due, overtaken := false, moved := false, established := [], ciphering := e.ciphering || (e.config.security.ciphering.isNone && c.security.ciphering.isSome),
    integrity := e.integrity || (e.config.security.integrity.isNone && c.security.integrity.isSome) }

/-- 38.323 5.1.4. The SDUs of an AM DRB from the first whose delivery is not confirmed, and the SDUs of a UM DRB not submitted yet, are kept for the re-establishment. -/
def PdcpEntity.suspend (e : PdcpEntity) : PdcpEntity :=
  let c := e.config; let keep := e.tx.fromUnconfirmed (fun _ => true)
  let t := if c.am then e.tx.renew fun g => g.count.any fun n => keep.head?.any fun k => decide (k ≤ n) else e.tx.renew (·.links.isEmpty)
  { e with suspended := true, tx := { t with next := initialNext c, last := none }, rx := if e.rx.running then if c.bearer = .mrb then e.rx.handAll else { ReceptionMemory.initial c with contexts := e.rx.contexts } else
    if c.bearer = .mrb then e.rx else { ReceptionMemory.initial c with contexts := e.rx.contexts } }

/-! ### Receiving -/

/-- The integrity verification of the PDU received fails: the course says so, or gives an X-MAC that is not the MAC-I. -/
def verificationFails (notes : List PdcpAct) (pdu : Octets) : Bool := notes.any fun | .verified b => !b | .computesXMac x => !notes.contains (.verified true) && x != macField pdu | _ => false

/-- What the Data field becomes once decompressed: what the course says; or the same octets, without header compression; or, with EHC alone or for a non-IP packet, which bypasses ROHC (38.323 5.12.7), what its packets and contexts give. `none`: not known. -/
def PdcpEntity.decompressed (e : PdcpEntity) (link : Nat) (data : Octets) (notes : List PdcpAct) : Option Octets :=
  let c := e.config
  match notes.findSome? fun | .decompressesTo o => some o | _ => none with
  | some o => some o
  | none =>
    if ((if (c.links[link]?).any (·.target) then c.targetRohcReceive else c.rohcReceive).isSome && !(c.ehcReceive && notes.contains .carriesNoIp)) || (!c.atUe && c.udc.isSome) then none else if !c.ehcReceive then some data else
    let n := sdapLength c false data
    if isSdapControl c false data then some data else match readEhc c.ehcCidBits (data.drop n) with
      | some p => if p.first = 0 ∨ p.cid = 0 then some (data.take n ++ p.rest) else (e.rx.contexts[p.cid]?).map fun h => data.take n ++ h ++ p.rest
      | none => none

/-- The EHC packet of a Data PDU received, if it has one. -/
def PdcpEntity.ehcReceived (e : PdcpEntity) (link : Nat) (pdu : Octets) : Option EhcPacket :=
  let c := e.config; let data := dataField (readHeader c c.receiveBits pdu) (c.macLength (c.securityOf link)) pdu
  if !c.ehcReceive || isControl c pdu || isSdapControl c false data then none else readEhc c.ehcCidBits (data.drop (sdapLength c false data))

/-- The entity receives a PDU: it exists, or this PDU makes it exist. -/
def PdcpEntity.canReceive (e : PdcpEntity) : Bool := e.exists_ && (e.receiving || e.config.establishedByPdu)

/-- What happens to a Data PDU received: the COUNT found for it, and whether 38.323 5.2.2.1 has it discarded. `before`: the receiving side, with the initial values of its variables if this is the first PDU.
From: 38.323 5.2.2.1 -/
structure DataReception where
  before : ReceptionMemory
  sn : Nat
  count : Int
  fails : Bool
  old : Bool
  sdu : StoredSdu

/-- `none`: this is no Data PDU that the entity can process. -/
def PdcpEntity.reception (e : PdcpEntity) (link : Nat) (pdu : Octets) (notes : List PdcpAct) : Option DataReception :=
  let c := e.config
  if !e.canReceive || invalidPdu c link pdu || isControl c pdu || notes.contains .sessionUnknown then none else
  let h := readHeader c c.receiveBits pdu
  let given (v : CountVariable) : Option Nat := notes.findSome? fun | .initially w n => if w = v then some n else none | _ => none
  let r := ({ e.rx with asNext := given .rxNext <|> e.rx.asNext, asDeliv := given .rxDeliv <|> e.rx.asDeliv } : ReceptionMemory).start c h.sn
  let count := match notes.findSome? fun | .determines n => some n | _ => none with | some n => (n : Int) | none => rcvdCount c.receiveBits r.deliv h.sn
  let data := dataField h (c.macLength (c.securityOf link)) pdu
  some ⟨r, h.sn, count, verificationFails notes pdu, count < r.deliv || r.stored.contains count.toNat, ⟨e.decompressed link data notes, c.outOfOrder, notes.contains .decompressionFails⟩⟩

/-- The SDU is discarded, or not: what the course says, or what is prescribed. -/
def DataReception.dropped (d : DataReception) (notes : List PdcpAct) : Bool := if notes.contains .discards then true else if notes.contains .stores && !d.old then false else d.fails || d.old

/-- A status report was received: these SDUs are successfully delivered, and discarded (38.323 5.4.2). -/
def TransmissionMemory.report (t : TransmissionMemory) (fmc : Nat) (counts : List Nat) : TransmissionMemory :=
  let rec below (t : TransmissionMemory) : Nat → TransmissionMemory
    | 0 => t
    | f + 1 => match least t.held with | some (n, g) => if n < fmc then below (t.drop g.id .reported) f else t | none => t
  counts.foldl (fun t n => match t.held[n]? with | some g => t.drop g.id .reported | none => t) (below t t.held.size)

def PdcpEntity.receive (e : PdcpEntity) (link : Nat) (pdu : Octets) (notes : List PdcpAct) : PdcpEntity :=
  let c := e.config
  if !e.canReceive || invalidPdu c link pdu || notes.contains .sessionUnknown then e else
  if isControl c pdu then match controlKind pdu with
    | some .status => if c.amDrb then { e with tx := e.tx.report (firstCount pdu) (countsSet (firstCount pdu) (bitmapField pdu)) } else e
    | some .gapReport => { e with rx := e.rx.giveUp (firstCount pdu :: countsSet (firstCount pdu) (bitmapField pdu)) }
    | some .udcFeedback => if bitsAt pdu 4 1 = 1 then { e with tx := { e.tx with udc := c.udc.map fun u => .of (List.replicate u.bufferSize 0), udcReset := true } } else e
    | some .ehcFeedback => match readEhc c.ehcCidBits (pdu.drop 1) with
      | some p => { e with tx := { e.tx with contexts := match e.tx.contexts[p.cid]? with | some (h, _) => e.tx.contexts.insert p.cid (h, true) | none => e.tx.contexts } }
      | none => e
    | _ => e
  else match e.reception link pdu notes with
    | none => e
    | some d =>
      let r := if d.dropped notes || d.count < 0 then d.before else d.before.store d.count.toNat d.sdu
      let e := { e with receiving := true, rx := r }
      match e.ehcReceived link pdu with
      | some p => if d.dropped notes || p.first = 1 || p.cid = 0 then e else { e with rx := { r with contexts := r.contexts.insert p.cid (p.rest.take (ethernetHeaderLength p.rest)) }, established := if e.established.contains p.cid then e.established else p.cid :: e.established }
      | none => e

/-! ### Sending -/

/-- How a submitted Data PDU came to be: the first one for its SDU; another copy of the PDU just submitted; one submitted again; one for an SDU that the entity should no longer have.
From: 38.323 5.2.1, 38.323 5.1.2 -/
inductive PduOrigin where
  | new
  | copy
  | again
  | dropped
deriving DecidableEq

/-- What a submitted PDU is, found once for each. `control`: a Control PDU. `sdu`: the SDU that it carries, as the entity knew it before; `none` when nothing fits. `arrival`: for a new one, its place among the SDUs that wait.
From: 38.323 6.1 -/
structure SentAs where
  control : Bool := false
  sdu : Option GivenSdu := none
  origin : PduOrigin := .new
  arrival : Nat := 0
deriving DecidableEq

/-- The ROHC channel used through this link. -/
def PdcpConfig.rohcOf (c : PdcpConfig) (link : Nat) : Option RohcChannel := if c.daps && (c.links[link]?).any (·.target) then c.targetRohcSend else c.rohcSend
/-- The Data field of what it sends through this link may differ from the SDU. -/
def PdcpConfig.transforms (c : PdcpConfig) (link : Nat) : Bool := (c.rohcOf link).isSome || c.ehcSend || c.compressesUdc

/-- The SDU can be the one of this Data field. With a compression, only its SDAP header can be compared. -/
def fits (c : PdcpConfig) (link : Nat) (data : Octets) (g : GivenSdu) : Bool :=
  if c.transforms link && !g.facts.sdapControl then (if c.sdapSend then data.take 1 == g.sdu.take 1 else true) else data == g.sdu

/-- An SDU that a Data PDU carries, and how. `arrival`: its place among those that wait. -/
def GivenSdu.sentAs (g : GivenSdu) (arrival : Nat := 0) : SentAs :=
  { sdu := some g, arrival := arrival, origin := if g.dropped.isSome then .dropped else if g.count.isNone || g.links.isEmpty then .new else .again }
def TransmissionMemory.sentAs (t : TransmissionMemory) (id : Nat) : Option SentAs := (t.find id).map fun g => match t.places[id]? with | some (true, a) => g.sentAs a | _ => g.sentAs

/-- What a submitted Data PDU is, when it is not a copy. The SDU is the one that the course says, or else one that has the SN of the PDU and fits, or else one that fits. -/
def PdcpEntity.guess (e : PdcpEntity) (link : Nat) (pdu : Octets) (notes : List PdcpAct) : SentAs :=
  let c := e.config; let t := e.tx
  let h := readHeader c c.sendBits pdu; let m := 2 ^ c.sendBits
  let fit := fits c link (dataField h (c.macLength (c.securityOf link)) pdu)
  match notes.findSome? fun | .carries id => some id | _ => none with
  | some id => (t.sentAs id).getD {}
  | none =>
    -- the highest COUNT associated that has this SN
    let withSn (d : Std.TreeMap Nat GivenSdu) : Option GivenSdu := if t.next = 0 then none else
      let top := t.next - 1; let back := (top % m + m - h.sn) % m
      if top < back then none else (d[top - back]?).filter fit
    let atSn : Option SentAs := let k := (h.sn + m - t.next % m) % m; if t.waiting.size ≤ k then none else
      ((t.firstWaiting (k + 1))[k]?).bind fun (a, g) => if fit g && g.dropped.isNone then some (g.sentAs a) else none
    let due : Option GivenSdu := t.due.findSome? fun n => if n % m = h.sn then (t.held[n]?).filter fit else none
    let dueAny (_ : Unit) : Option GivenSdu := t.due.findSome? fun n => (t.held[n]?).filter fit
    let first (p : GivenSdu → Bool) : Option SentAs := (t.ahead t.arrivals).findSome? fun (a, g) => if p g && fit g then some (g.sentAs a) else none
    match due <|> withSn t.held with
    | some g => g.sentAs
    | none => match atSn with
      | some x => x
      | none => (((if c.transforms link then none else withSn t.lost) <|> dueAny ()).map (·.sentAs) <|> first (·.dropped.isNone) <|> first fun _ => true).getD {}

/-- What a submitted PDU is. -/
def PdcpEntity.sentAs (e : PdcpEntity) (link : Nat) (pdu : Octets) (notes : List PdcpAct) : SentAs :=
  if isControl e.config pdu then { control := true } else match e.tx.last with
  | some (p, id, links) => if p == pdu && !links.contains link then { (e.tx.sentAs id).getD {} with origin := .copy } else e.guess link pdu notes
  | none => e.guess link pdu notes

/-- The EHC packet of a Data PDU sent, if it has one. -/
def PdcpEntity.ehcSent (e : PdcpEntity) (link : Nat) (pdu : Octets) : Option EhcPacket :=
  let c := e.config; let data := dataField (readHeader c c.sendBits pdu) (c.macLength (c.securityOf link)) pdu
  if !c.ehcSend || isControl c pdu || isSdapControl c true data then none else readEhc c.ehcCidBits (data.drop (sdapLength c true data))
/-- The UDC packet of a Data PDU sent, if it has one. -/
def PdcpEntity.udcSent (e : PdcpEntity) (link : Nat) (pdu : Octets) : Option UdcPacket :=
  let c := e.config; let data := dataField (readHeader c c.sendBits pdu) (c.macLength (c.securityOf link)) pdu
  if !c.compressesUdc || isControl c pdu || isSdapControl c true data then none else readUdc (data.drop (sdapLength c true data))

/-- The UDC packet that an SDU got when it was last submitted, if this one is submitted again as it was: for a data recovery, or because drb-ContinueUDC is configured and the SDU was compressed before (38.323 5.1.2). -/
def PdcpEntity.udcKept (e : PdcpEntity) (link : Nat) (as_ : SentAs) : Option UdcPacket :=
  if as_.origin != .again then none else (as_.sdu.bind (·.pdu)).bind fun p => (e.udcSent link p).filter fun k => e.tx.why = .recovery || (e.config.continueUdc && k.fu = 1)

def PdcpEntity.submit (e : PdcpEntity) (link : Nat) (pdu : Octets) (as_ : SentAs) : PdcpEntity :=
  let c := e.config; let t := e.tx
  if as_.control then match controlKind pdu with
    | some .status => { e with statusDue := false, overtaken := false }
    | some .gapReport => { e with gaps := [], gapSaid := false }
    | some .ehcFeedback => { e with feedback := e.feedback.eraseP fun f => f.1 == .ehcFeedback && f.2.2 == pdu.drop 1, established := match readEhc c.ehcCidBits (pdu.drop 1) with | some p => e.established.erase p.cid | none => e.established }
    | some k => { e with feedback := e.feedback.eraseP fun f => f.1 == k && (f.2.2 == pdu.drop 1 || f.2.2 == pdu) }
    | none => e
  else
  let e := { e with overtaken := e.statusDue }
  let t := match e.ehcSent link pdu with
    | some p => if as_.origin = PduOrigin.copy ∨ p.first = 1 ∨ p.cid = 0 then t else let h := p.rest.take (ethernetHeaderLength p.rest)
      { t with contexts := match t.contexts[p.cid]? with | some (o, fed) => t.contexts.insert p.cid (h, fed && o == h) | none => t.contexts.insert p.cid (h, false) }
    | none => t
  let t := match e.udcSent link pdu, as_.sdu, t.udc with
    | some p, some g, some u => if as_.origin = PduOrigin.copy ∨ p.fu = 0 ∨ (e.udcKept link as_).isSome then t else { t with udc := some (u.push (g.sdu.drop (if c.sdapSend then 1 else 0))), udcReset := false, udcRenewed := false }
    | _, _, _ => t
  let m := 2 ^ c.sendBits; let sn := (readHeader c c.sendBits pdu).sn
  match as_.sdu with
  | none => { e with tx := { t with last := none, next := if e.given then t.next else let n := t.next + (sn + m - t.next % m) % m; if (sn + m - t.next % m) % m < m / 2 then n + 1 else t.next } }
  | some g =>
    let t := if g.count.isSome then t else
      let k := (sn + m - t.next % m) % m; let before := (t.ahead as_.arrival).length
      t.associate as_.arrival (t.next + if k ≤ before then k else (t.ahead as_.arrival).countP fun (x : Nat × GivenSdu) => x.2.dropped.isNone)
    let t := t.change g.id fun g => { g with pdu := some pdu, links := if g.links.contains link then g.links else g.links ++ [link] }
    let t := { t with last := some (pdu, g.id, link :: match t.last with | some (p, _, l) => if p == pdu then l else [] | none => []) }
    { e with tx := match (t.find g.id).bind (·.count) with | some n => if t.due.head? == some n then { t with due := t.due.drop 1 } else if t.due.contains n then { t with due := t.due.erase n } else t | none => t }

/-! ### Causes -/

/-- The SDUs that the expiry of a discard timer has discarded (38.323 5.3). -/
def PdcpEntity.expiredWith (e : PdcpEntity) (id : Nat) : List GivenSdu := match e.tx.has id with
  | some g => if e.config.pduSetDiscard && g.facts.pduSet.isSome then e.tx.having.filter fun x => x.facts.pduSet == g.facts.pduSet else [g]
  | none => []

def PdcpEntity.effect (e : PdcpEntity) (a : PdcpAct) (notes : List PdcpAct) (as_ : SentAs) : PdcpEntity :=
  let c := e.config
  match a with
  | .configured c => e.new c
  | .reconfigured d =>
    let released := c.daps && !d.daps
    let e := if c.newDuplication d then e.withDuplication d else e
    { e with
      config := d, switched := e.switched && !released, statusDue := e.statusDue || (released && d.dapsSourceRelease && d.amDrb && d.statusReport), overtaken := if released then false else e.overtaken, moved := if released then false else e.moved,
      ciphering := e.ciphering || (c.security.ciphering.isNone && d.security.ciphering.isSome), integrity := e.integrity || (c.security.integrity.isNone && d.security.integrity.isSome),
      tx := if d.udc = c.udc then e.tx else { e.tx with udc := d.udc.map fun u => .of u.filled, udcReset := false, udcRenewed := false } }
  | .upperLayersUnseen => { e with hidden := true }
  | .establishmentAsked => e.new c
  | .reestablishmentAsked d => e.reestablish d
  | .releaseAsked => { ({ e with tx := e.tx.dropAll .reset, rx := {} } : PdcpEntity) with exists_ := false, receiving := false, statusDue := false, feedback := [], gaps := [], established := [] }
  | .suspendAsked => e.suspend
  | .recoveryAsked links =>
    let again := e.tx.held.toList.filter fun (_, g) => g.links.any links.contains && g.confirmedBy.isEmpty
    { e with tx := if c.amDrb then { e.tx with due := again.map (·.1), why := .recovery, renewed := true } else e.tx, statusDue := e.statusDue || ((c.amDrb || c.amMrb) && !c.bearer.isSidelink && c.statusReport), overtaken := false, moved := false }
  | .switchAsked =>
    let source (l : Nat) : Bool := (c.links[l]?).any (!·.target)
    { e with switched := true, tx := if c.am then { e.tx with due := e.tx.fromUnconfirmed source, why := .switching, renewed := true } else e.tx, statusDue := e.statusDue || (c.bearer = .drb && c.statusReport), overtaken := false, moved := false }
  | .sduFromAbove id sdu facts =>
    let t := e.tx.add { id := id, sdu := sdu, facts := facts }
    { e with given := true, tx := if facts.pduSet.any e.tx.sets.contains then t.drop id .expired else t }
  | .discardAsked => if c.bearer.isSrb then { e with tx := e.tx.dropAll .asked } else e
  | .discardExpires id =>
    let gone := e.expiredWith id; let t := gone.foldl (fun t g => t.drop g.id .expired) e.tx
    { e with tx := match gone with | g :: _ => if c.pduSetDiscard then { t with sets := (g.facts.pduSet.map t.sets.insert).getD t.sets } else t | [] => t }
  | .remaining id t => { e with tx := e.tx.change id fun g => { g with remaining := some t } }
  | .confirmed link id =>
    let t := e.tx.change id fun g => { g with confirmedBy := link :: g.confirmedBy }
    let rec sweep (t : TransmissionMemory) : Nat → TransmissionMemory
      | 0 => t
      | f + 1 => match least t.held with | some (_, g) => if g.confirmedBy.isEmpty then t else sweep (t.drop g.id .confirmed) f | none => t
    { e with tx := if c.daps then t else sweep t t.held.size }
  | .receives link pdu => { e.receive link pdu notes with moved := true }
  | .reorderingExpires => { e with rx := e.rx.expire }
  | .reorderingChanged => if e.rx.running then { e with rx := { e.rx with reord := e.rx.next } } else e
  | .lowImportanceDiscard b => { e with lowImportance := b }
  | .duplicationForBearer b => if !c.duplication || c.bearer.isSrb then e else if b then { e with duplicating := true, active := if e.active.isEmpty then c.others else e.active } else { e with duplicating := false, active := [] }
  | .duplicationForLinks b links =>
    if !c.duplication || c.bearer.isSrb then e else
    let active := if b then e.active ++ links.filter fun l => l != c.primary && !e.active.contains l else e.active.filter fun l => !links.contains l
    { e with active := active, duplicating := if b then true else e.duplicating && !active.isEmpty }
  | .feedbackMade k target o => { e with feedback := e.feedback ++ [(k, target, o)] }
  | .securityIs a b => { e with ciphering := a, integrity := b }
  | .submits link pdu => e.submit link pdu as_
  | .settled => { e with tx := { e.tx with renewed := false } }
  | _ => e

def PdcpEntity.set (e : PdcpEntity) (v : CountVariable) (n : Nat) : PdcpEntity := match v with
  | .txNext => { e with tx := e.tx.setNext n }
  | .rxNext => { e with rx := { e.rx with next := n } }
  | .rxDeliv => if n = e.rx.deliv then e else { e with rx := { e.rx with deliv := n }.forgetBelow n }
  | .rxReord => { e with rx := { e.rx with reord := n } }

/-- What the course says of the inside replaces what was computed. `first`: the variables have not started yet. -/
def PdcpEntity.heed (e : PdcpEntity) (a : PdcpAct) : PdcpEntity := match a with
  | .has v n => e.set v n
  | .initially v n => if e.rx.fresh then { e with rx := match v with | .rxNext => { e.rx with asNext := some n } | .rxDeliv => { e.rx with asDeliv := some n } | _ => e.rx } else e
  | .starts => { e with rx := { e.rx with running := true } }
  | .stops => { e with rx := { e.rx with running := false } }
  | .runs b => { e with rx := { e.rx with running := b } }
  | .exists_ b => { e with exists_ := b }
  | .keepsSdu id false => { e with tx := e.tx.drop id .reset }
  | .associates id n => match e.tx.places[id]? with | some (true, a) => { e with tx := e.tx.associate a n } | _ => e
  | .bufferIs o => { e with tx := { e.tx with udc := some (.of o) } }
  | .triggers .status b => { e with statusDue := b }
  | .triggers .gapReport b => { e with gapSaid := b }
  | .duplicates b links => { e with duplicating := b, active := links }
  | .sessionIs n => { e with session := some n }
  | _ => e

/-! ## A course of events, one step at a time -/

/-- A cause, or a PDU submitted, with what is said after it, and the entity before and after. `as_`: what the PDU is, for a submission.
From: none, how a course of events is cut into pieces -/
structure Moment where
  number : Nat
  before : PdcpEntity
  act : PdcpAct
  notes : List PdcpAct
  after : PdcpEntity
  as_ : SentAs := {}

def PdcpAct.isAnchor (a : PdcpAct) : Bool := a.isCause || match a with | .submits .. => true | _ => false

/-- Each cause or submission with what follows it. What comes before the first of them is about nothing. -/
def cutUp (l : List (Nat × PdcpAct)) : List (Nat × PdcpAct × List PdcpAct) :=
  (l.foldr (fun (n, a) (notes, done) => if a.isAnchor then ([], (n, a, notes) :: done) else (a :: notes, done)) ([], [])).2

/-- The SN gap reports that a discard triggers (38.323 5.16.1): the COUNTs of the SDUs discarded, when they are known and never submitted, and a stored SDU has a larger one. -/
def PdcpEntity.newGap (before after : PdcpEntity) : List Nat :=
  let out := before.tx.held.toList.filterMap fun (n, g) => if !after.tx.held.contains n && g.links.isEmpty then some n else none
  if out.isEmpty || !(greatest after.tx.held).any fun k => out.any (· < k) then [] else out

/-- The buffer is given just before a UDC packet goes into it, so it is heeded before the submission; a COUNT too. -/
def PdcpEntity.step (e : PdcpEntity) (a : PdcpAct) (notes : List PdcpAct) (as_ : SentAs) : PdcpEntity :=
  let e := if a.isCause then { e with tx := { e.tx with last := none } } else notes.foldl (fun e n => match n with | .bufferIs _ => e.heed n | _ => e) e
  let f := (e.effect a notes as_); let f := notes.foldl (fun e n => match n with | .bufferIs _ => if a.isCause then e.heed n else e | _ => e.heed n) f
  match a with
  | .discardExpires _ => if f.config.gapReport && f.config.bearer = .drb then match e.newGap f with | [] => f | g => { f with gaps := f.gaps ++ [g] } else f
  | _ => f

def momentsFrom (e : PdcpEntity) : List (Nat × PdcpAct × List PdcpAct) → List Moment
  | [] => []
  | (n, a, notes) :: r => let as_ := match a with | .submits l p => e.sentAs l p notes | _ => {}; let f := e.step a notes as_; ⟨n, e, a, notes, f, as_⟩ :: momentsFrom f r

/-- Everything that happens to one entity. -/
def momentsOf (entity : String) (es : List Event) : List Moment := momentsFrom {} (cutUp (es.filterMap (PdcpAct.of entity)))

/-- The entities of a course of events: those that are said to be configured. -/
def pdcpEntities (es : List Event) : List String := (es.filterMap fun | .inside _ _ node words _ => if words == "PDCP is configured" then some node else none | _ => none).eraseDups

/-- The situations that `f` finds in each moment, knowing the ones that come after it, with the number of the event. -/
def through {α : Type} (f : Moment → List Moment → List α) : List Moment → List (Nat × α)
  | [] => []
  | b :: r => match f b r with
    | [] => through f r
    | l => l.map (b.number, ·) ++ through f r

/-- The same for every entity of a course of events. All watches of NR PDCP are written with it. -/
def observe {α : Type} (f : Moment → List Moment → List α) (es : List Event) : List (Nat × α) := (pdcpEntities es).flatMap fun e => through f (momentsOf e es)

/-- For a situation that needs nothing of what comes later. -/
def atOnce {α : Type} (f : Moment → List α) (b : Moment) (_ : List Moment) : List α := f b

/-! ### Questions to a moment -/

/-- The value that the course gives to a variable after this moment. -/
def Moment.said (b : Moment) (v : CountVariable) : Option Nat := (b.notes.filterMap fun | .has w n => if w = v then some n else none | _ => none).getLast?
def Moment.first {α : Type} (b : Moment) (f : PdcpAct → Option α) : Option α := b.notes.findSome? f
def Moment.delivered (b : Moment) : List Octets := b.notes.filterMap fun | .delivers s => some s | _ => none

/-- What the course says of t-Reordering. `none`: nothing. `was`: whether it runs before; when it just expired, it does not. -/
def Moment.timer (b : Moment) (was : Bool) : Option FiveG.NrRlc.TimerStory :=
  let own := b.notes.filter fun | .starts | .stops | .runs _ => true | _ => false
  if own.isEmpty then none else
  let runs := own.foldl (fun r a => match a with | .starts => true | .stops => false | .runs x => x | _ => r) was
  some ⟨was, own.contains .stops || (was && !runs), own.contains .starts || (!was && runs)⟩
/-- All that the course says of t-Reordering is that it runs after this. -/
def Moment.onlyRuns (b : Moment) : Bool := b.notes.contains (.runs true) && !b.notes.any fun | .starts | .stops | .runs false => true | _ => false

/-- The link and the PDU, for a submission. -/
def Moment.pdu? (b : Moment) : Option (Nat × Octets) := match b.act with | .submits l p => some (l, p) | _ => none
/-- A Data PDU submitted. -/
def Moment.data? (b : Moment) : Option (Nat × Octets) := if b.as_.control then none else b.pdu?

/-- What follows a submission without another cause: other submissions. -/
def sameCause (r : List Moment) : List Moment := r.takeWhile fun b => !b.act.isCause

end FiveG.NrPdcp
