import FiveG.NrRlc.Pdu

/-! What can happen to an SDAP entity (37.324), and how to write it down. Every rule about SDAP reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one entity**, given by the name of the node: any name that stands for one entity only, such as `"UE session 5"` or `"gNB session 5"`. Judge only the entities that you mean to judge: one without `configured` is never judged.

    say 1 0 "UE" (.configured { bearers := [{ id := 1, sendHeader := true, receiveHeader := true }], default := some 1 }),
    say 2 10 "UE" (.sduFromAbove 9 [1, 2, 3]),
    say 3 10 "UE" (.submits 1 (ulPdu 9 [1, 2, 3])),
    say 4 20 "UE" (.receives 1 (dlPdu false false 9 [4])),
    say 5 20 "UE" (.delivers [4])

`say number time node act` is the event. Numbers increase. `SdapAct` lists all that can be said, with its meaning.
`story first node [act, act, ...]` writes several of them in a row for one entity, with numbers from `first`.
A PDU seen on its way is the event `passes number time from to pdu`: `from` submits it through its bearer 0 and `to` receives it from its bearer 0. For another bearer, write `submits` and `receives`. Never write the same PDU both ways.

## Order

An entity is described by causes (`SdapAct.isCause`): RRC configures something, an SDU or a PDU arrives...
**All that the entity does because of a cause is written after it, and before the next cause of the same entity.** SDAP has no buffer and no timer: what is not there before the next cause, or before the end, was not done.
Start with `configured`: RRC gives the configuration and requests the establishment of the entity. The entity then exists, with the rules of the configuration and no other.

## What is not written

* **The PDUs submitted and the SDUs delivered are complete**: if one is not written, it did not happen. When nobody can see what passes between the entity and the upper layers, say `upperLayersUnseen` after `configured`: nothing is then concluded about SDUs.
* **All the rest is optional**: what the entity stores, what it tells NAS, whether it exists. What is not written is unknown, and no rule is judged on it: the rest of the course is read as if the entity had done what 37.324 prescribes.
  What is written is taken as it is, right or wrong. To say that something was *not* done, use the act with `false`, or with `none`.
-/
namespace FiveG.Sdap
open FiveG.NrRlc (Octets numbers numbersOf truth placeIn)

/-- For what an SDAP entity is: a PDU session or an MBS session of NR Uu; or unicast, groupcast or broadcast of NR sidelink communication.
From: 37.324 4.2.2, 37.324 5.1.1 -/
inductive SdapScope where
  | pduSession
  | mbsSession
  | sidelinkUnicast
  | sidelinkGroupcast
  | sidelinkBroadcast
deriving DecidableEq

/-- A DRB, an MRB or an SL-DRB, as RRC configures it for the entity. `id`: any number that stands for it. `sendHeader`, `receiveHeader`: SDAP header is present in what the entity sends, or receives, on it: at the UE, the UL and the DL one.
From: 37.324 4.2.1, 38.331 6.3.2 -/
structure SdapBearer where
  id : Nat
  mrb : Bool := false
  sendHeader : Bool := false
  receiveHeader : Bool := false
deriving DecidableEq

/-- A rule that maps a QoS flow onto a DRB, or a PC5 QoS flow onto an SL-DRB, for what the entity sends.
From: 37.324 3.1
Also: QoS flow to DRB mapping rule, PC5 QoS flow to SL-DRB mapping rule -/
structure FlowRule where
  flow : Nat
  bearer : Nat
deriving DecidableEq

/-- How an SDAP entity is configured when it is established. `atUe`: it is in a UE; otherwise in the network. `default`: the default DRB, or SL-DRB. `rules`: the mapping rules that it has from the start.
From: 37.324 4.2.1, 37.324 5.1.1, 38.331 6.3.2 -/
structure SdapConfig where
  scope : SdapScope := .pduSession
  atUe : Bool := true
  bearers : List SdapBearer
  default : Option Nat := none
  rules : List FlowRule := []
deriving DecidableEq

/-- All that can be said about an entity. A `flow` is a QFI, or a PQFI in the sidelink. A `bearer` is the `id` of a `SdapBearer`.

Causes:
* `configured c`: RRC requests the establishment of the entity, with this configuration. `upperLayersUnseen`: see "What is not written". `releaseAsked`: RRC requests the release of the entity.
* `ruleConfigured flow bearer`: RRC configures a mapping rule for this flow, once the entity is established. `ruleReleased flow`: RRC releases it.
* `bearerAdded b`: RRC adds this bearer, or changes how it is configured. `defaultIs b`: the default bearer is now this one. `bearerReleased bearer`: RRC indicates that a bearer is released.
* `sduFromAbove flow sdu`: upper layers give an SDAP SDU of this flow. `receives bearer pdu`: a PDU comes from lower layers.

What it does:
* `submits bearer pdu`: to lower layers. `delivers sdu`: to upper layers.
* `informsNas flow b`: it informs the NAS layer of the RQI and this QFI, or not. `keepsRule flow bearer`: the mapping rule that it has now for this flow; `none`: it has none. `exists_ b`: the entity exists or not.
* `serves sessions entities`: it is for so many PDU sessions, MBS sessions, or pairs of destination and cast type, and each of these has so many SDAP entities. `amongEntities n`: the UE has so many SDAP entities in all, this one included.

From: none, it gathers in one place what 37.324 says can happen to an SDAP entity
Also: SDAP event -/
inductive SdapAct where
  | configured (config : SdapConfig)
  | upperLayersUnseen
  | releaseAsked
  | ruleConfigured (flow bearer : Nat)
  | ruleReleased (flow : Nat)
  | bearerAdded (b : SdapBearer)
  | defaultIs (b : Option Nat)
  | bearerReleased (bearer : Nat)
  | sduFromAbove (flow : Nat) (sdu : Octets)
  | receives (bearer : Nat) (pdu : Octets)
  | submits (bearer : Nat) (pdu : Octets)
  | delivers (sdu : Octets)
  | informsNas (flow : Nat) (b : Bool)
  | keepsRule (flow : Nat) (bearer : Option Nat)
  | exists_ (b : Bool)
  | serves (sessions entities : Nat)
  | amongEntities (n : Nat)
deriving DecidableEq

/-- The acts that come from outside the entity. All the others are what the entity does, and belong to the last cause. -/
def SdapAct.isCause : SdapAct → Bool
  | .submits .. | .delivers _ | .informsNas .. | .keepsRule .. | .exists_ _ | .serves .. | .amongEntities _ => false
  | _ => true

/-! ## Acts as lines of a capture

In a capture, an act is a line with `inside` as protocol, the entity as source, the words of `SdapAct.words` as destination, and `SdapAct.data` as payload.
Each number takes four octets, the most significant first, a truth value too (0 or 1). What may be absent is two numbers: 0 and 0, or 1 and the number. A PDU or an SDU comes last, as it is. A PDU on its way is a packet of protocol `nr-sdap`. -/

def SdapScope.all : List SdapScope := [.pduSession, .mbsSession, .sidelinkUnicast, .sidelinkGroupcast, .sidelinkBroadcast]
def optional (n : Option Nat) : List Nat := [truth n.isSome, n.getD 0]
def SdapBearer.numbers (b : SdapBearer) : List Nat := [b.id, truth b.mrb, truth b.sendHeader, truth b.receiveHeader]

/-- The scope, the side, the default bearer, how many bearers, the bearers, then the rules. -/
def SdapConfig.data (c : SdapConfig) : Octets :=
  numbers ([placeIn SdapScope.all c.scope, truth c.atUe] ++ optional c.default ++ c.bearers.length :: c.bearers.flatMap (·.numbers) ++ c.rules.flatMap fun r => [r.flow, r.bearer])

def bearersOf : Nat → List Nat → List SdapBearer × List Nat
  | n + 1, i :: m :: s :: r :: l => let (b, l) := bearersOf n l; (⟨i, m == 1, s == 1, r == 1⟩ :: b, l)
  | _, l => ([], l)
def rulesOf : List Nat → List FlowRule
  | f :: b :: l => ⟨f, b⟩ :: rulesOf l
  | _ => []
def SdapConfig.ofNumbers : List Nat → Option SdapConfig
  | s :: u :: d :: n :: k :: l => (SdapScope.all[s]?).map fun s => let (b, l) := bearersOf k l; ⟨s, u == 1, b, if d == 1 then some n else none, rulesOf l⟩
  | _ => none

def SdapAct.words : SdapAct → String
  | .configured _ => "SDAP is configured"
  | .upperLayersUnseen => "upper layers are unseen"
  | .releaseAsked => "is asked: release"
  | .ruleConfigured .. => "rule configured"
  | .ruleReleased _ => "rule released"
  | .bearerAdded _ => "bearer added"
  | .defaultIs _ => "default bearer"
  | .bearerReleased _ => "bearer released"
  | .sduFromAbove .. => "is given an SDU"
  | .receives .. => "receives"
  | .submits .. => "submits"
  | .delivers _ => "delivers"
  | .informsNas .. => "informs NAS"
  | .keepsRule .. => "keeps rule"
  | .exists_ _ => "exists"
  | .serves .. => "serves"
  | .amongEntities _ => "is among entities"

def SdapAct.data : SdapAct → Octets
  | .configured c => c.data
  | .ruleConfigured a b | .serves a b => numbers [a, b]
  | .ruleReleased a | .bearerReleased a | .amongEntities a => numbers [a]
  | .bearerAdded b => numbers b.numbers
  | .defaultIs b => numbers (optional b)
  | .sduFromAbove a o | .receives a o | .submits a o => numbers [a] ++ o
  | .delivers o => o
  | .informsNas a b => numbers [a, truth b]
  | .keepsRule a b => numbers (a :: optional b)
  | .exists_ b => numbers [truth b]
  | .upperLayersUnseen | .releaseAsked => []

/-- An act with these words and this payload. `none`: they are not of this vocabulary. -/
def SdapAct.ofWords (words : String) (o : Octets) : Option SdapAct :=
  let l := numbersOf (o.take 16); let n (i : Nat) : Nat := l.getD i 0; let maybeAt (i : Nat) : Option Nat := if n i == 1 then some (n (i + 1)) else none
  match words with
  | "SDAP is configured" => (SdapConfig.ofNumbers (numbersOf o)).map .configured
  | "upper layers are unseen" => some .upperLayersUnseen
  | "is asked: release" => some .releaseAsked
  | "rule configured" => some (.ruleConfigured (n 0) (n 1))
  | "rule released" => some (.ruleReleased (n 0))
  | "bearer added" => some (.bearerAdded ⟨n 0, n 1 == 1, n 2 == 1, n 3 == 1⟩)
  | "default bearer" => some (.defaultIs (maybeAt 0))
  | "bearer released" => some (.bearerReleased (n 0))
  | "is given an SDU" => some (.sduFromAbove (n 0) (o.drop 4))
  | "receives" => some (.receives (n 0) (o.drop 4))
  | "submits" => some (.submits (n 0) (o.drop 4))
  | "delivers" => some (.delivers o)
  | "informs NAS" => some (.informsNas (n 0) (n 1 == 1))
  | "keeps rule" => some (.keepsRule (n 0) (maybeAt 1))
  | "exists" => some (.exists_ (n 0 == 1))
  | "serves" => some (.serves (n 0) (n 1))
  | "is among entities" => some (.amongEntities (n 0))
  | _ => none

/-- The event that says this act of this entity. -/
def say (number time : Nat) (entity : String) (a : SdapAct) : Event := .inside number time entity a.words a.data

/-- A PDU on its way: `sender` submits it and `receiver` receives it, each through its bearer 0. -/
def passes (number time : Nat) (sender receiver : String) (pdu : Octets) : Event := .packet ⟨number, time, "nr-sdap", sender, receiver, pdu, none⟩

/-- Several acts of one entity in a row, numbered from `first`. The time is the number. -/
def story (first : Nat) (entity : String) (acts : List SdapAct) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (first + i) entity a

/-- What an event says about an entity. -/
def SdapAct.of (entity : String) : Event → Option (Nat × SdapAct)
  | .inside n _ node words o => if node == entity then (SdapAct.ofWords words o).map (n, ·) else none
  | .packet p => if p.proto != "nr-sdap" then none else let o := p.plain.getD p.data
    if p.src == entity then some (p.number, .submits 0 o) else if p.dst == entity then some (p.number, .receives 0 o) else none

/-! ## Writing well-formed PDUs (37.324 6.2)

Without SDAP header, the PDU is the SDU. -/

/-- An UL SDAP Data PDU with SDAP header; for unicast in the sidelink too, with the PQFI. -/
def ulPdu (flow : Nat) (sdu : Octets) : Octets := (128 + flow).toUInt8 :: sdu
/-- A DL SDAP Data PDU with SDAP header. -/
def dlPdu (rdi rqi : Bool) (flow : Nat) (sdu : Octets) : Octets := (truth rdi * 128 + truth rqi * 64 + flow).toUInt8 :: sdu
/-- An End-Marker Control PDU. -/
def endMarker (flow : Nat) : Octets := [flow.toUInt8]

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.configured { scope := .sidelinkUnicast, atUe := false, bearers := [⟨1, true, false, true⟩, ⟨2, false, true, false⟩], default := some 2, rules := [⟨5, 1⟩, ⟨6, 2⟩] }, .configured { bearers := [] }, .upperLayersUnseen,
    .releaseAsked, .ruleConfigured 5 1, .ruleReleased 5, .bearerAdded ⟨3, false, true, true⟩, .defaultIs none, .defaultIs (some 3), .bearerReleased 2, .sduFromAbove 5 [1, 2], .receives 1 [3], .submits 1 [4], .delivers [],
    .informsNas 5 true, .keepsRule 5 none, .keepsRule 5 (some 1), .exists_ false, .serves 1 2, .amongEntities 3] : List SdapAct), SdapAct.of "e" (say 7 0 "e" a) = some (7, a) := by decide +kernel

end FiveG.Sdap
