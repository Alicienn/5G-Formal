import Std.Data.TreeMap
import FiveG.Sdap.Events

/-! What an SDAP entity knows, as 37.324 prescribes it, after a course of events. The watches need it to know the situation in which the entity acts, whatever the course leaves unsaid.
No rule demands that an entity agrees with this file. What the course says that the entity keeps replaces what is computed here. -/
namespace FiveG.Sdap
open FiveG.NrRlc (Octets bitsAt)

/-- An SDAP entity: the bearers that RRC configured, the default one, and the mapping rules stored, by flow. `hidden`: nobody sees what passes between it and the upper layers.
From: 37.324 4.2.2, 37.324 5.3 -/
structure SdapEntity where
  scope : SdapScope := .pduSession
  atUe : Bool := true
  bearers : List SdapBearer := []
  default : Option Nat := none
  rules : Std.TreeMap Nat Nat := ∅
  exists_ : Bool := false
  hidden : Bool := false

def SdapScope.isSidelink : SdapScope → Bool
  | .pduSession | .mbsSession => false
  | _ => true
def SdapEntity.bearer (e : SdapEntity) (id : Nat) : Option SdapBearer := e.bearers.find? (·.id == id)

/-- An SDAP Data PDU with an SDAP header, or an End-Marker Control PDU, read as the figures of 37.324 6.2 lay them out. `high`, `low`: the two first bits: D/C and R, or RDI and RQI in the downlink. `flow`: QFI or PQFI.
From: 37.324 6.2.2, 37.324 6.2.3
Also: SDAP header, QFI, PQFI, RDI, RQI -/
structure SdapHeader where
  high : Nat
  low : Nat
  flow : Nat
  rest : Octets
deriving DecidableEq
def readSdap (pdu : Octets) : Option SdapHeader := match pdu with
  | [] => none
  | _ :: r => some ⟨bitsAt pdu 0 1, bitsAt pdu 1 1, bitsAt pdu 2 6, r⟩

/-- For groupcast or broadcast of NR sidelink communication: 37.324 6.2.1 knows no SDAP header there, whatever is configured. -/
def SdapEntity.neverHeaded (e : SdapEntity) : Bool := e.scope == .sidelinkGroupcast || e.scope == .sidelinkBroadcast
/-- What it sends has a D/C bit: in the uplink and in the sidelink, not in the downlink. The first bit of the downlink header is RDI. -/
def SdapEntity.sendsDc (e : SdapEntity) : Bool := e.atUe || e.scope.isSidelink
/-- The PDU that it submits on this bearer is a Control PDU. -/
def SdapEntity.sendsControl (e : SdapEntity) (bearer : Nat) (pdu : Octets) : Bool := e.sendsDc && !e.neverHeaded && ((e.bearer bearer).any (·.sendHeader)) && bitsAt pdu 0 1 == 0
/-- The PDU that it receives from this bearer is a Control PDU. -/
def SdapEntity.receivesControl (e : SdapEntity) (bearer : Nat) (pdu : Octets) : Bool := (!e.atUe || e.scope.isSidelink) && !e.neverHeaded && ((e.bearer bearer).any (·.receiveHeader)) && bitsAt pdu 0 1 == 0

/-- The header of a DL SDAP Data PDU received by a UE, if it has one. -/
def SdapEntity.downlinkHeader (e : SdapEntity) (bearer : Nat) (pdu : Octets) : Option SdapHeader :=
  if e.atUe && e.scope == .pduSession && (e.bearer bearer).any (fun b => b.receiveHeader && !b.mrb) then readSdap pdu else none

def SdapEntity.effect (e : SdapEntity) : SdapAct → SdapEntity
  | .configured c => { scope := c.scope, atUe := c.atUe, bearers := c.bearers, default := c.default, rules := c.rules.foldl (fun m r => m.insert r.flow r.bearer) ∅, exists_ := true, hidden := e.hidden }
  | .upperLayersUnseen => { e with hidden := true }
  | .releaseAsked => { e with exists_ := false, rules := ∅ }
  | .ruleConfigured f b => { e with rules := e.rules.insert f b }
  | .ruleReleased f => { e with rules := e.rules.erase f }
  | .bearerAdded b => { e with bearers := b :: e.bearers.filter (·.id != b.id) }
  | .defaultIs b => { e with default := b }
  | .bearerReleased b => { e with bearers := e.bearers.filter (·.id != b), default := e.default.filter (· != b), rules := e.rules.filter fun _ x => x != b }
  | .receives b pdu => match e.downlinkHeader b pdu with
    | some h => if h.high = 1 then { e with rules := e.rules.insert h.flow b } else e
    | none => e
  | _ => e

def SdapEntity.heed (e : SdapEntity) : SdapAct → SdapEntity
  | .keepsRule f (some b) => { e with rules := e.rules.insert f b }
  | .keepsRule f none => { e with rules := e.rules.erase f }
  | .exists_ b => { e with exists_ := b }
  | _ => e

/-- A cause, with what the entity does because of it, and the entity before and after.
From: none, how a course of events is cut into pieces -/
structure SdapMoment where
  number : Nat
  before : SdapEntity
  act : SdapAct
  notes : List SdapAct
  after : SdapEntity

def cutUp (l : List (Nat × SdapAct)) : List (Nat × SdapAct × List SdapAct) :=
  (l.foldr (fun (n, a) (notes, done) => if a.isCause then ([], (n, a, notes) :: done) else (a :: notes, done)) ([], [])).2
def momentsFrom (e : SdapEntity) : List (Nat × SdapAct × List SdapAct) → List SdapMoment
  | [] => []
  | (n, a, notes) :: r => let f := notes.foldl SdapEntity.heed (e.effect a); ⟨n, e, a, notes, f⟩ :: momentsFrom f r

/-- The entities of a course of events: those that are said to be configured. -/
def sdapEntities (es : List Event) : List String := (es.filterMap fun | .inside _ _ node words _ => if words == "SDAP is configured" then some node else none | _ => none).eraseDups

/-- The situations that `f` finds in each moment of each entity, with the number of the event. All watches of SDAP are written with it. -/
def survey {α : Type} (f : SdapMoment → List α) (es : List Event) : List (Nat × α) := (sdapEntities es).flatMap fun e =>
  (momentsFrom {} (cutUp (es.filterMap (SdapAct.of e)))).flatMap fun m => (f m).map (m.number, ·)

/-- The PDUs submitted, and those among them that are Control PDUs. -/
def SdapMoment.submitted (m : SdapMoment) : List (Nat × Octets) := m.notes.filterMap fun | .submits b p => some (b, p) | _ => none
/-- A PDU is judged with the bearers as they are after the cause, or before it if the cause releases one. -/
def SdapMoment.isControl (m : SdapMoment) (x : Nat × Octets) : Bool := m.after.sendsControl x.1 x.2 || m.before.sendsControl x.1 x.2
/-- What is submitted when no SDU comes is an end marker if its D/C bit is 0, on a bearer with SDAP header or alone in its octet. When nobody sees the SDUs, a PDU on a bearer without SDAP header could be anything, and nothing is concluded. -/
def SdapMoment.markers (m : SdapMoment) : List (Nat × Octets) := m.submitted.filter fun x =>
  m.isControl x || (!m.after.hidden && m.after.sendsDc && x.2.length == 1 && bitsAt x.2 0 1 == 0)
def SdapMoment.delivered (m : SdapMoment) : List Octets := m.notes.filterMap fun | .delivers s => some s | _ => none

end FiveG.Sdap
