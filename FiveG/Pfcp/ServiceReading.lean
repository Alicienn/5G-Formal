import FiveG.Pfcp.ForwardingRules
import FiveG.Pfcp.PolicyControl
import FiveG.Pfcp.RuleReading

/-! How the rules of the services of 5.20 to 5.31 read a course of events: what a function does on an occasion, what it wants to obtain with a message, and what a request and its response have. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- A function had the occasion for one of these deeds. `known`: the circumstances that hold, of those that matter for it. `done`: it did it.
From: 29.244 5.20, 29.244 5.22, 29.244 5.23, 29.244 5.24, 29.244 5.26, 29.244 5.31 -/
structure Service (deeds : List ServiceDeed) where
  deed : ServiceDeed
  known : List ServiceCircumstance := []
  done : Bool
deriving DecidableEq
def services (deeds : List ServiceDeed) (s : PfcpStep) : List (Service deeds) := match s.happens with
  | .acts _ (.serves d known done) => if deeds.contains d then [⟨d, known, done⟩] else []
  | _ => []
/-- One of the sets of circumstances that the table has for this deed holds. -/
def Service.calledFor {deeds : List ServiceDeed} (x : Service deeds) (table : List (ServiceDeed × List (List ServiceCircumstance))) : Bool :=
  table.any fun t => t.1 == x.deed && t.2.any fun all => all.all x.known.contains

/-- What a function wants to obtain, or to tell, with the last message that it sent, among `aims`, and what this message does. `aim`, `ids`, `value`: as in `ServiceAim`. `seid`: the SEID of the header. `up`: the features that the UP function announced, empty when they are not known. `request`: the elements of the message. `before`, `after`: the rules of the PFCP session before and after it, for a message about a session that is known.
From: 29.244 5.20, 29.244 5.22, 29.244 5.23, 29.244 5.24, 29.244 5.26, 29.244 5.31 -/
structure AimSeen (aims : List ServiceAim) where
  aim : ServiceAim
  ids : List Nat := []
  value : Octets := []
  message : MessageKind
  seid : Option Nat := none
  up : Octets := []
  request : Elements := []
  before : List SessionRule := []
  after : List SessionRule
deriving DecidableEq
def aimsSeen (aims : List ServiceAim) (s : PfcpStep) : List (AimSeen aims) := match s.happens with
  | .acts n (.pursues a ids value) => if !aims.contains a then [] else match (s.before.node n).lastSent with
    | none => []
    | some m =>
      let up := (s.before.featuresOf .up m.source m.target).getD []
      let seen (kind : MessageKind) (old new : List SessionRule) : AimSeen aims := ⟨a, ids, value, kind, m.message.seid, up, m.message.all, old, new⟩
      match m.message.kind? with
      | none => []
      | some kind =>
        if kind = .sessionEstablishmentRequest ∨ kind = .sessionModificationRequest then
          ((s.before.contentAsked m).map fun c =>
            let waits := (s.before.waiting.get? (requestKey m)).any fun q => q.2.number == m.number
            seen kind (if kind = .sessionEstablishmentRequest then [] else if waits then ((s.before.contentFor m).map (·.rules)).getD [] else c.previous) c.rules).toList
        else
          let rules := if kind = .sessionReportRequest then ((s.before.contentFor m).map (·.rules)).getD [] else []
          [seen kind rules rules]
  | _ => []
def AimSeen.supports {aims : List ServiceAim} (x : AimSeen aims) (f : UpFeature) : Bool := upHas x.up f
/-- There are rules concerned, all are PDRs of the session, and each satisfies `f`. -/
def AimSeen.eachPdr {aims : List ServiceAim} (x : AimSeen aims) (f : SessionRule → Bool) : Bool := !x.ids.isEmpty && x.ids.all fun i => (ruleWith x.after 1 i).any f
/-- The PDR with this ID, and the one at place `n` of the ones concerned, from 0. -/
def AimSeen.numbered {aims : List ServiceAim} (x : AimSeen aims) (id : Nat) : Option SessionRule := ruleWith x.after 1 id
def AimSeen.pdr {aims : List ServiceAim} (x : AimSeen aims) (n : Nat) : Option SessionRule := x.ids[n]?.bind x.numbered

/-- A request of a CP function, for an association or a PFCP session, that is about the element or the service with the number `about`. `up`: the features that the UP function announced; `none`: not known. `asked`: its elements.
From: 29.244 5.20, 29.244 5.23, 29.244 5.24, 29.244 5.26, 29.244 5.31 -/
structure Asked (about : Nat) where
  request : MessageKind := .sessionEstablishmentRequest
  up : Option Octets := none
  asked : Elements
deriving DecidableEq
def asked (about : Nat) (isAbout : Elements → Bool) (s : PfcpStep) : List (Asked about) := match s.happens with
  | .passes m _ => match [MessageKind.associationSetupRequest, .associationUpdateRequest, .sessionEstablishmentRequest, .sessionModificationRequest, .sessionDeletionRequest].find? m.message.is with
    | none => []
    | some k => let l := m.message.all; if isAbout l then [⟨k, s.before.featuresOf .up m.source m.target l, l⟩] else []
  | _ => []
/-- Such a request of a CP function about a PFCP session, and the elements of the response that accepts it.
From: 29.244 5.20, 29.244 5.25, 29.244 5.26, 29.244 5.31 -/
structure Answered (about : Nat) where
  request : MessageKind := .sessionEstablishmentRequest
  up : Option Octets := none
  asked : Elements
  given : Elements
deriving DecidableEq
def answered (about : Nat) (isAbout : Elements → Bool) (s : PfcpStep) : List (Answered about) := match s.happens with
  | .passes m (some q) =>
    if m.message.cause != some 1 || ![MessageKind.sessionEstablishmentRequest, .sessionModificationRequest, .sessionDeletionRequest].any q.message.is then [] else
    let l := q.message.all
    if !isAbout l then [] else (q.message.kind?.map fun k => ⟨k, s.before.featuresOf .up q.source q.target, l, m.message.all⟩).toList
  | _ => []
/-- The UP function announced the feature, or it is not known what it announced. -/
def Asked.allows {about : Nat} (x : Asked about) (f : UpFeature) : Bool := x.up.all (upHas · f)
def Answered.allows {about : Nat} (x : Answered about) (f : UpFeature) : Bool := x.up.all (upHas · f)

end FiveG.Pfcp
