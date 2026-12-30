import FiveG.Pfcp.Allocation
import FiveG.Pfcp.DataForwarding
import FiveG.Pfcp.SessionProcedures

/-! How the rules of a PFCP session are read from the messages that bring them, and from what the functions say of them: the situations of the clauses 5.2 (packet forwarding model), 5.4 (policy and charging control) and 5.13 (Ethernet traffic) of 29.244 that several files share. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Looking into rules -/

/-- What a grouped element of this type has, `[]` without it. -/
def Elements.inside (l : Elements) (type : Nat) : Elements := elementsOf ((l.first type).getD [])
def Elements.has (l : Elements) (type : Nat) : Bool := l.any (·.1 == type)
/-- The rules of this kind that a rule names with elements of this type. -/
def namedBy (rules : List SessionRule) (r : SessionRule) (kind idType : Nat) : List SessionRule := (r.elements.contents idType).filterMap fun o => ruleWith rules kind (number o)
def farsOf (rules : List SessionRule) (pdr : SessionRule) : List SessionRule := namedBy rules pdr 3 108
def urrsOf (rules : List SessionRule) (pdr : SessionRule) : List SessionRule := namedBy rules pdr 6 81
def qersOf (rules : List SessionRule) (pdr : SessionRule) : List SessionRule := namedBy rules pdr 7 109
def marsOf (rules : List SessionRule) (pdr : SessionRule) : List SessionRule := namedBy rules pdr 165 170
def pdrsIn (rules : List SessionRule) : List SessionRule := rules.filter (·.kind == 1)
/-- The Source Interface of a PDR: 0 Access, 1 Core, 2 SGi-LAN or N6-LAN, 3 CP function. -/
def sideOf (pdr : SessionRule) : Option Nat := ((pdr.elements.inside 2).first 20).map lowBits
def forwardingOf (far : SessionRule) : Elements := far.elements.inside 4
/-- The Destination Interface of a FAR: 0 Access, 1 Core, 2 SGi-LAN or N6-LAN, 3 CP function. -/
def destinationOf (far : SessionRule) : Option Nat := ((forwardingOf far).first 42).map lowBits
/-- A flag of the Apply Action of a FAR, by its octet and bit: DROP (1, 1), FORW (1, 2), BUFF (1, 3), NOCP (1, 4), DUPL (1, 5), IPMA (1, 6), IPMD (1, 7), DFRT (1, 8), EDRT (2, 1), BDPN (2, 2), DDPN (2, 3), FSSM (2, 4), MBSU (2, 5). -/
def acts (far : SessionRule) (octet b : Nat) : Bool := (far.elements.first 44).any fun o => bitOf o octet b
/-- A trigger of a URR, by the octet and bit of its Reporting Triggers. -/
def armed (urr : Elements) (octet b : Nat) : Bool := (urr.first 37).any fun o => bitOf o octet b
/-- The methods of a URR: DURAT (bit 1), VOLUM (2), EVENT (3). -/
def measures (urr : Elements) (b : Nat) : Bool := urr.bit 62 b
/-- A rule ID with the most significant bit set is the one of a predefined rule. -/
def isPredefined (id : Octets) : Bool := bitOf id 1 8
/-- The Ethernet Packet Filters (132) of a PDR. -/
def ethernetFilters (rules : List SessionRule) (pdr : SessionRule) : List Elements := ((detection rules pdr).contents 132).map elementsOf

/-- The sum of the products of each pair. -/
def weightedSum (l : List (List Nat)) : Nat := (l.map fun p => p.getD 0 0 * p.getD 1 0).sum

/-! ## What a CP function wants -/

/-- What a CP function wants to obtain with the last request that it sent, among `goals`, and what this request does. `goal`, `ids`, `value`: as in `RuleGoal`. `establishes`: it is a PFCP Session Establishment Request. `on`: the reference points. `up`: the features that the UP function announced. `request`: the elements of the request. `before`, `after`: the rules of the session before and after it.
From: 29.244 5.2, 29.244 5.4, 29.244 5.13 -/
structure GoalSeen (goals : List RuleGoal) where
  goal : RuleGoal
  ids : List Nat := []
  value : Octets := []
  establishes : Bool := false
  on : List Interface := [.n4]
  up : Octets := []
  request : Elements := []
  before : List SessionRule := []
  after : List SessionRule
deriving DecidableEq
def goalsSeen (goals : List RuleGoal) (s : PfcpStep) : List (GoalSeen goals) := match s.happens with
  | .acts n (.wants g ids value) => if !goals.contains g then [] else match (s.before.node n).lastSent with
    | some m => ((s.before.contentAsked m).map fun c =>
        let first := m.message.is .sessionEstablishmentRequest
        let waits := (s.before.waiting.get? (requestKey m)).any fun q => q.2.number == m.number
        let old := if first then [] else if waits then ((s.before.contentFor m).map (·.rules)).getD [] else c.previous
        ⟨g, ids, value, first, s.before.interfaces m.source m.target, ((s.before.toldBy m.target m.source).features).getD [], m.message.all, old, c.rules⟩).toList
    | none => []
  | _ => []
/-- There are PDRs concerned, the session has them, and each satisfies `f`. -/
def GoalSeen.eachPdr {goals : List RuleGoal} (x : GoalSeen goals) (f : SessionRule → Bool) : Bool := !x.ids.isEmpty && x.ids.all fun i => (ruleWith x.after 1 i).any f
def GoalSeen.eachPdrHas {goals : List RuleGoal} (x : GoalSeen goals) (type : Nat) : Bool := x.eachPdr fun p => (detection x.after p).has type
def GoalSeen.eachFar {goals : List RuleGoal} (x : GoalSeen goals) (f : SessionRule → Bool) : Bool := x.eachPdr fun p => (farsOf x.after p).any f
def GoalSeen.eachQer {goals : List RuleGoal} (x : GoalSeen goals) (f : Elements → Bool) : Bool := x.eachPdr fun p => (qersOf x.after p).any fun q => f q.elements
def GoalSeen.eachUrr {goals : List RuleGoal} (x : GoalSeen goals) (f : Elements → Bool) : Bool := x.eachPdr fun p => (urrsOf x.after p).any fun u => f u.elements
/-- PDR `n` of the ones concerned, from 0. -/
def GoalSeen.pdr {goals : List RuleGoal} (x : GoalSeen goals) (n : Nat) : Option SessionRule := x.ids[n]?.bind (ruleWith x.after 1)
def GoalSeen.epc {goals : List RuleGoal} (x : GoalSeen goals) : Bool := x.on.any fun i => i == .sxa || i == .sxb || i == .sxc

/-! ## Rules that a request brings -/

/-- A rule that a message creates or updates. `carrier`: the kind of this message, also a PFCP Session Report Response for a BAR. `created`: it is new. `on`: the reference points. `up`: the features that the UP function announced; `none`: not known. `sent`: the elements that the message gives for it; `rule`: all those that it has then. `session`: the rules of the session after the message. `id`: the ID of the rule, which is in none of the lists of elements.
From: 29.244 5.2.1 -/
structure RuleGiven where
  carrier : MessageKind := .sessionEstablishmentRequest
  created : Bool := true
  on : List Interface := [.n4]
  up : Option Octets := some []
  sent : Elements
  rule : Elements
  session : List SessionRule := []
  id : Nat := 0
deriving DecidableEq
/-- A PDR without what its Traffic Endpoints say. -/
def RuleGiven.pdi (x : RuleGiven) : Elements := x.rule.inside 2
def RuleGiven.epc (x : RuleGiven) : Bool := x.on.any fun i => i == .sxa || i == .sxb || i == .sxc
def RuleGiven.fiveG (x : RuleGiven) : Bool := x.on.any fun i => i == .n4 || i == .n4mb
/-- The UP function announced the feature, or it is not known what it announced. -/
def RuleGiven.supports (x : RuleGiven) (f : UpFeature) : Bool := x.up.all (upHas · f)
/-- The rules of one kind, by the IE type that creates it, that a message gives. -/
def rulesGiven (kind : Nat) (s : PfcpStep) : List RuleGiven := match s.happens with
  | .passes m _ =>
    if m.message.is .sessionReportResponse then
      if kind != 85 then [] else ((m.message.all).contents 12).map fun o =>
        let all := elementsOf o; let l := all.filter (·.1 != 88)
        ⟨.sessionReportResponse, false, s.before.interfaces m.source m.target, s.before.featuresOf .up m.source m.target, l, l, [], number ((all.first 88).getD [])⟩
    else if !isRequest m.message then [] else
      let l := m.message.all
      let first := m.message.is .sessionEstablishmentRequest
      let created := (rulesBy (·.create) l).filter (·.kind == kind)
      let changed := if first then [] else (rulesBy (·.update) l).filter (·.kind == kind)
      if created.isEmpty && changed.isEmpty then [] else
        let after := rulesAfter (if first then [] else ((s.before.contentFor m).map (·.rules)).getD []) l
        let on := s.before.interfaces m.source m.target
        let up := s.before.featuresOf .up m.source m.target
        let which : MessageKind := if first then .sessionEstablishmentRequest else .sessionModificationRequest
        created.map (fun r => ⟨which, true, on, up, r.elements, r.elements, after, r.id⟩)
          ++ changed.filterMap fun r => (ruleWith after kind r.id).map fun a => ⟨which, false, on, up, r.elements, a.elements, after, r.id⟩
  | _ => []

/-- A rule of one kind that a message creates or updates. `kind`: the IE type that creates it.
From: 29.244 5.2.1
Differs: FiveG.Pfcp.RuleGiven, which does not say the kind of the rule -/
structure RuleAsked (kind : Nat) where
  given : RuleGiven
deriving DecidableEq
def rulesAsked (kind : Nat) (s : PfcpStep) : List (RuleAsked kind) := (rulesGiven kind s).map (⟨·⟩)

/-- Something optional in a rule that a message creates or updates. `taken`: the message gives it.
From: 29.244 5.2.2.2.1, 29.244 5.2.3.1, 29.244 5.2.4.2, 29.244 5.2.7.1 -/
structure OptionTaken (α : Type) where
  option : α
  taken : Bool
  given : RuleGiven
deriving DecidableEq
/-- Each option of `all` for each rule of this kind, with `taken` read from what the message gives. -/
def optionsTaken {α : Type} (kind : Nat) (all : List α) (taken : α → RuleGiven → Bool) (s : PfcpStep) : List (OptionTaken α) := (rulesGiven kind s).flatMap fun g => all.map fun o => ⟨o, taken o g, g⟩

/-! ## Whole requests -/

/-- A request that creates or modifies the rules of a PFCP session. `establishes`: it establishes the session. `on`, `up`: as in `RuleGiven`. `request`: its elements. `before`, `after`: the rules of the session before and after it.
From: 29.244 5.2.1 -/
structure SessionAsked where
  establishes : Bool := false
  on : List Interface := [.n4]
  up : Option Octets := some []
  request : Elements := []
  before : List SessionRule := []
  after : List SessionRule
deriving DecidableEq
def sessionsAsked (s : PfcpStep) : List SessionAsked := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else
    let l := m.message.all; let first := m.message.is .sessionEstablishmentRequest
    match if first then some [] else (s.before.contentFor m).map (·.rules) with
    | some old => [⟨first, s.before.interfaces m.source m.target, s.before.featuresOf .up m.source m.target, l, old, rulesAfter old l⟩]
    | none => []
  | _ => []

/-! ## What a function does with rules -/

/-- What a function does with rules, among `deeds`, and in which circumstances.
From: 29.244 5.2, 29.244 5.4, 29.244 5.13 -/
structure Handling (deeds : List RuleDeed) where
  deed : RuleDeed
  known : List Circumstance := []
  done : Bool
deriving DecidableEq
def handlings (deeds : List RuleDeed) (s : PfcpStep) : List (Handling deeds) := match s.happens with
  | .acts _ (.handles d k b) => if deeds.contains d then [⟨d, k, b⟩] else []
  | _ => []
/-- The circumstances that the table gives for the deed. -/
def Handling.calledFor {deeds : List RuleDeed} (x : Handling deeds) (table : List (RuleDeed × List Circumstance)) : Bool := table.any fun t => t.1 == x.deed && t.2.any x.known.contains

end FiveG.Pfcp
