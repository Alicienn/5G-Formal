import FiveG.NrRrc.Events

/-! How a course of events is read: what is known of a node when something happens to it, and the situations that the watches of NR RRC find. No rule demands that a node agrees with this file. -/
namespace FiveG.NrRrc
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (unpack)
open FiveG.Nas (Act Saying isUe isNetwork)

/-- No act: the cause of a deed that came before any cause. -/
def noAct : Act := { verb := "" }

/-- One deed of a node, done or not, with what was known when its cause came.
`deed`: the deed, whole. `done`: it was done; otherwise it was omitted, or, for the submission of a message of `ueMessages`, not written before the next cause.
`cause`: the last cause, whole; `message`: the RRC message that it brought, if it brought one. `known`: the facts when the cause came, those that the reader keeps included.
`values`: the stored values then. `answered`: the last RRC message that the node had submitted before the cause. `pending`: the last RRC message that it had received before the cause, `since` the time when it came.
`earlier`: the deeds done since the cause, before this one, the first first. `sent`: the message of the deed, when it is a submission. `time`: of the deed.
`deeds`: the deeds that the rules on this type are about, each without what it is about (`kind`); a watch only finds those.
From: none, it is what the events say of one deed -/
structure RrcDeed (deeds : List Act) where
  deed : Act
  done : Bool := true
  cause : Act := noAct
  message : RrcMessage := {}
  known : List Act := []
  values : List (String × String) := []
  answered : RrcMessage := {}
  pending : RrcMessage := {}
  since : Nat := 0
  earlier : List Act := []
  sent : RrcMessage := {}
  time : Nat := 0
deriving DecidableEq

def RrcDeed.is {l : List Act} (x : RrcDeed l) (a : Act) : Bool := x.known.contains a
def RrcDeed.isNot {l : List Act} (x : RrcDeed l) (a : Act) : Bool := !x.known.contains a
/-- The cause was the reception of a message of this name. -/
def RrcDeed.got {l : List Act} (x : RrcDeed l) (name : String) : Bool := x.cause.verb == (receivesRrc {}).verb && x.message.name == name
/-- The cause was the reception of one of these messages. -/
def RrcDeed.gotOne {l : List Act} (x : RrcDeed l) (names : List String) : Bool := x.cause.verb == (receivesRrc {}).verb && names.contains x.message.name
/-- A fact cannot be known and not known. -/
theorem RrcDeed.notBoth {l : List Act} (x : RrcDeed l) (a : Act) (h : x.is a = true) (k : x.isNot a = true) : False := by
  simp [RrcDeed.isNot, RrcDeed.is] at h k; exact k h

/-- The last message submitted before the cause, which a message received answers, has this name. -/
def RrcDeed.answers {l : List Act} (x : RrcDeed l) (names : List String) : Bool := names.contains x.answered.name
/-- The cause is this act, whatever it is about. -/
def RrcDeed.after {l : List Act} (x : RrcDeed l) (a : Act) : Bool := x.cause.verb == a.verb && x.cause.name == a.name && x.cause.value == a.value
/-- The deed is this one, whatever it is about. -/
def RrcDeed.isDeed {l : List Act} (x : RrcDeed l) (a : Act) : Bool := x.deed.verb == a.verb && x.deed.name == a.name && x.deed.value == a.value
/-- The deed is the submission of a message of this name. -/
def RrcDeed.submits {l : List Act} (x : RrcDeed l) (name : String) : Bool := x.deed.verb == (submitsRrc {}).verb && x.deed.name == name
/-- One of these deeds was done earlier, since the cause. -/
def RrcDeed.didEarlier {l : List Act} (x : RrcDeed l) (a : Act) : Bool := x.earlier.contains a
def RrcDeed.value {l : List Act} (x : RrcDeed l) (name : String) : Option String := x.values.lookup name
def RrcDeed.runs {l : List Act} (x : RrcDeed l) (timer : String) : Bool := x.known.any fun a => a.verb == (timerRuns "").verb && a.name == timer
def RrcDeed.inState {l : List Act} (x : RrcDeed l) (s : String) : Bool := x.is (FiveG.NrIdle.inRrc s)

/-- The submission of a message of this name, as it is listed among the deeds of a rule. -/
def submission (name : String) : Act := { verb := (submitsRrc {}).verb, name := name }

/-- To write a situation shortly: this deed, because this message was received, with these facts. -/
def sentBy (deed : Act) : RrcMessage := if deed.verb == (submitsRrc {}).verb then unpack deed.about else {}
def gets {l : List Act} (m : RrcMessage) (deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l := { deed := deed, done := done, cause := receivesRrc m, message := m, known := known, sent := sentBy deed }
/-- The same, because of this cause, which is not a message. -/
def upon {l : List Act} (cause : Act) (deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l := { deed := deed, done := done, cause := cause, known := known, sent := sentBy deed }

/-- What is known of a node. `facts`: what holds. `cause`, `message`, `known`, `values`, `answered`, `pending`, `since`: as in `RrcDeed`, for the cause being read. `earlier`: the deeds of this cause so far, the last first. `submitted`: the names of the messages submitted since the cause.
`sent`, `received`, `receivedAt`: the last message submitted, the last received and when. `ue`: the node is a UE.
From: none, it is the memory of the reader of a course of events -/
structure RrcNode where
  ue : Bool := true
  facts : List Act := []
  values : List (String × String) := []
  sent : RrcMessage := {}
  received : RrcMessage := {}
  receivedAt : Nat := 0
  cause : Act := noAct
  message : RrcMessage := {}
  known : List Act := []
  knownValues : List (String × String) := []
  answered : RrcMessage := {}
  pending : RrcMessage := {}
  since : Nat := 0
  earlier : List Act := []
  submitted : List String := []
  open_ : Bool := false

/-- The situation of a deed of the node now. -/
def RrcNode.occasion (n : RrcNode) (a : Act) (done : Bool) (t : Nat) : RrcDeed [] :=
  { deed := a, done := done, cause := n.cause, message := n.message, known := n.known, values := n.knownValues, answered := n.answered, pending := n.pending, since := n.since, earlier := n.earlier.reverse,
    sent := if a.verb == (submitsRrc {}).verb then unpack a.about else {}, time := t }

/-- The end of a cause: the messages of `ueMessages` that a UE did not submit since. -/
def RrcNode.close (n : RrcNode) (t : Nat) : List (RrcDeed []) :=
  if !n.open_ || !n.ue then [] else (ueMessages.filter fun m => !n.submitted.contains m).map fun m => n.occasion (submitsNamed m) false t

def RrcNode.hear (n : RrcNode) (t : Nat) (s : Saying) (a : Act) : RrcNode := match s with
  | .cause =>
    let m : RrcMessage := if a.verb == (receivesRrc {}).verb then unpack a.about else {}
    let facts := afterCause n.facts a
    { n with
      cause := a, message := m, known := n.facts, knownValues := n.values, answered := n.sent, pending := n.received, since := n.receivedAt, earlier := [], submitted := [], open_ := true,
      facts := facts, received := if m.name == "" then n.received else m, receivedAt := if m.name == "" then n.receivedAt else t }
  | .deed =>
    let n := { n with facts := afterDeed n.facts a, earlier := a :: n.earlier }
    if a.verb == (submitsRrc {}).verb then { n with sent := unpack a.about, submitted := a.name :: n.submitted }
    else if a.verb == (setsValue "" "").verb then { n with values := setValue n.values a.name a.value } else n
  | .fact => if a.verb == (hasValue "" "").verb then { n with values := setValue n.values a.name a.value } else { n with facts := putFact n.facts a }
  | .noFact => { n with facts := n.facts.filter (· != a) }
  | .settled => { n with open_ := false }
  | .omission => n

/-- What is known of each node that is a UE or a network. -/
def replaceNode (l : List (String × RrcNode)) (node : String) (p : RrcNode) : List (String × RrcNode) := match l with
  | [] => [(node, p)]
  | (n, q) :: r => if n == node then (n, p) :: r else (n, q) :: replaceNode r node p

/-- The situations of each event, with its number; the list of the results is built backwards. -/
def scanRrc : List Event → List (String × RrcNode) → Nat → List (Nat × RrcDeed []) → List (Nat × RrcDeed [])
  | [], l, last, found => ((l.flatMap fun (_, p) => p.close last).foldl (fun r x => (last, x) :: r) found).reverse
  | .packet _ :: es, l, last, found => scanRrc es l last found
  | .inside n t node verb o :: es, l, last, found => match FiveG.Nas.Act.read verb o with
    | none => scanRrc es l last found
    | some (s, a) => match l.lookup node with
      | none => scanRrc es (if s == .fact && (a == isUe || a == isNetwork) then (node, { ue := a == isUe }) :: l else l) last found
      | some p =>
        let closing := if s == .cause || s == .settled then p.close t else []
        let own := if s == .deed || s == .omission then [p.occasion a (s == .deed) t] else []
        let q := p.hear t s a
        scanRrc es (replaceNode l node q) n ((closing ++ own).foldl (fun r x => (n, x) :: r) found)

/-- The same situation, for rules about other deeds. -/
def RrcDeed.retag {l : List Act} (m : List Act) (x : RrcDeed l) : RrcDeed m :=
  { deed := x.deed, done := x.done, cause := x.cause, message := x.message, known := x.known, values := x.values, answered := x.answered, pending := x.pending, since := x.since,
    earlier := x.earlier, sent := x.sent, time := x.time }

/-- Every deed of every node that is one of `deeds`, done or not, with its situation. All watches of NR RRC read with it. -/
def rrcDeeds (deeds : List Act) (es : List Event) : List (Nat × RrcDeed deeds) :=
  (scanRrc es [] 0 []).filterMap fun (n, x) => if deeds.contains (FiveG.NrIdle.kind x.deed) then some (n, x.retag deeds) else none

example : rrcDeeds [] [] = [] := rfl

end FiveG.NrRrc
