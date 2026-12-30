import FiveG.Pfcp.NodeTables

/-! Which information elements the PFCP node related messages carry (29.244 7.4), stated once over all the tables of `NodeTables.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-- One row of a table, held against a message or a grouped element that a node sends. `place`: which row, from 0. `interfaces`: the reference points between the two nodes. `elements`: what is there. `truths`: the conditions of which it is known whether they are met. `rejects`: the message is a response that rejects its request. `stops`: the grouped element is empty, with a null length that says to stop something. `asSaid`: whether the elements of this row say what the table wants there.
From: 29.244 7.4.1, 29.244 7.2.3.2 -/
structure RowUse where
  container : Container
  place : Nat
  interfaces : List Interface := [.n4]
  elements : Elements := []
  truths : List (Condition × Bool) := []
  rejects : Bool := false
  stops : Bool := false
  asSaid : Option Bool := none

def RowUse.row (x : RowUse) : Option ElementRow := x.container.rows[x.place]?
/-- The Node Type of an FQ-CSID: the octet after the address and the CSIDs. -/
def nodeTypeOf (csid : Octets) : Option Nat :=
  let first := (csid.getD 0 0).toNat
  (csid[1 + (if first / 16 = 1 then 16 else 4) + 2 * (first % 16)]?).map fun o => o.toNat % 16
/-- The elements of the row. -/
def RowUse.found (x : RowUse) (r : ElementRow) : Elements := x.elements.filter fun e => e.1 = r.type && (r.nodeType.isNone || nodeTypeOf e.2 == r.nodeType)
def RowUse.has (x : RowUse) (r : ElementRow) : Bool := !(x.found r).isEmpty
/-- The table has an X for a reference point between the two nodes. -/
def RowUse.applicable (x : RowUse) (r : ElementRow) : Bool := x.interfaces.any r.on.contains
def RowUse.truth (x : RowUse) (c : Condition) : Option Bool := (x.truths.find? (·.1 = c)).map (·.2)
/-- At least one is met; `none` when that is not known. -/
def anyOf : List (Option Bool) → Option Bool
  | [] => some false
  | a :: l => match a, anyOf l with | some true, _ | _, some true => some true | some false, b => b | none, _ => none
def allOf : List (Option Bool) → Option Bool
  | [] => some true
  | a :: l => match a, allOf l with | some false, _ | _, some false => some false | some true, b => b | none, _ => none
/-- Whether the condition of a row is met; `none` when that is not known. -/
def RowUse.meets (x : RowUse) (c : List (List Condition)) : Option Bool := allOf (c.map fun l => anyOf (l.map x.truth))

/-! ## Finding them in a course -/

/-- What the message, the nodes and the facts tell of a condition. -/
def truthOf (s : PfcpNet) (m : Travelling) (now beside : Elements) (c : Condition) : Option Bool :=
  match c with
  | .sentBy side => (s.side m.source m.target).map (· == side)
  | .senderSupportsAFeature => (s.node m.source).config.map fun c => c.features.any (· != 0)
  | .cpAnnounces f => s.cpAnnounces m.source m.target f now
  | .upAnnounces f => s.upAnnounces m.source m.target f now
  | .partiallyAccepted => m.message.cause.map (· == 3)
  | .rejected => m.message.cause.map (64 ≤ ·)
  | .rejectedForMissingOrFaultyElement => m.message.cause.bind fun n => if n = 66 || n = 67 || n = 69 then some true else if n < 64 then some false else none
  | .flag type bit => (beside.first type).map (bitOf · 1 bit)
  | .without type => some (beside.first type).isNone
  | .told f => (s.node m.source).knows f

/-- The grouped elements of these tables. -/
def groupTypes : List Nat := [58, 59, 397, 183, 233, 203, 238, 355, 378, 267, 102, 187, 205, 239, 240, 315, 356, 290, 51, 54]
/-- The grouped elements in these elements, and in them; the second value: with a null length. `fuel` bounds the depth. -/
def groupsIn : Nat → Elements → List (Container × Elements)
  | 0, _ => []
  | fuel + 1, l => l.flatMap fun e => if groupTypes.contains e.1 then let inside := elementsOf e.2; (.group e.1, inside) :: groupsIn fuel inside else []
/-- The message and its grouped elements. -/
def containersOf (m : Message) : List (Container × Elements) :=
  match m.kind? with
  | none => []
  | some k => (.message k, m.all) :: if m.nodeRelated then groupsIn 3 m.all else groupsIn 1 (m.all.filter fun e => e.1 = 51 || e.1 = 54)
def stopsByNullLength (m : Message) (c : Container) (l : Elements) : Bool := m.is .associationUpdateRequest && (l.isEmpty && [Container.group 203, .group 238, .group 355].contains c || c == .group 355 && l.all (·.1 == 377))

/-- What is known of the element itself: the Node ID, the start time and the features are those of the configuration, or else what the node said before; a start time may grow. -/
def knownContent (s : PfcpNet) (m : Travelling) (r : ElementRow) (o : Octets) : Option Bool :=
  let c := (s.node m.source).config; let t := s.toldBy m.source m.target
  if r.name = "Node ID" then (c.map fun c => o == c.nodeId).or (if s.associated m.source m.target then t.nodeId.map (· == o) else none)
  else if r.name = "Recovery Time Stamp" then (c.map fun c => number o == c.startTime).or (t.startTime.map (· ≤ number o))
  else if r.name = "UP Function Features" || r.name = "CP Function Features" then c.map fun c => o == c.features
  else none

def rowUses (s : PfcpNet) (m : Travelling) (say : ElementRow → RowUse → Option Bool) : List RowUse :=
  let now := m.message.all
  (containersOf m.message).flatMap fun (c, l) => c.rows.zipIdx.map fun (r, i) =>
    let x : RowUse := {
      container := c, place := i, interfaces := s.interfaces m.source m.target, elements := l
      truths := (r.when.flatten ++ r.only.flatten).filterMap fun k => (truthOf s m now l k).map (k, ·)
      rejects := m.message.cause.any (64 ≤ ·), stops := stopsByNullLength m.message c l }
    { x with asSaid := say r x }

/-- Each row, for each message sent. A message of another version, or whose octets are not elements to the end, is left out. -/
def sentRows (s : PfcpStep) : List RowUse := match s.happens with
  | .passes m _ =>
    let o := (m.message.field .elements).getD []
    if m.message.version != 1 || !elementsFit o.length o then [] else rowUses s.before m fun r x => ((x.found r).head?).bind fun e => knownContent s.before m r e.2
  | _ => []
/-- The rows of which the sender says whether they are as the table wants. -/
def toldRows (s : PfcpStep) : List RowUse := match s.happens with
  | .acts n (.elementTrue type b) => match (s.before.node n).lastSent with
    | some m => (rowUses s.before m fun _ _ => some b).filter fun x => x.row.any fun r => r.type = type && x.has r
    | none => []
  | _ => []

/-! ## The rules -/

/-- A mandatory element is there. A response that rejects its request needs only its Cause and its Node ID (7.2.3.2), and a grouped element that says to stop, with a null length or, for one instance of the N6 delay measurement, with its ID alone, needs nothing more. -/
abbrev mandatoryElementsPresent : Rule RowUse where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩, ⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "7.2.3.2"⟩, ⟨"29.244", "7.4.2.1"⟩, ⟨"29.244", "7.4.2.2"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.4.5"⟩, ⟨"29.244", "7.4.4.6"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.1.2"⟩, ⟨"29.244", "7.4.5.1.3"⟩, ⟨"29.244", "7.4.5.1.4"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.6"⟩, ⟨"29.244", "7.4.5.1.7"⟩, ⟨"29.244", "7.4.5.1.8"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "7.4.7.2"⟩, ⟨"29.244", "7.5.3.3"⟩, ⟨"29.244", "7.5.3.4"⟩, ⟨"29.244", "5.21.3.2"⟩, ⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.stops = false ∧ ∃ r ∈ x.row, r.need = .mandatory ∧ x.applicable r = true ∧ (x.rejects = true → r.name ∈ ["Cause", "Node ID"])
  demands x := ∃ r ∈ x.row, x.has r = true
  respected := { container := .message .associationReleaseRequest, place := 0, elements := [(60, [0, 10, 0, 0, 1])] }
  broken := { container := .message .associationReleaseRequest, place := 0, elements := [(96, [0, 0, 0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryElementsPresent.watch : Watch mandatoryElementsPresent where read := observe sentRows

/-- A conditional element is there when its condition is met. In a response that rejects its request, only the Offending IE is (7.2.3.2). -/
abbrev conditionalElementsPresent : Rule RowUse where
  sources := [⟨"29.244", "6.2.5.3"⟩, ⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "6.2.9.2"⟩, ⟨"29.244", "7.2.3.2"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.1.4"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.6"⟩, ⟨"29.244", "7.4.5.1.8"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.2"⟩, ⟨"29.244", "7.5.3.4"⟩, ⟨"29.244", "5.8.2"⟩, ⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := ∃ r ∈ x.row, r.need = .conditional ∧ x.applicable r = true ∧ x.meets r.when = some true ∧ (x.rejects = true → r.name = "Offending IE")
  demands x := ∃ r ∈ x.row, x.has r = true
  respected := { container := .message .nodeReportRequest, place := 3, elements := [(101, [1]), (102, [])], truths := [(.flag 101 1, true)] }
  broken := { container := .message .nodeReportRequest, place := 3, elements := [(101, [1])], truths := [(.flag 101 1, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalElementsPresent.watch : Watch conditionalElementsPresent where read := observe sentRows

/-- The UPF tells the N6 delay measurement protocols that it supports when it sets up the association, if it announces the feature, and when they change. -/
abbrev recommendedElementsPresent : Rule RowUse where
  sources := [⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "5.33.8.1"⟩]
  strength := .should
  actors := ["UPF", "UP function"]
  applies x := x.rejects = false ∧ ∃ r ∈ x.row, r.need = .recommended ∧ x.applicable r = true ∧ x.meets r.when = some true
  demands x := ∃ r ∈ x.row, x.has r = true
  respected := { container := .message .associationUpdateRequest, place := 13, elements := [(354, [1])], truths := [(.sentBy .up, true), (.told .n6ProtocolsChanged, true)] }
  broken := { container := .message .associationUpdateRequest, place := 13, truths := [(.sentBy .up, true), (.told .n6ProtocolsChanged, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedElementsPresent.watch : Watch recommendedElementsPresent where read := observe sentRows

/-- An optional element may be there; when the table gives a condition, if it is met. -/
abbrev optionalElementsPresent : Rule RowUse where
  sources := [⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "7.4.2.1"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.5.1.4"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.8"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩, ⟨"29.244", "7.2.3.2"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.rejects = false ∧ ∃ r ∈ x.row, r.need = .optional ∧ x.applicable r = true ∧ x.meets r.when = some true
  demands x := ∃ r ∈ x.row, x.has r = true
  respected := { container := .message .pfdManagementRequest, place := 1, elements := [(60, [0, 10, 0, 0, 1])] }
  broken := { container := .message .pfdManagementRequest, place := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalElementsPresent.watch : Watch optionalElementsPresent where read := observe sentRows

/-- An element for which the text leaves no other occasion is not there when this occasion is not given. -/
abbrev noElementOutsideItsCondition : Rule RowUse where
  sources := [⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "7.4.2.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := ∃ r ∈ x.row, r.only ≠ [] ∧ x.has r = true ∧ (x.meets r.only).isSome = true
  demands x := ∃ r ∈ x.row, x.meets r.only = some true
  respected := { container := .message .nodeReportRequest, place := 3, elements := [(101, [1]), (102, [])], truths := [(.flag 101 1, true)] }
  broken := { container := .message .nodeReportRequest, place := 3, elements := [(101, [2]), (102, [])], truths := [(.flag 101 1, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noElementOutsideItsCondition.watch : Watch noElementOutsideItsCondition where read := observe sentRows

/-- An element is not sent over a reference point for which the table has no X. -/
abbrev noElementWhereNotApplicable : Rule RowUse where
  sources := [⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.1.2"⟩, ⟨"29.244", "7.4.5.1.3"⟩, ⟨"29.244", "7.4.5.1.4"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.6"⟩, ⟨"29.244", "7.4.5.1.7"⟩, ⟨"29.244", "7.4.5.1.8"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "7.4.7.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.interfaces ≠ [] ∧ ∃ r ∈ x.row, x.has r = true
  demands x := ∃ r ∈ x.row, x.applicable r = true
  respected := { container := .message .nodeReportRequest, place := 5, interfaces := [.n4], elements := [(205, [])] }
  broken := { container := .message .nodeReportRequest, place := 5, interfaces := [.sxb], elements := [(205, [])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noElementWhereNotApplicable.watch : Watch noElementWhereNotApplicable where read := observe sentRows

/-- Several elements of the same type may be there where the table says so. -/
abbrev severalElementsAllowed : Rule RowUse where
  sources := [⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.1.2"⟩, ⟨"29.244", "7.4.5.1.3"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.7"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := ∃ r ∈ x.row, r.several = true ∧ x.has r = true
  demands x := ∃ r ∈ x.row, 2 ≤ (x.found r).length
  respected := { container := .group 102, place := 0, elements := [(103, [2, 10, 0, 0, 1]), (103, [2, 10, 0, 0, 2])] }
  broken := { container := .group 102, place := 0, elements := [(103, [2, 10, 0, 0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalElementsAllowed.watch : Watch severalElementsAllowed where read := observe sentRows

/-- An element that is there says what its table wants it to say. -/
abbrev elementsSayWhatTheTableWants : Rule RowUse where
  sources := [⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩, ⟨"29.244", "6.2.6.2.1"⟩, ⟨"29.244", "6.2.6.2.2"⟩, ⟨"29.244", "6.2.6.3.1"⟩, ⟨"29.244", "6.2.6.3.2"⟩, ⟨"29.244", "6.2.9.2"⟩, ⟨"29.244", "7.4.2.1"⟩, ⟨"29.244", "7.4.2.2"⟩, ⟨"29.244", "7.4.3.1"⟩, ⟨"29.244", "7.4.3.2"⟩, ⟨"29.244", "7.4.4.1.1"⟩, ⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "7.4.4.1.3"⟩, ⟨"29.244", "7.4.4.1.4"⟩, ⟨"29.244", "7.4.4.2"⟩, ⟨"29.244", "7.4.4.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "7.4.4.4"⟩, ⟨"29.244", "7.4.4.5"⟩, ⟨"29.244", "7.4.4.6"⟩, ⟨"29.244", "7.4.5.1.1"⟩, ⟨"29.244", "7.4.5.1.2"⟩, ⟨"29.244", "7.4.5.1.3"⟩, ⟨"29.244", "7.4.5.1.4"⟩, ⟨"29.244", "7.4.5.1.5"⟩, ⟨"29.244", "7.4.5.1.6"⟩, ⟨"29.244", "7.4.5.1.7"⟩, ⟨"29.244", "7.4.5.1.8"⟩, ⟨"29.244", "7.4.5.2.1"⟩, ⟨"29.244", "7.4.6.1"⟩, ⟨"29.244", "7.4.6.2"⟩, ⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "7.4.7.2"⟩, ⟨"29.244", "7.5.3.3"⟩, ⟨"29.244", "7.5.3.4"⟩, ⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := ∃ r ∈ x.row, x.has r = true ∧ x.asSaid.isSome = true
  demands x := x.asSaid = some true
  respected := { container := .message .heartbeatRequest, place := 0, elements := [(96, [0, 0, 0, 1])], asSaid := some true }
  broken := { container := .message .heartbeatRequest, place := 0, elements := [(96, [0, 0, 0, 1])], asSaid := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The Node ID, the start time and the features are compared with what is known of the sender; for the others, the sender says it. -/
def elementsSayWhatTheTableWants.watch : Watch elementsSayWhatTheTableWants where read := observe fun s => sentRows s ++ toldRows s

end FiveG.Pfcp
