import FiveG.NetworkSelection.Order

/-! How a course of events is read when a PLMN is chosen: what is remembered of each phone, and the situations that the watches of 23.122 find. The rules on one deed use `occasions` of 38.304. No rule demands that a phone agrees with this file. -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs unpack)
open FiveG.Nas FiveG.NrIdle

/-- What is known of a phone that selects a network. `phone`: what 38.304 remembers too. `sim`: nothing is judged before its files are said. `procedure`: the one that began last; `tried`: the combinations attempted since. `previous`: the one selected before the user reselection.
From: none, it is the memory of the reader of a course of events -/
structure Seeker where
  phone : Phone := {}
  sim : Option SimLists := none
  me : MeLists := {}
  offers : List Offer := []
  serving : Option Combination := none
  previous : Option Combination := none
  disaster : Option Octets := none
  procedure : String := automaticSelection
  tried : List Combination := []

def Seeker.view (s : Seeker) : Option View := s.sim.map fun sim => { sim, me := s.me, nas := s.phone.lists, facts := s.phone.facts, offers := s.offers, serving := s.serving, disaster := s.disaster }

/-- An element is put in a list where it may already be. -/
def putIn {α : Type} [BEq α] (a : α) (l : List α) : List α := if l.contains a then l else a :: l
/-- The ME puts something in one of its lists, takes it out, or empties the list. -/
def MeLists.add (m : MeLists) (list : String) (o : Octets) : MeLists :=
  if list = restrictedTechnologies then { m with restricted := putIn (unpack o) m.restricted }
  else if list = plmnsAtPlace then { m with placed := putIn ⟨unpack o, false, false⟩ m.placed }
  else if list = lspPlmnsAtPlace then { m with placed := putIn ⟨unpack o, true, false⟩ m.placed }
  else if list = abortedBySor then { m with aborted := putIn o m.aborted }
  else { m with listed := putIn (list, o) m.listed }
def MeLists.remove (m : MeLists) (list : String) (gone : Octets → Bool) : MeLists :=
  let away (c : Combination) : Bool := gone (Packs.pack c)
  if list = restrictedTechnologies then { m with restricted := m.restricted.filter (!away ·) }
  else if list = plmnsAtPlace then { m with placed := m.placed.filter fun e => e.lsp || !away e.combination }
  else if list = lspPlmnsAtPlace then { m with placed := m.placed.filter fun e => !e.lsp || !away e.combination }
  else if list = abortedBySor then { m with aborted := m.aborted.filter (!gone ·) }
  else { m with listed := m.listed.filter fun e => e.1 != list || !gone e.2 }

def Seeker.holds (s : Seeker) (t : Nat) (a : Act) : Seeker := match a.verb with
  | "has a SIM with the files" => { s with sim := some (unpack a.about) }
  | "has an ME with the lists" => { s with me := unpack a.about }
  | "finds available the combinations" => { s with offers := unpack a.about }
  | "is served by the combination" => { s with serving := some (unpack a.about) }
  | "had selected before" => { s with previous := some (unpack a.about) }
  | _ => { s with phone := s.phone.hear t .fact a }
def Seeker.did (s : Seeker) (t : Nat) (a : Act) : Seeker := match a.verb with
  | "begins the selection procedure" => { s with procedure := a.name, tried := [] }
  | "selects and attempts registration" => { s with tried := putIn (unpack a.about) s.tried }
  | "determines as PLMN with disaster condition" => { s with disaster := some a.about }
  | "adds to the list" => if a.about.isEmpty then s else { s with me := s.me.add a.name a.about }
  | "removes from the list" => if a.about.isEmpty then s else { s with me := s.me.remove a.name (· == a.about) }
  | "deletes" => { s with me := s.me.remove a.name fun _ => true }
  | _ => { s with phone := s.phone.hear t .deed a }
def Seeker.hear (s : Seeker) (t : Nat) (saying : Saying) (a : Act) : Seeker := match saying with
  | .fact => s.holds t a
  | .deed => s.did t a
  | .cause => if a == switchedOn then { phone := s.phone.hear t .cause a, sim := s.sim, me := s.me } else { s with phone := s.phone.hear t .cause a }
  | _ => { s with phone := s.phone.hear t saying a }

/-- One deed of a phone, done or omitted, with what was known of the phone before.
From: none, it is one step in the reading of a course of events -/
structure SeekerStep where
  act : Act
  done : Bool
  seeker : Seeker
  view : View

def remember : List (String × Seeker) → String → Seeker → List (String × Seeker)
  | [], node, s => [(node, s)]
  | (n, q) :: r, node, s => if n == node then (n, s) :: r else (n, q) :: remember r node s
/-- The situations that `f` finds in each deed, done or omitted, of a phone whose SIM is known, with the number of the event. The results are built backwards. -/
def seek {α : Type} (f : SeekerStep → List α) : List Event → List (String × Seeker) → List (Nat × α) → List (Nat × α)
  | [], _, found => found.reverse
  | .packet _ :: es, l, found => seek f es l found
  | .inside n t node verb o :: es, l, found => match Act.read verb o with
    | none => seek f es l found
    | some (saying, a) => match l.lookup node with
      | none => seek f es (if saying == .fact && a == isUe then (node, {}) :: l else l) found
      | some s => seek f es (remember l node (s.hear t saying a)) (match s.view with
        | some view => if saying == .deed || saying == .omission then (f ⟨a, saying == .deed, s, view⟩).foldl (fun r x => (n, x) :: r) found else found
        | none => found)

/-! ## Situations -/

/-- The phone selects this combination and attempts registration on it, in this procedure. `tried`: those attempted before, since the procedure began. `previous`: the previously selected combination.
From: 23.122 4.4.3.1.1, 23.122 4.4.3.2.1 -/
structure SelectionAttempt where
  view : View
  procedure : String := automaticSelection
  combination : Combination
  tried : List Combination := []
  previous : Option Combination := none
deriving DecidableEq
def SelectionAttempt.offer (x : SelectionAttempt) : Option Offer := x.view.offers.find? (·.combination == x.combination)
def attemptsSeen (es : List Event) : List (Nat × SelectionAttempt) :=
  seek (fun s => if s.done && s.act.verb == "selects and attempts registration" then [⟨s.view, s.act.name, unpack s.act.about, s.seeker.tried, s.seeker.previous⟩] else []) es [] []

/-- An available combination that the phone considers as a candidate in this procedure, or does not.
From: 23.122 4.4.3.1.1, 23.122 3.1 -/
structure Candidate where
  view : View
  procedure : String := automaticSelection
  offer : Offer
  considered : Bool
deriving DecidableEq
/-- An attempt says that its combination was considered. -/
def candidatesSeen (es : List Event) : List (Nat × Candidate) := seek (fun s =>
  let found (procedure : String) (done : Bool) : List Candidate := ((s.view.offers.find? (·.combination == unpack s.act.about)).map fun o => ⟨s.view, procedure, o, done⟩).toList
  if s.act.verb == "considers as a candidate the combination" then found s.seeker.procedure s.done
  else if s.done && s.act.verb == "selects and attempts registration" && s.act.name != rlosSelection then found s.act.name true else []) es [] []

/-- What the phone takes a PLMN, or a PLMN in one access technology, to be: this standing (`taken`) or not.
From: 23.122 1.2 -/
structure Standing where
  view : View
  standing : String
  combination : Combination
  taken : Bool
deriving DecidableEq
def standingsSeen (es : List Event) : List (Nat × Standing) := seek (fun s => if s.act.verb == "takes the PLMN as" then [⟨s.view, s.act.name, unpack s.act.about, s.done⟩] else []) es [] []

/-- The phone determines a PLMN to be the one with disaster condition: by the lists that are broadcast, or by the disaster related indication.
From: 23.122 4.4.3.1.1 -/
structure Determination where
  view : View
  plmn : Octets
  byList : Bool
deriving DecidableEq
def determinationsSeen (es : List Event) : List (Nat × Determination) := seek (fun s => if s.done && s.act.verb == "determines as PLMN with disaster condition" then [⟨s.view, s.act.about, s.act.value == "by the list"⟩] else []) es [] []

/-- The list of combinations shown to the user in manual mode, in its order.
From: 23.122 4.4.3.1.2 -/
structure Presentation where
  view : View
  shown : List Combination
deriving DecidableEq
def presentationsSeen (es : List Event) : List (Nat × Presentation) := seek (fun s => if s.done && s.act.verb == "presents to the user the combinations" then [⟨s.view, unpack s.act.about⟩] else []) es [] []

/-- The phone presents a PLMN in NG-RAN or satellite NG-RAN to the user with this CAG-ID, or without any, or does not.
From: 23.122 4.4.3.1.2 -/
structure CagPresentation where
  view : View
  offer : Offer
  cag : Option Nat := none
  shown : Bool
deriving DecidableEq
def cagsSeen (es : List Event) : List (Nat × CagPresentation) := seek (fun s =>
  if s.act.verb != "presents to the user with the CAG-ID" then [] else
    let x : Combination × Option Nat := unpack s.act.about
    ((s.view.offers.find? (·.combination == x.1)).map fun o => ⟨s.view, o, x.2, s.done⟩).toList) es [] []

/-- For access to RLOS, the phone selects a PLMN (`none`: it does not select any), or shows these PLMNs to the user.
From: 23.122 4.4.3.1.1, 23.122 4.4.3.1.2 -/
structure RlosChoice where
  view : View
  chosen : Option Combination
deriving DecidableEq
def rlosChoicesSeen (es : List Event) : List (Nat × RlosChoice) := seek (fun s =>
  if s.act.verb == "selects and attempts registration" && s.act.name == rlosSelection && s.done then [⟨s.view, some (unpack s.act.about)⟩]
  else if s.act == begins rlosSelection && !s.done then [⟨s.view, none⟩] else []) es [] []
/-- The PLMNs shown to the user for access to RLOS, in their order.
From: 23.122 4.4.3.1.2
Differs: FiveG.NetworkSelection.Presentation, the PLMNs shown for normal service -/
structure RlosPresentation where
  view : View
  shown : List Combination
deriving DecidableEq
def rlosPresentationsSeen (es : List Event) : List (Nat × RlosPresentation) := seek (fun s => if s.done && s.act.verb == "presents to the user for access to RLOS" then [⟨s.view, unpack s.act.about⟩] else []) es [] []

/-- The deeds of one verb that carry all their numbers: these are complete in themselves. -/
def carried {α : Type} [Packs α] (verb : String) (es : List Event) : List (Nat × α) := es.filterMap fun
  | .inside n _ _ v o => if v != verb then none else (Act.read v o).bind fun (s, a) => if s == .deed then some (n, unpack a.about) else none
  | .packet _ => none

end FiveG.NetworkSelection
