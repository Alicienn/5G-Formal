import FiveG.F1ap.Statements

/-! # How the procedures of F1AP are stated (38.473 clause 8)

The courses are those of `Events.lean`, with two more events:
* `finds`: what a node that has received a message finds, and that no message shows: whether it can accept what is asked, whether a DRB of the message is established, whether it supports an IE. It holds for the last message with this name that the node received about the same thing, until the next one comes, or until the node finds the contrary: a time has passed, an event has come. What a *sender* knows is still told with `knows`, before the message.
* `omits`: a node does not send a message at a moment when it could. What it knew is told before with `knows`, as if the message came. It uses up this knowledge, as `sends` does.

**Facts with a place.** A fact without `ie` holds for the whole message. With `ie` and `place` it holds for this IE, or this item of a list, and for all that is in it.
**Support.** `"supports it"`, with the path of an IE and no place, tells whether a node supports this IE. Where the text asks for something "if supported", a row has `ifSupported`, and nothing is judged as long as the course does not say that the node supports the IE.

**What the rows of a clause say**
* `Duty`: what a node does, or with `yes := false` does not do, with a message that it has received. The strength is that of the rule over the rows. To answer with a message, or to send one later, is such a deed: `"sends F1 SETUP RESPONSE"`. The watches find it by themselves when the message is on the line; `does` with `yes := false` says that it is not sent.
* `Inclusion`: an IE that a node writes, or does not write, in a message that it sends.
* `Content` of `Statements.lean`: which values it writes in it. `Telling`: what is so when it writes it.
* `Accounting`: what is listed in one place is also listed in others, such as each DRB of a request in the response.
* `Occasion`: when a message is sent, and when it is not.

**An earlier message.** A condition can look at a message that the two nodes exchanged before about the same thing, the last one with its name. In these definitions it stands behind the IEs of the message that is judged, as a group with its name: `.top (.inside "F1 SETUP REQUEST" (.has "gNB-DU Name"))`. A course does not write it there; each watch says which messages it remembers. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue Message putNat getNat)

/-- After it has received the last message with this name about this, the node finds that the fact is so, or is not. -/
def finds (number time : Nat) (node : String) (about : Nat) (message : String) (f : KnownFact) : Event := .inside number time node ("finds: " ++ message) (putNat about ++ f.octets)
/-- The node does not send a message with this name about this, where it could. -/
def omits (number time : Nat) (node : String) (about : Nat) (message : String) : Event := .inside number time node ("omits: " ++ message) (putNat about)

/-- The facts that hold at this place of a message: those about the whole message, about the IE at the end of the path, and about what it is in. -/
def factsAt (path : List String) (place : List Nat) (l : List KnownFact) : List KnownFact := l.filter fun f => f.ie.isPrefixOf path && f.place.isPrefixOf place
/-- The node is said to support this IE. -/
def supportsIe (path : List String) (l : List KnownFact) : Bool := l.any fun f => f.what == "supports it" && f.yes && f.ie == path

/-! ## What a node does with a message -/

/-- What a node does, or does not do, with the last message with this name that it has received, and what it had found. `ies`: those of the message, and behind them the earlier messages that the watch remembers.
Differs: FiveG.UserPlane.Conduct, it has the message of F1AP and what the node found
From: 38.473 8.1 -/
structure Conduct (message : String) where
  node : String
  ies : List Ie
  found : List KnownFact := []
  deed : KnownFact
deriving DecidableEq

/-- What a node does with an IE that it receives, or with the message as a whole if `ie` is empty, when the condition holds; with `yes := false`, what it does not do.
`ifSupported`: only a node that supports the IE. `evenAbsent`: the IE need not be there; else the row speaks only of an IE that is there.
Differs: FiveG.Pfcp.Duty, it is a row of a table for F1AP; ReceiverDuty, its condition can rest on what the node has found, and it can depend on support.
From: 38.473 8.1 -/
structure Duty where
  ie : List String := []
  deed : String
  when : When := .always
  ifSupported : Bool := false
  evenAbsent : Bool := false
  yes : Bool := true
deriving DecidableEq

/-- The row is about what the node does here. -/
def Duty.calls (d : Duty) {message : String} (x : Conduct message) : Bool :=
  d.deed == x.deed.what && d.ie == x.deed.ie && (!d.ifSupported || supportsIe d.ie x.found) &&
    if d.ie == [] then d.when.holds x.ies (factsAt [] [] x.found) x.ies == some true
    else ((scopes d.ie x.ies).find? (·.1 == x.deed.place)).any fun s => (d.evenAbsent || !(lastOf d.ie s.2).isEmpty) && d.when.holds x.ies (factsAt d.ie x.deed.place x.found) s.2 == some true
/-- What these rows ask of the node, or allow it, for what it does here: to do it, or not. -/
def Conduct.asked {message : String} (x : Conduct message) (l : List Duty) : List Bool := (l.filter (·.calls x)).map (·.yes)

/-! ## What a node writes in a message -/

/-- An IE that is in a message when the condition holds, or with `yes := false` is not in it. `ifSupported`: only if the sender supports the IE. For an IE in a list, the row speaks of each item.
From: 38.473 8.1 -/
structure Inclusion where
  ie : List String
  when : When := .always
  ifSupported : Bool := false
  yes : Bool := true
deriving DecidableEq

/-- For each place where the condition holds: whether the IE is there as the row says, or is not there as the row says. What a stand-in, such as a number in the place of a group, leaves out is not judged. -/
def Inclusion.cases (c : Inclusion) {name : String} (x : MessageSent name) : List Bool :=
  if c.ifSupported && !supportsIe c.ie x.facts then [] else
    (scopes c.ie x.ies).filterMap fun (p, here) => if !(here.isEmpty && 1 < c.ie.length) && c.when.holds x.ies (factsAt c.ie p x.facts) here == some true then some ((lastOf c.ie here).isEmpty != c.yes) else none
/-- What comes out of these rows, place by place. -/
def MessageSent.includes {name : String} (x : MessageSent name) (l : List Inclusion) : List Bool := l.flatMap (·.cases x)

/-- What the sender says by an IE that it writes when the condition holds, or by the message if `ie` is empty: `fact` is so, or with `yes := false` is not.
Differs: MessageMeaning, it has a condition, which can rest on what the sender knows.
From: 38.473 8.1 -/
structure Telling where
  ie : List String := []
  fact : String
  when : When := .always
  yes : Bool := true
deriving DecidableEq

/-- For each place where the IE is, the condition holds and the sender knew whether the fact is so: whether it is as the message says. -/
def Telling.cases (t : Telling) {name : String} (x : MessageSent name) : List Bool :=
  (if t.ie == [] then [([], x.ies)] else (scopes t.ie x.ies).filter fun (_, here) => !(lastOf t.ie here).isEmpty).flatMap fun (p, here) =>
    if t.when.holds x.ies (factsAt t.ie p x.facts) here == some true then (x.facts.filter fun f => f.what == t.fact && f.ie == t.ie && f.place == p).map (·.yes == t.yes) else []
/-- What comes out of these rows, place by place. -/
def MessageSent.tells {name : String} (x : MessageSent name) (l : List Telling) : List Bool := l.flatMap (·.cases x)

/-- Each value at the end of one of the paths `each` is also at the end of one of the paths `among`, and with `once` only once. `onlyThose`: these places have no other value. The paths can begin with an earlier message. Nothing is judged without a value in `each`, but for `onlyThose`.
From: 38.473 8.1 -/
structure Accounting where
  each : List (List String)
  among : List (List String)
  once : Bool := true
  onlyThose : Bool := false
deriving DecidableEq

/-- The IEs at the end of these paths, in the order of the message, without their names: what counts is the value, or what is in it. -/
def valuesAt (ies : List Ie) (paths : List (List String)) : List Ie := paths.flatMap fun p => (scopes p ies).flatMap fun (_, here) => (lastOf p here).map fun i => .mk "" i.value i.parts
/-- There is something to account for. -/
def Accounting.speaks (a : Accounting) {name : String} (x : MessageSent name) : Bool := !(valuesAt x.ies a.each).isEmpty || (a.onlyThose && !(valuesAt x.ies a.among).isEmpty)
/-- It is as the row says. -/
def Accounting.fits (a : Accounting) {name : String} (x : MessageSent name) : Bool :=
  let l := valuesAt x.ies a.among; let e := valuesAt x.ies a.each
  e.all (fun v => if a.once then l.count v == 1 else l.contains v) && (!a.onlyThose || l.all e.contains)

/-! ## When a node sends a message -/

/-- A moment when a node sends a message with this name, or does not send it; what it knew, and the earlier messages that the watch remembers, each as a group.
From: 38.473 8.1 -/
structure SendingMoment (message : String) where
  node : String
  earlier : List Ie := []
  known : List KnownFact := []
  sent : Bool
deriving DecidableEq

/-- When the condition holds, the message is sent, or with `yes := false` is not sent.
Differs: FiveG.Ngap.Occasion, its condition is written as `When`
From: 38.473 8.1 -/
structure Occasion where
  when : When
  yes : Bool := true
deriving DecidableEq

/-- What these rows ask, or allow, at this moment: to send the message, or not. -/
def SendingMoment.asked {message : String} (x : SendingMoment message) (l : List Occasion) : List Bool := (l.filter fun o => o.when.holds x.earlier (factsAt [] [] x.known) x.earlier == some true).map (·.yes)

/-- A message of a procedure, with its IEs at the top.
From: 38.473 8.1 -/
structure Signalled (procedure : String) where
  message : String
  identifiers : List String
deriving DecidableEq

/-- The identifiers of a UE, and of an MBS session, on the F1 interface. -/
def ueIdentifiers : List String := ["gNB-CU UE F1AP ID", "gNB-DU UE F1AP ID"]
def mbsIdentifiers : List String := ["gNB-CU MBS F1AP ID", "gNB-DU MBS F1AP ID"]

/-! ## Examples made from others -/

/-- These IEs without those at the end of the path. -/
def without : List String → List Ie → List Ie
  | [], l => l
  | [n], l => l.filter (·.name != n)
  | n :: path, l => l.map fun i => if i.name != n then i else
      .mk i.name i.value (if i.parts.any (·.name == "Item") then i.parts.map fun k => .mk k.name k.value (without path k.parts) else without path i.parts)
/-- The same message without the IEs at the end of these paths. -/
def MessageSent.lacking {name : String} (x : MessageSent name) (paths : List (List String)) : MessageSent name := { x with ies := paths.foldl (fun l p => without p l) x.ies }
/-- The same message, whose sender knew the contrary of this fact. -/
def MessageSent.denying {name : String} (x : MessageSent name) (what : String) : MessageSent name := { x with facts := x.facts.map fun f => if f.what == what then { f with yes := !f.yes } else f }

/-! ## Rows that never speak together -/

/-- One of the two conditions contradicts a part of the other. -/
def When.opposes (a b : When) : Bool := a == .not b || b == .not a || match a with
  | .both x y => x.opposes b || y.opposes b
  | _ => false
/-- The two conditions contradict each other. -/
def When.excludes (a b : When) : Bool := a.opposes b || b.opposes a || match a with
  | .both x y => x.excludes b || y.excludes b
  | _ => false

theorem holds_not {top here : List Ie} {facts : List KnownFact} {w : When} (h : (When.not w).holds top facts here = some true) : w.holds top facts here ≠ some true := by
  intro k; simp [When.holds, k] at h
theorem holds_both {top here : List Ie} {facts : List KnownFact} {a b : When} (h : (When.both a b).holds top facts here = some true) : a.holds top facts here = some true ∧ b.holds top facts here = some true := by
  simp only [When.holds] at h; split at h <;> simp_all
theorem not_both_of_opposes {top here : List Ie} {facts : List KnownFact} (b : When) : ∀ a : When, a.opposes b = true → a.holds top facts here = some true → b.holds top facts here ≠ some true := by
  intro a; induction a with
  | both x y hx hy =>
    intro h k; simp only [When.opposes, Bool.or_eq_true, beq_iff_eq] at h; have ⟨k1, k2⟩ := holds_both k
    rcases h with (h | h) | h | h
    · cases h
    · intro m; rw [h] at m; exact holds_not m k
    · exact hx h k1
    · exact hy h k2
  | _ => intro h k; simp only [When.opposes, Bool.or_eq_true, beq_iff_eq, Bool.or_false] at h; rcases h with h | h
         · first | (cases h; done) | (rw [h] at k; exact holds_not k)
         · intro m; rw [h] at m; exact holds_not m k
theorem not_both {top here : List Ie} {facts : List KnownFact} (b : When) : ∀ a : When, a.excludes b = true → a.holds top facts here = some true → b.holds top facts here ≠ some true := by
  intro a; induction a with
  | both x y hx hy =>
    intro h k; simp only [When.excludes, Bool.or_eq_true] at h; have ⟨k1, k2⟩ := holds_both k
    rcases h with (h | h) | h | h
    · exact not_both_of_opposes b _ h k
    · intro m; exact not_both_of_opposes _ b h m k
    · exact hx h k1
    · exact hy h k2
  | _ => intro h k; simp only [When.excludes, Bool.or_eq_true, Bool.or_false] at h; rcases h with h | h
         · exact not_both_of_opposes b _ h k
         · intro m; exact not_both_of_opposes _ b h m k

/-- No row of the first list speaks of the same deed with the same IE as a row of the second one, unless their conditions contradict each other. -/
def dutiesApart (l k : List Duty) : Bool := l.all fun a => k.all fun b => a.deed != b.deed || a.ie != b.ie || a.when.excludes b.when
theorem Duty.not_both {a b : Duty} {message : String} {x : Conduct message} (h : (a.deed != b.deed || a.ie != b.ie || a.when.excludes b.when) = true) (ha : a.calls x = true) : b.calls x ≠ true := by
  intro hb; simp only [Duty.calls, Bool.and_eq_true, beq_iff_eq] at ha hb
  obtain ⟨⟨⟨a1, a2⟩, _⟩, a3⟩ := ha; obtain ⟨⟨⟨b1, b2⟩, _⟩, b3⟩ := hb
  have e : a.when.excludes b.when = true := by simpa [a1, b1, a2, b2] using h
  rw [a2] at a3; rw [b2] at b3
  split at a3
  · rename_i c; rw [ite_eq_left c] at b3; exact FiveG.F1ap.not_both _ _ e (by simpa using a3) (by simpa using b3)
  · rename_i c; rw [ite_eq_right c] at b3
    cases hs : (scopes x.deed.ie x.ies).find? (·.1 == x.deed.place) with
    | none => simp [hs] at a3
    | some s => simp only [hs, Option.any_some, Bool.and_eq_true, beq_iff_eq] at a3 b3; exact FiveG.F1ap.not_both _ _ e a3.2 b3.2
/-- A filter that keeps something keeps a member of the list. -/
theorem kept_of_ne_nil {α β : Type} {p : α → Bool} {f : α → β} {l : List α} (h : (l.filter p).map f ≠ []) : ∃ a ∈ l, p a = true := by
  cases e : l.filter p with
  | nil => simp [e] at h
  | cons a r => have m : a ∈ l.filter p := by simp [e]
                exact ⟨a, (List.mem_filter.mp m).1, (List.mem_filter.mp m).2⟩
/-- Two lists of rows that never speak of the same deed of a node at once. -/
theorem asked_apart {l k : List Duty} (h : dutiesApart l k = true) {message : String} (x : Conduct message) : x.asked l ≠ [] → ¬ x.asked k ≠ [] := by
  intro hl hk
  obtain ⟨a, ha, ca⟩ := kept_of_ne_nil hl; obtain ⟨b, hb, cb⟩ := kept_of_ne_nil hk
  exact Duty.not_both (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) ca cb
/-- No condition of the first list can hold together with one of the second. -/
def occasionsApart (l k : List Occasion) : Bool := l.all fun a => k.all fun b => a.when.excludes b.when
theorem moments_apart {l k : List Occasion} (h : occasionsApart l k = true) {message : String} (x : SendingMoment message) : x.asked l ≠ [] → ¬ x.asked k ≠ [] := by
  intro hl hk
  obtain ⟨a, ha, ca⟩ := kept_of_ne_nil hl; obtain ⟨b, hb, cb⟩ := kept_of_ne_nil hk
  exact FiveG.F1ap.not_both _ _ (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) (by simpa using ca) (by simpa using cb)

/-! ## How the watches read a course -/

/-- A message that two nodes have exchanged: about what, from whom, to whom, its name, and its IEs.
From: none, it is what a watch keeps in mind while it reads a course -/
abbrev Exchanged := (Nat × String × String) × String × List Ie
/-- It is between these two nodes, about this, and has this name. -/
def Exchanged.isOf (e : Exchanged) (about : Nat) (a b name : String) : Bool := e.1.1 == about && e.2.1 == name && ((e.1.2.1 == a && e.1.2.2 == b) || (e.1.2.1 == b && e.1.2.2 == a))
/-- The last message with each of these names that the two nodes have exchanged about this, as a group. -/
def recalled (names : List String) (about : Nat) (a b : String) (past : List Exchanged) : List Ie := names.filterMap fun n => (past.find? (·.isOf about a b n)).map fun e => FiveG.Ngap.group n e.2.2
def remember (e : Exchanged) (past : List Exchanged) : List Exchanged := e :: past.filter fun o => !o.isOf e.1.1 e.1.2.1 e.1.2.2 e.2.1

/-- The fact that an event of this kind gives, and what it is about. -/
def factIn (data : List UInt8) : Option (Nat × KnownFact) := (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, ·)

/-- A message that a node has received: what it is about, who has it, who sent it, its IEs, and what the node found since.
From: none, it is what a watch keeps in mind while it reads a course -/
structure Waiting where
  about : Nat
  node : String
  peer : String
  ies : List Ie
  found : List KnownFact := []

def conductFrom (name didKey foundKey : String) (earlier : List String) (got : List Waiting) (past : List Exchanged) : List Event → List (Nat × Conduct name)
  | [] => []
  | .inside number _ node what data :: r =>
    if what == didKey then
      match factIn data with
      | some (about, f) => ((got.find? fun w => w.about == about && w.node == node).map fun w => (number, { node := kindOf node, ies := w.ies, found := w.found, deed := f })).toList ++ conductFrom name didKey foundKey earlier got past r
      | none => conductFrom name didKey foundKey earlier got past r
    else if what == foundKey then
      match factIn data with
      | some (about, f) => conductFrom name didKey foundKey earlier (got.map fun w => if w.about == about && w.node == node then { w with found := f :: w.found } else w) past r
      | none => conductFrom name didKey foundKey earlier got past r
    else conductFrom name didKey foundKey earlier got past r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        let sending := ((got.find? fun w => w.about == about && w.node == p.src && w.peer == p.dst).map fun w => (p.number, { node := kindOf p.src, ies := w.ies, found := w.found, deed := { what := "sends " ++ n } })).toList
        if n == name then
          match Message.ofOctets l with
          | some m => sending ++ conductFrom name didKey foundKey earlier ({ about, node := p.dst, peer := p.src, ies := m.ies ++ recalled earlier about p.src p.dst past } :: got.filter fun w => !(w.about == about && w.node == p.dst)) past r
          | none => conductFrom name didKey foundKey earlier got past r
        else if earlier.contains n then
          match Message.ofOctets l with
          | some m => sending ++ conductFrom name didKey foundKey earlier got (remember ((about, p.src, p.dst), n, m.ies) past) r
          | none => sending ++ conductFrom name didKey foundKey earlier got past r
        else sending ++ conductFrom name didKey foundKey earlier got past r
      | none => conductFrom name didKey foundKey earlier got past r
    else conductFrom name didKey foundKey earlier got past r
/-- What the receivers of the messages with this name do, and which messages they send afterwards to its sender about the same thing. `earlier`: the messages that are remembered. -/
def conduct (name : String) (l : List Event) (earlier : List String := []) : List (Nat × Conduct name) := conductFrom name ("does: " ++ name) ("finds: " ++ name) earlier [] [] l

def sentAfterFrom (name key : String) (earlier : List String) (known : Known) (past : List Exchanged) : List Event → List (Nat × MessageSent name)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what == key then
      match factIn data with
      | some (about, f) => sentAfterFrom name key earlier (known ++ [((node, about), f)]) past r
      | none => sentAfterFrom name key earlier known past r
    else sentAfterFrom name key earlier known past r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        if n == name || earlier.contains n then
          match Message.ofOctets l with
          | some m =>
            let past' := if earlier.contains n then remember ((about, p.src, p.dst), n, m.ies) past else past
            if n == name then
              (p.number, { source := kindOf p.src, target := kindOf p.dst, ies := m.ies ++ recalled earlier about p.src p.dst past, criticality := m.criticality, facts := (known.filter (·.1 == (p.src, about))).map (·.2) }) ::
                sentAfterFrom name key earlier (known.filter (·.1 != (p.src, about))) past' r
            else sentAfterFrom name key earlier known past' r
          | none => sentAfterFrom name key earlier known past r
        else sentAfterFrom name key earlier known past r
      | none => sentAfterFrom name key earlier known past r
    else sentAfterFrom name key earlier known past r
/-- The messages with this name, each with what its sender knew and with the last message of each name in `earlier` that the two nodes had exchanged about the same thing. -/
def sentAfter (name : String) (l : List Event) (earlier : List String := []) : List (Nat × MessageSent name) := sentAfterFrom name ("knows: " ++ name) earlier [] [] l

def momentsFrom (name knownKey omitKey : String) (earlier : List String) (known : Known) (past : List Exchanged) : List Event → List (Nat × SendingMoment name)
  | [] => []
  | .inside number _ node what data :: r =>
    if what == knownKey then
      match factIn data with
      | some (about, f) => momentsFrom name knownKey omitKey earlier (known ++ [((node, about), f)]) past r
      | none => momentsFrom name knownKey omitKey earlier known past r
    else if what == omitKey then
      match getNat data with
      | some (about, _) => (number, { node := kindOf node, earlier := earlier.filterMap fun n => (past.find? fun e => e.1.1 == about && e.2.1 == n && (e.1.2.1 == node || e.1.2.2 == node)).map fun e => FiveG.Ngap.group n e.2.2, known := (known.filter (·.1 == (node, about))).map (·.2), sent := false }) ::
          momentsFrom name knownKey omitKey earlier (known.filter (·.1 != (node, about))) past r
      | none => momentsFrom name knownKey omitKey earlier known past r
    else momentsFrom name knownKey omitKey earlier known past r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        let past' := if earlier.contains n then match Message.ofOctets l with | some m => remember ((about, p.src, p.dst), n, m.ies) past | none => past else past
        if n == name then (p.number, { node := kindOf p.src, earlier := recalled earlier about p.src p.dst past, known := (known.filter (·.1 == (p.src, about))).map (·.2), sent := true }) ::
          momentsFrom name knownKey omitKey earlier (known.filter (·.1 != (p.src, about))) past' r
        else momentsFrom name knownKey omitKey earlier known past' r
      | none => momentsFrom name knownKey omitKey earlier known past r
    else momentsFrom name knownKey omitKey earlier known past r
/-- The moments when a node sends a message with this name, or is said not to. -/
def moments (name : String) (l : List Event) (earlier : List String := []) : List (Nat × SendingMoment name) := momentsFrom name ("knows: " ++ name) ("omits: " ++ name) earlier [] [] l

/-- The messages with these names, those of one procedure, with the identifiers of a UE or of an MBS session that they have. -/
def signalled (procedure : String) (names : List String) (l : List Event) : List (Nat × Signalled procedure) := l.filterMap fun
  | .packet p => if p.proto == "f1ap-ies" then (headOf p.data).bind fun (_, n, l) => if names.contains n then (Message.ofOctets l).map fun m => (p.number, ⟨n, (ueIdentifiers ++ mbsIdentifiers).filter fun i => m.ies.any (·.name == i)⟩) else none else none
  | _ => none

end FiveG.F1ap
