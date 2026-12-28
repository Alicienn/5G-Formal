/-! What a rule of a specification is, how a real capture is held against it, and what it means for rules to hold together.
Changing this file makes every review lapse. -/
namespace FiveG

/-- A clause of a specification, such as `⟨"29.244", "7.2.2.1"⟩`. -/
structure Source where
  ts : String
  clause : String

/-- What the text says: `shall` is an obligation, `should` a recommendation, `may` a permission. -/
inductive Strength where
  | must
  | should
  | may

/-- One rule, about situations of type `α` (a message, an exchange, a whole session...).
It cannot be built without a situation that triggers and respects it, and one that triggers and breaks it. -/
structure Rule (α : Type) where
  /-- The clauses it comes from. -/
  sources : List Source
  strength : Strength
  /-- Who has to respect it, or is allowed to: the names the text gives, such as `["UPF", "UP function"]`, or `["any"]`. -/
  actors : List String
  /-- When the rule says something. -/
  applies : α → Prop
  /-- What it then asks for, recommends or allows. -/
  demands : α → Prop
  respected : α
  broken : α
  respected_ok : applies respected ∧ demands respected
  broken_ok : applies broken ∧ ¬ demands broken
  /-- Why no capture could ever show it. Left empty for a rule that can be seen in traffic. -/
  unobservable : String := ""

/-- One packet: when it passed, in microseconds since the start, who sent it, to whom, and its payload.
`plain` is the same payload deciphered, when it was ciphered and the keys were known. -/
structure Packet where
  number : Nat
  time : Nat
  proto : String
  src : String
  dst : String
  data : List UInt8
  plain : Option (List UInt8) := none

/-- What happens: a packet, or something inside a node that no packet shows, such as a timer that starts or a value stored. -/
inductive Event where
  | packet (p : Packet)
  | inside (number time : Nat) (node what : String) (data : List UInt8)

/-- How to find situations of a rule in what happened. Named `<rule>.watch`. `read` gives, with each situation,
the number of the event that is being judged. The rule must be an `abbrev` for the two decisions to be found. -/
structure Watch {α : Type} (r : Rule α) where
  read : List Event → List (Nat × α)
  decApplies : DecidablePred r.applies := by intro x; infer_instance
  decDemands : DecidablePred r.demands := by intro x; infer_instance
  nothing_from_nothing : read [] = [] := by rfl

/-- `none` when the rule does not apply, else whether what it demands is there. -/
def Watch.verdict {α : Type} {r : Rule α} (w : Watch r) (x : α) : Option Bool :=
  match w.decApplies x with
  | isTrue _ => some (match w.decDemands x with | isTrue _ => true | isFalse _ => false)
  | isFalse _ => none

/-- Events judged by the rule, each with the verdict. -/
def Watch.judge {α : Type} {r : Rule α} (w : Watch r) (es : List Event) : List (Nat × Bool) :=
  (w.read es).filterMap fun (n, x) => (w.verdict x).map (n, ·)

/-- A rule in a subject, given by its watch: `⟨myRule.watch⟩`. -/
structure Member where
  {α : Type}
  {rule : Rule α}
  watch : Watch rule

/-- The rule is at work in these events: it applies at least once, and is respected each time. A permission is used at least once. -/
def Member.atWork (m : Member) (es : List Event) : Bool :=
  let v := (m.watch.judge es).map (·.2)
  match m.rule.strength with
  | .may => v.any id
  | _ => !v.isEmpty && v.all id

/-- Rules that a system must respect together, such as those of one procedure, and one scenario where all are at work.
The scenario may be left out when a real capture does the same: tools/verify.py looks for one. -/
structure Subject where
  title : String
  members : List Member
  scenario : List Event := []
  together : scenario = [] ∨ members.all (·.atWork scenario) = true := by first | exact Or.inl rfl | exact Or.inr (by decide)

/-- Two rules agree: here is a situation where both apply and both are respected. -/
structure Agree {α : Type} (r s : Rule α) where
  situation : α
  ok : (r.applies situation ∧ r.demands situation) ∧ s.applies situation ∧ s.demands situation

/-- Two rules never apply together. -/
structure Apart {α : Type} (r s : Rule α) : Prop where
  never : ∀ x, r.applies x → ¬ s.applies x

/-- Two rules contradict each other: they can apply together, and then can never both be respected. A finding about the text, or a misreading of it. -/
structure Clash {α : Type} (r s : Rule α) where
  situation : α
  meet : r.applies situation ∧ s.applies situation
  never : ∀ x, r.applies x → s.applies x → ¬ (r.demands x ∧ s.demands x)

end FiveG
