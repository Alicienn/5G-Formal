/-! What a rule of a specification is, and how a real capture is held against it. Changing this file makes every review lapse. -/
namespace FiveG

/-- A clause of a specification, such as `⟨"29.244", "7.2.2.1"⟩`. -/
structure Source where
  ts : String
  clause : String

/-- One rule, about situations of type `α` (a message, an exchange, a whole session...).
It cannot be built without a situation that triggers and respects it, and one that triggers and breaks it. -/
structure Rule (α : Type) where
  /-- The clauses it comes from. -/
  sources : List Source
  /-- When the rule says something. -/
  applies : α → Prop
  /-- What it then asks for. -/
  demands : α → Prop
  respected : α
  broken : α
  respected_ok : applies respected ∧ demands respected
  broken_ok : applies broken ∧ ¬ demands broken
  /-- Why no capture could ever show it. Left empty for a rule that can be seen in traffic. -/
  unobservable : String := ""

/-- One captured packet: when it passed, in microseconds since the first packet of the capture, who sent it, to whom, and its payload.
`plain` is the same payload deciphered, when it was ciphered and the keys were known. -/
structure Packet where
  number : Nat
  time : Nat
  proto : String
  src : String
  dst : String
  data : List UInt8
  plain : Option (List UInt8)

/-- How to find situations of a rule in a capture. Named `<rule>.watch`. `read` gives, with each situation,
the number of the packet that is being judged. The rule must be an `abbrev` for the two decisions to be found. -/
structure Watch {α : Type} (r : Rule α) where
  read : List Packet → List (Nat × α)
  decApplies : DecidablePred r.applies := by intro x; infer_instance
  decDemands : DecidablePred r.demands := by intro x; infer_instance
  nothing_from_nothing : read [] = [] := by rfl

/-- Packets judged by the rule, each with the verdict. -/
def Watch.judge {α : Type} {r : Rule α} (w : Watch r) (ps : List Packet) : List (Nat × Bool) :=
  (w.read ps).filterMap fun (n, x) =>
    match w.decApplies x with
    | isTrue _ => some (n, match w.decDemands x with | isTrue _ => true | isFalse _ => false)
    | isFalse _ => none

end FiveG
