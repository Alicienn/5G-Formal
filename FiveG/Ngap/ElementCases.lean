import FiveG.Ngap.Elements

/-! The cases of the elements of 38.413 9.3.1 to 9.3.6 that the rules of `ElementConditions.lean` read: what the presence or the use of an IE depends on, and the forms of the cases of presence, of what is ignored, and of the values left out. The cases themselves are in `ElementConditions.lean` for 9.3.1 and in `TransferConditions.lean` for 9.3.2 to 9.3.6. -/
namespace FiveG.Ngap

/-- What the presence, or the use, of an IE of an element depends on.
`value`: the IE with this name in the same place has one of these values; `valueAt`: the IE at this path in the element has one of these values; `bit`: this bit of it is set, the first one being 1; `beside`: it is there; `within`: there is something at this path in the element; `around`: the message has an IE with this name; `inMessages`: it is in one of these messages; `inIe`: it is somewhere in an IE with this name.
`gbr`: the QoS flow is a GBR QoS flow, as the node said, or for the QoS Flow Level QoS Parameters as their GBR QoS Flow Information says; `so`: this is said to be so, one of the `facts`; `both`, `either`, `not`: of others; `always`.
From: 38.413 9.3.1
Differs: FiveG.Ngap.Condition, which is about a message and the IEs at its paths, not about the place of an IE in an element, its bits or its QoS flow -/
inductive Given where
  | value (name : String) (values : List String)
  | valueAt (path : List String) (values : List String)
  | bit (name : String) (n : Nat)
  | beside (name : String)
  | within (path : List String)
  | around (name : String)
  | inMessages (names : List String)
  | inIe (name : String)
  | gbr
  | so (fact : String)
  | both (a b : Given)
  | either (a b : Given)
  | not (a : Given)
  | always
deriving DecidableEq

/-- Whether it holds, if it is known, for an IE that is in the place `near` of this element. -/
def Given.holds (u : UeView) (s : SentMessage) (p : Placed) (near : List Ie) : Given → Option Bool
  | .value n l => match get near n with | none => some false | some i => i.word?.map fun w => l.any (sameWord w)
  | .bit n k => match get near n with | none => some false | some i => i.value.bits?.map fun b => b.getD (k - 1) false
  | .beside n => some (has near n)
  | .valueAt path l => some ((insideAt path.dropLast p.sent.content).any fun k => match get k (path.getLastD "") with | some i => (i.word?.map fun w => l.any (sameWord w)).getD false | none => false)
  | .within path => some ((insideAt path.dropLast p.sent.content).any (has · (path.getLastD "")))
  | .around n => some (has s.message.ies n)
  | .inMessages l => some (l.contains s.message.name)
  | .inIe n => some (p.outer.contains n)
  | .gbr => ((u.act "is a GBR QoS flow" p.session p.flow).map (·.2.yes)).orElse fun _ => if p.sent.element == "QoS Flow Level QoS Parameters" then some (has p.sent.content "GBR QoS Flow Information") else none
  | .so f => ((u.act "is so" p.session p.flow f).orElse fun _ => u.act "is so" none none f).map (·.2.yes)
  | .both a b => match a.holds u s p near, b.holds u s p near with | some true, some true => some true | some false, _ | _, some false => some false | _, _ => none
  | .either a b => match a.holds u s p near, b.holds u s p near with | some false, some false => some false | some true, _ | _, some true => some true | _, _ => none
  | .not a => (a.holds u s p near).map (!·)
  | .always => some true

/-- What the text makes of the condition: the IE is there when it holds and not otherwise; it is there when it holds; it is there only when it holds.
From: 38.413 9.1, 38.413 9.3.1 -/
inductive Tie where
  | exactly
  | whenever
  | onlyIf
deriving DecidableEq

/-- An IE of an element whose presence depends on something.
From: 38.413 9.3.1 -/
structure PresenceCase where
  element : String
  place : List String
  ie : String
  given : Given
  tie : Tie
deriving DecidableEq

/-- An IE of an element that its receiver ignores when something holds.
From: 38.413 9.3.1 -/
structure IgnoredCase where
  element : String
  place : List String
  ie : String
  given : Given
deriving DecidableEq

/-- A value of an IE of an element that a message has.
From: 38.413 9.3.1 -/
structure PartValue where
  element : String
  place : List String
  ie : String
  value : IeValue
deriving DecidableEq

end FiveG.Ngap
