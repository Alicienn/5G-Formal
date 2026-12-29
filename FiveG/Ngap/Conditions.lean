import FiveG.Ngap.Tables

/-! What the text adds to "if this IE is included" when it is about the message itself, or about something that only the node knows: one notion for the use of an IE (`Circumstance`) and for an action (`Occasion`). -/
namespace FiveG.Ngap

/-- What is true of a message, of an IE in it, or of what is around. `has`: an IE is there, in one of the places where it can be; `lacks`: it is missing in one of them, or there is no such place. `is`: it is there with one of these values; `isNot`: it is not.
For the IE that the sentence is about: `beside`, another IE is in the same place, the message or the item of a list; `notBeside`, it is not; `within`, the IE itself has this in it.
`itemWithout`: an item of this list has none of these IEs. `refused`: the receiver said, with `succeeds`, that it cannot do what the message asks; `notRefused`: it did not say so.
`so`: one of the `facts` was last said to be so; `notSo`: it was not.
From: 38.413 8.5, 38.413 8.7, 38.413 8.8, 38.413 8.12, 38.413 8.17, 38.413 8.18
Differs: FiveG.Pfcp.Condition, which says when an IE of a PFCP message has to be there -/
inductive Condition where
  | has (path : List String)
  | lacks (path : List String)
  | is (path : List String) (values : List String)
  | isNot (path : List String) (values : List String)
  | beside (name : String)
  | notBeside (name : String)
  | within (path : List String)
  | itemWithout (list : List String) (names : List String)
  | refused
  | notRefused
  | so (fact : String)
  | notSo (fact : String)
deriving DecidableEq

/-- The IEs at the end of a path, in every item of the lists on the way. -/
def everywhere (path : List String) (l : List Ie) : List Ie := (places path.dropLast l).flatMap fun k => k.filter (·.name == path.getLastD "")
/-- This was last said to be so. -/
def UeView.saysSo (u : UeView) (fact : String) : Bool := (u.act "is so" none none fact).any (·.2.yes)

def Moment.meets (m : Moment) (s : SentMessage) (path : List String) (got : Option Ie) (c : Condition) : Bool :=
  let l := s.message.ies
  let near (x : String) : Bool := got.any fun g => (places path.dropLast l).any fun k => k.contains g && has k x
  let no := (m.was.since s.number "can do what is asked" none none s.message.name).any (!·.yes)
  match c with
  | .has p => !(everywhere p l).isEmpty
  | .lacks p => let k := places p.dropLast l; k.isEmpty || k.any (!has · (p.getLastD ""))
  | .is p values => (everywhere p l).any (·.word?.any values.contains)
  | .isNot p values => !(everywhere p l).any (·.word?.any values.contains)
  | .beside x => near x
  | .notBeside x => !near x
  | .within p => got.any fun g => !(everywhere p g.parts).isEmpty
  | .itemWithout p names => (places p l).any fun k => !names.any (has k)
  | .refused => no
  | .notRefused => !no
  | .so f => m.was.saysSo f
  | .notSo f => !m.was.saysSo f

end FiveG.Ngap
