import FiveG.F1ap.Events

/-! How a table of 38.473 is stated, and what it asks of a message. The tables themselves stand beside the rules of their clauses, one for each clause, so that a row that is corrected changes the rules of its own clause only.

Presence, Range, Criticality and Assigned Criticality are those of 38.413 9.1. M: always there. O: there or not. C: see the conditions of the clause. Range: the least and the most copies. "..." adds no value and no size: this version defines those that are listed. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue IeCriticality ElementType RowPresence)

/-- A row of a table, with the rows inside it. `ie`: an IE, with its type, `elsewhere` being the clause that defines it. `group`: a row that has only other rows in it and comes once.
`list`: what comes `least` to `most` times; `item` is the name of the row that repeats, if it is another one than the row of the list, and `each` the criticality that each repetition has. `choice`: a CHOICE, of which one alternative is taken.
From: 38.473 9.1 -/
inductive Row where
  | ie (name : String) (need : RowPresence) (type : ElementType) (criticality : Option IeCriticality)
  | group (name : String) (need : RowPresence) (criticality : Option IeCriticality) (rows : List Row)
  | list (name : String) (need : RowPresence) (criticality : Option IeCriticality) (item : String) (each : Option IeCriticality) (least most : Nat) (rows : List Row)
  | choice (name : String) (need : RowPresence) (criticality : Option IeCriticality) (alternatives : List Row)

/-- The table of a message: the criticality of its Message Type, which is always there, and its other rows.
From: 38.473 9.2 -/
structure Table where
  messageType : IeCriticality
  rows : List Row

/-! ### Short names for the rows: `must_` for M, `may_` for O, `if_` for C, `or_` for an alternative of a CHOICE -/

def must_ (name : String) (type : ElementType) (c : Option IeCriticality := none) : Row := .ie name .mandatory type c
def may_ (name : String) (type : ElementType) (c : Option IeCriticality := none) : Row := .ie name .optional type c
def if_ (name : String) (type : ElementType) (c : Option IeCriticality := none) : Row := .ie name .conditional type c
def or_ (name : String) (type : ElementType) (c : Option IeCriticality := none) : Row := .ie name .alternative type c

def Row.name : Row → String
  | .ie n .. => n
  | .group n .. => n
  | .list n .. => n
  | .choice n .. => n

/-- The IEs with this name. -/
def named (n : String) (l : List Ie) : List Ie := l.filter (·.name == n)
/-- The name, if it is mandatory and not there. -/
def lacking (n : String) (need : RowPresence) (l : List Ie) : List String := if need == .mandatory && (named n l).isEmpty then [n] else []
/-- The name, if it is there more than once. -/
def doubled (n : String) (l : List Ie) : List String := if (named n l).length ≤ 1 then [] else [n]
/-- How many of these alternatives are there. -/
def chosen (alternatives : List Row) (l : List Ie) : Nat := alternatives.countP fun r => !(named r.name l).isEmpty

mutual
/-- The mandatory rows that are not there, in the message and in each group, item and alternative that is there. -/
def Row.missing : Row → List Ie → List String
  | .ie n need _ _, l => lacking n need l
  | .group n need _ rows, l => lacking n need l ++ (named n l).flatMap fun i => missingIn rows i.parts
  | .list n need _ _ _ _ _ rows, l => lacking n need l ++ (named n l).flatMap fun i => i.parts.flatMap fun k => missingIn rows k.parts
  | .choice n need _ rows, l => (if need == .mandatory && chosen rows l == 0 then [n] else []) ++ missingIn rows l
def missingIn : List Row → List Ie → List String
  | [], _ => []
  | r :: rows, l => r.missing l ++ missingIn rows l
end

mutual
/-- The rows that are there more often than their range allows, or a list with fewer items; and a CHOICE with two alternatives. -/
def Row.outside : Row → List Ie → List String
  | .ie n _ _ _, l => doubled n l
  | .group n _ _ rows, l => doubled n l ++ (named n l).flatMap fun i => outsideIn rows i.parts
  | .list n _ _ _ _ least most rows, l => doubled n l ++ (named n l).flatMap fun i => (if least ≤ i.parts.length ∧ i.parts.length ≤ most then [] else [n]) ++ i.parts.flatMap fun k => outsideIn rows k.parts
  | .choice n _ _ rows, l => (if chosen rows l ≤ 1 then [] else [n]) ++ outsideIn rows l
def outsideIn : List Row → List Ie → List String
  | [], _ => []
  | r :: rows, l => r.outside l ++ outsideIn rows l
end

mutual
/-- The IEs whose value their type does not have. -/
def Row.invalid : Row → List Ie → List String
  | .ie n _ type _, l => if (named n l).any fun i => type.admits i.value == some false then [n] else []
  | .group n _ _ rows, l => (named n l).flatMap fun i => invalidIn rows i.parts
  | .list n _ _ _ _ _ _ rows, l => (named n l).flatMap fun i => i.parts.flatMap fun k => invalidIn rows k.parts
  | .choice _ _ _ rows, l => invalidIn rows l
def invalidIn : List Row → List Ie → List String
  | [], _ => []
  | r :: rows, l => r.invalid l ++ invalidIn rows l
end

/-- A criticality that is assigned, with the place of its row. -/
def assign (place : String) : Option IeCriticality → List (String × IeCriticality)
  | some c => [(place, c)]
  | none => []

mutual
/-- The criticality that each row is assigned, by its place: see the vocabulary in `Events.lean`. -/
def Row.assigned (place : String) : Row → List (String × IeCriticality)
  | .ie n _ _ c => assign (place ++ n) c
  | .group n _ c rows => assign (place ++ n) c ++ assignedIn (place ++ n ++ " > ") rows
  | .list n _ c item each _ _ rows => assign (place ++ n) c ++ assign (place ++ n ++ " > " ++ item) each ++ assignedIn (place ++ n ++ " > ") rows
  | .choice n _ c rows => assign (place ++ "CHOICE " ++ n) c ++ assignedIn place rows
def assignedIn (place : String) : List Row → List (String × IeCriticality)
  | [] => []
  | r :: rows => r.assigned place ++ assignedIn place rows
end

namespace Table
def missing (t : Table) (l : List Ie) : List String := missingIn t.rows l
def outside (t : Table) (l : List Ie) : List String := outsideIn t.rows l
def invalid (t : Table) (l : List Ie) : List String := invalidIn t.rows l
def assigned (t : Table) : List (String × IeCriticality) := ("Message Type", t.messageType) :: assignedIn "" t.rows
/-- What the message gives another criticality than the table assigns. -/
def misassigned (t : Table) (l : List (String × IeCriticality)) : List (String × IeCriticality) := l.filter fun g => t.assigned.any fun a => a.1 == g.1 && a.2 != g.2
end Table

end FiveG.F1ap
