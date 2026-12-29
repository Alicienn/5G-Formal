import FiveG.Ngap.State

/-! What the tables of 38.413 9.2 are made of, and how an IE of a table is found in a message. -/
namespace FiveG.Ngap

/-- A row of the table of a message. `path`: the IE, or the list and then the IE in each of its items; a CHOICE by its name, and then what is in one of its alternatives by the alternative and the IE. A list in an item, or in an alternative, is entered in the same way. `mandatory`: M, or a list with range 1. `criticality`: the Assigned Criticality, `none` when it is "-". `isList`: a list, with the number of items that `mostItems` gives, or 1 to 256.
From: 38.413 9.1 -/
structure IeRow where
  path : List String
  mandatory : Bool
  criticality : Option IeCriticality
  isList : Bool := false
deriving DecidableEq

/-- The table of a message, with its direction.
From: 38.413 9.2.1, 38.413 9.2.2, 38.413 9.2.3, 38.413 9.2.4, 38.413 9.2.5, 38.413 9.2.6 -/
structure MessageTable where
  name : String
  source : String
  target : String
  rows : List IeRow
deriving DecidableEq

def must_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], true, some c, false⟩
def may_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], false, some c, false⟩
/-- A list of PDU sessions whose items have a PDU Session ID and this transfer. -/
def sessions_ (name transfer : String) (mandatory : Bool) (c : IeCriticality) : List IeRow := [⟨[name], mandatory, some c, true⟩, ⟨[name, "PDU Session ID"], true, none, false⟩, ⟨[name, transfer], true, none, false⟩]
/-- The Message Type and the two identifiers of the UE. -/
def heads_ (type ids : IeCriticality) : List IeRow := [must_ "Message Type" type, must_ "AMF UE NGAP ID" ids, must_ "RAN UE NGAP ID" ids]
/-- An IE whose criticality is "-". -/
def plain_ (name : String) (mandatory : Bool) : IeRow := ⟨[name], mandatory, none, false⟩
/-- What is in an alternative of a CHOICE. -/
def alt_ (name : String) (rows : List IeRow) : List IeRow := rows.map fun r => { r with path := name :: r.path }
/-- A list, and what is in each of its items. -/
def list_ (name : String) (mandatory : Bool) (c : Option IeCriticality) (items : List IeRow) : List IeRow := ⟨[name], mandatory, c, true⟩ :: alt_ name items

/-- The CHOICEs of the messages, with their alternatives: one of them is written, without the CHOICE. -/
def choices : List (String × List String) := [("UE NGAP IDs", ["UE NGAP ID pair", "AMF UE NGAP ID"]), ("5GC Action", ["HLCom Activate", "HLCom Deactivate"]), ("Reset Type", ["NG interface", "Part of NG interface"]),
  ("Cell List for Restart", ["E-UTRA", "NR"]), ("PWS Failed Cell List", ["E-UTRA", "NR"])]
/-- The names under which an IE can be there: those of the alternatives, for a CHOICE. -/
def writtenAs (name : String) : List String := (choices.lookup name).getD [name]
/-- What is at the end of a path of lists and of alternatives of CHOICEs: each item of a list, or what is in an alternative that is there. -/
def places : List String → List Ie → List (List Ie)
  | [], l => [l]
  | x :: r, l => (l.filter (·.name == x)).flatMap fun i => (if choices.any (·.2.contains x) || i.parts.any (·.name != "Item") then [i.parts] else i.parts.map (·.parts)).flatMap (places r)
/-- The name of the IE of a row. -/
def IeRow.name (r : IeRow) : String := r.path.getLast?.getD ""
/-- The IE is there: in the message, or in every item of the lists that lead to it. The Message Type is the name of the message. -/
def IeRow.isIn (r : IeRow) (l : List Ie) : Bool := r.path == ["Message Type"] || (places r.path.dropLast l).all fun k => (writtenAs r.name).any (has k)
/-- How many times it is there, at most in one item. -/
def IeRow.times (r : IeRow) (l : List Ie) : Nat := ((places r.path.dropLast l).map fun k => k.countP fun i => (writtenAs r.name).contains i.name).foldl max 0

end FiveG.Ngap
