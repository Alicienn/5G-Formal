import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared
import FiveG.SmPolicy.Errors
import FiveG.SmPolicy.Api

/-! The words in which the procedures of the session policy control service are written: what a node does in a case, what a message has in it in a case, what it has to pass on of what its sender knows (29.512 4.2).

Each rule has a table. A row is called for when each condition of its case is known to hold; what is not said is not judged. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (afterSegment)
open FiveG.CommonData

/-! ## Deeds -/

/-- The table has this deed, for a case that is there. A condition under `notSo` has to be told as not holding. -/
def PolicyDeed.isCalled {a : String} (x : PolicyDeed a) (l : List CommonDuty) : Bool := l.any fun d => d.deed == x.deed && d.cases.any (caseHolds .null x.told)

/-! ## Places in a value -/

/-- The values at the end of this path of attributes, through the elements of each array on the way; `"*"` stands for each entry of a map. -/
def valuesThrough : List String → Json → List Json
  | [], j => [j]
  | n :: rest, j =>
    let next : List Json := match n, j with | "*", .object l => l.map (·.2) | _, _ => j.values n
    next.flatMap fun v => match v with | .array l => l.flatMap (valuesThrough rest) | v => valuesThrough rest v
/-- The value has something at this place, and the text of the place if it has one. Null is nothing, unless it is what the place asks for. -/
def standsAt (j : Json) (place : List String × String) : Bool := (valuesThrough place.1 j).any fun v => if place.2 == "" then !(v matches .null) else plainText v == place.2
example : let j := readJson "{\"a\":{\"k\":{\"b\":[\"x\",\"y\"]},\"l\":null}}"
  [(["a", "*", "b"], "y"), (["a", "*", "b"], "z"), (["a", "*"], "null"), (["a", "l"], ""), (["a", "k"], "")].map (standsAt j) = [true, false, true, false, true] := by decide +kernel

/-- The attributes of a type of the book or of the common types. -/
def attributesOfType (type : String) : List CommonAttribute :=
  let base := ((policyBook.nullableOf type).orElse fun _ => nullableBase type).getD type
  match policyBook.objectOf base with | some t => t.attributes | none => ((objectType base).map (·.attributes)).getD []
/-- The path leads somewhere from this type, and the text asked for at its end, if any, is one that the type there has. `fuel` bounds the depth. -/
def leadsFrom : (fuel : Nat) → String → List String → String → Bool
  | fuel + 1, type, n :: rest, text => (attributesOfType type).any fun a => a.name == n && if rest.isEmpty
      then ["", "true", "false", "null"].contains text || (namesIn a.form).any fun t => policyBook.fitsIn 24 (.ofType t) (.string text)
      else (namesIn a.form).any fun t => leadsFrom fuel t rest text
  | _, _, _, _ => false
def placeExists (type : String) (place : List String × String) : Bool := leadsFrom 8 type (place.1.filter (· != "*")) place.2

/-! ## Contents -/

/-- What a value of this type has in a case: something at one of the places, each a path of attributes, with this text if one is given.
From: 29.512 4.2 -/
structure PolicyContent where
  type : String
  case : List String
  places : List (List String × String)
/-- The rows of the table that are called for. -/
def contentsIn {a : String} (l : List PolicyContent) (x : CommonValue a) : List PolicyContent := l.filter fun r => r.type == x.type && holdsIn x r.case
def hasContents {a : String} (l : List PolicyContent) (x : CommonValue a) : Bool := (contentsIn l x).all fun r => r.places.any (standsAt x.value)
/-- The value has nothing of what the rows name. -/
def lacksContents {a : String} (l : List PolicyContent) (x : CommonValue a) : Bool := (contentsIn l x).all fun r => !r.places.any (standsAt x.value)
def contentsExist (l : List PolicyContent) : Bool := l.all fun r => r.places.all (placeExists r.type)

/-- What a value of this type passes on in a case: what its sender knows under the name `says`, at one of the places.
From: 29.512 4.2 -/
structure PolicyGift where
  type : String
  case : List String
  says : String
  places : List (List String)
def giftsIn {a : String} (l : List PolicyGift) (x : CommonValue a) : List PolicyGift := l.filter fun r => r.type == x.type && holdsIn x r.case && !(x.knows r.says).isEmpty
/-- What stands at the end of a path: the whole of it, and each element if it is an array. -/
def wholeAt (path : List String) (j : Json) : List Json := (valuesThrough path.dropLast j).flatMap fun v => v.values (path.getLast?.getD "")
/-- Each thing that the sender knows is at one of the places of its row. -/
def passesOn {a : String} (l : List PolicyGift) (x : CommonValue a) : Bool := (giftsIn l x).all fun r => (x.knows r.says).all fun t => r.places.any fun p => (wholeAt p x.value ++ valuesThrough p x.value).any fun v => sameContent 24 v (readJson t)
def giftsExist (l : List PolicyGift) : Bool := l.all fun r => r.places.all fun p => placeExists r.type (p, "")

/-! ## Refusals -/

/-- The PCF or the SMF answers a request that it refuses for these application errors only, as far as it says, and does not send its client elsewhere. -/
def failsOnlyFor {a : String} (x : PolicySent a) (causes : List String) : Bool := failsForAReason x && (failuresOf x).all fun f => causes.contains f.cause
/-- The answer has the status code and the application error of a reason that holds. -/
def refusesAsItShould {a : String} (x : PolicySent a) : Bool := (failuresOf x).any fun f => x.status == f.status && errorGiven x == some f.cause

/-- A path of the service without what stands before the name of the API. -/
def behindApiRoot (path : List String) : Option (List String) := afterSegment policyApi path

end FiveG.SmPolicy
