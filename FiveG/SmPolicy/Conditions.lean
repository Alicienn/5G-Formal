import FiveG.SmPolicy.Book

/-! The words in which the tables of 29.512 write a condition, and how a condition is held against a value (29.512 5.6.2).

A condition is a text. Those of the first group below are read from the value itself; any other is a circumstance that the sender tells. Each can be turned into its contrary with `notSo`. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-! ## Conditions read from the value -/

/-- The attribute is there. -/
def has (field : String) : String := "it has " ++ field
/-- The attribute is true. -/
def saysTrue (field : String) : String := "it says true for " ++ field
/-- The attribute has this value, written as a text. -/
def gives (value field : String) : String := "it gives " ++ value ++ " for " ++ field
/-- This value is in the array. -/
def lists (value field : String) : String := "it lists " ++ value ++ " in " ++ field

/-! ## Conditions that the sender tells -/

/-- The feature was negotiated between the two sides. -/
def feature (name : String) : String := "the feature " ++ name ++ " is in use"
/-- The PCF subscribed to this policy control request trigger. -/
def provisioned (trigger : String) : String := "the trigger " ++ trigger ++ " is provisioned"
/-- The object is provisioned for the first time: it is not a change of one that the other side has. -/
def firstTime : String := "it is provisioned for the first time"
/-- The session uses the interworking with EPS of Annex B. -/
def withEpc : String := "the PDU session is in the interworking with EPS"
/-- An earlier message of the sender gave this attribute of the same object. -/
def suppliedBefore (field : String) : String := field ++ " was supplied before"
def inCreation : String := "it is in the request that creates the policy association"
def inCreationAnswer : String := "it is in the answer to the creation of the policy association"
def inUpdate : String := "it is in a request to update the policy association"
def inUpdateAnswer : String := "it is in the answer to a request to update the policy association"
def inDeletion : String := "it is in the request that ends the policy association"
def inReading : String := "it is in the answer to the reading of the policy association"
def inNotice : String := "it is in a notification of the PCF that updates the policies"

/-- The contrary of a condition. -/
def notSo (condition : String) : String := "not: " ++ condition

/-! ## A condition and a value -/

def toldOf (told : List (String × Bool)) (condition : String) : Option Bool := (told.find? (·.1 == condition)).map (·.2)
/-- Whether a condition holds, `none` when it is not known. An absent attribute is not true and has no value, notSo an earlier message supplied one. -/
def holdsFor (value : Json) (told : List (String × Bool)) (condition : String) : Option Bool :=
  let absent (a : String) : Option Bool := if told.contains (suppliedBefore a, true) then none else some false
  match cut ' ' condition with
  | ["it", "has", a] => some (value.has a)
  | ["it", "says", "true", "for", a] => match value.values a with | .bool b :: _ => some b | [] => absent a | _ => none
  | ["it", "gives", x, "for", a] => if value.has a then some (textIn value a == x) else absent a
  | ["it", "lists", x, "in", a] => match value.values a with | .array l :: _ => some (l.any (plainText · == x)) | [] => absent a | _ => none
  | _ => toldOf told condition
/-- Whether a condition, or the contrary of one, holds. -/
def isSo (value : Json) (told : List (String × Bool)) (condition : String) : Option Bool := match after "not: " condition with
  | some c => (holdsFor value told (String.ofList c)).map (!·)
  | none => holdsFor value told condition
/-- Each condition of the case holds. -/
def caseHolds (value : Json) (told : List (String × Bool)) (case : List String) : Bool := case.all fun c => isSo value told c == some true
/-- One condition of the case does not hold. -/
def caseFails (value : Json) (told : List (String × Bool)) (case : List String) : Bool := case.any fun c => isSo value told c == some false

example : let v := readJson "{\"a\":true,\"b\":\"X\",\"c\":[\"Y\"]}"
  [has "a", notSo (has "d"), saysTrue "a", gives "X" "b", lists "Y" "c", feature "F", notSo (feature "F"), gives "X" "d", saysTrue "e", "other"].map (isSo v [(feature "F", false), (suppliedBefore "e", true)])
    = [some true, some true, some true, some true, some true, some false, some true, some false, none, none] := by decide +kernel

/-! ## Strings -/

/-- So many hexadecimal digits, with A to F as capital letters. -/
def upperHex (count : Nat) (s : String) : Bool := charsIn (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')) count count s.toList

end FiveG.SmPolicy
