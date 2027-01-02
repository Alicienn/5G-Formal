import FiveG.CommonData.Tables

/-! How the specifications on policies and charging write down their own data types, beside the common ones of 29.571 (29.512 5.6). The rows have the structures of `FiveG/CommonData/Forms.lean`. A type that a book does not have is looked for in the tables of `FiveG/CommonData/`.

Another specification of the package writes a book of its own with its tables; `++` puts two books together when one refers to the types of the other. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- The data types that one specification defines or takes from others: `simple`: those with a form of their own, and those of other specifications, known only by the kind of their value; `enumerations`; `objects`; `nullables`: for a type that may also be null, the type without null.
From: 29.512 5.6.1 -/
structure TypeBook where
  simple : List (String × CommonForm) := []
  enumerations : List CommonEnumeration := []
  objects : List CommonType := []
  nullables : List (String × String) := []
instance : Append TypeBook := ⟨fun a b => ⟨a.simple ++ b.simple, a.enumerations ++ b.enumerations, a.objects ++ b.objects, a.nullables ++ b.nullables⟩⟩

namespace TypeBook
def nullableOf (b : TypeBook) (type : String) : Option String := (b.nullables.find? (·.1 == type)).map (·.2)
def formOf (b : TypeBook) (type : String) : Option CommonForm := match b.simple.find? (·.1 == type) with
  | some (_, f) => some f
  | none => (b.enumerations.find? (·.name == type)).map fun e => .oneOf (e.values.map (·.1))
def objectOf (b : TypeBook) (type : String) : Option CommonType := b.objects.find? (·.name == type)
def names (b : TypeBook) : List String := b.simple.map (·.1) ++ b.enumerations.map (·.name) ++ b.objects.map (·.name) ++ b.nullables.map (·.1)
/-- The types that the tables of the book mention. -/
def mentioned (b : TypeBook) : List String := (b.objects.flatMap fun t => t.attributes.flatMap fun a => namesIn a.form) ++ b.simple.flatMap (fun p => namesIn p.2) ++ b.nullables.map (·.2)

/-- The value has this form, as `fits` of `FiveG/CommonData/Tables.lean` says for the common types. -/
def fitsIn (b : TypeBook) : (fuel : Nat) → CommonForm → Json → Bool
  | 0, _, _ => false
  | fuel + 1, .either x y, j => b.fitsIn fuel x j || b.fitsIn fuel y j
  | fuel + 1, .listFrom least most item, .array l => least ≤ l.length && most.all (l.length ≤ ·) && l.all (b.fitsIn fuel item)
  | fuel + 1, .mapFrom key item, .object l => !l.isEmpty && l.all fun (k, v) => b.fitsIn fuel key (.string k) && b.fitsIn fuel item v
  | fuel + 1, .ofType type, j => match b.nullableOf type with
    | some base => (match j with | .null => true | _ => false) || b.fitsIn fuel (.ofType base) j
    | none => match b.formOf type with
      | some f => b.fitsIn fuel f j
      | none => match b.objectOf type with
        | some t => j.isObject && t.attributes.all fun a => (if a.mandatory then Json.one else Json.atMostOne) j a.name (b.fitsIn fuel a.form)
        | none => fits fuel (.ofType type) j
  | fuel + 1, f, j => fits (fuel + 1) f j
/-- The value and the values inside it that have a type of the book, each with the name of its type. Those of a common type are left to `FiveG/CommonData/`. -/
def valuesIn (b : TypeBook) : (fuel : Nat) → CommonForm → Json → List (String × Json)
  | fuel + 1, .ofType type, j => match b.nullableOf type with
    | some base => (type, j) :: (match j with | .null => [] | _ => b.valuesIn fuel (.ofType base) j)
    | none => match b.formOf type with
      | some f => (type, j) :: b.valuesIn fuel f j
      | none => match b.objectOf type with
        | some t => (type, j) :: t.attributes.flatMap fun a => (j.values a.name).flatMap (b.valuesIn fuel a.form)
        | none => []
  | fuel + 1, .either x y, j => if b.fitsIn 24 x j then b.valuesIn fuel x j else b.valuesIn fuel y j
  | fuel + 1, .listFrom _ _ item, .array l => l.flatMap (b.valuesIn fuel item)
  | fuel + 1, .mapFrom _ item, .object l => l.flatMap fun (_, v) => b.valuesIn fuel item v
  | _, _, _ => []
def fitsType (b : TypeBook) (type : String) (j : Json) : Bool := b.fitsIn 24 (.ofType type) j
end TypeBook

/-! ## What goes with the objects of a book -/

def rowsIn (l : List CommonType) (type : String) : List CommonAttribute := ((l.find? (·.name == type)).map (·.attributes)).getD []

/-- What the attributes of an object ask of each other, in the case where it is asked: an empty case for always.
From: 29.512 5.6.2 -/
structure PolicyBond where
  type : String
  case : List String := []
  bond : CommonBond
/-- What a value of an attribute means. `field`: the attribute, empty when it is the value of the type itself; `written`: the value as a text, empty for an absent attribute; `says`: the meaning. `first`: an absent attribute has this meaning only as long as it was never supplied; afterwards it leaves the value as it was.
From: 29.512 5.6.2, 29.512 5.6.3 -/
structure PolicyMeaning where
  type : String
  field : String := ""
  written : String
  says : String
  first : Bool := false
/-- The values of enumerations with their meaning. -/
def meaningsIn (l : List CommonEnumeration) : List PolicyMeaning := l.flatMap fun e => e.values.map fun (v, s) => { type := e.name, written := v, says := s }

/-- The object without the attributes that are null: an attribute that is null is removed, and is not given. -/
def givenOnly : Json → Json
  | .object l => .object (l.filter fun (_, v) => match v with | .null => false | _ => true)
  | j => j

end FiveG.SmPolicy
