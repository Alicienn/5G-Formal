import FiveG.CommonData.SimpleTypes
import FiveG.CommonData.Enumerations
import FiveG.CommonData.GenericTypes
import FiveG.CommonData.NetworkTypes
import FiveG.CommonData.ServiceTypes
import FiveG.CommonData.TraceTypes
import FiveG.CommonData.MbsTypes
import FiveG.CommonData.ImsTypes

/-! All the common data types together, and how a JSON value is held against them (29.571 5). -/
namespace FiveG.CommonData

/-! ## The types by their name

More types are added here, at the end of each list. -/

def allSimpleTypes : List (String × CommonForm) := genericSimpleTypes ++ nullAndLinks ++ identitySimpleTypes ++ networkSimpleTypes ++ objectsAsText ++ typesFromElsewhere ++
  qosSimpleTypes ++ serviceSimpleTypes ++ traceSimpleTypes ++ mbsSimpleTypes ++ mbsTypesFromElsewhere ++ imsSimpleTypes
def allEnumerations : List CommonEnumeration := genericEnumerations ++ accessEnumerations ++ serviceEnumerations ++ qosEnumerations ++ barringEnumerations ++ traceEnumerations ++ traceCountEnumerations ++ mbsEnumerations ++ imsEnumerations
def allObjects : List CommonType := genericTypes ++ identityTypes ++ sliceTypes ++ locationTypes ++ areaTypes ++ authorizationTypes ++ trafficTypes ++ sessionTypes ++
  qosTypes ++ serviceTypes ++ traceTypes ++ mbsTypes ++ channelTypes ++ imsEventTypes ++ callerTypes
def allNullables : List (String × String) := nullableSimpleTypes ++ nullableEnumerations ++ nullableObjects ++ nullableQosTypes ++ nullableQosEnumerations ++ nullableQosObjects ++ nullableServiceTypes ++
  nullableTraceTypes ++ nullableMbsObjects ++ nullableImsTypes

def nullableBase (type : String) : Option String := (allNullables.find? (·.1 == type)).map (·.2)
/-- The form of a type that is no object, `none` for the others. -/
def simpleFormOf (type : String) : Option CommonForm := match allSimpleTypes.find? (·.1 == type) with
  | some (_, f) => some f
  | none => (allEnumerations.find? (·.name == type)).map fun e => .oneOf (e.values.map (·.1))
def objectType (type : String) : Option CommonType := allObjects.find? (·.name == type)

/-! ## A value and its type -/

def inBounds (least most : Option Int) (n : Int) : Bool := least.all (· ≤ n) && most.all (n ≤ ·)
/-- The value has this form: its type, its range or its pattern; for an object, its mandatory attributes, each attribute at most once, and each with the form of its own type. `fuel` bounds the depth. -/
def fits : (fuel : Nat) → CommonForm → Json → Bool
  | 0, _, _ => false
  | _ + 1, .anyJson, _ => true
  | _ + 1, .flagValue, .bool _ => true
  | _ + 1, .onlyTrue, .bool b => b
  | _ + 1, .numeral, .integer _ => true
  | _ + 1, .numeral, .decimal _ => true
  | _ + 1, .whole least most, .integer n => inBounds least most n
  | _ + 1, .such test, .string s => test s
  | _ + 1, .oneOf values, .string s => values.contains s
  | _ + 1, .onlyNull, .null => true
  | _ + 1, .emptyObject, .object l => l.isEmpty
  | _ + 1, .anyObject, .object _ => true
  | fuel + 1, .either a b, j => fits fuel a j || fits fuel b j
  | fuel + 1, .listFrom least most item, .array l => least ≤ l.length && most.all (l.length ≤ ·) && l.all (fits fuel item)
  | fuel + 1, .mapFrom key item, .object l => !l.isEmpty && l.all fun (k, v) => fits fuel key (.string k) && fits fuel item v
  | fuel + 1, .ofType type, j => match nullableBase type with
    | some base => (match j with | .null => true | _ => false) || fits fuel (.ofType base) j
    | none => match simpleFormOf type with
      | some f => fits fuel f j
      | none => match objectType type with
        | some t => j.isObject && t.attributes.all fun a => (if a.mandatory then Json.one else Json.atMostOne) j a.name (fits fuel a.form)
        | none => false
  | _ + 1, _, _ => false
def fitsType (type : String) (j : Json) : Bool := fits 24 (.ofType type) j

/-- The value and all the values inside it, each with the name of its common data type. -/
def valuesInside : (fuel : Nat) → CommonForm → Json → List (String × Json)
  | fuel + 1, .ofType type, j => (type, j) :: match nullableBase type with
    | some base => (match j with | .null => [] | _ => valuesInside fuel (.ofType base) j)
    | none => match simpleFormOf type with
      | some f => valuesInside fuel f j
      | none => match objectType type with
        | some t => t.attributes.flatMap fun a => (j.values a.name).flatMap (valuesInside fuel a.form)
        | none => []
  | fuel + 1, .either a b, j => if fits 24 a j then valuesInside fuel a j else valuesInside fuel b j
  | fuel + 1, .listFrom _ _ item, .array l => l.flatMap (valuesInside fuel item)
  | fuel + 1, .mapFrom _ item, .object l => l.flatMap fun (_, v) => valuesInside fuel item v
  | _, _, _ => []

/-- A value as a text: a string as it is, a number in decimal digits, true, false or null; of an array or an object, only whether it is empty. -/
def plainText : Json → String
  | .string s => s
  | .integer n => if n < 0 then "-" ++ toString n.natAbs else toString n.natAbs
  | .decimal w => w
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .array l => if l.isEmpty then "[]" else "[...]"
  | .object l => if l.isEmpty then "{}" else "{...}"
/-- What the attribute holds, as a text; an empty name for the value itself. Nothing when it is absent. -/
def textIn (j : Json) (field : String) : String := if field == "" then plainText j else match j.values field with | v :: _ => plainText v | [] => ""

def hasOneOf (j : Json) (names : List String) : Bool := names.any j.has
def CommonBond.holds (j : Json) : CommonBond → Bool
  | .someOf l => hasOneOf j l
  | .oneOnly l => (l.filter j.has).length == 1
  | .oneGroup a b => hasOneOf j a != hasOneOf j b
  | .neverBoth a b => !(j.has a && j.has b)
  | .bothOrNone a b => j.has a == j.has b
  | .onlyWith a l => !j.has a || hasOneOf j l
  | .calls a values l => !values.contains (textIn j a) || l.all j.has
  | .callsOne a values l => !values.contains (textIn j a) || hasOneOf j l
  | .settles a value b other => textIn j a != value || textIn j b == other
  | .shuts a values l => !values.contains (textIn j a) || !hasOneOf j l

/-- The first value says what the second one does: letters in either case, the members of an object and the elements of an array in any order. An object may have more members than the second one. -/
def sameContent : (fuel : Nat) → Json → Json → Bool
  | fuel + 1, .array a, .array b => a.length == b.length && a.all (fun x => b.any (sameContent fuel x)) && b.all fun y => a.any fun x => sameContent fuel x y
  | fuel + 1, .object a, .object b => b.all fun (n, y) => a.any fun (m, x) => n == m && sameContent fuel x y
  | _ + 1, .array _, _ => false
  | _ + 1, .object _, _ => false
  | _ + 1, _, .array _ => false
  | _ + 1, _, .object _ => false
  | _ + 1, a, b => FiveG.Sbi.sameText (plainText a) (plainText b)
  | 0, _, _ => false

/-- The JSON value that a text writes, null if it writes none. -/
def readJson (s : String) : Json := (Json.read (ascii s)).getD .null
/-- A JSON value as a text, with quotes and backslashes escaped. -/
def writeJson : (fuel : Nat) → Json → String
  | 0, _ => "null"
  | fuel + 1, j =>
    let quote (s : String) : String := "\"" ++ String.ofList (s.toList.flatMap fun c => if c == '\x22' || c == '\\' then ['\\', c] else [c]) ++ "\""
    let commas (l : List String) : String := match l with | [] => "" | a :: r => r.foldl (fun t b => t ++ "," ++ b) a
    match j with
    | .string s => quote s
    | .array l => "[" ++ commas (l.map (writeJson fuel)) ++ "]"
    | .object l => "{" ++ commas (l.map fun (n, v) => quote n ++ ":" ++ writeJson fuel v) ++ "}"
    | v => plainText v

/-- Every type that a table names is in a table, and no name stands twice. -/
def typeNames : List String := allSimpleTypes.map (·.1) ++ allEnumerations.map (·.name) ++ allObjects.map (·.name) ++ allNullables.map (·.1)
def namesIn : CommonForm → List String
  | .ofType t => [t]
  | .either a b => namesIn a ++ namesIn b
  | .listFrom _ _ a => namesIn a
  | .mapFrom a b => namesIn a ++ namesIn b
  | _ => []
example : ((allObjects.flatMap fun t => t.attributes.flatMap fun a => namesIn a.form) ++ allSimpleTypes.flatMap (fun p => namesIn p.2) ++ allNullables.map (·.2)).all typeNames.contains = true := by decide +kernel
example : typeNames.Nodup := by decide +kernel
example : fitsType "Tai" (readJson "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}") = true ∧ fitsType "TaiRm" .null = true ∧ fitsType "Tai" .null = false := by decide +kernel

end FiveG.CommonData
