import FiveG.Rule
/-! JSON values as they arrive, before any check, and the vocabulary of the tables that define JSON data types. -/
namespace FiveG

/-- The characters written by these bytes in UTF-8. Called with `0 0`; `left` is how many bytes the current character still needs, `value` what was read of it. -/
def utf8 : List UInt8 → (left value : Nat) → List Char
  | [], _, _ => []
  | b :: r, left, value =>
    let n := b.toNat
    if n < 128 then Char.ofNat n :: utf8 r 0 0
    else if n < 192 then
      if left = 1 then Char.ofNat (value * 64 + (n - 128)) :: utf8 r 0 0 else utf8 r (left - 1) (value * 64 + (n - 128))
    else if n < 224 then utf8 r 1 (n - 192)
    else if n < 240 then utf8 r 2 (n - 224)
    else utf8 r 3 (n - 240)

/-- The text written by these bytes. -/
def textOf (bytes : List UInt8) : String := String.ofList (utf8 bytes 0 0)

/-- The bytes of a text that holds only ASCII characters. -/
def ascii (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

/-- The value of a hexadecimal digit, in either case. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- The number written by these hexadecimal digits, `none` if one of them is not a digit. -/
def hexNumber (cs : List Char) : Option Nat :=
  cs.foldl (fun n c => do return (← n) * 16 + (← hexDigit c)) (some 0)

/-- The number written by these decimal digits, `none` if there is none or if one of them is not a digit. -/
def decimalNumber (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none else some (cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

/-- A JSON value as it was sent. An object keeps its members in order, even when a name comes twice.
A number written with a fraction or an exponent is `decimal`, and is not an integer.
From: none, IETF RFC 8259 defines it
Also: JSON value -/
inductive Json where
  | null
  | bool (b : Bool)
  | integer (n : Int)
  | decimal (written : String)
  | string (s : String)
  | array (items : List Json)
  | object (members : List (String × Json))

namespace Json

/-- What follows the opening quote of a string: the string, and what comes after its closing quote. -/
def readString : List Char → (before : List Char) → Option (String × List Char)
  | [], _ => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r, before => readString r (Char.ofNat ((hexNumber [a, b, c, d]).getD 0) :: before)
  | '\\' :: 'n' :: r, before => readString r ('\n' :: before)
  | '\\' :: 't' :: r, before => readString r ('\t' :: before)
  | '\\' :: 'r' :: r, before => readString r ('\r' :: before)
  | '\\' :: c :: r, before => readString r (c :: before)
  | c :: r, before => if c = '\x22' then some (String.ofList before.reverse, r) else readString r (c :: before)

def skipSpace (cs : List Char) : List Char := cs.dropWhile fun c => c = ' ' || c = '\n' || c = '\r' || c = '\t'

def readNumber (cs : List Char) : Option (Json × List Char) :=
  let (word, rest) := cs.span fun c => c.isDigit || c = '-' || c = '+' || c = '.' || c = 'e' || c = 'E'
  match word with
  | [] => none
  | '-' :: ds => match decimalNumber ds with
    | some n => some (.integer (-(n : Int)), rest)
    | none => some (.decimal (String.ofList word), rest)
  | _ => match decimalNumber word with
    | some n => some (.integer n, rest)
    | none => some (.decimal (String.ofList word), rest)

mutual
/-- One value at the start of a text, and what follows it. `fuel` bounds the work. -/
def readValue : (fuel : Nat) → List Char → Option (Json × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skipSpace cs with
    | '{' :: r => match skipSpace r with
      | '}' :: r => some (.object [], r)
      | r => readMembers fuel r []
    | '[' :: r => match skipSpace r with
      | ']' :: r => some (.array [], r)
      | r => readItems fuel r []
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | c :: r => if c = '\x22' then (readString r []).map fun (s, r) => (.string s, r) else readNumber (c :: r)
    | [] => none
def readItems : (fuel : Nat) → List Char → (before : List Json) → Option (Json × List Char)
  | 0, _, _ => none
  | fuel + 1, cs, before =>
    match readValue fuel cs with
    | none => none
    | some (v, r) => match skipSpace r with
      | ',' :: r => readItems fuel r (v :: before)
      | ']' :: r => some (.array (v :: before).reverse, r)
      | _ => none
def readMembers : (fuel : Nat) → List Char → (before : List (String × Json)) → Option (Json × List Char)
  | 0, _, _ => none
  | fuel + 1, cs, before =>
    match skipSpace cs with
    | [] => none
    | c :: r =>
      if c ≠ '\x22' then none else
      match readString r [] with
      | none => none
      | some (name, r) => match skipSpace r with
        | ':' :: r => match readValue fuel r with
          | none => none
          | some (v, r) => match skipSpace r with
            | ',' :: r => readMembers fuel r ((name, v) :: before)
            | '}' :: r => some (.object ((name, v) :: before).reverse, r)
            | _ => none
        | _ => none
end

/-- The JSON value that these bytes write, `none` when they do not write exactly one. -/
def read (bytes : List UInt8) : Option Json :=
  match readValue (bytes.length + 1) (utf8 bytes 0 0) with
  | some (v, r) => if (skipSpace r).isEmpty then some v else none
  | none => none

/-- The values that an object gives to a name: none if the attribute is absent, several if it is repeated. -/
def values (j : Json) (name : String) : List Json :=
  match j with
  | .object ms => (ms.filter fun m => m.1 == name).map (·.2)
  | _ => []

def isObject : Json → Bool | .object _ => true | _ => false
def isString : Json → Bool | .string _ => true | _ => false
def isInteger : Json → Bool | .integer _ => true | _ => false
def integer? : Json → Option Int | .integer n => some n | _ => none
def string? : Json → Option String | .string s => some s | _ => none
def items : Json → List Json | .array l => l | _ => []

/-- The attribute is there, whatever its value. -/
def has (j : Json) (name : String) : Bool := !(j.values name).isEmpty

/-- Cardinality 1: the attribute is there once, with a value of this type. -/
def one (j : Json) (name : String) (type : Json → Bool) : Bool :=
  match j.values name with | [v] => type v | _ => false

/-- Cardinality 0..1: the attribute is absent, or there once with a value of this type. -/
def atMostOne (j : Json) (name : String) (type : Json → Bool) : Bool :=
  match j.values name with | [] => true | [v] => type v | _ => false

/-- An array of at least one element, all of this type. -/
def isArrayOf (type : Json → Bool) : Json → Bool
  | .array l => !l.isEmpty && l.all type
  | _ => false

/-- One of the values of an enumeration. -/
def isOneOf (names : List String) : Json → Bool
  | .string s => names.contains s
  | _ => false

/-- Two values say the same thing: the order of the members of an object does not count. `fuel` bounds the depth. -/
def sameUpTo : (fuel : Nat) → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .integer a, .integer b => a == b
  | _ + 1, .decimal a, .decimal b => a == b
  | _ + 1, .string a, .string b => a == b
  | fuel + 1, .array a, .array b => a.length == b.length && (a.zip b).all fun (x, y) => sameUpTo fuel x y
  | fuel + 1, .object a, .object b => a.length == b.length && a.all fun (n, x) => b.any fun (m, y) => n == m && sameUpTo fuel x y
  | _ + 1, _, _ => false

def same (a b : Json) : Bool := sameUpTo 64 a b

/-- A string in the "date-time" format of OpenAPI, as 29.122 5.2.1.3.2 defines DateTime: `2026-12-29T10:00:00Z`, with an optional fraction, and `Z` or an offset. -/
def isDateTime : Json → Bool
  | .string s =>
    let shape (cs form : List Char) : Bool := cs.length == form.length && (cs.zip form).all fun (c, f) => if f = '0' then c.isDigit else c = f
    let cs := s.toList
    let rest := cs.drop 19
    let zone := match rest with
      | '.' :: r => if (r.takeWhile Char.isDigit).isEmpty then [] else r.dropWhile Char.isDigit
      | _ => rest
    shape (cs.take 19) "0000-00-00T00:00:00".toList && (zone = ['Z'] || shape zone "+00:00".toList || shape zone "-00:00".toList)
  | _ => false

end Json
end FiveG
