import FiveG.CommonData.Node

/-! What the values of some common data types amount to: the features of a bit mask, whether a text matches, whether an address is in a range, what a change does to a resource (29.571 5.2, 5.4). The rules compare with it what a node writes or takes. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-! ## Features -/

/-- The feature with this number, from 1, is in the mask: the last digit holds the features 1 to 4, its lowest bit the first of them. A feature without a digit is not in it. -/
def featureIn (mask : String) (n : Nat) : Bool := 0 < n && ((mask.toList.reverse[(n - 1) / 4]?).bind hexDigit).any fun d => d / 2 ^ ((n - 1) % 4) % 2 == 1
def numberOf (s : String) : Nat := (decimalNumber s.toList).getD 0

/-! ## Matching -/

/-- The part stands somewhere in the text. -/
def standsIn (part : List Char) : List Char → Bool
  | [] => part.isEmpty
  | c :: r => part.isPrefixOf (c :: r) || standsIn part r
/-- The text meets a condition with a matching operator. `none` for an operator that no table has. -/
def meetsCondition (text : List Char) (operator : String) (model : List Char) : Option Bool := match operator with
  | "FULL_MATCH" => some (text == model)
  | "MATCH_ALL" => some true
  | "STARTS_WITH" => some (model.isPrefixOf text)
  | "NOT_START_WITH" => some (!model.isPrefixOf text)
  | "ENDS_WITH" => some (model.reverse.isPrefixOf text.reverse)
  | "NOT_END_WITH" => some (!model.reverse.isPrefixOf text.reverse)
  | "CONTAINS" => some (standsIn model text)
  | "NOT_CONTAIN" => some (!standsIn model text)
  | _ => none
/-- The conditions of a matching rule, of an FQDN pattern or of a condition alone. -/
def conditionsOf (type : String) (j : Json) : List Json := match type with
  | "StringMatchingCondition" => [j]
  | "StringMatchingRule" => (j.values "stringMatchingConditions").flatMap Json.items
  | "FqdnPatternMatchingRule" => (j.values "stringMatchingRule").flatMap fun r => (r.values "stringMatchingConditions").flatMap Json.items
  | _ => []
/-- Whether the text meets each condition; an FQDN is compared without regard to case. -/
def verdictsOn (type : String) (j : Json) (text : String) : List (Option Bool) :=
  let letters (s : String) : List Char := if type == "FqdnPatternMatchingRule" then Http.lower s.toList else s.toList
  (conditionsOf type j).map fun c => meetsCondition (letters text) (textIn c "matchingOperator") (letters (textIn c "matchingString"))

/-! ## Queries -/

/-- Whether an atom holds: `facts` says of the parameter and its value, written `nf-type=AMF`, whether it is so; `negative` turns it round. -/
def atomHolds (facts : List (String × String)) (j : Json) : Option Bool :=
  ((facts.find? (·.1 == textIn j "attr" ++ "=" ++ textIn j "value")).map (·.2 == "true")).map (· != (textIn j "negative" == "true"))
def allSaid (l : List (Option Bool)) (f : List Bool → Bool) : Option Bool := if l.isEmpty || l.any Option.isNone then none else some (f (l.filterMap id))
def unitHolds (facts : List (String × String)) (name : String) (j : Json) : Option Bool := allSaid (((j.values name).flatMap Json.items).map (atomHolds facts)) fun l => if name == "cnfUnit" then l.any id else l.all id
/-- Whether a query holds: a conjunctive one if each unit has an atom that holds, a disjunctive one if all the atoms of some unit hold. `none` if something is not said. -/
def queryHolds (facts : List (String × String)) (type : String) (j : Json) : Option Bool :=
  let units (name item : String) (f : List Bool → Bool) : Option Bool := allSaid (((j.values name).flatMap Json.items).map (unitHolds facts item)) f
  match type with
  | "CnfUnit" => unitHolds facts "cnfUnit" j
  | "DnfUnit" => unitHolds facts "dnfUnit" j
  | "Atom" => atomHolds facts j
  | "Cnf" | "Dnf" | "ComplexQuery" => if j.has "cnfUnits" then units "cnfUnits" "cnfUnit" (·.all id) else units "dnfUnits" "dnfUnit" (·.any id)
  | _ => none

/-! ## Ranges -/

def wordsValue (l : List Nat) : Nat := l.foldl (fun n g => n * 65536 + g) 0
/-- The first and the last number that a text stands for: an address, or all those of a network; six hexadecimal digits for an SD. -/
def spanOf (type text : String) : Option (Nat × Nat) := match type with
  | "Ipv4AddressRange" => if isIpv4 text then let n := (cut '.' text).foldl (fun n p => n * 256 + numberOf p) 0; some (n, n) else none
  | "SdRange" => if hexIn 6 6 text then (hexNumber text.toList).map fun n => (n, n) else none
  | "Ipv6AddressRange" | "Ipv6PrefixRange" => match cut '/' text with
    | [a] => (readIpv6 false a).map fun r => (wordsValue r.1, wordsValue r.1)
    | [a, n] => if !isPrefixLength n then none else (readIpv6 false a).map fun r => let size := 2 ^ (128 - numberOf n); let low := wordsValue r.1 / size * size; (low, low + size - 1)
    | _ => none
  | _ => none
/-- The first and the last number of a range. The last one of a range of IPv6 networks is the last address of its last network. -/
def rangeSpan (type : String) (j : Json) : Option (Nat × Nat) := match spanOf type (textIn j "start"), spanOf type (textIn j "end") with
  | some a, some b => some (a.1, b.2)
  | _, _ => none
def isInRange (type : String) (j : Json) (text : String) : Option Bool := match rangeSpan type j, spanOf type text with
  | some r, some x => some (r.1 ≤ x.1 && x.2 ≤ r.2)
  | _, _ => none

/-! ## Changes of a resource -/

/-- The names and indexes of a pointer. -/
def pointerParts (s : String) : List String := ((cut '/' s).drop 1).map fun p => String.ofList (plain p.toList) where
  plain : List Char → List Char
    | '~' :: '1' :: r => '/' :: plain r
    | '~' :: '0' :: r => '~' :: plain r
    | c :: r => c :: plain r
    | [] => []
def indexIn (length : Nat) (s : String) : Option Nat := if s.toList.all Char.isDigit && decimalTo length s then some (numberOf s) else none
/-- The value at this place, and what is left without it. `none` if there is nothing there. -/
def takeOut : List String → Json → Option (Json × Json)
  | [], j => some (j, .null)
  | [n], .object l => (l.find? (·.1 == n)).map fun p => (p.2, .object (l.filter (·.1 != n)))
  | [n], .array l => (indexIn l.length n).bind fun i => l[i]?.map fun v => (v, .array (l.eraseIdx i))
  | n :: r, .object l => (l.find? (·.1 == n)).bind fun p => (takeOut r p.2).map fun (v, j) => (v, .object (l.map fun q => if q.1 == n then (n, j) else q))
  | n :: r, .array l => (indexIn l.length n).bind fun i => l[i]?.bind fun x => (takeOut r x).map fun (v, j) => (v, .array (l.set i j))
  | _, _ => none
/-- The value put at this place: it takes the place of a member, comes before the element of an array with this index, or after the last one. `none` if what should hold it is not there, or if the index is beyond the end. -/
def putIn (v : Json) : List String → Json → Option Json
  | [], _ => some v
  | [n], .object l => some (.object (if l.any (·.1 == n) then l.map fun q => if q.1 == n then (n, v) else q else l ++ [(n, v)]))
  | [n], .array l => if n == "-" then some (.array (l ++ [v])) else (indexIn l.length n).map fun i => .array (l.take i ++ v :: l.drop i)
  | n :: r, .object l => (l.find? (·.1 == n)).bind fun p => (putIn v r p.2).map fun j => .object (l.map fun q => if q.1 == n then (n, j) else q)
  | n :: r, .array l => (indexIn l.length n).bind fun i => l[i]?.bind fun x => (putIn v r x).map fun j => .array (l.set i j)
  | _, _ => none
/-- The resource after a change, as a text: `no resource` when it is deleted, `error` when the change cannot be made. -/
def afterChange (before : Option Json) (item : Json) : Option Json ⊕ String :=
  let path := pointerParts (textIn item "path"); let source := pointerParts (textIn item "from"); let new := (item.values "newValue").headD .null
  let result (o : Option Json) : Option Json ⊕ String := match o with | some j => .inl (some j) | none => .inr "error"
  match textIn item "op", before with
  | "ADD", some j => result (putIn new path j)
  | "ADD", none => if path.isEmpty then .inl (some new) else .inr "error"
  | "REMOVE", some j => if path.isEmpty then .inl none else result ((takeOut path j).map (·.2))
  | "REPLACE", some j => result (if path.isEmpty then some new else (takeOut path j).bind fun (_, k) => putIn new path k)
  | "MOVE", some j => if source.isPrefixOf path && source != path then .inr "error" else result ((takeOut source j).bind fun (v, k) => putIn v path k)
  | _, _ => .inr "error"
def saysResource (result : String) : Option Json ⊕ String → Bool
  | .inl (some j) => (Json.read (ascii result)).any (Json.same j)
  | .inl none => result == "no resource"
  | .inr t => result == t

/-! ## Other values -/

/-- A slice as a text, such as `1-0000ab`, is among those of an ExtSnssai. FFFFFF in the ranges stands for no SD. -/
def coversSlice (j : Json) (slice : String) : Bool :=
  let sst := (cut '-' slice).headD ""; let sd := ((cut '-' slice)[1]?).getD "FFFFFF"
  textIn j "sst" == sst && (if textIn j "wildcardSd" == "true" then true
    else if j.has "sdRanges" then ((j.values "sdRanges").flatMap Json.items).any fun r => isInRange "SdRange" r sd == some true
    else sameText (if j.has "sd" then textIn j "sd" else "FFFFFF") sd)
/-- The period that goes with this load: the one of the highest load of the list that it reaches. -/
def periodFor (load : Nat) (l : List Json) : Option String :=
  ((l.filter fun p => p.has "percValueNfLoad" && numberOf (textIn p "percValueNfLoad") ≤ load).foldl (fun (best : Option (Nat × String)) p =>
    let n := numberOf (textIn p "percValueNfLoad"); if best.all (·.1 < n) then some (n, textIn p "repPeriod") else best) none).map (·.2)
/-- The number that hexadecimal digits write, in decimal digits; in a text with hyphens, those of the last part. -/
def hexValue (s : String) : String := match hexNumber (((cut '-' s).getLast?).getD "").toList with | some n => toString n | none => ""
/-- The text that stands for an object in a key. -/
def objectText (j : Json) : String := ((["sst", "mcc", "mnc", "sd", "nid"].filter j.has).map (textIn j)).foldl (fun s t => if s == "" then t else s ++ "-" ++ t) ""
/-- The numbers written in a text. -/
def numbersIn (s : String) : List String := ((s.toList.foldr (fun c (l : List (List Char)) => if c.isDigit then (match l with | w :: r => (c :: w) :: r | [] => [[c]]) else [] :: l) [[]]).filter (!·.isEmpty)).map String.ofList

/-! ## Questions of single rules -/

/-- What an attribute holds, behind this path of names, as a text. -/
def textBehind (path : List String) (j : Json) : String := ((placesIn path j).map plainText).headD ""
def membersOf : Json → List String | .object l => l.map (·.1) | _ => []
/-- The text in the place of a parameter of this kind; for a member of a JSON body, its name is already given as a pointer. `none` for a kind that the table does not have. -/
def parameterText (kind name : String) : Option String := match kind with
  | "member of a JSON body" => some name
  | "header" => some ("header: " ++ name)
  | "query parameter" => some ("query: " ++ name)
  | "part of the path" => some ("{" ++ name ++ "}")
  | "claim of an access token" => some ("access-token-claim: " ++ name)
  | _ => none
/-- The parts of a URI that carry data: its path segments, and the names and values of its query. -/
def piecesOfUri (s : String) : List String := (s.toList.foldr (fun c (l : List (List Char)) => if "/?&=#".toList.contains c then [] :: l else match l with | w :: r => (c :: w) :: r | [] => [[c]]) [[]]).map String.ofList
/-- This part says the data, and every reserved character in it is encoded. -/
def saysEncoded (data part : String) : Bool := percentDecode part == data && !part.toList.any (":/?#[]@!$&'()*+,;=".toList.contains ·)
/-- MNC in three digits, as in the name of a set. -/
def threeDigits (mnc : String) : String := if mnc.toList.length == 2 then "0" ++ mnc else mnc
/-- The network and the identity of an offload identifier, and its version. -/
def offloadParts (s : String) : List String × Option Nat := ((cut '-' s).take 3, ((cut '-' s)[3]?).bind fun v => (after "v" v).bind decimalNumber)
/-- All the changes made one after the other. -/
def afterChanges (before : Json) (l : List Json) : Option Json ⊕ String := l.foldl (fun r item => match r with | .inl j => afterChange j item | .inr t => .inr t) (.inl (some before))
/-- The CAGs configured after this operation on a list of them, in any order. -/
def cagsAfter (operation : String) (old new : List String) : List String := match operation with
  | "ADD" => old ++ new.filter (!old.contains ·)
  | "REMOVE" => old.filter (!new.contains ·)
  | _ => new
/-- The same texts, in any order.
Differs: FiveG.Nrf.sameUris, the URIs in an answer of the NRF, whose files these tables do not need -/
def sameMembers (a b : List String) : Bool := a.all b.contains && b.all a.contains
def textsIn (j : Json) : List String := j.items.map plainText

example : featureIn "80000000" 32 = true ∧ featureIn "001" 1 = true ∧ featureIn "001" 2 = false ∧ featureIn "1" 9 = false ∧ featureIn "A" 2 = true := by decide +kernel
example : isInRange "Ipv6PrefixRange" (readJson "{\"start\":\"240e:6a::/32\",\"end\":\"250e:6a::/32\"}") "250e:6a:ffff::1" = some true := by decide +kernel
example : numbersIn "failed [operation 14: 4]" = ["14", "4"] ∧ objectText (readJson "{\"sd\":\"0000ab\",\"sst\":1}") = "1-0000ab" := by decide +kernel

end FiveG.CommonData
