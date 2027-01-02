import FiveG.SmPolicy.Procedures

/-! How the rules on the content of policy decisions read a decision: the references from rules to other objects of the decision, and the changes that a later decision describes (29.512 4.2.6). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (entriesOf)
open FiveG.CommonData

/-! ## References -/

/-- Where a PCC rule or a session rule refers to another object of the decision, and the map that holds this object. -/
def decisionLinks : List (List String × String) := [
  (["pccRules", "*", "refQosData"], "qosDecs"), (["pccRules", "*", "refAltQosParams"], "qosDecs"), (["pccRules", "*", "refTcData"], "traffContDecs"), (["pccRules", "*", "refChgData"], "chgDecs"),
  (["pccRules", "*", "refChgN3gData"], "chgDecs"), (["pccRules", "*", "refUmData"], "umDecs"), (["pccRules", "*", "refUmN3gData"], "umDecs"), (["pccRules", "*", "refQosMon"], "qosMonDecs"),
  (["pccRules", "*", "refCondData"], "conds"), (["sessRules", "*", "refUmData"], "umDecs"), (["sessRules", "*", "refUmN3gData"], "umDecs"), (["sessRules", "*", "refCondData"], "conds")]
/-- The objects to which the rules of a decision refer: the map and the key. -/
def referredIn (j : Json) : List (String × String) := decisionLinks.flatMap fun (p, m) => (valuesThrough p j).filterMap fun v => match v with | .string s => some (m, s) | _ => none
/-- The entry of a map of the decision, if it has one. Without a map, the attribute of the decision with the name `key`. -/
def entryOf (j : Json) (map key : String) : Option Json := if map == "" then (j.values key).head? else ((j.values map).flatMap entriesOf).find? (·.1 == key) |>.map (·.2)
/-- The decision holds this object, and does not take it away. -/
def holdsObject (j : Json) (map key : String) : Bool := (entryOf j map key).any (·.isObject)
example : let j := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refCondData\":\"k1\"}},\"qosDecs\":{\"q1\":{\"qosId\":\"q1\"}},\"conds\":{\"k1\":null}}"
  referredIn j = [("qosDecs", "q1"), ("conds", "k1")] ∧ (referredIn j).map (fun (m, k) => holdsObject j m k) = [true, false] := by decide +kernel

/-! ## Changes -/

/-- The new value has everything that the change has: for an object, each attribute, one after the other in the same way; anything else, null included, whole. -/
def coversChange : (fuel : Nat) → Json → Json → Bool
  | fuel + 1, .object new, .object change => change.all fun (n, c) => new.any fun (m, v) => n == m && coversChange fuel v c
  | _, new, change => sameContent 24 new change && sameContent 24 change new
example : coversChange 9 (readJson "{\"a\":{\"b\":1,\"c\":2},\"d\":null}") (readJson "{\"a\":{\"b\":1},\"d\":null}") = true ∧ coversChange 9 (readJson "{\"a\":{\"b\":1}}") (readJson "{\"a\":{\"b\":2}}") = false ∧
  coversChange 9 (readJson "{\"a\":[1,2]}") (readJson "{\"a\":[1]}") = false := by decide +kernel
/-- A change that the sender wants to make to an entry of a map, as it tells it: `{"map": …, "key": …, "value": …}`. An empty `map` stands for the decision itself: the change is then to its attribute `key`. -/
def changeParts (s : String) : String × String × Json := let j := readJson s; (textIn j "map", textIn j "key", ((j.values "value").head?).getD .null)
/-- The attribute of the entries of a map that holds their identity. -/
def identityOf (map : String) : String := ((policyMaps.find? fun (t, f, _) => t == "SmPolicyDecision" && f == map).map (·.2.2)).getD ""
/-- The entry or the attribute is there with everything that the sender tells of it, and the identity in an entry is equal to its key. -/
def addsEntry (j : Json) (s : String) : Bool := let (m, k, v) := changeParts s; (entryOf j m k).any fun e => (m == "" || (e.isObject && textIn e (identityOf m) == k)) && coversChange 24 e v
/-- Neither the entry nor the attribute is there. -/
def leavesOut (j : Json) (s : String) : Bool := let (m, k, _) := changeParts s; (entryOf j m k).isNone
/-- The entry is null. -/
def deletesEntry (j : Json) (s : String) : Bool := let (m, k, _) := changeParts s; (entryOf j m k).any (· matches .null)

example : let j := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"5qi\":7},\"q2\":null},\"offline\":true}"
  addsEntry j "{\"map\":\"qosDecs\",\"key\":\"q1\",\"value\":{\"5qi\":7}}" = true ∧ addsEntry j "{\"map\":\"\",\"key\":\"offline\",\"value\":true}" = true ∧ addsEntry j "{\"map\":\"qosDecs\",\"key\":\"q2\",\"value\":{}}" = false ∧
  deletesEntry j "{\"map\":\"qosDecs\",\"key\":\"q2\"}" = true ∧ leavesOut j "{\"map\":\"qosDecs\",\"key\":\"q3\"}" = true := by decide +kernel

/-! ## Counts -/

/-- How many elements the attribute has. A value that is not an array counts as one. -/
def countIn (j : Json) (field : String) : Nat := ((j.values field).map fun v => match v with | .array l => l.length | .null => 0 | _ => 1).sum

/-- Each of these numbers comes once. -/
def allDiffer (l : List String) : Bool := l.all fun a => l.countP (· == a) == 1

/-- A whole number that the sender knows, or that stands in an attribute.
Differs: FiveG.Nrf.numberIn, which is in a file of rules of the NRF that this package does not load -/
def numberOf (s : String) : Option Nat := decimalNumber s.toList

/-- A bit rate such as `1.5 Gbps`, in bits per second; part of a bit is left out. -/
def rateOf (s : String) : Option Nat := match cut ' ' s with
  | [n, u] => match bitRateUnits.findIdx? (· == u), cut '.' n with
    | some i, [w] => (numberOf w).map (· * 1000 ^ i)
    | some i, [w, f] => match numberOf (w ++ f) with | some k => some (k * 1000 ^ i / 10 ^ f.length) | none => none
    | _, _ => none
  | _ => none
example : ["10 Mbps", "1.5 Gbps", "0.25 Kbps", "x", "3 apples"].map rateOf = [some 10000000, some 1500000000, some 250, none, none] := by decide +kernel
/-- Each direction of the first session AMBR is not above that of the second one. -/
def withinAmbr (a most : Json) : Bool := ["uplink", "downlink"].all fun d => match rateOf (textIn a d), rateOf (textIn most d) with | some x, some y => x ≤ y | _, _ => true

end FiveG.SmPolicy
