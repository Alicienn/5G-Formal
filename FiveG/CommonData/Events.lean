import FiveG.Sbi.Events

/-! What can happen around the values of the common data types, beside the messages and acts of `FiveG/Sbi/Events.lean` (29.571 5).

These types have no message of their own: any request or response of a service may carry their values. Before a node sends a message, it says with `carriesValue` where a value of a common data type stands in it, and what it knows of this value. The rules then look at this value and at all those inside it. A node that received a value says with `concludes` what it takes from it, and with `performs` what it does because of it.

The circumstances are written in the words of the tables: those of `needed`, `wanted`, `offered` and `barred` in `GenericTypes.lean` and `NetworkTypes.lean`, those of the cases and duties beside the rules. What is not said is not judged. What a sender knows is given as pairs: the name that the table gives in `says` to what an attribute holds, with the JSON value, written as a text; the other names are given beside the rules that read them. -/
namespace FiveG.CommonData
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said)
open FiveG.Sbi

/-- * `carriesValue exchange place type told known`: the message that the node sends next in this exchange has a value of this type at this place. `told`: circumstances of this value, and whether each holds; `known`: what the node knows that the value has to give. Both are about the value itself, not about those inside it: another act says what there is to say of one of them. It is told before the message.
  The place is `body`, or names of attributes behind it, `body/ueLocation/nrLocation`, where `*` is each element of an array or each value of a map and `#` each key of a map; or `query/` and the name of a parameter; or `path/` and the number of a segment from 0.
* `concludes type value field beside result`: the node takes this from a value of this type that it received, written as JSON. `field`: what it looks for, such as an attribute; `beside`: what else it uses.
* `performs deed told b`: in these circumstances the node does this, or does not. The deeds are those of the tables of duties beside the rules.
They change nothing in what is remembered of HTTP.
From: none, it gathers what 29.571 says can happen to a value -/
inductive CommonAct where
  | carriesValue (exchange : Nat) (place type : String) (told : List (String × Bool)) (known : List (String × String))
  | concludes (type value field : String) (beside : List (String × String)) (result : String)
  | performs (deed : String) (told : List (String × Bool)) (b : Bool)
deriving DecidableEq

def CommonAct.words : CommonAct → String
  | .carriesValue .. => "common data carries"
  | .concludes .. => "common data concludes"
  | .performs .. => "common data performs"
def CommonAct.data : CommonAct → Octets
  | .carriesValue e p t l k => join [pack e, pack p, pack t, pack l, pack k]
  | .concludes t v f g r => join [pack t, pack v, pack f, pack g, pack r]
  | .performs d l b => join [pack d, pack l, pack b]
def CommonAct.ofWords (words : String) (o : Octets) : Option CommonAct :=
  let l := partsOf o
  match words with
  | "common data carries" => some (.carriesValue (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "common data concludes" => some (.concludes (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "common data performs" => some (.performs (part l 0) (part l 1) (part l 2))
  | _ => none
instance : Said CommonAct := ⟨CommonAct.words, CommonAct.data, CommonAct.ofWords⟩

example : ∀ a ∈ ([.carriesValue 7 "body/x" "Tai" [("a", true), ("b", false)] [("c", "{}")], .concludes "Fqdn" "\"a.b\"" "x" [("y", "z")] "same", .performs "d" [("e", true)] false] : List CommonAct),
  CommonAct.ofWords a.words a.data = some a := by decide +kernel

end FiveG.CommonData
