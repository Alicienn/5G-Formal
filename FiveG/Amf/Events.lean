import FiveG.Sbi.Events

/-! What can happen around an AMF and the network functions that use its services, beside the messages and acts of `FiveG/Sbi/Events.lean` and the values and conclusions of `FiveG/CommonData/Events.lean` (29.518 4.1, 6.1).

A node says with `intends` which operation its next request is meant for, with `knows` what holds of an exchange before it sends its message, with `goesOnFrom` on which earlier exchange this one rests, and with `does` what it does, or does not, in some circumstances.

Operations, circumstances, deeds and what is known are texts, those of the tables beside the rules. The other services of the AMF add their own texts and their own tables, without a change here. What is not said is not judged. -/
namespace FiveG.Amf
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said)

/-- * `does exchange deed about told known done`: in these circumstances the node does this, or does not (`done`). `about`: the thing concerned; `known`: what it uses or what comes out, by name; `exchange`: the exchange that gives the occasion, 0 for none.
* `knows exchange told`: circumstances of an exchange, such as the features in use, and whether each holds. It is said before the message that the node sends.
* `intends exchange op`: the request that the node sends next is meant for the operation with this name.
* `goesOnFrom exchange before`: the exchange rests on what the exchange `before` created or asked for, such as a subscription.
They change nothing in what is remembered of HTTP.
From: none, it gathers what 29.518 says of a service of the AMF beside its messages
Differs: FiveG.SmPolicy.PolicyAct, whose operations are a closed list, those of the session policies; here an operation is a name, so that each service of the AMF has its own -/
inductive AmfAct where
  | does (exchange : Nat) (deed about : String) (told : List (String × Bool)) (known : List (String × String)) (done : Bool)
  | knows (exchange : Nat) (told : List (String × Bool))
  | intends (exchange : Nat) (op : String)
  | goesOnFrom (exchange before : Nat)
deriving DecidableEq

def AmfAct.words : AmfAct → String
  | .does .. => "access function does"
  | .knows .. => "access function knows"
  | .intends .. => "access function intends"
  | .goesOnFrom .. => "access function goes on from"
def AmfAct.data : AmfAct → Octets
  | .does e d a t k b => join [pack e, pack d, pack a, pack t, pack k, pack b]
  | .knows e t => join [pack e, pack t]
  | .intends e o => join [pack e, pack o]
  | .goesOnFrom e f => join [pack e, pack f]
def AmfAct.ofWords (words : String) (o : Octets) : Option AmfAct :=
  let l := partsOf o
  match words with
  | "access function does" => some (.does (part l 0) (part l 1) (part l 2) (part l 3) (part l 4) (part l 5))
  | "access function knows" => some (.knows (part l 0) (part l 1))
  | "access function intends" => some (.intends (part l 0) (part l 1))
  | "access function goes on from" => some (.goesOnFrom (part l 0) (part l 1))
  | _ => none
instance : Said AmfAct := ⟨AmfAct.words, AmfAct.data, AmfAct.ofWords⟩

example : ∀ a ∈ ([.does 7 "d" "x" [("a", true), ("b", false)] [("c", "{}")] false, .knows 7 [("a", true)], .intends 3 "CreateUEContext", .goesOnFrom 9 8] : List AmfAct),
  AmfAct.ofWords a.words a.data = some a := by decide +kernel

end FiveG.Amf
