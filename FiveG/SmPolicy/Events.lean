import FiveG.Sbi.Events

/-! What can happen in the services on policies and charging, beside the messages and acts of `FiveG/Sbi/Events.lean` and the values and conclusions of `FiveG/CommonData/Events.lean` (29.512 4.1, 5).

The session management policy control service has six operations: an SMF creates, reads, updates and deletes a policy association at the PCF; the PCF notifies the SMF of new policies, or asks it to end the association. A node says with `intends` which one it means, with `knows` what holds of an exchange before it sends its message, and with `does` what it does, or does not, in some circumstances.

Circumstances, deeds and what is known are texts, those of the tables beside the rules: another specification of the package adds its own, without a change here. What is not said is not judged. -/
namespace FiveG.SmPolicy
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said)

/-- The operations of Npcf_SMPolicyControl as requests: on the collection of policies, on one policy, and the two notifications.
From: 29.512 5.3.1, 29.512 5.5.1 -/
inductive PolicyOp where
  | create | read | update | delete | notifyUpdate | notifyTermination
deriving DecidableEq
def PolicyOp.all : List PolicyOp := [.create, .read, .update, .delete, .notifyUpdate, .notifyTermination]
instance : Packs PolicyOp := ⟨fun o => [UInt8.ofNat (PolicyOp.all.idxOf o)], fun o => (PolicyOp.all[(o.headD 0).toNat]?).getD .create⟩

/-- * `does exchange deed about told known done`: in these circumstances the node does this, or does not (`done`). `about`: the thing concerned; `known`: what it uses or what comes out, by name; `exchange`: the exchange that gives the occasion, 0 for none.
* `knows exchange told`: circumstances of an exchange, such as the features in use, and whether each holds. It is said before the message that the node sends.
* `intends exchange op`: the request that the node sends next is meant for this operation.
* `goesOnFrom exchange before`: the exchange concerns the policy association that the exchange `before` created.
They change nothing in what is remembered of HTTP.
From: none, it gathers what 29.512 says of a session policy association beside its messages -/
inductive PolicyAct where
  | does (exchange : Nat) (deed about : String) (told : List (String × Bool)) (known : List (String × String)) (done : Bool)
  | knows (exchange : Nat) (told : List (String × Bool))
  | intends (exchange : Nat) (op : PolicyOp)
  | goesOnFrom (exchange before : Nat)
deriving DecidableEq

def PolicyAct.words : PolicyAct → String
  | .does .. => "policy control does"
  | .knows .. => "policy control knows"
  | .intends .. => "policy control intends"
  | .goesOnFrom .. => "policy control goes on from"
def PolicyAct.data : PolicyAct → Octets
  | .does e d a t k b => join [pack e, pack d, pack a, pack t, pack k, pack b]
  | .knows e t => join [pack e, pack t]
  | .intends e o => join [pack e, pack o]
  | .goesOnFrom e f => join [pack e, pack f]
def PolicyAct.ofWords (words : String) (o : Octets) : Option PolicyAct :=
  let l := partsOf o
  match words with
  | "policy control does" => some (.does (part l 0) (part l 1) (part l 2) (part l 3) (part l 4) (part l 5))
  | "policy control knows" => some (.knows (part l 0) (part l 1))
  | "policy control intends" => some (.intends (part l 0) (part l 1))
  | "policy control goes on from" => some (.goesOnFrom (part l 0) (part l 1))
  | _ => none
instance : Said PolicyAct := ⟨PolicyAct.words, PolicyAct.data, PolicyAct.ofWords⟩

example : ∀ a ∈ ([.does 7 "d" "x" [("a", true), ("b", false)] [("c", "{}")] false, .knows 7 [("a", true)], .goesOnFrom 9 8] ++ PolicyOp.all.map (.intends 3) : List PolicyAct),
  PolicyAct.ofWords a.words a.data = some a := by decide +kernel

end FiveG.SmPolicy
