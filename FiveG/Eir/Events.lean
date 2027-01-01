import FiveG.Sbi.Events

/-! What can happen at a 5G-EIR and around it, beside the messages and acts of `FiveG/Sbi/Events.lean`: the circumstances that a node knows and the decisions that it takes (29.511).

A course of events about the 5G-EIR is one of the service based interfaces: nodes are told with `SbiAct.configured`, a 5G-EIR with the NF type "5G_EIR"; requests and responses are messages of `FiveG/Sbi/Events.lean`, with their facts. The acts below are added to them, in lines `inside` whose words begin with `EIR`; the rules on HTTP do not see them.

What is said between nodes in the facts `known thing value` has this thing, beside those of `FiveG/Sbi/Events.lean`. What is not said is not judged.
* `"status of the equipment"`: the list on which the 5G-EIR has the PEI of the request, as a value of EquipmentStatus such as `"WHITELISTED"`.
* `"access token"`, told by the 5G-EIR of the token that came with the request: `"valid"`, or what is wrong with it, `"invalid"`, `"expired"` or `"without the scope"`, when it does not grant n5g-eir-eic.
* `"place of the new instance"`, told by the 5G-EIR that redirects a check: where the instance of the Location header is, `"same 5G-EIR"`, `"same 5G-EIR set"`, `"same service set"` or `"elsewhere"`. -/
namespace FiveG.Eir
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said)
open FiveG.Sbi

/-! ## Circumstances -/

/-- A circumstance that a node knows when it sends a message or takes a decision. It is given with whether it holds; what is not given is not known.
From: 29.511 5, 29.511 6 -/
inductive EirCondition where
  /-- The node has to do what the operation, or the thing that `about` names, is for. -/
  | needsIt
  /-- The 5G-EIR does not know the PEI of the request. -/
  | peiUnknown
  /-- The sender supports at least one of the features that the API defines. -/
  | supportsSomeFeature
  /-- The feature that `about` names is supported. -/
  | featureSupported
  /-- The receiver of the request sends its client to another instance. -/
  | redirects
  /-- The new target is another 5G-EIR of the same 5G-EIR set. -/
  | toAnotherOfTheSet
  /-- The initial registration of the UE is going on, and the AMF obtained the PEI from the UE. -/
  | initialRegistration
  /-- The AMF received the answer of the 5G-EIR to a check of the PEI. -/
  | answerReceived
  /-- OAuth 2.0 is used for the access to the API. -/
  | oauthUsed
  /-- The local configuration of the node lets it use OAuth 2.0. -/
  | configurationAllowsOauth
  /-- A consumer asked the NRF for an access token for the API. -/
  | tokenAsked
  /-- The request has an access token in its Authorization header. -/
  | tokenReceived
  /-- The message goes from one node to another of the same PLMN. -/
  | insidePlmn
  /-- Other means than TLS give the security of the network. -/
  | protectedByOtherMeans
deriving DecidableEq

/-! ## Decisions -/

/-- What a node decides to do, or not, beside sending messages. What the decision is about is told in `about`, as each choice says.
From: 29.511 5, 29.511 6 -/
inductive EirChoice where
  /-- The node offers a service of the 5G-EIR. `about`: its name. -/
  | offersService
  /-- For something that it does, the node uses the service operation that is defined for this. `about`: the procedure, one of `eirProcedures`. -/
  | usesOperation
  /-- The AMF checks the PEI with a 5G-EIR. -/
  | checksPei
  /-- The AMF looks at the status of the equipment and at the problem that the answer gives, and decides from them what it does next. -/
  | readsTheAnswer
  /-- The node does something as another clause or document says. `about`: the clause, one of `eirCommonClauses`. -/
  | followsClause
  /-- The node supports a content type of the API. `about`: the media type. -/
  | supportsContentType
  /-- The node supports something that the API names. `about`: a feature of the API such as "ES3XX", or "TLS", or "OAuth 2.0 with client credentials". -/
  | supportsFeature
  /-- The node supports what a feature of the API consists of. `about`: the feature. -/
  | actsOnFeature
  /-- The access of the consumer to the API is authorized with OAuth 2.0, with the grant of client credentials. -/
  | usesOauth
  /-- The NRF gives access tokens for the API to a consumer, as authorization server. -/
  | issuesTokens
  /-- The 5G-EIR checks an access token, its expiry and its scope before it gives access to the resource. -/
  | validatesToken
  /-- The node protects the messages of the API with TLS. -/
  | usesTls
deriving DecidableEq

/-! ## Acts -/

/-- What a node does or knows, beside what `SbiAct` says.
* `chooses exchange choice about circumstances b`: it does this, or it does not, in these circumstances. `exchange` is the message that gives the occasion, `0` if there is none: what the node knows of it counts too. It changes nothing in what is remembered.
* `knows exchange circumstances`: what it knows of the exchange, told before the message that it sends in it. What is said of a circumstance replaces what was said before of the same one; the others stay.
From: none, it gathers what 29.511 says can happen to a node -/
inductive EirAct where
  | chooses (exchange : Nat) (choice : EirChoice) (about : String) (circumstances : List (EirCondition × Bool)) (b : Bool)
  | knows (exchange : Nat) (circumstances : List (EirCondition × Bool))
deriving DecidableEq

/-! ## As lines of a capture -/

def EirCondition.all : List EirCondition := [.needsIt, .peiUnknown, .supportsSomeFeature, .featureSupported, .redirects, .toAnotherOfTheSet, .initialRegistration, .answerReceived, .oauthUsed,
  .configurationAllowsOauth, .tokenAsked, .tokenReceived, .insidePlmn, .protectedByOtherMeans]
instance : Packs EirCondition := packsIn EirCondition.all .needsIt
def EirChoice.all : List EirChoice := [.offersService, .usesOperation, .checksPei, .readsTheAnswer, .followsClause, .supportsContentType, .supportsFeature, .actsOnFeature, .usesOauth, .issuesTokens,
  .validatesToken, .usesTls]
instance : Packs EirChoice := packsIn EirChoice.all .offersService

def EirAct.words : EirAct → String
  | .chooses .. => "EIR chooses"
  | .knows .. => "EIR knows"
def EirAct.data : EirAct → Octets
  | .chooses e c a l b => join [pack e, pack c, pack a, pack l, pack b]
  | .knows e l => join [pack e, pack l]
def EirAct.ofWords (words : String) (o : Octets) : Option EirAct :=
  let l := partsOf o
  match words with
  | "EIR chooses" => some (.chooses (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
  | "EIR knows" => some (.knows (part l 0) (part l 1))
  | _ => none
instance : Said EirAct := ⟨EirAct.words, EirAct.data, EirAct.ofWords⟩

/-! What is said is read back as it was said. -/

example : ∀ c ∈ EirChoice.all, EirAct.ofWords "EIR chooses" (EirAct.chooses 7 c "a" [(.needsIt, false)] true).data = some (.chooses 7 c "a" [(.needsIt, false)] true) := by decide +kernel
example : ∀ c ∈ EirCondition.all, EirAct.ofWords "EIR knows" (EirAct.knows 7 [(c, true)]).data = some (.knows 7 [(c, true)]) := by decide +kernel

end FiveG.Eir
