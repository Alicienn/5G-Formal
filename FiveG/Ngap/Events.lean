import FiveG.Rule

/-! What can happen between an NG-RAN node and the core (38.413, NGAP), and how to write it down. Every rule about NGAP reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. An event is either a message that passes from one node to another, or something that happens inside one node.

    nodeIs 1 "gNB" "NG-RAN node",
    nodeIs 2 "AMF1" "AMF",
    nodeSupports 3 "gNB" "Network Instance",
    sends 4 10 "AMF1" "gNB" 1 { name := "PDU SESSION RESOURCE RELEASE COMMAND", ies := [num "AMF UE NGAP ID" 70, num "RAN UE NGAP ID" 5,
      list "PDU Session Resource to Release List" [[num "PDU Session ID" 5, group "PDU Session Resource Release Command Transfer" [word "Cause" "Normal Release"]]]] },
    say 5 20 "gNB" 1 (.releasesSession 5),
    say 6 90 "gNB" 1 .settled

* `sends number time from to ue message`: the message is sent by `from` and received by `to`. Write it once. Messages are not lost.
* `say number time node ue act`: the act happens inside this node, about this UE. `Act` lists what can be said.
* Numbers increase. The time is in microseconds; nothing is deduced from it.
* A node is any name that stands for one node. `ue` is a number of your choice, from 1, that stands for one UE, the same at all the nodes. It is not an identifier of NGAP: these are IEs.
* The SMF is a node too: what it receives is what the AMF transfers to it, and it is said to act after the message that holds it.

## Messages

`Message.name` is the title of the clause of 9.2 that defines the message, such as `"PDU SESSION RESOURCE SETUP REQUEST"`. It stands for the Message Type IE, which is not written.
`Message.ies` holds its IEs **under the names, in the nesting and with the values that the tables of 38.413 9.2 and 9.3 give**, for this procedure and for any other. Nothing else has to be declared for a new message.

* `num name n`, `word name w`, `raw name octets`, `group name parts`: an IE that is a number, one of the words of an ENUMERATED or a cause, octets, or made of other IEs. `list name items`: a list; each item is the list of its IEs, and the "... Item" row of the table is not written.
* An IE whose own table has one row with the same name is written once: `word "PDU Session Type" "ethernet"`. A CHOICE is written by the row that is chosen, without the CHOICE: `group "User Location Information" [group "NR user location information" [num "NR CGI" 7, group "TAI" [num "PLMN Identity" 20895, num "TAC" 1]]]`, `group "TSC Assistance Information Uplink" [group "RAN Feedback Type" [...]]`.
  An IE that the table of a clause gives the type of another IE keeps the name of its row: `Additional DL QoS Flow per TNL Information` is a list, whose items hold `QoS Flow per TNL Information`.
* An OCTET STRING that contains an IE or a message is written as what it contains: the name of the row, and inside it the IEs of what is contained if it has the same name (all the "... Transfer" IEs), otherwise one IE or message with its own name:
  `group "NGAP Message" [group "INITIAL UE MESSAGE" [...]]`. If it holds something else, write `raw`.
* A transport layer address (UP Transport Layer Information, and every "... UP TNL Information" that is not a list) is a number of your choice, one for each endpoint. A NAS-PDU is `raw`.
* An S-NSSAI is `raw` too: its SST and SD octets.
* What you do not know, or do not care about, of the content of an IE: write its name with any value, always the same. An IE that is not written is absent from the message.
* `Message.criticality` is optional: the criticality that the message gives to some of its IEs, by name, `"Message Type"` included.

`sessionSetup`, `tnlFlows` and `causes` write frequent parts.

## What is not written

* **Messages are complete**: one that is not written was not sent.
* **`settled` says that the node has had all the time that it needs** for this UE: a message that it had to send because of what came before, and did not, will not come. Without it, a message that never comes is never missed.
* **What happens inside a node is optional**: what is not said is unknown, and no rule is judged on it. To say that something was *not* done, use the act with `false`, `usesNot` or `holdsNot`.
  What is said is taken as it is, right or wrong. As long as nothing is said, the rest of the course is read as if the node had done what 38.413 prescribes.
* A rule "shall, if supported" is judged only if `nodeSupports` was said before of this node, with the name of the IE that the sentence is about: `supportable` lists them. What is never said to be supported is not judged.

## Order

* First `nodeIs` and `nodeSupports`, then what exists already: `connection`, `hasSession`.
* What a node does because of a message is written after the message. What a message reports, such as `accepts` or `fits`, is written before that message, and after the request that it answers.
* What a node does with an IE (`uses`, `holds`) is about the last message received that has this IE for this PDU session and this QoS flow. If it depends on the success of the request, write it after the response.

## What an event does to what exists already

* `nodeIs`, `nodeSupports` again: the last one holds. A node can support several things; `nodeSupports ... false` takes one back.
* `connection` again: the new identifiers replace the old ones. `leaves`: all about this UE is forgotten, its identifiers are free, its PDU sessions are gone. A UE CONTEXT RELEASE COMPLETE message does the same.
* A message with an AMF UE NGAP ID and a RAN UE NGAP ID, for a UE without a connection, gives it one with these identifiers. The connection of a UE does not change with a later message.
* `hasSession` again for the same PDU session: the session is replaced by the new one, with nothing of the old. `hasNoSession`: it is gone.
* A second request of the same procedure for a UE replaces the first: responses answer the last one. What was said to describe the outcome of the first (`accepts`, `fits`, `resources`...) no longer counts.
* PDU SESSION RESOURCE SETUP RESPONSE: the sessions of its Setup Response List exist from then on, those of the Failed to Setup List are as before the request. PDU SESSION RESOURCE RELEASE RESPONSE: the sessions of its list are gone, with all that was said about them.
  PDU SESSION RESOURCE MODIFY RESPONSE: the QoS flows added are added, and those to be released are gone, for the sessions of its Modify Response List. PDU SESSION RESOURCE NOTIFY: the flows and sessions released are gone.
  PDU SESSION RESOURCE MODIFY CONFIRM: the QoS flows confirmed are on the NG-U transport bearers that the indication gave.
* A PDU session set up by a procedure that is not one of 38.413 8.2 (Initial Context Setup, handover...) is said with `hasSession`.
* `holds ie` again: the new content replaces what the node held under this name, for this session and flow. A message with such an IE does the same, as long as no `holds` or `holdsNot` says otherwise.
* Any other act again, for the same session and flow: the last one holds. `releasesSession`, on the contrary, is counted.

## Extending

Another procedure of 38.413 needs no change here for its messages. For an act that no existing one can say, add a function `Act.<name>` that gives an `Act` with words of its own: `Act` and the way events are written stay as they are.
New purposes for `uses` are new strings, listed beside the rules that read them.
-/
namespace FiveG.Ngap

/-! ## Information elements and messages -/

/-- The value of an IE that is not made of others. `none_`: it has parts, or it is only there.
From: 38.413 9.1 -/
inductive IeValue where
  | none_
  | number (n : Nat)
  | word (w : String)
  | octets (o : List UInt8)
deriving DecidableEq

/-- An information element of NGAP, by the name that the tables of 38.413 give it, with its value or the elements in it.
From: 38.413 9.1
Also: Information Element, IE -/
inductive Ie where
  | mk (name : String) (value : IeValue) (parts : List Ie)

namespace Ie
def name : Ie → String | mk n _ _ => n
def value : Ie → IeValue | mk _ v _ => v
def parts : Ie → List Ie | mk _ _ p => p

mutual
def same : Ie → Ie → Bool
  | mk n v p, mk n' v' p' => n == n' && v == v' && sameAll p p'
def sameAll : List Ie → List Ie → Bool
  | [], [] => true
  | a :: l, b :: r => same a b && sameAll l r
  | _, _ => false
end

mutual
theorem same_eq : ∀ a b : Ie, same a b = true → a = b
  | mk n v p, mk n' v' p', h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, sameAll_eq p p' h.2]
theorem sameAll_eq : ∀ a b : List Ie, sameAll a b = true → a = b
  | [], [], _ => rfl
  | a :: l, b :: r, h => by
    simp only [sameAll, Bool.and_eq_true] at h
    rw [same_eq a b h.1, sameAll_eq l r h.2]
  | [], _ :: _, h => by simp [sameAll] at h
  | _ :: _, [], h => by simp [sameAll] at h
end

mutual
theorem same_self : ∀ a : Ie, same a a = true
  | mk n v p => by simp [same, sameAll_self p]
theorem sameAll_self : ∀ a : List Ie, sameAll a a = true
  | [] => rfl
  | a :: l => by simp [sameAll, same_self a, sameAll_self l]
end

instance : DecidableEq Ie := fun a b => if h : same a b = true then isTrue (same_eq a b h) else isFalse fun e => h (e ▸ same_self a)
end Ie

/-- What a receiver does with an IE that it does not comprehend: reject, ignore, or ignore and notify the sender.
From: 38.413 9.3.1.3, 38.413 10.3.2
Differs: FiveG.Aper.Criticality, the one of 36.423 and 37.483: a change there must not touch the rules of 38.413 -/
inductive IeCriticality where
  | reject
  | ignore
  | notify
deriving DecidableEq

/-- A message of NGAP. `criticality`: what the message gives to some of its IEs, by name; optional.
From: 38.413 9.2
Differs: FiveG.Diameter.Message, FiveG.Http.Message, FiveG.Pfcp.Message and FiveG.Nas.Message, the messages of other protocols, with other contents -/
structure Message where
  name : String
  ies : List Ie := []
  criticality : List (String × IeCriticality) := []
deriving DecidableEq

def num (name : String) (n : Nat) : Ie := .mk name (.number n) []
def word (name w : String) : Ie := .mk name (.word w) []
def raw (name : String) (o : List UInt8) : Ie := .mk name (.octets o) []
def group (name : String) (parts : List Ie) : Ie := .mk name .none_ parts
def list (name : String) (items : List (List Ie)) : Ie := .mk name .none_ (items.map (.mk "Item" .none_))

/-- An item of a PDU session list: its PDU Session ID, its transfer, and what else the item has. -/
def sessionItem (session : Nat) (transfer : String) (parts : List Ie) (others : List Ie := []) : List Ie := num "PDU Session ID" session :: group transfer parts :: others
/-- QoS Flow per TNL Information under the name of its row: an endpoint, and the QoS flows that use it. -/
def tnlFlows (name : String) (endpoint : Nat) (flows : List Nat) : Ie :=
  group name [num "UP Transport Layer Information" endpoint, list "Associated QoS Flow List" (flows.map fun f => [num "QoS Flow Identifier" f])]
/-- A QoS Flow List with Cause under the name of its row. -/
def causes (name : String) (flows : List (Nat × String)) : Ie := list name (flows.map fun (f, c) => [num "QoS Flow Identifier" f, word "Cause" c])

/-! ## What happens inside a node -/

/-- Something that happens in a node, about a PDU session, a QoS flow of it, both or none. `what`: which act it is. `yes`: it happens, or it does not. The rest are its details.
Never write one directly: use the functions `Act....` below.
From: none, a notation for what no message shows
Differs: FiveG.NrRlc.Act, what an RLC entity does: it has the acts of RLC as cases; FiveG.Nas.Act, what a UE or an AMF does in NAS, said by a verb and one value: here an act can carry information elements, sessions and flows -/
structure Act where
  what : String
  session : Option Nat := none
  flow : Option Nat := none
  yes : Bool := true
  detail : String := ""
  numbers : List Nat := []
  ies : List Ie := []
deriving DecidableEq

namespace Act

/-! ### What exists, and the end -/

/-- The UE-associated logical NG-connection exists, with this RAN UE NGAP ID and this AMF UE NGAP ID. -/
def connection (ran amf : Nat) : Act := { what := "has a connection", numbers := [ran, amf] }
/-- AMF: before the course begins, it had sent the `"UE Aggregate Maximum Bit Rate"` for the UE to the NG-RAN node. Without this, only the messages written count. -/
def hadSent (ie : String) : Act := { what := "had sent", detail := ie }
/-- The node establishes, or has not, the UE-associated logical NG-connection because of the message just received. -/
def establishesConnection (b : Bool := true) : Act := { what := "establishes the connection", yes := b }
/-- The UE is gone from the node. -/
def leaves : Act := { what := "leaves" }
/-- The PDU session is established, with these QoS flows, all on one NG-U transport bearer whose endpoint at the NG-RAN node is `endpoint`. -/
def hasSession (session : Nat) (flows : List Nat) (endpoint : Nat := 0) : Act := { what := "has a PDU session", session := some session, numbers := endpoint :: flows }
/-- The established PDU session has these NG-U transport bearers, each with its endpoint at the NG-RAN node and its QoS flows: a split PDU session. After `hasSession`. -/
def hasBearers (session : Nat) (bearers : List (Nat × List Nat)) : Act := { what := "has NG-U bearers", session := some session, numbers := bearers.flatMap fun (e, l) => e :: l.length :: l }
def hasNoSession (session : Nat) : Act := { what := "has a PDU session", session := some session, yes := false }
/-- See "What is not written". -/
def settled : Act := { what := "settled" }

/-! ### What a node does with an IE -/

/-- The node uses, handles or considers the content `ie` for this purpose, one of those listed in `purposes`. Write the IE under its name in the message, with the content that the node really uses. -/
def uses (ie : Ie) (purpose : String) (session flow : Option Nat := none) : Act := { what := "uses", session, flow, detail := purpose, ies := [ie] }
/-- It does not use what it received under this name for this purpose. -/
def usesNot (name purpose : String) (session flow : Option Nat := none) : Act := { what := "uses", session, flow, yes := false, detail := purpose, ies := [group name []] }
/-- The node now has this IE stored for the UE (the UE context), for this session and flow if there is one, with this content. For a whole QoS Flow Add or Modify Request Item, the IE is `group "Item" [...]`. -/
def holds (ie : Ie) (session flow : Option Nat := none) : Act := { what := "holds", session, flow, ies := [ie] }
/-- It has nothing stored under this name. -/
def holdsNot (name : String) (session flow : Option Nat := none) : Act := { what := "holds", session, flow, yes := false, ies := [group name []] }

/-! ### The outcome of a request -/

/-- NG-RAN node, or for a PDU SESSION RESOURCE MODIFY INDICATION the core: it sets up or modifies this PDU session, or this QoS flow, successfully, or not. -/
def accepts (session : Nat) (b : Bool := true) (flow : Option Nat := none) : Act := { what := "accepts", session := some session, flow, yes := b }
/-- The values of the Cause IE that fit what happened to this session, or to this flow: precise enough for the receiver to know the reason. -/
def fits (causes : List String) (session flow : Option Nat := none) : Act := { what := "causes that fit", session, flow, ies := causes.map (word "Cause") }
/-- Resources are available for the requested configuration of the session, or not. -/
def resources (session : Nat) (b : Bool := true) : Act := { what := "has resources", session := some session, yes := b }
/-- The request triggers a modification of the NG-RAN configuration for the session, or not. -/
def needsModification (session : Nat) (b : Bool := true) : Act := { what := "configuration to be modified", session := some session, yes := b }
/-- It executes the requested configuration, or its modification, for the session. -/
def executes (session : Nat) (b : Bool := true) : Act := { what := "executes the configuration", session := some session, yes := b }
/-- After the request, it has resources allocated for the session over Uu, and over NG. -/
def allocated (session : Nat) (uu ng : Bool) : Act := { what := "has allocated", session := some session, numbers := [uu.toNat, ng.toNat] }
/-- NG-RAN node: it initiates the release of the PDU session. Counted: write it once for each time. -/
def releasesSession (session : Nat) : Act := { what := "releases the PDU session", session := some session }
/-- NG-RAN node: it releases the QoS flow, or does not. -/
def releasesFlow (session flow : Nat) (b : Bool := true) : Act := { what := "releases the QoS flow", session := some session, flow := some flow, yes := b }
/-- NG-RAN node: it is ready to receive a request to set up a new PDU session with this ID, or not. -/
def preparedFor (session : Nat) (b : Bool := true) : Act := { what := "is prepared for a setup", session := some session, yes := b }
/-- The configuration of the PDU session, or of the QoS flow, is now this one: a number of your choice for each different configuration. -/
def configurationIs (n : Nat) (session : Nat) (flow : Option Nat := none) : Act := { what := "configuration", session := some session, flow, numbers := [n] }

/-! ### Radio bearers and QoS flows -/

/-- The DRBs established for the session are now these. -/
def drbs (session : Nat) (ids : List Nat) : Act := { what := "has DRBs", session := some session, numbers := ids }
/-- The QoS flow is now associated with this DRB, or with none. -/
def flowOnDrb (session flow : Nat) (drb : Option Nat) : Act := { what := "associates with a DRB", session := some session, flow := some flow, numbers := drb.toList }
/-- The QoS flow is associated with an MBS QoS flow. -/
def isMbs (session flow : Nat) : Act := { what := "is associated with an MBS QoS flow", session := some session, flow := some flow }
/-- The QoS flow is a GBR QoS flow, or a Non-GBR one. As long as it is not said, a flow with the GBR QoS Flow Information IE is GBR, and one without is Non-GBR. -/
def isGbr (session flow : Nat) (b : Bool := true) : Act := { what := "is a GBR QoS flow", session := some session, flow := some flow, yes := b }
/-- NG-RAN node: because of a request to modify the session, it changes, or not, one of `"DRB configuration"`, `"resources on NG"`, `"resources on Uu"`. -/
def changes (session : Nat) (part : String) (b : Bool := true) : Act := { what := "changes", session := some session, detail := part, yes := b }
/-- What the NG-RAN node can fulfil now for the QoS flow: 0 for the requested QoS parameters, i for the alternative QoS parameters set with index i. -/
def canFulfil (session flow : Nat) (sets : List Nat) : Act := { what := "can fulfil", session := some session, flow := some flow, numbers := sets }
/-- What it fulfils for the QoS flow that it accepted, with the same numbers. -/
def fulfils (session flow set : Nat) : Act := { what := "fulfils", session := some session, flow := some flow, numbers := [set] }

/-! ### Pre-emption -/

/-- The resource situation requires a pre-emption for the QoS flow to be served, or not. -/
def needsPreemption (session flow : Nat) (b : Bool := true) : Act := { what := "resources require pre-emption", session := some session, flow := some flow, yes := b }
/-- The request for this QoS flow triggers the pre-emption procedure, or not. -/
def triggersPreemption (session flow : Nat) (b : Bool := true) : Act := { what := "triggers pre-emption", session := some session, flow := some flow, yes := b }
/-- This QoS flow is included in the pre-emption process, as one that may be released, or not. -/
def inPreemption (session flow : Nat) (b : Bool := true) : Act := { what := "is included in pre-emption", session := some session, flow := some flow, yes := b }
/-- For this QoS flow, others are pre-empted: for each, in the order in which they are, its UE and its Priority Level (1 is the highest priority, 15 the lowest). -/
def preempts (session flow : Nat) (victims : List (Nat × Nat)) : Act := { what := "pre-empts", session := some session, flow := some flow, numbers := victims.flatMap fun (u, p) => [u, p] }

/-! ### NG-U transport bearers -/

/-- NG-RAN node: in answer to the IE with this name (`"Additional UL NG-U UP TNL Information"`, `"Redundant UL NG-U UP TNL Information"`, `"Additional Redundant UL NG-U UP TNL Information"`), it allocates a further NG-U transport bearer, whose endpoint at the node is `endpoint`, for these QoS flows. No flow: it allocates none. -/
def allocatesBearer (session : Nat) (ie : String) (endpoint : Nat) (flows : List Nat) : Act := { what := "allocates an NG-U bearer", session := some session, detail := ie, numbers := endpoint :: flows }
/-- NG-RAN node: its endpoint to be used for the PDU session. -/
def endpoint (session n : Nat) : Act := { what := "endpoint", session := some session, numbers := [n] }
/-- NG-RAN node: for the NG-U transport bearer whose endpoint at the node is `dl`, uplink data now goes to `ul`. -/
def sendsUplinkTo (session dl ul : Nat) : Act := { what := "sends uplink data", session := some session, detail := "", numbers := [dl, ul] }
/-- NG-RAN node, before it sends a PDU SESSION RESOURCE MODIFY INDICATION: after the modification that it asks for, the bearer with this endpoint has these QoS flows. -/
def willCarry (session endpoint : Nat) (flows : List Nat) : Act := { what := "bearer will carry", session := some session, numbers := endpoint :: flows }
/-- Any node: it considers that the NG-U transport bearer whose endpoint at the NG-RAN node is this one is removed for the PDU session and its NG-U UP TNL information available again, or not. -/
def considersRemoved (session endpoint : Nat) (removed available : Bool := true) : Act := { what := "considers the bearer removed", session := some session, numbers := [endpoint, removed.toNat, available.toNat] }
/-- SMF: it considers the UL NG-U UP TNL information that it proposed under this name as available again, or not. -/
def takesBack (session : Nat) (ie : String) (b : Bool := true) : Act := { what := "takes back", session := some session, detail := ie, yes := b }
/-- NG-RAN node: it performs the redundant transmission for the PDU session, and has the redundant tunnel. -/
def redundant (session : Nat) (transmits tunnel : Bool) : Act := { what := "redundant transmission", session := some session, numbers := [transmits.toNat, tunnel.toNat] }
/-- NG-RAN node: the redundancy requirement of the PDU session is fulfilled using the secondary NG-RAN node that this Global RAN Node ID names. -/
def redundancyBy (session : Nat) (node : Ie) : Act := { what := "redundancy by a secondary node", session := some session, ies := [node] }
/-- NG-RAN node, after a User Plane Failure Indication: what it decides to do. `"notify"`: trigger the PDU Session Resource Notify procedure to release the tunnel and its QoS flows; `"move"`: trigger the PDU Session Resource Modify Indication procedure to move the flows to the other tunnel; `"replace"`: establish a new NG-U tunnel; `""`: none of these. -/
def answersFailure (session : Nat) (choice : String) : Act := { what := "answers the failure", session := some session, detail := choice }
/-- NG-RAN node, once a modification that it indicated is refused, for the PDU session or for one QoS flow of it. `releases`: it releases the configuration and resources of the session, or de-associates the DRB of the flow. `keeps`: it keeps the transport layer information that it had before the indication. -/
def afterRefusal (session : Nat) (releases keeps : Bool) (flow : Option Nat := none) : Act := { what := "after the refusal", session := some session, flow, numbers := [releases.toNat, keeps.toNat] }

/-! ### The user plane -/

/-- NG-RAN node: it performs header compression for the PDU session, or not. -/
def compresses (session : Nat) (b : Bool := true) : Act := { what := "compresses headers", session := some session, yes := b }
/-- NG-RAN node: it can perform user plane `"integrity protection"` or `"ciphering"` for the PDU session, or cannot. As long as it is not said, it can. -/
def canProtect (session : Nat) (kind : String) (b : Bool := true) : Act := { what := "can protect", session := some session, detail := kind, yes := b }
/-- NG-RAN node: it performs user plane `"integrity protection"` or `"ciphering"` for the PDU session, or not. -/
def protects (session : Nat) (kind : String) (b : Bool := true) : Act := { what := "protects", session := some session, detail := kind, yes := b }
/-- The node behaves for this PDU session as this specification says, such as `"TS 33.501"`, or not. -/
def follows (session : Nat) (ts : String) (b : Bool := true) : Act := { what := "follows", session := some session, detail := ts, yes := b }

/-! ### IMS voice, handover -/

/-- The QoS flow is for IMS voice. Whether the node can support IMS voice is said by `nodeSupports ... "IMS voice"`. -/
def isImsVoice (session flow : Nat) : Act := { what := "is for IMS voice", session := some session, flow := some flow }
/-- NG-RAN node: it initiates the EPS fallback or RAT fallback for IMS voice procedure, or not. -/
def fallsBack (session flow : Nat) (b : Bool := true) : Act := { what := "initiates IMS voice fallback", session := some session, flow := some flow, yes := b }
/-- A handover becomes necessary for the UE. -/
def needsHandover : Act := { what := "handover is necessary" }
/-- NG-RAN node: because a handover is necessary, it interrupts the ongoing PDU session procedure, or does not. -/
def interrupts (b : Bool := true) : Act := { what := "interrupts the procedure", yes := b }
/-- NG-RAN node: it triggers the handover procedure. -/
def triggersHandover : Act := { what := "triggers the handover" }
/-- AMF, or SMF: although another PDU session procedure is ongoing, it goes on with the PDU SESSION RESOURCE MODIFY INDICATION, or with the transfer of it, or does not. -/
def proceeds (b : Bool := true) : Act := { what := "proceeds with the indication", yes := b }

/-! ### In the core -/

/-- AMF: it has to have these PDU session resources set up. `asksRelease`: released. Written before the message that asks for it. -/
def asksSetup (sessions : List Nat) : Act := { what := "asks for setup", numbers := sessions }
def asksRelease (sessions : List Nat) : Act := { what := "asks for release", numbers := sessions }
/-- The SMF associated with the PDU session is this node. -/
def smfIs (session : Nat) (smf : String) : Act := { what := "SMF", session := some session, detail := smf }
/-- AMF: it passes to this node, for the PDU session, this "... Transfer" IE of the message that it received. -/
def transfers (session : Nat) (smf : String) (ie : Ie) : Act := { what := "transfers", session := some session, detail := smf, ies := [ie] }
/-- AMF: it does not pass on what the message received has under this name (`"PDU Session Resource Setup Response Transfer"`...) for the PDU session. -/
def transfersNot (session : Nat) (name : String) : Act := { what := "transfers", session := some session, yes := false, ies := [group name []] }
/-- SMF: it initiates the release or modify procedure on the core network side for the PDU session or the QoS flow, or does not. -/
def actsInCore (session : Nat) (flow : Option Nat := none) (b : Bool := true) : Act := { what := "initiates release or modify in the core", session := some session, flow, yes := b }

/-! ### Notifications -/

/-- NG-RAN node: what happens to an established QoS flow: `"released"`, `"not fulfilled"`, `"fulfilled"` (again), or `"update not accepted"` (its QoS parameters were updated during the Path Switch Request procedure and could not be accepted). Without a flow, the PDU session is `"released"` by the node. -/
def becomes (session : Nat) (state : String) (flow : Option Nat := none) : Act := { what := "becomes", session := some session, flow, detail := state }

/-! ### NAS messages, and what comes from the UE -/

/-- NG-RAN node: it receives this NAS message from the UE over the radio interface, to be forwarded to an AMF. -/
def nasFromUe (o : List UInt8) : Act := { what := "receives NAS from the UE", ies := [raw "NAS-PDU" o] }
/-- NG-RAN node: it receives this IE from the radio interface, before the first message about the UE: `"5G-S-TMSI"`, `"GUAMI"`, `"GUAMI Type"` or `"Requested NSSAI"`. -/
def fromRadio (ie : Ie) : Act := { what := "receives from the radio interface", detail := ie.name, ies := [ie] }
/-- NG-RAN node: it passes this NAS message to the UE. `session`: the one that the message received gives for this PDU session. -/
def passesNas (o : List UInt8) (session : Option Nat := none) : Act := { what := "passes NAS to the UE", session, ies := [raw "NAS-PDU" o] }
/-- NG-RAN node: it does not pass to the UE the NAS message received, for this PDU session or for the UE. -/
def passesNoNas (session : Option Nat := none) : Act := { what := "passes NAS to the UE", session, yes := false }
/-- NG-RAN node: it decides not to start the delivery of this NAS message received, or cannot ensure that the UE has received it. The causes: see `fits`. -/
def undelivered (o : List UInt8) (causes : List String) : Act := { what := "does not deliver NAS", ies := raw "NAS-PDU" o :: causes.map (word "Cause") }
/-- With network sharing: the UE selected this PLMN (`num "PLMN Identity" n`), and this NID for an SNPN (`num "NID" n`). `ntn`: the UE is served by NTN. -/
def selected (plmn : Ie) (nid : Option Ie := none) (ntn : Bool := false) : Act := { what := "selected network", yes := ntn, ies := plmn :: nid.toList }
/-- The sender of a message knows, before it sends it, that this is the true content of the IE with this name. If the IE should not be there at all, because it does not hold: `isNotTrue name`. -/
def isTrue_ (ie : Ie) : Act := { what := "truth", detail := ie.name, ies := [ie] }
def isNotTrue (name : String) : Act := { what := "truth", detail := name, yes := false }
/-- AMF: it expects the IE with this name in the message to come, or not. -/
def expects (name : String) (b : Bool := true) : Act := { what := "expects", detail := name, yes := b }
/-- The receiver considers the procedure of the message with this name, just received, as failed, or not. -/
def considersFailed (message : String) (b : Bool := true) : Act := { what := "considers failed", detail := message, yes := b }
/-- NG-RAN node: it considers that no roaming and no access restriction apply to the UE (PNI NPN mobility apart), or not. -/
def unrestricted (b : Bool := true) : Act := { what := "considers the UE unrestricted", yes := b }
/-- NG-RAN node: it considers that roaming or access to CAG cells is allowed for the UE, or not. -/
def cagAllowed (b : Bool := true) : Act := { what := "considers CAG cells allowed", yes := b }
/-- NG-RAN node: the UE is a mobile IAB-MT. -/
def isMobileIabMt : Act := { what := "is a mobile IAB-MT" }
/-- NG-RAN node: UE capability related information was successfully retrieved from the UE, or not. -/
def capabilityRetrieved (b : Bool := true) : Act := { what := "UE capability retrieved", yes := b }

end Act

/-! ## Purposes

What an IE can be used for, with `uses` and `usesNot`. For each purpose, the names of the IEs that 38.413 8.2 and 8.6 give it.
Two IEs have one purpose in a PDU SESSION RESOURCE SETUP REQUEST and another in a PDU SESSION RESOURCE MODIFY REQUEST: the Network Instance ("selecting the transport network resource", then "TS 23.501") and the Redundant Common Network Instance
("selecting the transport network resource for the redundant transmission", then "redundant transmission"). "TS ..." stands for "as specified in TS ...". -/
def purposes : List (String × List String) := [
  -- NG-RAN node, PDU sessions
  ("selecting the transport network resource", ["Network Instance", "Common Network Instance"]),
  ("selecting the transport network resource for the redundant transmission", ["Redundant Common Network Instance"]),
  ("uplink termination point of the user plane data", ["UL NG-U UP TNL Information"]),
  ("uplink termination point of the user plane data for the redundant transmission", ["Redundant UL NG-U UP TNL Information"]),
  ("traffic policing for Non-GBR QoS flows", ["PDU Session Aggregate Maximum Bit Rate"]),
  ("limit of the integrity protected traffic", ["Maximum Integrity Protected Data Rate Downlink", "Maximum Integrity Protected Data Rate Uplink"]),
  ("setup of the redundant user plane", ["Redundant PDU Session Information"]),
  ("identifying the paired PDU sessions", ["PDU Session Pair ID"]),
  ("failure of the NG-U tunnel", ["User Plane Failure Indication"]),
  -- NG-RAN node, QoS flows
  ("resource allocation", ["QoS Flow Level QoS Parameters", "Priority Level"]),
  ("whether the setup is performed unconditionally and immediately", ["Priority Level", "Pre-emption Capability", "Pre-emption Vulnerability"]),
  ("pre-emption", ["Priority Level", "Pre-emption Vulnerability"]),
  ("DRB allocation", ["Additional QoS Flow Information"]),
  ("alternative QoS parameters sets", ["Maximum Data Burst Volume"]),
  ("TSC Traffic Characteristics Feedback", ["RAN Feedback Type"]),
  ("redundant transmission", ["Redundant QoS Flow Indicator", "Redundant Common Network Instance"]),
  ("delay measurement and QoS monitoring", ["QoS Monitoring Request"]),
  ("RAN part delay reporting", ["QoS Monitoring Reporting Frequency"]),
  ("available bitrate monitoring", ["Monitoring Request on Available Bitrate"]),
  ("ECN marking or congestion information reporting", ["ECN Marking or Congestion Information Reporting Request"]),
  ("relation to a multi-modal service", ["MMSID"]),
  ("uplink rate control", ["Indication of Bitrate Adaptation"]),
  -- NG-RAN node, the UE
  ("priority for paging in RRC_INACTIVE", ["RAN Paging Priority"]),
  ("all Non-GBR QoS flows", ["UE Aggregate Maximum Bit Rate"]),
  ("each S-NSSAI", ["UE Slice Maximum Bit Rate List"]),
  ("target of a mobility action", ["Mobility Restriction List"]),
  ("selection of an SCG", ["Mobility Restriction List"]),
  ("assignment of RNAs", ["Mobility Restriction List"]),
  ("AMF from which the connection was redirected", ["Old AMF", "Extended Old AMF"]),
  ("no further NAS PDUs", ["End Indication"]),
  ("partially allowed network slices", ["Partially Allowed NSSAI"]),
  ("characteristics of the UE", ["Masked IMEISV"]),
  ("no UE served by the mobile IAB node", ["Mobile IAB Authorized"]),
  ("identification of the logical connection", ["AMF UE NGAP ID", "RAN UE NGAP ID"]),
  -- AMF
  ("rerouted message", ["AMF Set ID"]),
  ("related to an IAB node", ["IAB Node Indication"]),
  ("related to a mobile IAB-node", ["Mobile IAB Node Indication"]),
  ("extended NAS timer settings", ["CE-mode-B Support Indicator"]),
  ("EDT session initiated by the UE", ["EDT Session"]),
  ("cell and PLMN of the first NAS message", ["NPN Access Information"]),
  -- SMF
  ("whether ECN marking or congestion information reporting is active", ["ECN Marking or Congestion Information Reporting Status"]),
  ("new DL transport layer address", ["DL NG-U UP TNL Information", "Additional NG-U UP TNL Information"]),
  ("new DL transport layer address for the redundant transmission", ["Additional Redundant NG-U UP TNL Information"]),
  ("DL transport layer address of the associated QoS flows", ["DL QoS Flow per TNL Information", "Additional DL QoS Flow per TNL Information"]),
  ("DL transport layer address of the associated QoS flows for the redundant transmission", ["Redundant DL QoS Flow per TNL Information", "Additional Redundant DL QoS Flow per TNL Information"]),
  ("security status of the PDU session", ["Security Result"]),
  ("release due to a GTP-U Error Indication", ["User Plane Error Indicator"]),
  -- any node, for another specification
  ("TS 23.216", ["SRVCC Operation Possible"]),
  ("TS 23.247", ["MBS Support Indicator"]),
  ("TS 23.501", ["Network Instance", "TSC Traffic Characteristics", "PDU Set QoS Parameters", "PDU Session Expected UE Activity Behaviour", "Index to RAT/Frequency Selection Priority", "Extended Connected Time", "Enhanced Coverage Restriction",
    "UE Differentiation Information", "CE-mode-B Restricted", "UE Radio Capability ID", "Target NSSAI Information", "Partially Allowed NSSAI", "User Location Information", "LTE-M Indication", "NPN Access Information", "RedCap Indication", "eRedCap Indication",
    "Global RAN Node ID of Secondary NG-RAN Node", "PDU Set based Handling Indicator"]),
  ("TS 23.502", ["S-NSSAI", "UE Radio Capability ID", "AMF Set ID", "Allowed NSSAI", "Partially Allowed NSSAI", "Source to Target AMF Information Reroute", "Secondary RAT Usage Information"]),
  ("TS 23.527", ["User Plane Failure Indication Report"]),
  ("TS 29.585", ["Downlink TL Container"]),
  ("TS 38.300", ["E-RAB ID", "UE Radio Capability"])]

/-! ## What a node can support

The names for `nodeSupports`, by the kind of the node. For an IE received, the name is the one of this IE; for one that only the response has, it is this one. -/
def supportable : List (String × List String) := [
  ("NG-RAN node", ["Network Instance", "Common Network Instance", "Redundant Common Network Instance", "Redundant UL NG-U UP TNL Information", "Security Indication", "Redundant PDU Session Information", "Downlink TL Container",
    "PDU Session Expected UE Activity Behaviour", "User Plane Failure Indication", "TSC Traffic Characteristics", "RAN Feedback Type", "Redundant QoS Flow Indicator", "QoS Monitoring Request",
    "QoS Monitoring Reporting Frequency", "Monitoring Request on Available Bitrate", "PDU Set QoS Parameters", "ECN Marking or Congestion Information Reporting Request", "MMSID", "Indication of Bitrate Adaptation",
    "UE Slice Maximum Bit Rate List", "Index to RAT/Frequency Selection Priority", "Extended Old AMF", "SRVCC Operation Possible", "Extended Connected Time", "Enhanced Coverage Restriction",
    "UE Differentiation Information", "CE-mode-B Restricted", "UE Radio Capability ID", "Partially Allowed NSSAI", "Masked IMEISV", "Mobile IAB Authorized", "DL PDU Set Information Marking Support Indication",
    "UL NG-U UP TNL Information", "Global RAN Node ID of Secondary NG-RAN Node", "User Location Information", "Additional Redundant UL NG-U UP TNL Information", "AMF Set ID", "IMS voice",
    "NAS Node Selection Function"]),
  ("AMF", ["AMF Set ID", "Partially Allowed NSSAI", "CE-mode-B Support Indicator", "LTE-M Indication", "EDT Session", "NPN Access Information", "RedCap Indication", "eRedCap Indication"]),
  ("SMF", ["ECN Marking or Congestion Information Reporting Status", "Global RAN Node ID of Secondary NG-RAN Node", "PDU Set based Handling Indicator", "MBS Support Indicator", "User Plane Failure Indication Report",
    "User Plane Error Indicator", "Additional NG-U UP TNL Information", "Additional Redundant NG-U UP TNL Information", "Additional DL QoS Flow per TNL Information", "Redundant DL QoS Flow per TNL Information",
    "Additional Redundant DL QoS Flow per TNL Information"])]

/-! ## Events as lines of a capture

A message is a packet of protocol `ngap-ies`: its payload is `Message.octets`, after the UE on two numbers' worth of octets. It is not the APER encoding that NGAP uses on the wire (38.413 9.4 and 9.5): a program that decodes a real trace has to write its IEs this way.
An act is a line with `inside` as protocol, the node as source, `Act.what` as destination, and the rest as payload.
A number is one octet that gives how many octets follow, then these octets, the most significant first. A text is the number of its characters, then one octet for each. A list begins with how many things it has. -/

def digits : Nat → Nat → List UInt8 → List UInt8
  | 0, _, l => l
  | f + 1, n, l => if n = 0 then l else digits f (n / 256) ((n % 256).toUInt8 :: l)
def putNat (n : Nat) : List UInt8 := let d := digits 64 n []; d.length.toUInt8 :: d
def putText (s : String) : List UInt8 := let l := s.toList; putNat l.length ++ l.map fun c => c.toNat.toUInt8
def putOctets (o : List UInt8) : List UInt8 := putNat o.length ++ o

mutual
def Ie.octets : Ie → List UInt8
  | .mk n v p => putText n ++ (match v with | .none_ => [0] | .number k => 1 :: putNat k | .word w => 2 :: putText w | .octets o => 3 :: putOctets o) ++ putNat p.length ++ octetsOfAll p
def octetsOfAll : List Ie → List UInt8
  | [] => []
  | a :: l => a.octets ++ octetsOfAll l
end

def IeCriticality.code : IeCriticality → UInt8 | .reject => 0 | .ignore => 1 | .notify => 2
def Message.octets (m : Message) : List UInt8 :=
  putText m.name ++ putNat m.ies.length ++ octetsOfAll m.ies ++ putNat m.criticality.length ++ m.criticality.flatMap fun (n, c) => putText n ++ [c.code]
def Act.octets (a : Act) : List UInt8 :=
  let one (o : Option Nat) := match o with | none => [0] | some n => 1 :: putNat n
  one a.session ++ one a.flow ++ [a.yes.toUInt8] ++ putText a.detail ++ putNat a.numbers.length ++ a.numbers.flatMap putNat ++ putNat a.ies.length ++ octetsOfAll a.ies

/-! ### Back from the lines -/

def shift (n : Nat) (b : UInt8) : Nat := n * 256 + b.toNat
def getNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | [_] => some (0, [])
  | 0 :: r => some (0, r)
  | 1 :: b :: r => some (b.toNat, r)
  | k :: r => some ((r.take k.toNat).foldl shift 0, r.drop k.toNat)
def getOctets (l : List UInt8) : Option (List UInt8 × List UInt8) := (getNat l).map fun (n, r) => (r.take n, r.drop n)
def getText (l : List UInt8) : Option (String × List UInt8) := (getNat l).map fun (n, r) => (String.ofList ((r.take n).map Char.ofUInt8), r.drop n)
def getValue : List UInt8 → Option (IeValue × List UInt8)
  | 0 :: r => some (.none_, r)
  | 1 :: r => (getNat r).map fun (n, r) => (.number n, r)
  | 2 :: r => (getText r).map fun (w, r) => (.word w, r)
  | 3 :: r => (getOctets r).map fun (o, r) => (.octets o, r)
  | _ => none
/-- `count` IEs, one after the other. `fuel` bounds their depth and their number together. -/
def getIes : (fuel count : Nat) → List UInt8 → Option (List Ie × List UInt8)
  | _, 0, l => some ([], l)
  | 0, _, _ => none
  | f + 1, n + 1, l => match getText l with
    | none => none
    | some (name, l) => match getValue l with
      | none => none
      | some (v, l) => match getNat l with
        | none => none
        | some (k, l) => match (if k = 0 then some ([], l) else getIes f k l) with
          | none => none
          | some (parts, l) => match getIes f n l with
            | none => none
            | some (rest, l) => some (.mk name v parts :: rest, l)
def mostIes : Nat := 100000
def getCounted (l : List UInt8) : Option (List Ie × List UInt8) := (getNat l).bind fun (n, l) => getIes mostIes n l
def getNats : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, l => some ([], l)
  | n + 1, l => (getNat l).bind fun (a, l) => (getNats n l).map fun (r, l) => (a :: r, l)
def getCriticalities : Nat → List UInt8 → List (String × IeCriticality)
  | 0, _ => []
  | n + 1, l => match getText l with
    | some (name, c :: r) => (name, if c == 0 then .reject else if c == 1 then .ignore else .notify) :: getCriticalities n r
    | _ => []
def getOption : List UInt8 → Option (Option Nat × List UInt8)
  | 0 :: r => some (none, r)
  | _ :: r => (getNat r).map fun (n, r) => (some n, r)
  | [] => none

def Message.ofOctets (l : List UInt8) : Option Message := do
  let (name, l) ← getText l
  let (ies, l) ← getCounted l
  let (n, l) ← getNat l
  return ⟨name, ies, getCriticalities n l⟩
def Act.ofOctets (what : String) (l : List UInt8) : Option Act := do
  let (session, l) ← getOption l
  let (flow, l) ← getOption l
  let yes := l.headD 0 == 1
  let (detail, l) ← getText (l.drop 1)
  let (n, l) ← getNat l
  let (numbers, l) ← getNats n l
  let (ies, _) ← getCounted l
  return ⟨what, session, flow, yes, detail, numbers, ies⟩

/-! ## Events -/

/-- `source` sends the message to `target`, which receives it. -/
def sends (number time : Nat) (source target : String) (ue : Nat) (m : Message) : Event := .packet ⟨number, time, "ngap-ies", source, target, putNat ue ++ m.octets, none⟩
/-- The act happens in the node. -/
def say (number time : Nat) (node : String) (ue : Nat) (a : Act) : Event := .inside number time node a.what (putNat ue ++ a.octets)
/-- What this node is: `"NG-RAN node"` (a gNB, or any access node that is no ng-eNB), `"ng-eNB"` (which is an NG-RAN node too), `"AMF"` or `"SMF"`. -/
def nodeIs (number : Nat) (node kind : String) : Event := say number number node 0 { what := "is", detail := kind }
/-- This node supports what 38.413 asks "if supported" about the IE with this name, or does not. `"IMS voice"` and `"NAS Node Selection Function"` are such names too. -/
def nodeSupports (number : Nat) (node ie : String) (b : Bool := true) : Event := say number number node 0 { what := "supports", detail := ie, yes := b }
/-- This AMF belongs to the AMF set with this AMF Set ID. -/
def nodeInAmfSet (number : Nat) (node : String) (set : Nat) : Event := say number number node 0 { what := "is in the AMF set", numbers := [set] }
/-- Several acts of one node about one UE, numbered from `first`. The time is the number. -/
def story (first : Nat) (node : String) (ue : Nat) (acts : List Act) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (first + i) node ue a

/-- The acts of a course whose purpose is not listed in `known` for this IE: no rule will read them. To check a course before it is used. -/
def misspelt (known : List (String × List String)) (es : List Event) : List (Nat × String) := es.filterMap fun
  | .inside n _ _ "uses" o => match (getNat o).bind fun (_, o) => Act.ofOctets "uses" o with
    | some a => if known.any fun (p, l) => p == a.detail && a.ies.all (l.contains ·.name) then none else some (n, a.detail)
    | none => some (n, "")
  | _ => none
/-- The names of `nodeSupports` that are listed for no kind of node. -/
def misspeltSupport (known : List (String × List String)) (es : List Event) : List (Nat × String) := es.filterMap fun
  | .inside n _ _ "supports" o => match (getNat o).bind fun (_, o) => Act.ofOctets "supports" o with
    | some a => if known.any (·.2.contains a.detail) then none else some (n, a.detail)
    | none => some (n, "")
  | _ => none

/-! What is written is read back as it was written. -/

example : let m : Message := { name := "PDU SESSION RESOURCE NOTIFY", ies := [num "AMF UE NGAP ID" 1099511627775, raw "NAS-PDU" [0, 255], word "Cause" "x", list "L" [[num "PDU Session ID" 5, tnlFlows "T" 0 [1, 2]], []]], criticality := [("Message Type", .notify)] }
    Message.ofOctets m.octets = some m := by decide +kernel
example : let a := Act.uses (group "Security Indication" [word "Integrity Protection Indication" "required"]) "TS 23.501" (some 300) (some 0); Act.ofOctets a.what a.octets = some a := by decide +kernel
example : let a := Act.preempts 1 2 [(70000, 15)]; Act.ofOctets a.what a.octets = some a := by decide +kernel

end FiveG.Ngap
