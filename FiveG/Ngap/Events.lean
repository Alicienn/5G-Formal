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
* A message that is about no UE is written in the same way, with a number that no UE has, never 0: it stands for what the message is about. One number for each NG-C interface instance, that is for each pair of an NG-RAN node and an AMF, or an AIOTF: its setup, updates, overload, removal, error indications without a UE and configuration transfers.
  An NG Reset that a node initiates while the one of the other node is ongoing has a number of its own. One number for each MBS session, or for each area session of it; one for the warning messages of an NG-RAN node; one for each TSCTSF, with its Routing ID; one for each A-IoT session, that is for each pair of an AIOTF Identifier and an A-IoT Correlation Identifier, with all its messages. PAGING has the number of the UE that is paged.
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
* The MDT Mode and the Area Scope of MDT are CHOICEs too: `group "MDT Configuration-NR" [word "MDT Activation" "Immediate MDT only", group "PLMN wide" [], group "Immediate MDT" [...]]`. So are the UE NGAP IDs of a UE CONTEXT RELEASE COMMAND, `group "UE NGAP ID pair" [num "AMF UE NGAP ID" 70, num "RAN UE NGAP ID" 5]`
  or `num "AMF UE NGAP ID" 70`, and the 5GC Action of an MT COMMUNICATION HANDLING REQUEST, `group "HLCom Activate" [...]` or `group "HLCom Deactivate" [...]`.
* A bitmap of algorithms in the UE Security Capabilities IE is `raw`: two octets, the first bit of the text is the most significant one of the first.
* What you do not know, or do not care about, of the content of an IE: write its name with any value, always the same. An IE that is not written is absent from the message.
* A BIT STRING whose bits are to be judged is written with `bits`, or with `raw` if it is made of whole octets. An INTEGER below 0 is written with `below`.
* An element of 38.413 9.3.1 is judged against its table wherever it is in a message, as soon as it has a value of the kind that the table gives, or at least one of its parts: then write all of them. `num "Global RAN Node ID" 1`, a number for something that has parts, only stands for it and is not judged.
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
* `nodeAccess` is said after the `nodeIs` of the same node, and before its first message. `onTheWire` is written just before the `sends` of the same message, with nothing between the two; `carriedOn` before both.
* What a node does because of a message is written after the message. What a message reports, such as `accepts` or `fits`, is written before that message, and after the request that it answers.
* What a node does with an IE (`uses`, `holds`) is about the last message received that has this IE for this PDU session and this QoS flow. If it depends on the success of the request, write it after the response.
* What the content of a message means (`means`, `amount`, `servesCells`, `visited`) is said before the message is sent, by the node that sends it; `understands` is said after it is received, by the node that receives it.
* What a node finds wrong in a message (`detects`, `mayAnswer`) is said after the message; then come its reactions, and `settled`.
* What the node was before a message matters for `does`, and is written before it: `dualConnectivity`, `pscellKnown`, `rrcState`, `allows`, `securityNeeded`. `does` itself is written after the message, or the act, that calls for it.

## What an event does to what exists already

* `nodeIs`, `nodeSupports` again: the last one holds. A node can support several things; `nodeSupports ... false` takes one back.
* `connection` again: the new identifiers replace the old ones. `leaves`: all about this UE is forgotten, its identifiers are free, its PDU sessions are gone. A UE CONTEXT RELEASE COMPLETE or a UE CONTEXT RESUME FAILURE message does the same,
  but what a node does with this message, and because of it, can still be said after it.
* A message with an AMF UE NGAP ID and a RAN UE NGAP ID, for a UE without a connection, gives it one with these identifiers. The connection of a UE does not change with a later message, with two exceptions:
  a UE CONTEXT MODIFICATION REQUEST with the New AMF UE NGAP ID IE changes the AMF UE NGAP ID of the connection from then on;
  after a RAN CP RELOCATION INDICATION the UE has its old connection at the old node, and none yet at the node that sent this message: the CONNECTION ESTABLISHMENT INDICATION gives it. The UE CONTEXT RELEASE COMPLETE of the old node ends the old connection only.
* `hasSession` again for the same PDU session: the session is replaced by the new one, with nothing of the old. `hasNoSession`: it is gone.
* INITIAL CONTEXT SETUP RESPONSE: the PDU sessions of its Setup Response List exist from then on. INITIAL CONTEXT SETUP FAILURE: nothing changes, the connection stays.
* UE CONTEXT MODIFICATION FAILURE after a New AMF UE NGAP ID: the connection has from then on the AMF UE NGAP ID that the failure names, the new one or the one before.
* UE CONTEXT SUSPEND RESPONSE, UE CONTEXT RESUME RESPONSE: the connection and the PDU sessions are still there, suspended or not. A PDU session that the node released because it failed to resume is said with `hasNoSession`.
* `rrcState` again: the UE goes from the state before to this one. The first one says only where the UE is.
* `timer` again for the same timer: the last one holds.
* What the NG-RAN node had stored of an IE is replaced by a message that has this IE. An INITIAL CONTEXT SETUP REQUEST does not erase what it does not have.
* A second request of the same procedure for a UE replaces the first: responses answer the last one. What was said to describe the outcome of the first (`accepts`, `fits`, `resources`...) no longer counts.
* PDU SESSION RESOURCE SETUP RESPONSE: the sessions of its Setup Response List exist from then on, those of the Failed to Setup List are as before the request. PDU SESSION RESOURCE RELEASE RESPONSE: the sessions of its list are gone, with all that was said about them.
  PDU SESSION RESOURCE MODIFY RESPONSE: the QoS flows added are added, and those to be released are gone, for the sessions of its Modify Response List. PDU SESSION RESOURCE NOTIFY: the flows and sessions released are gone.
  PDU SESSION RESOURCE MODIFY CONFIRM: the QoS flows confirmed are on the NG-U transport bearers that the indication gave.
* HANDOVER REQUEST: the target NG-RAN node, which is not the source NG-RAN node, gets a second connection for the UE; its RAN UE NGAP ID is that of the HANDOVER REQUEST ACKNOWLEDGE. The source keeps its own, and the PDU sessions are as before. HANDOVER FAILURE, or the UE CONTEXT RELEASE COMPLETE of the target: the second connection is gone.
  HANDOVER NOTIFY: the connection with the target is from then on that of the UE, with the PDU sessions of the PDU Session Resource Admitted List IE and no other; the source has the old one, until its UE CONTEXT RELEASE COMPLETE.
* PATH SWITCH REQUEST: the node that sends it has a second connection for the UE, with its RAN UE NGAP ID. PATH SWITCH REQUEST ACKNOWLEDGE: this connection is from then on that of the UE, with the PDU sessions of its Switched List on the NG-U transport bearers that the request gave; those of the Released List, and those that failed to be set up, are gone. PATH SWITCH REQUEST FAILURE: the PDU sessions of its Released List are gone.
* HANDOVER REQUIRED, HANDOVER COMMAND, HANDOVER PREPARATION FAILURE, HANDOVER CANCEL, HANDOVER SUCCESS and the status transfers change nothing.
* A PDU session set up by a procedure that is not one of 38.413 8.2, Initial Context Setup or a handover is said with `hasSession`.
* `holds ie` again: the new content replaces what the node held under this name, for this session and flow. A message with such an IE does the same, as long as no `holds` or `holdsNot` says otherwise.
* `means`, `understands` again for the same IE and the same fact, `amount`, `visited` again for the same IE: the last one holds, for all the messages that follow.
* `detects` counts for the message that it is about, the last one that the node received, and several add to each other. A new message to the node starts afresh, for `detects`, `mayAnswer` and `reacts`.
* Any other act again, for the same session and flow: the last one holds. `releasesSession`, on the contrary, is counted.

* The messages about no UE, for the number that stands for what they are about. NG SETUP RESPONSE, NG REMOVAL RESPONSE: the configuration data that the two nodes had are erased, and for the first replaced by those of the request and of the response. RAN CONFIGURATION UPDATE ACKNOWLEDGE, AMF CONFIGURATION UPDATE ACKNOWLEDGE: what the update has replaces what the other node had, the rest is unchanged.
  An OVERLOAD START replaces the one before, and holds until an OVERLOAD STOP or an NG SETUP RESPONSE. `broadcasts` again, for the same area: the last one holds; a warning request does not change it by itself. `removesTnl`, `updatesTnl`, `establishesTnl` again, for the same endpoints: the last one holds.
  A LOCATION REPORTING CONTROL replaces the one before. PAGING, MULTICAST GROUP PAGING, the transport of NRPPa and RIM, configuration transfers, indications of a status, of a failure or of a restart, trace messages and reports change nothing.
* TRACE START and UE RADIO CAPABILITY CHECK REQUEST: like any message with both identifiers, they give a connection to a UE without one.

* Non-3GPP access (29.413). `nodeAccess` again, with the same kind: the last one holds; a node can have several kinds. `ignoresIe` and `takesOver` are about the last message that the node received; with a new message, they are to be said again.
* The transport of NG-C and NG-U (38.410 to 38.412), for the number that stands for the interface. `carriedOn` is about the next message only. `startsAssociation`, `restrictsAssociation`, `bindsAssociation` again, for the same association: the last one holds. An additional association stays one until a message was carried on it.
  `reservesStreams` again: the streams that it gives replace all those of before. `usesStreams` again, for the same UE: the node now uses these instead. `freesStream` allows one such change, whatever its reason: it no longer counts after the next `usesStreams`.
* `onTheWire` changes nothing by itself: what a message does to the state comes from the `sends` beside it. `constructsList` and `providesFeature` change nothing either.

## Extending

Another procedure of 38.413 needs no change here for its messages. For an act that no existing one can say, add a function `Act.<name>` that gives an `Act` with words of its own: `Act` and the way events are written stay as they are.
New purposes for `uses` are new strings, listed in `purposes`; what a node does because of a message, with no content of an IE to compare, is said with `does`, and listed in `actions`.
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
/-- A BIT STRING whose bits matter, the first one first, as a word of 0 and 1: `bits "Measurements to Activate" "10000000"`. -/
def bits (name zerosAndOnes : String) : Ie := word name zerosAndOnes
/-- An INTEGER below 0: `below "Altitude" 420` is -420. -/
def below (name : String) (n : Nat) : Ie := word name ("-" ++ toString n)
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
/-- Any node: its signalling connection to this peer breaks; `told`: the signalling transport notifies NGAP of this node, or does not. -/
def connectionBreaks (peer : String) (told : Bool := true) : Act := { what := "signalling connection breaks", detail := peer, yes := told }
/-- Any node: the signalling transport delivered to NGAP of this node the messages of this peer in the order in which the peer sent them, or not. -/
def delivers (peer : String) (inOrder : Bool := true) : Act := { what := "delivers in sequence", detail := peer, yes := inOrder }
/-- The node that sends the next message: the BIT STRING IE at the end of this path, in the message or in its items, holds information imported from another specification, whose bits are these, 1 or 0, in the order of that specification. -/
def carriesBits (path : List String) (bits : List Nat) : Act := { what := "carries bits", detail := String.intercalate "/" path, ies := path.map (group · []), numbers := bits }
/-- The same for a BIT STRING IE that holds this number. -/
def carriesNumber (path : List String) (n : Nat) : Act := { what := "carries a number", detail := String.intercalate "/" path, ies := path.map (group · []), numbers := [n] }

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
/-- The values of the Cause IE that fit what happened to this session, or to this flow: precise enough for the receiver to know the reason. Without a session: those that are appropriate for the next message about the UE context or about a handover that has a cause: UE CONTEXT RELEASE REQUEST, UE CONTEXT MODIFICATION FAILURE, HANDOVER REQUIRED, HANDOVER PREPARATION FAILURE, HANDOVER FAILURE or HANDOVER CANCEL; or for the next failure message, one of `failureMessages` in `Results.lean` or ERROR INDICATION; it holds for this message only. -/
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
/-- NG-RAN node, or AMF: the UE is a mobile IAB-MT, or not. -/
def isMobileIabMt (b : Bool := true) : Act := { what := "is a mobile IAB-MT", yes := b }
/-- NG-RAN node: UE capability related information was successfully retrieved from the UE, or not. -/
def capabilityRetrieved (b : Bool := true) : Act := { what := "UE capability retrieved", yes := b }

/-! ### The UE context (38.413 8.3) -/

/-- The node does this, one of `actions`, or does not. `ie`: the IE that calls for it, by its name, if the list `actions` gives one. -/
def does (action : String) (ie : String := "") (b : Bool := true) (session flow : Option Nat := none) : Act := { what := "does", session, flow, yes := b, detail := action, ies := if ie == "" then [] else [group ie []] }
/-- The receiver of this request can do what it asks for the UE, and decides to, or not. INITIAL CONTEXT SETUP REQUEST: it is able to establish the UE context. UE CONTEXT MODIFICATION REQUEST: the update can be performed. UE CONTEXT SUSPEND REQUEST: the AMF decides to suspend.
UE CONTEXT RESUME REQUEST: the AMF is able to resume at least one PDU session. MT COMMUNICATION HANDLING REQUEST: the AMF is able to activate, or deactivate, the MT communication handling.
Any request of `answeredProcedures` about no UE: it can accept or do what is asked. INVENTORY REQUEST: the NG-RAN node accepts it and can perform the inventory. COMMAND REQUEST: the NG-RAN node can send the A-IoT NAS PDU to the device and receives its A-IoT NAS response.
A functionality that the receiver does not support, and that the text asks for only if supported, does not make it unable: it goes on with the procedure (38.413 4.1). BROADCAST SESSION SETUP REQUEST: the NG-RAN node accepts all the MBS QoS flows of the MBS session in at least one of its cells. The AMF, for a BROADCAST SESSION TRANSPORT REQUEST or a DISTRIBUTION SETUP REQUEST: the shared NG-U transport can be set up.
HANDOVER REQUIRED: the preparation, with the reservation of resources at the target side, is ready, for at least one PDU session. HANDOVER REQUEST: the target admits the handover, with at least one PDU session if there is one to set up. PATH SWITCH REQUEST: the path switch is completed in the 5GC for at least one PDU session. -/
def succeeds (request : String) (b : Bool := true) : Act := { what := "can do what is asked", detail := request, yes := b }
/-- AMF: this IE, with this content, is available for the UE: `"Index to RAT/Frequency Selection Priority"`. -/
def available (ie : Ie) : Act := { what := "has available", detail := ie.name, ies := [ie] }
/-- NG-RAN node: its configured list of allowed algorithms, for `"integrity protection"` or `"ciphering"`: `"NIA0"`, `"NIA1"`, `"EIA2"`, `"NEA0"`, `"EEA1"`... -/
def allows (kind : String) (algorithms : List String) : Act := { what := "allows algorithms", detail := kind, ies := algorithms.map (word "Algorithm") }
/-- NG-RAN node: it is required to activate security for the UE, or not. -/
def securityNeeded (b : Bool := true) : Act := { what := "has to activate security", yes := b }
/-- NG-RAN node: the UE is now in this RRC state: `"Inactive"`, `"Connected"` or `"Idle"`. -/
def rrcState (state : String) : Act := { what := "RRC state", ies := [word "RRC State" state] }
/-- NG-RAN node: the UE is configured with MR-DC, that is with DC radio resources, or not. -/
def dualConnectivity (b : Bool := true) : Act := { what := "is configured with DC", yes := b }
/-- NG-RAN node: the PSCell information is available, or not. -/
def pscellKnown (b : Bool := true) : Act := { what := "PSCell information available", yes := b }
/-- NG-RAN node: one of the QoS flows of the UE includes the particular ARP value of TS 23.501 with which no restriction applies. -/
def exemptArp : Act := { what := "has the particular ARP value" }
/-- NG-RAN node: the RATs for which the UE has radio capabilities for paging, according to the UE Radio Capability IE: `"NR"`, `"E-UTRA"`, `"NB-IoT"`. -/
def pagingRats (rats : List String) : Act := { what := "RATs of the UE", ies := rats.map (word "RAT") }
/-- NG-RAN node: the timer with this name, such as `"TNGRELOCOverall"`, starts (`true`), or expires. -/
def timer (name : String) (starts : Bool := true) : Act := { what := "timer", detail := name, yes := starts }
/-- NG-RAN node: the UE returns to it, after a handover was prepared. -/
def ueReturns : Act := { what := "the UE returns" }
/-- AMF: there is downlink signalling, or data, for the UE, or not. -/
def downlinkPending (b : Bool := true) : Act := { what := "has downlink signalling", yes := b }
/-- AMF: with the UL CP Security Information IE of the RAN CP RELOCATION INDICATION just received, the authentication is successful, or not. -/
def authenticates (b : Bool := true) : Act := { what := "authenticates the UE", yes := b }
/-- NG-RAN node before a UE CONTEXT RESUME REQUEST, AMF or, for a QoS flow, SMF before the UE CONTEXT RESUME RESPONSE: it is able to admit the suspended PDU session, or QoS flow, or not. -/
def admits (session : Nat) (b : Bool := true) (flow : Option Nat := none) : Act := { what := "admits what was suspended", session := some session, flow, yes := b }
/-- AMF: the MT communication handling is now active for the PDU session, or not. -/
def mtHandling (session : Nat) (active : Bool := true) : Act := { what := "MT communication handling", session := some session, yes := active }
/-- AMF or SMF: the 5GC is prepared to receive user data of the PDU session, or not. -/
def preparedForData (session : Nat) (b : Bool := true) : Act := { what := "is prepared for user data", session := some session, yes := b }

/-! ### The mobility of the UE (38.413 8.4) -/

/-- This is so for the node, one of `facts`, or not. `numbers`: what it is about, such as DRB IDs, if the list `facts` says so. Of the target NG-RAN node, or about it: written after the HANDOVER REQUEST. Of the source NG-RAN node: written after the HANDOVER REQUIRED, but what it proposes, or requests, in this message is written before it, after the one of an earlier handover. Of the NG-RAN node that asks for a path switch: before the PATH SWITCH REQUEST. The MBS sessions that the UE has joined: before the HANDOVER REQUEST. What the UE, or its S-NSSAI, is: at any time. -/
def isSo (fact : String) (b : Bool := true) (numbers : List Nat := []) (session flow : Option Nat := none) : Act := { what := "is so", session, flow, yes := b, detail := fact, numbers }
/-- NG-RAN node, for the DRB with this DRB ID: what it does with one packet, whose COUNT is `count`: `"delivers the uplink packet"`, `"transmits the forwarded downlink SDU"`, `"discards the forwarded downlink SDU"`, whose transmission it has not attempted. Or does not. -/
def handlesPacket (action : String) (drb count : Nat) (b : Bool := true) : Act := { what := "handles a packet", yes := b, detail := action, numbers := [drb, count] }
/-- Target NG-RAN node: it considers this MBS session, by its MBS Session ID, that the UE has joined, as active, or as inactive. -/
def considersMbsActive (mbs : Ie) (b : Bool := true) : Act := { what := "considers the MBS session active", yes := b, ies := [mbs] }
/-- Target NG-RAN node: it has the information that the functionality of the IE with this NGAP Protocol IE-Id is supported, or is not; `received`: the HANDOVER REQUEST had this IE. -/
def knowsIeSupport (id : Nat) (supported received : Bool) : Act := { what := "knows the support of an IE", detail := toString id, numbers := [id, supported.toNat, received.toNat] }

/-! ### What is about no UE (38.413 8.7 to 8.18)

An endpoint of a TNL association is an IP address, a number of your choice, the value of the Endpoint IP Address IE, and a port. -/

/-- These numbers in one text, which tells an association from another. -/
def keyOf (l : List Nat) : String := String.ofList (l.flatMap fun n => '/' :: Nat.toDigits 10 n)
/-- Because of a configuration update, the node initiates the removal of the TNL association between these endpoints at the NG-RAN node and at the AMF, or does not. -/
def removesTnl (ran amf : Nat × Nat) (b : Bool := true) : Act := { what := "removes a TNL association", yes := b, detail := keyOf [ran.1, ran.2, amf.1, amf.2], numbers := [ran.1, ran.2, amf.1, amf.2] }
/-- NG-RAN node: it updates the TNL association between these endpoints, or does not. -/
def updatesTnl (ran amf : Nat × Nat) (b : Bool := true) : Act := { what := "updates a TNL association", yes := b, detail := keyOf [ran.1, ran.2, amf.1, amf.2], numbers := [ran.1, ran.2, amf.1, amf.2] }
/-- NG-RAN node: it has established a TNL association towards this AMF TNL Association Address, given with its port or without, or it failed to. -/
def establishesTnl (address : Nat) (port : Option Nat) (b : Bool := true) : Act := { what := "establishes a TNL association", yes := b, detail := keyOf [address, port.getD 0], numbers := address :: port.toList }
/-- NG-RAN node: for this AMF TNL Association Address of the AMF TNL Association to Add List, it takes this port for the endpoint. -/
def takesPort (address port : Nat) : Act := { what := "takes a port", numbers := [address, port] }
/-- NG-RAN node: a UE establishes its RRC connection over this RAT, `"NR"` or `"E-UTRA"`, for this RRC cause, such as `"mo-data"`, with these requested S-NSSAIs, for this GUAMI if it is known; the node sends the signalling of this UE to the AMF, or not. -/
def sendsSignalling (rat cause : String) (slices : List Ie := []) (guami : Option Ie := none) (b : Bool := true) : Act := { what := "sends signalling to the AMF", yes := b, detail := rat, ies := word "RRC Establishment Cause" cause :: list "Requested NSSAI" (slices.map ([·])) :: guami.toList }
/-- AMF: it transfers this IE of the message received towards this destination: the IE of the message that names it, such as a `"Global RAN Node ID"`, an `"NR CGI"` or a `"Target eNB-ID"`, for an MME that serves this eNB; or `group "MB-SMF" []`. -/
def forwards (ie destination : Ie) : Act := { what := "forwards", detail := ie.name, ies := [ie, destination] }
/-- NG-RAN node: it sends `"GTP"` or `"SCTP"` traffic to the peer NG-RAN node, whose item of the Xn Extended Transport Layer Addresses IE is `item`: to this endpoint, and within the IP-Sec tunnel terminated at `tunnel`, if there is one. The addresses are numbers. -/
def sendsXnTraffic (protocol : String) (item : List Ie) (endpoint : Option Nat) (tunnel : Option Nat := none) : Act := { what := "sends Xn traffic", detail := protocol, ies := group "Item" item :: (endpoint.map (num "Endpoint")).toList ++ (tunnel.map (num "Tunnel")).toList }
/-- NG-RAN node: in this area, the IE that names it in the Warning Area List IE, the warning messages being broadcast are now these, each by its Message Identifier and its Serial Number. Write it before the request too, `[]` for none. A Primary Notification is a warning message as much as a secondary one. -/
def broadcasts (area : Ie) (warnings : List (Nat × Nat)) : Act := { what := "broadcasts warnings", ies := [area], numbers := warnings.flatMap fun (i, s) => [i, s] }
/-- NG-RAN node, for the last WRITE-REPLACE WARNING REQUEST: it broadcasts, or does not, in the areas where the warning message was not already being broadcast: `"Primary Notification"`, or `"secondary notification"`, that is the warning message that the Data Coding Scheme and the Warning Message Contents give, scheduled as the Repetition Period and the Number of Broadcasts Requested say; `"indefinitely"`, the warning message until a request to stop it. -/
def broadcastsPart (part : String) (b : Bool := true) : Act := { what := "broadcasts part of the warning", detail := part, yes := b }
/-- AMF: the UE radio capability information that it has for this UE Radio Capability ID. Write it before the UE RADIO CAPABILITY ID MAPPING RESPONSE. -/
def mapsCapability (id capability : Ie) : Act := { what := "maps a UE Radio Capability ID", ies := [id, capability] }
/-- AMF: it considers that the NG-RAN node had no ongoing broadcast to stop in this area for the warning message of the PWS CANCEL REQUEST, or does not. -/
def considersNoBroadcast (area : Ie) (b : Bool := true) : Act := { what := "considers no broadcast", yes := b, ies := [area] }

/-! ### What a message means (9.3.1) -/

/-- The node that sends the next message with this IE: the fact, one of those of `meanings` for this IE in `ElementMeanings.lean`, is so, or is not. For an element as a whole, `ie` is the title of its clause. Without this, what the message says is not compared with anything. -/
def means (ie fact : String) (b : Bool := true) (session flow : Option Nat := none) : Act := { what := "means", session, flow, yes := b, detail := ie ++ ": " ++ fact }
/-- The node that received the last message with this IE: it takes the message to say that the fact is so, or that it is not. The same facts. -/
def understands (ie fact : String) (b : Bool := true) (session flow : Option Nat := none) : Act := { what := "understands", session, flow, yes := b, detail := ie ++ ": " ++ fact, ies := [group ie []] }
/-- The node that sends the next message with this IE: the true amount of what the IE gives, in the smallest unit that `amounts` has for it, in `Meanings.lean`; `positive := false`: below 0. -/
def amount (ie : String) (n : Nat) (positive : Bool := true) (session flow : Option Nat := none) : Act := { what := "amount", session, flow, yes := positive, detail := ie, numbers := [n] }
/-- Any node: for a node ID IE such as `bits "gNB ID" ...`, the node that has this ID serves the cells with these cell identities, each one `bits "NR Cell Identity" ...` or `bits "E-UTRA Cell Identity" ...`. -/
def servesCells (id : Ie) (cells : List Ie) : Act := { what := "serves cells", ies := id :: cells }
/-- NG-RAN node, before it sends a list of cells or of nodes: for each item, in the order of the list, whether the UE visited it, and the rank of this visit, 1 for the most recent one. For an item that was not visited: the rank of the visited one that it is associated with. -/
def visited (list : String) (items : List (Bool × Nat)) : Act := { what := "visited", detail := list, numbers := items.flatMap fun (v, n) => [v.toNat, n] }
/-- The node treats the value `a` of this IE as of a higher priority than the value `b`, or does not. -/
def prefers (ie : String) (a b : Nat) (higher : Bool := true) : Act := { what := "prefers", detail := ie, numbers := [a, b], yes := higher }
/-- The node reads something out of the content of this IE, or keeps to its value as a whole. -/
def interprets (ie : String) (b : Bool := true) : Act := { what := "interprets the content", detail := ie, yes := b }
/-- AMF: the UE Security Capabilities IE that says exactly what it received from the UE in NAS signalling. -/
def nasCapabilities (ie : Ie) : Act := { what := "NAS security capabilities", ies := [ie] }
/-- NG-RAN node: it considers the value received in this IE as a logical error, or does not. -/
def considersError (ie : String) (b : Bool := true) : Act := { what := "considers a logical error", detail := ie, yes := b }

/-! ### The elements of 9.3.2 to 9.3.6

Added with these clauses: two acts that say what a message cannot show. -/

/-- AMF: the 5G-TMSI that it has allocated to the UE, which the UE has now; a number, its 32 bits. -/
def hasTmsi (tmsi : Nat) : Act := { what := "has the 5G-TMSI", numbers := [tmsi] }
/-- Target NG-RAN node, before the HANDOVER REQUEST ACKNOWLEDGE: for this PDU session, its endpoint `dl` of an additional NG-U transport bearer is the one that goes with the additional endpoint `ul` of the UPF that the HANDOVER REQUEST gave. One act for each pair. -/
def answersEndpoint (session dl ul : Nat) : Act := { what := "answers the endpoint", session := some session, detail := toString dl, numbers := [dl, ul] }

/-! ### Errors in a message (10) -/

/-- The node finds this error, one of `findings`, in the last message that it received. `id`: the IE ID of the IE that it is about, 0 if none. `criticality`: the one received for what is not comprehended, an IE or the Procedure Code; the one specified for an IE that is missing. Several errors: one act for each. -/
def detects (finding : String) (id : Nat := 0) (criticality : IeCriticality := .reject) : Act :=
  { what := "detects", detail := finding ++ ": " ++ toString id, ies := [num finding id], numbers := [match criticality with | .reject => 0 | .ignore => 1 | .notify => 2] }
/-- The node treats such an error as of this class: `"Transfer Syntax Error"`, `"Abstract Syntax Error"` or `"Logical Error"`. -/
def treatsAs (finding class_ : String) : Act := { what := "treats as an error", detail := finding, ies := [word finding class_] }
/-- For the last message received, the node has what it needs for this answer: a value for every IE that the failure or the response message with this name requires, or, with `"ERROR INDICATION"`, what determines the receiver of a message that it would return. As long as it is not said, it has. -/
def mayAnswer (answer : String) (b : Bool := true) : Act := { what := "has what it needs to answer", detail := answer, yes := b }
/-- What the node does because of the errors in the last message, one of `reactions`: it does it, or does not. -/
def reacts (reaction : String) (b : Bool := true) : Act := { what := "reacts", detail := reaction, yes := b }
/-- The last message received has an erroneous AP ID: `unknown`, a local AP ID that the node does not know; `inconsistent`, a remote AP ID that is not the one stored for the connection. `stage`: the message is the `"first returned"` one for the UE-associated logical connection, the `"last"` one, or `"other"`. -/
def apIdError (stage : String) (unknown inconsistent : Bool) : Act := { what := "erroneous AP ID", detail := stage, numbers := [unknown.toNat, inconsistent.toNat] }

/-! ### Non-3GPP access (29.413)

The node of the access is an `"NG-RAN node"`, and `nodeAccess` says which one. -/

/-- The node ignores the IE at the end of this path, in the last message that it received, or does not ignore it. The path goes from the top of the message, through lists and transfers, to the IE: `["PDU Session Resource Setup Request List", …, "Notification Control"]` may leave out what is between, as long as the last names are those of `ignoredIes` in `NonThreeGpp.lean`. -/
def ignoresIe (path : List String) (b : Bool := true) : Act := { what := "ignores the IE", yes := b, detail := String.intercalate "/" path, ies := path.map (group · []) }
/-- N3IWF, after a UE CONTEXT MODIFICATION REQUEST that is the first message from a new AMF for this UE: it does this, or does not. `part`: `"identifies the old AMF and the UE"`, `"releases the connection to the old AMF"` or `"creates a connection to the new AMF"`. `by_`: for the first, the name of the IE that it used. -/
def takesOver (part : String) (by_ : String := "") (b : Bool := true) : Act := { what := "takes over from another AMF", yes := b, detail := part, ies := if by_ == "" then [] else [group by_ []] }
/-- The node reads what 38.413 clause 8 says of the Uu reference point as said of this one, such as `"Y2"`. -/
def readsUuAs (reference : String) : Act := { what := "reads Uu as", detail := reference }
/-- The node behaves, in this procedure, as 38.413 clause 8 with the changes of 29.413 5.3 says of an NG-RAN node, or does not. -/
def actsAsRanNode (procedure : String) (b : Bool := true) : Act := { what := "acts as an NG-RAN node", yes := b, detail := procedure }
/-- The key that the node, or the AMF, takes the Security Key IE of the last or of the next message to hold, by its name in TS 33.501: `"KN3IWF"`. -/
def securityKeyIs (key : String) : Act := { what := "the security key is", detail := key }

/-! ### The interface and what carries it (38.410, 38.411, 38.412)

About the number that stands for the NG-C interface, but for `usesStreams` and `freesStream`, which are about a UE. An SCTP association is a number of your choice, one for each association of the course, whatever its interface; a stream too, one for each pair of stream identifiers (one in each direction). -/

/-- The node is connected to the 5GC through this interface: `"NG"`. -/
def connectedThrough (interface : String) : Act := { what := "is connected to the 5GC through", detail := interface }
/-- The node has so many of these towards the 5GC: `"NG access points"`, for the NG-RAN; `"NG-C interfaces"`, `"NG-U interfaces"`, for one NG-RAN node. -/
def hasInterfaces (kind : String) (n : Nat) : Act := { what := "has interfaces", detail := kind, numbers := [n] }
/-- This access point of the node fulfils by itself the requirements of this specification of the 38.41x series, or does not. -/
def pointFulfils (point : Nat) (ts : String) (b : Bool := true) : Act := { what := "an access point fulfils", yes := b, detail := ts ++ " at " ++ toString point, numbers := [point] }
/-- For the UE, one of the interfaces of this kind, `"NG-C"` or `"NG-U"`, is selected by this function or this part of the system: `"NAS Node Selection function"`, `"5GC"`. `signalledBy`: who then tells the NG-RAN node, if anyone does. -/
def interfaceSelected (kind by_ : String) (signalledBy : String := "") : Act := { what := "an interface is selected", detail := kind, ies := [word "selected by" by_, word "signalled by" signalledBy] }
/-- The node supports this for the transport of NG, or does not; one of `transportOptions` in `Transport.lean`. -/
def supportsTransport (option : String) (b : Bool := true) : Act := { what := "supports for the transport", yes := b, detail := option }
/-- On this layer, `"layer 1"` or `"data link layer"`, the node prevents the use of this suitable technique or protocol, or does not. -/
def preventsTechnique (layer technique : String) (b : Bool := true) : Act := { what := "prevents a technique", yes := b, detail := layer, ies := [word "Technique" technique] }
/-- This function towards the management plane is foreseen, or not: `"performance monitoring"`, `"alarm status reporting"`, `"synchronisation source management"`. -/
def foresees (function : String) (b : Bool := true) : Act := { what := "foresees for the management plane", yes := b, detail := function }
/-- The IP packets with the next message go to one IP address, or to several at once. -/
def ipTransmission (pointToPoint : Bool := true) : Act := { what := "sends IP packets", detail := "to one address", yes := pointToPoint }
/-- The node sends the INIT that sets up this SCTP association with the peer, to this destination port. `requested`: the AMF had asked for this further association. `additional`: the interface is already set up and the association serves an endpoint that the NG-RAN node adds. -/
def startsAssociation (peer : String) (association port : Nat) (requested additional : Bool := false) : Act := { what := "sets up an SCTP association", detail := toString association, ies := [word "peer" peer], numbers := [association, port, requested.toNat, additional.toNat] }
/-- The endpoint sends an INIT for this SCTP association, which is established. -/
def sendsInitAgain (association : Nat) : Act := { what := "sends an INIT for an established association", detail := toString association }
/-- The other endpoint handles this INIT as subclause 5.2 of IETF RFC 4960 defines, or in another way. -/
def handlesInit (association : Nat) (b : Bool := true) : Act := { what := "handles the INIT", yes := b, detail := toString association }
/-- AMF, or AIOTF: it asks the NG-RAN node to add, or to remove, SCTP associations. -/
def asksAssociations (add : Bool) : Act := { what := "asks for a change of the SCTP associations", detail := if add then "add" else "remove" }
/-- AMF: it asks the NG-RAN node to use this SCTP association for these types of NG-C signalling only, such as `"UE-associated"`. No type: no restriction. -/
def restrictsAssociation (association : Nat) (types : List String) : Act := { what := "restricts an SCTP association", detail := toString association, ies := types.map (word "Type"), numbers := [association] }
/-- The node selects the SCTP association for its signalling as TS 23.501 and TS 23.502 specify, or in another way. -/
def selectsAssociation (b : Bool := true) : Act := { what := "selects an SCTP association", yes := b }
/-- The next message goes on this SCTP association and this pair of streams, with a Payload Protocol Identifier whose four octets, as sent, are these. `protocol`: what SCTP carries, `"NGAP"`, or `"DTLS"` when NGAP is protected by DTLS over SCTP. -/
def carriedOn (association stream : Nat) (ppid : List UInt8 := [0, 0, 0, 60]) (protocol : String := "NGAP") : Act := { what := "is carried on", detail := protocol, numbers := [association, stream], ies := [raw "ppid" ppid] }
/-- Between the two nodes, these pairs of streams, each with its SCTP association, are reserved: for procedures with non UE-associated signalling, and for those with UE-associated signalling. -/
def reservesStreams (nonUe ue : List (Nat × Nat)) : Act := { what := "reserves streams", numbers := nonUe.length :: (nonUe ++ ue).flatMap fun (a, s) => [a, s] }
/-- NG-RAN node: for the signalling of this UE, it uses these streams, each with its SCTP association. -/
def usesStreams (streams : List (Nat × Nat)) : Act := { what := "uses streams for the UE", numbers := streams.flatMap fun (a, s) => [a, s] }
/-- Why the streams of this UE may change from now on: `"association failed"`, `"association removed"`, or `"TNL binding updated"`. -/
def freesStream (reason : String) : Act := { what := "frees the stream of the UE", detail := reason }
/-- AMF: it associates this SCTP association with the interface instance of the NG-RAN node that has this Global RAN Node ID. -/
def bindsAssociation (association : Nat) (node : Ie) : Act := { what := "associates a TNLA with an interface", detail := toString association, ies := [node] }
/-- Two endpoints get redundancy from SCTP multi-homing: one or both have several IP addresses. -/
def multiHomed (b : Bool := true) : Act := { what := "is redundant by multi-homing", yes := b }
/-- The congestion control of SCTP makes the protocols above do this, or does not: `"reduce the signalling traffic at the source"`, `"prioritise certain messages"`. -/
def congestionMakes (effect : String) (b : Bool := true) : Act := { what := "congestion control makes higher layers", yes := b, detail := effect }

/-! ### The code of a message (38.413 9.4) -/

/-- The node that sends the next message puts in this list, an IE container list, elements of these kinds. -/
def constructsList (list : String) (kinds : List String) : Act := { what := "constructs a list", detail := list, ies := kinds.map (word "Kind") }
/-- The node handles an error of this kind in the last message as this clause of 38.413 says: `"10.3.6"`. The error is one that `detects` can give, or `"several kinds of elements in a list"`. -/
def handlesErrorBy (finding clause : String) : Act := { what := "handles an error by", detail := finding, ies := [word finding clause] }
/-- Who runs or makes the node provides a feature, with private messages or without. `kind`: `"special feature of an operator or a vendor"`, `"research of a vendor"`, or `"basic functionality"`, what a full specification needs for equipment of several vendors to work together. `standardised`: 3GPP specifies the feature. -/
def providesFeature (kind : String) (withPrivateMessages standardised : Bool) : Act := { what := "provides a feature", detail := kind, numbers := [withPrivateMessages.toNat, standardised.toNat] }

end Act

/-! ## Facts

The facts of `means` and `understands` are in `ElementMeanings.lean`. What can be said with `isSo`: the kind of the node, the fact, and what its numbers are. -/
def facts : List (String × String × String) := [
  -- source NG-RAN node
  ("NG-RAN node", "direct data forwarding is applied", ""),
  ("NG-RAN node", "it proposes forwarding of downlink data", "a QoS flow, given as `flow`"),
  ("NG-RAN node", "it proposes forwarding of uplink data", "a QoS flow, given as `flow`"),
  ("NG-RAN node", "it proposes forwarding of downlink data for DRBs", "DRB IDs, of the PDU session given"),
  ("NG-RAN node", "only the uplink or the downlink of the QoS flow is mapped to the DRB", "a QoS flow, given as `flow`"),
  ("NG-RAN node", "it requests a DAPS handover for DRBs", "DRB IDs, of the PDU session given"),
  ("NG-RAN node", "it has stopped assigning PDCP-SNs to downlink SDUs", ""),
  ("NG-RAN node", "the transmitter and receiver status is frozen", ""),
  ("NG-RAN node", "PDCP-SN and HFN status preservation applies to DRBs", "DRB IDs"),
  ("NG-RAN node", "it has accepted the uplink forwarding requested for DRBs", "DRB IDs"),
  ("NG-RAN node", "DRBs are served by the source and the target simultaneously", "DRB IDs"),
  ("NG-RAN node", "DAPS handover applies to DRBs", "DRB IDs"),
  ("NG-RAN node", "the handover preparation has a time-based trigger condition", ""),
  ("NG-RAN node", "the expected HANDOVER CANCEL ACKNOWLEDGE is missing", ""),
  -- target NG-RAN node
  ("NG-RAN node", "the ACL functionality is deployed and a direct forwarding path is available", ""),
  ("NG-RAN node", "a direct forwarding path is available", ""),
  ("NG-RAN node", "the appropriate address space applies", ""),
  ("NG-RAN node", "it uses redundant transmission", "the PDU session given"),
  ("NG-RAN node", "the MBS session resources are applicable", ""),
  ("NG-RAN node", "it accepts data forwarding", "a QoS flow, given as `flow`; for the downlink, unless it is said as the next one"),
  ("NG-RAN node", "it accepts uplink data forwarding", "a QoS flow, given as `flow`"),
  ("NG-RAN node", "it accepts data forwarding for DRBs", "DRB IDs, of the PDU session given"),
  ("NG-RAN node", "it requests forwarding of uplink data for DRBs", "DRB IDs, of the PDU session given"),
  ("NG-RAN node", "it accepts downlink data forwarding for E-RABs", "E-RAB IDs, of the PDU session given"),
  ("NG-RAN node", "it allocates resources for data forwarding of the MBS session", "the MBS Session ID"),
  ("NG-RAN node", "the target cell is a CAG cell", ""),
  ("NG-RAN node", "the serving PLMN can be determined without the Mobility Restriction List", ""),
  ("NG-RAN node", "the target cell supports the serving PLMN", ""),
  ("NG-RAN node", "the Allowed PNI-NPN List allows access to the target cell", ""),
  ("NG-RAN node", "the serving PLMN and NID allow access to the target cell", ""),
  ("NG-RAN node", "the UE is identified in the target cell and the handover is completed", ""),
  ("NG-RAN node", "it uses Full Configuration for the handover", ""),
  ("NG-RAN node", "it continues the PDU session management procedure of the AMF", ""),
  ("NG-RAN node", "it continues with the handover procedure", ""),
  -- NG-RAN node, path switch
  ("NG-RAN node", "it has accepted QoS flows", "QoS Flow Identifiers, of the PDU session given"),
  ("NG-RAN node", "it failed to set up PDU sessions", "PDU Session IDs"),
  -- AMF, SMF
  ("AMF", "the UE is an IAB-MT", ""),
  ("NG-RAN node", "the UE is an IAB-MT", ""),
  ("AMF", "the S-NSSAI is dedicated to the backhaul of a WAB-MT", "the PDU session given"),
  ("NG-RAN node", "the S-NSSAI is dedicated to the backhaul of a WAB-MT", "the PDU session given"),
  ("SMF", "the UE has joined MBS sessions", "MBS Session IDs"),
  -- paging, interface management, configuration transfer (8.5, 8.7, 8.8); the ones of "any node" are of the node that sends the message
  ("any node", "a detected error of an incoming message cannot be reported by an appropriate failure message", ""), ("any node", "the error is in a message with UE-associated signalling", ""),
  ("any node", "the AMF UE NGAP ID or the RAN UE NGAP ID received is not correct", ""), ("any node", "only the 5G-S-TMSI is used to identify the UE", ""), ("any node", "the UE is an NB-IoT UE using Control Plane CIoT 5GS Optimisation", ""),
  ("any node", "it has lost transaction reference information in a failure", ""), ("any node", "the resources and identifiers on NG are released", ""), ("any node", "the time to wait has elapsed", ""),
  ("any node", "neither the acknowledgement nor the failure of the update came", ""), ("any node", "the first TNL association has become operational", ""),
  ("NG-RAN node", "the release of radio resources is completed", ""), ("NG-RAN node", "A-IoT radio resources are allocated", ""),
  ("AMF", "it identifies none of the PLMNs and SNPNs indicated", ""), ("AMF", "it supports none of the RATs indicated", ""), ("AMF", "it supports IAB", ""), ("AMF", "it supports mobile IAB", ""), ("AMF", "a backup AMF name is available for a GUAMI served", ""),
  ("AMF", "the AMF is overloaded", ""), ("AMF", "the overload situation has ended", ""),
  ("NG-RAN node", "an overload action is ongoing", ""), ("NG-RAN node", "an overload control is ongoing", ""), ("NG-RAN node", "no overload action is ongoing for one of the GUAMI values received", ""),
  ("NG-RAN node", "the ACL functionality is deployed", ""), ("NG-RAN node", "it had requested the SON information", ""), ("NG-RAN node", "it uses one IPsec tunnel for all NG and Xn traffic", ""),
  -- warnings, NRPPa, trace, location, radio capability (8.9 to 8.14)
  ("NG-RAN node", "the warning message is already being broadcast", ""), ("NG-RAN node", "the broadcast of the warning message has ended without a request", ""), ("NG-RAN node", "there is an area to report where an ongoing broadcast was stopped", ""),
  ("NG-RAN node", "ongoing PWS operation has failed for one or more cells", ""), ("NG-RAN node", "PWS information for some or all cells may be reloaded", ""), ("NG-RAN node", "the Emergency Area ID is available", ""),
  ("AMF", "the Routing ID is unknown for the UE", ""), ("AMF", "the Routing ID is unknown or unreachable", ""),
  ("NG-RAN node", "it is not able to start or stop the trace session due to an ongoing handover", ""), ("NG-RAN node", "a trace procedure or an ongoing trace has failed due to a handover or to multiple trace activations", ""),
  ("NG-RAN node", "a location reporting request or an ongoing aerial UE flight information reporting has failed", ""), ("NG-RAN node", "an ongoing aerial UE flight information reporting has failed", ""),
  ("NG-RAN node", "the location of the UE has changed", ""), ("NG-RAN node", "the PSCell of the UE has changed", ""), ("NG-RAN node", "Dual Connectivity is activated", ""), ("NG-RAN node", "UE Radio Capability information is available in the node", ""),
  -- said at the moment when Dual Connectivity, which was not active, becomes active for the UE: an event, where the one before is a state
  ("NG-RAN node", "Dual Connectivity has just been activated", ""),
  -- MBS sessions (8.17, 8.18)
  ("NG-RAN node", "it operates an NTN", ""), ("NG-RAN node", "it lacks MBS session resources for the established broadcast session", ""), ("NG-RAN node", "the MBS session resources are active", ""),
  ("any node", "the multicast session is location dependent", ""), ("NG-RAN node", "unicast shared NG-U transport is used", ""), ("AMF", "the NG-U resource of the MBS session is removed", ""),
  -- the presence of the IEs of elements (9.3.1), said by the node that sends the message
  ("any node", "the RNC identity is larger than 4095", ""), ("NG-RAN node", "the handover is an inter-system handover to 5G", ""), ("NG-RAN node", "the handover is in an NTN", ""), ("NG-RAN node", "the MBS Service Area is available in the source NG-RAN node", ""),
  ("any node", "the QoE measurement is configured for the first time", ""), ("any node", "the message is for an NG-based handover", ""), ("any node", "the QoE measurement is signalling-based", ""),
  ("NG-RAN node", "SCG resources are configured for the UE", ""), ("NG-RAN node", "the RAN feedback is reactive", "a QoS flow, given as `flow`"),
  ("any node", "the sidelink QoS flows are GBR QoS flows", ""), ("any node", "the sidelink QoS flows are for groupcast", ""),
  -- the settings of values (9.3.1)
  ("NG-RAN node", "the number of broadcasts is not known or not available", ""), ("NG-RAN node", "the counter of broadcasts has overflowed", ""), ("NG-RAN node", "it cannot fulfil even the alternative QoS parameters set with the lowest priority", "a QoS flow, given as `flow`"),
  ("NG-RAN node", "the UE falls back from a re-establishment to an RRC connection establishment", ""), ("NG-RAN node", "the UE resumes with a cause that maps to no other value", ""),
  -- A-IoT (8.20)
  ("any node", "no follow-on command remains to be transmitted for the A-IoT session", "")]

/-! ## Errors

The findings of `detects` and `treatsAs`: what is wrong in a message received (38.413 10), with the class of the error. An IE stands for an IE group too. -/
def findings : List (String × String) := [
  ("message that cannot be decoded", "Transfer Syntax Error"), ("value outside the range of the ASN.1 definition", "Transfer Syntax Error"), ("list size outside the constraint of the ASN.1 definition", "Transfer Syntax Error"),
  ("mandatory element missing in an ASN.1 SEQUENCE", "Transfer Syntax Error"), ("wrong order of elements in an ASN.1 SEQUENCE", "Transfer Syntax Error"),
  -- not comprehended; "Procedure Code not comprehended" is also the finding for a procedure that is not supported
  ("Procedure Code not comprehended", "Abstract Syntax Error"), ("Type of Message not decodable", "Abstract Syntax Error"),
  ("unknown IE ID", "Abstract Syntax Error"), ("logical range violated", "Abstract Syntax Error"), ("IE for a functionality that is not supported", "Abstract Syntax Error"),
  -- missing, according to the version of the specification that the receiver uses
  ("mandatory IE missing", "Abstract Syntax Error"), ("conditional IE missing though its condition is met", "Abstract Syntax Error"),
  -- falsely constructed
  ("IE in wrong order", "Abstract Syntax Error"), ("too many occurrences of an IE", "Abstract Syntax Error"), ("conditional IE present though its condition is not met", "Abstract Syntax Error"),
  ("content not valid", "Logical Error"), ("procedure not compatible with the state of the receiver", "Logical Error")]
/-- The reactions of `reacts`. A message that a node sends is not among them: it is written as a message. -/
def reactions : List String := ["executes functional requests of the message", "terminates the procedure", "continues with the procedure", "considers the procedure as unsuccessfully terminated", "initiates local error handling",
  "uses the content of the IEs in error", "reads the remaining message", "ignores the procedure", "follows another clause for the logical error", "judges the order with an IE that its version does not specify",
  -- each of the two nodes says it for itself, after the message with the erroneous AP ID or after the ERROR INDICATION
  "locally releases the connections with the erroneous AP IDs"]

/-! ## Purposes

What an IE can be used for, with `uses` and `usesNot`. For each purpose, the names of the IEs that 38.413 8.2 to 8.19 give it.
An IE that a message gives under another name than the one it replaces is written under the name that it has in this message: `"New GUAMI"`, `"Management Based MDT PLMN Modification List"`.
Two IEs have one purpose in a PDU SESSION RESOURCE SETUP REQUEST and another in a PDU SESSION RESOURCE MODIFY REQUEST: the Network Instance ("selecting the transport network resource", then "TS 23.501") and the Redundant Common Network Instance
("selecting the transport network resource for the redundant transmission", then "redundant transmission"). "TS ..." stands for "as specified in TS ...". -/
def purposes : List (String × List String) := [
  -- NG-RAN node, PDU sessions
  ("selecting the transport network resource", ["Network Instance", "Common Network Instance"]),
  ("selecting the transport network resource for the redundant transmission", ["Redundant Common Network Instance"]),
  ("uplink termination point of the user plane data", ["UL NG-U UP TNL Information", "Additional NG-U UP TNL Information", "Additional Redundant NG-U UP TNL Information"]),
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
  ("Non-GBR QoS flows", ["UE Aggregate Maximum Bit Rate"]),
  ("security of the UE", ["Security Key"]),
  ("AS key re-keying", ["Security Key"]),
  ("security with the received keys", ["UE Security Capabilities"]),
  ("next suspend, resume or handover", ["Security Context"]),
  ("subsequent Xn handovers", ["AMF UE NGAP ID 2"]),
  ("NR V2X sidelink communication in network scheduled mode", ["NR UE Sidelink Aggregate Maximum Bit Rate"]),
  ("LTE V2X sidelink communication in network scheduled mode", ["LTE UE Sidelink Aggregate Maximum Bit Rate"]),
  ("NR A2X sidelink communication in network scheduled mode", ["NR A2X UE PC5 Aggregate Maximum Bit Rate"]),
  ("LTE A2X sidelink communication in network scheduled mode", ["LTE A2X UE PC5 Aggregate Maximum Bit Rate"]),
  ("5G ProSe sidelink communication in network scheduled mode", ["5G ProSe Authorized", "5G ProSe UE PC5 Aggregate Maximum Bit Rate"]),
  ("mobile IAB-MT", ["Mobile IAB Authorized"]),
  ("configuring UE information", ["Network Controlled Repeater Authorized"]),
  ("Ranging and Sidelink Positioning service", ["Ranging and Sidelink Positioning Service Information"]),
  ("UE supports User Plane CIoT 5GS Optimisation", ["UE User Plane CIoT Support Indicator"]),
  ("decision of EPS fallback for voice", ["Redirection for Voice EPS Fallback"]),
  ("mobility actions for emergency service fallback", ["Emergency Service Target CN"]),
  ("forwarding to the UE", ["DL CP Security Information"]),
  -- NG-RAN node, RRC_INACTIVE and paging; the first two are also those of the whole Core Network Assistance Information
  ("RRC_INACTIVE state decision and RNA configuration", ["Core Network Assistance Information for RRC INACTIVE"]),
  ("RAN paging", ["Core Network Assistance Information for RRC INACTIVE", "UE Specific DRX", "Extended UE Identity Index Value", "UE Radio Capability for Paging", "Paging Policy Differentiation", "DL Signalling"]),
  ("configuration of the RAN paging", ["E-UTRA Paging eDRX Information", "NR Paging eDRX Information"]),
  ("UE configured with MICO mode", ["MICO Mode Indication"]),
  ("UE RRC state transition decision", ["Expected UE Behaviour"]),
  ("registration area of the UE is the full PLMN", ["MICO All PLMN"]),
  ("registration area of the UE", ["TAI List for RRC Inactive"]),
  ("paging subgrouping", ["PEIPS Assistance Information"]),
  ("start point of the PTW", ["Hashed UE Identity Index Value"]),
  ("LP-WUS paging subgrouping", ["LP-WUSPS Assistance Information"]),
  ("disabling LP-WUS", ["LP-WUS Disable Indication"]),
  -- NG-RAN node, trace, MDT and QoE
  ("trace", ["Interfaces to Trace", "Trace Depth", "Trace Collection Entity IP Address"]),
  ("requested MDT session", ["MDT Location Information"]),
  ("propagation of the MDT Configuration", ["Signalling Based MDT PLMN List"]),
  ("MDT Configuration", ["Bluetooth Measurement Configuration", "WLAN Measurement Configuration", "Sensor Measurement Configuration"]),
  ("MDT area scope in PNI-NPN areas", ["PNI-NPN Area Scope of MDT", "PNI-NPN Based MDT"]),
  ("MDT area scope", ["Network Slice Area Scope of MDT"]),
  ("selection of the UE for management based MDT", ["Management Based MDT PLMN List", "Management Based MDT PLMN Modification List"]),
  ("QoE management", ["QMC Configuration Information", "Source SN to Target SN QMC Information"]),
  ("reporting of application layer measurement when overloaded", ["Assistance Information for QoE Measurement"]),
  ("deactivation of QMC configurations", ["QMC Deactivation"]),
  ("no further NAS PDUs", ["End Indication"]),
  ("partially allowed network slices", ["Partially Allowed NSSAI"]),
  ("characteristics of the UE", ["Masked IMEISV"]),
  ("no UE served by the mobile IAB node", ["Mobile IAB Authorized"]),
  -- NG-RAN node, mobility (8.4)
  ("ACL functionality for direct data forwarding", ["Source Transport Layer Address", "Source Node Transport Layer Address"]),
  ("towards the UE, as specified in TS 33.501", ["NASC"]),
  ("handover for an IAB node", ["IAB Authorized"]),
  ("handover for a mobile IAB-node", ["Mobile IAB Authorized"]),
  ("mobile IAB-MT without PDU sessions", ["No PDU Session Indication"]),
  ("routing of the HANDOVER REQUEST", ["Target RAN Node ID"]),
  ("services for which the UE is authorized", ["NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "5G ProSe Authorized"]),
  ("future handover preparations", ["UE History Information from UE"]),
  ("whether a direct forwarding path is available", ["Source Node ID"]),
  ("path switch to an indirect path", ["Candidate Relay UE Information List"]),
  ("MBS area session from which the UE is handed over", ["MBS Area Session ID"]),
  ("setup of the MBS session resources", ["MBS Service Area"]),
  ("internal forwarding", ["SgNB UE X2AP ID"]),
  ("identifying an existing UE", ["UE Context Reference at Source"]),
  ("allocation of resources for the incoming handover", ["Time Based Handover Information"]),
  ("DAPS handover for the DRB", ["DAPS Request Information"]),
  ("forwarding of downlink data accepted for the DRB", ["DL Forwarding UP TNL Information"]),
  ("forwarding of downlink data accepted for the E-RABs", ["Data Forwarding Response E-RAB List"]),
  ("forwarding of uplink data accepted for the QoS flows", ["UL Forwarding UP TNL Information"]),
  ("forwarding of uplink data requested for the DRB", ["UL Forwarding UP TNL Information"]),
  ("QoS flows that failed to be handed over", ["QoS Flow Failed to Setup List"]),
  ("forwarding of the associated QoS flows", ["Additional DL Forwarding UP TNL Information"]),
  ("data forwarding of the MRB", ["DL Forwarding UP TNL Information"]),
  ("when to stop data forwarding", ["MRB Progress Information"]),
  ("first downlink packet without a PDCP-SN", ["DL COUNT Value"]),
  ("COUNT of the first downlink SDU forwarded", ["FIRST DL COUNT Value"]),
  ("Status Report to the UE", ["Receive Status of UL PDCP SDUs"]),
  ("identification of the logical connection", ["AMF UE NGAP ID", "RAN UE NGAP ID"]),
  -- AMF
  ("rerouted message", ["AMF Set ID"]),
  ("related to an IAB node", ["IAB Node Indication"]),
  ("related to a mobile IAB-node", ["Mobile IAB Node Indication"]),
  ("extended NAS timer settings", ["CE-mode-B Support Indicator"]),
  ("EDT session initiated by the UE", ["EDT Session"]),
  ("cell and PLMN of the first NAS message", ["NPN Access Information"]),
  ("UE context may be released", ["GW Context Release Indication"]),
  ("subsequent paging", ["Information on Recommended Cells and RAN Nodes for Paging", "Paging Assistance Data for CE Capable UE"]),
  ("actions for the RRC state", ["RRC State"]),
  ("authentication of the request", ["UL CP Security Information"]),
  ("immediate transition to RRC IDLE with Suspend", ["Suspend Request Indication"]),
  ("UE previously served by an E-UTRA cell", ["RedCap Indication", "eRedCap Indication"]),
  ("target cell and serving PLMN of the UE", ["NPN Access Information"]),
  ("MT communication handling", ["NR Paging Long eDRX Information for RRC INACTIVE"]),
  -- SMF
  ("whether ECN marking or congestion information reporting is active", ["ECN Marking or Congestion Information Reporting Status"]),
  ("new DL transport layer address", ["DL NG-U UP TNL Information", "Additional NG-U UP TNL Information"]),
  ("new DL transport layer address for the redundant transmission", ["Additional Redundant NG-U UP TNL Information"]),
  ("DL transport layer address of the associated QoS flows", ["DL QoS Flow per TNL Information", "Additional DL QoS Flow per TNL Information"]),
  ("DL transport layer address of the associated QoS flows for the redundant transmission", ["Redundant DL QoS Flow per TNL Information", "Additional Redundant DL QoS Flow per TNL Information"]),
  ("security status of the PDU session", ["Security Result"]),
  ("currently fulfilled QoS parameters set", ["Current QoS Parameters Set Index"]),
  ("downlink termination point of the associated QoS flows", ["Additional DL NG-U UP TNL Information", "Additional DL QoS Flow per TNL Information"]),
  ("downlink termination point of the associated QoS flows for the redundant transmission", ["Additional Redundant DL QoS Flow per TNL Information"]),
  ("forwarding tunnel of the associated QoS flows", ["Additional DL Forwarding UP TNL Information"]),
  ("termination points of the uplink forwarding tunnels", ["Additional UL Forwarding UP TNL Information"]),
  ("DL TNL information reused", ["DL NG-U TNL Information Reused"]),
  ("DL transport layer address for the redundant transmission", ["Redundant DL NG-U TNL Information Reused"]),
  ("release due to a GTP-U Error Indication", ["User Plane Error Indicator"]),
  ("PDU session considered as suspended", ["Suspend Indicator"]),
  -- any node, for another specification
  ("TS 23.216", ["SRVCC Operation Possible"]),
  ("TS 23.247", ["MBS Support Indicator", "MBS Session Setup Request List", "MBS Active Session Information Source to Target List", "MBS Service Area", "TAI MBS Support List"]),
  ("TS 23.501", ["Network Instance", "TSC Traffic Characteristics", "PDU Set QoS Parameters", "PDU Session Expected UE Activity Behaviour", "Index to RAT/Frequency Selection Priority", "Extended Connected Time", "Enhanced Coverage Restriction",
    "UE Differentiation Information", "CE-mode-B Restricted", "UE Radio Capability ID", "Target NSSAI Information", "Partially Allowed NSSAI", "User Location Information", "LTE-M Indication", "NPN Access Information", "RedCap Indication", "eRedCap Indication",
    "Global RAN Node ID of Secondary NG-RAN Node", "PDU Set based Handling Indicator", "Time Synchronisation Assistance Information", "S-NSSAI", "Allowed NSSAI", "NB-IoT UE Priority", "UE Radio Capability", "UE Radio Capability for Paging", "CN Assisted RAN Parameters Tuning", "Alternative QoS Parameters Set List", "NR Paging eDRX Information", "Paging Priority", "Relative AMF Capacity", "TAI NSAG Support List", "UE Radio Capability – E-UTRA Format"]),
  ("TS 23.256", ["A2X PC5 QoS Parameters"]),
  ("TS 23.287", ["PC5 QoS Parameters"]),
  ("TS 23.304", ["5G ProSe PC5 QoS Parameters"]),
  ("TS 23.502", ["PDU Session Resource List", "User Location Information", "S-NSSAI", "UE Radio Capability ID", "AMF Set ID", "Allowed NSSAI", "Partially Allowed NSSAI", "Source to Target AMF Information Reroute", "Secondary RAT Usage Information", "CN Packet Delay Budget Downlink", "CN Packet Delay Budget Uplink", "Burst Arrival Time Downlink", "Direct Forwarding Path Availability", "RRC Resume Cause", "PDU Session Resource Failed to Setup List", "QoS Flow Accepted List", "TNL Association Usage", "TNL Address Weight Factor", "RAT Information"]),
  ("TS 23.527", ["User Plane Failure Indication Report"]),
  ("TS 29.585", ["Downlink TL Container"]),
  ("TS 38.300", ["Inventory Assistance Information", "E-RAB ID", "UE Radio Capability", "Paging Cause Indication for Voice Service", "Aerial UE Subscription Information", "MBS Session Setup Request List", "MBS Active Session Information Source to Target List", "MBS Service Area", "Assistance Data for Recommended Cells", "Paging Attempt Information", "Next Paging Area Scope", "SON Information Report", "Inter-system SON Information Report", "Inter-system SON Information Reply", "Inter-system SON Information Request"]),
  ("TS 33.501", ["Security Context", "New Security Context Indicator", "UE Security Capabilities", "Security Indication", "User Plane Security Information", "NAS Security Parameters from NG-RAN"]),
  ("TS 38.304", ["Further Extended UE Identity Index Value", "NR Paging eDRX Information", "Paging DRX", "UE Paging List"]),
  ("TS 38.401", ["IAB Authorized"]),
  -- paging, interface management, configuration transfer, warnings, location, radio capability, MBS sessions (8.5, 8.7 to 8.18)
  ("TS 38.304 and TS 36.304", ["Paging DRX"]),
  ("transfer to the UE", ["Paging Origin", "Paging Cause"]),
  ("TS 36.304", ["NB-IoT Paging eDRX Information", "E-UTRA Paging eDRX Information", "NB-IoT Paging DRX"]),
  ("WUS group of the UE", ["WUS Assistance Information"]),
  ("paging occasion of the UE", ["NB-IoT Paging Time Window", "E-UTRA Paging Time Window", "NR Paging Time Window"]),
  ("multicast group paging, as specified in TS 23.247", ["MBS Service Area"]),
  ("AMF selection for the IAB-MT", ["IAB Supported"]),
  ("AMF selection for the mobile IAB-MT", ["Mobile IAB Supported"]),
  ("AMF reselection, as specified in TS 23.501", ["Backup AMF Name", "Extended Backup AMF Name"]),
  ("further AMF selection, as specified in TS 23.501", ["GUAMI Type"]),
  ("the AMF supports the SNPN", ["Item"]),
  ("the AMF supports UE onboarding for the SNPN", ["Item"]),
  ("further network slice selection and AMF selection", ["PLMN Support List"]),
  ("identification of the AMF", ["AMF Name"]),
  ("further AMF management and AMF selection, as specified in TS 23.501", ["Served GUAMI List"]),
  ("establishment of the TNL associations with the AMF", ["AMF TNL Association to Add List"]),
  ("identification of the signalling traffic to be rejected", ["Overload Action"]),
  ("reduction of the signalling traffic by this percentage", ["AMF Traffic Load Reduction Indication", "Slice Traffic Load Reduction Indication"]),
  ("identification of the traffic to which the rejections apply", ["GUAMI List"]),
  ("identification of the traffic to cease rejecting", ["GUAMI List"]),
  ("PLMN of the Xn TNL configuration information to be sent", ["Requested TNL Information"]),
  ("broadcast together with the warning message", ["Warning Area Coordinates"]),
  -- 9.3.1.35, 9.3.1.41: what the NG-RAN node gives the UE of a warning, as it received it
  ("warning broadcast to the UE", ["Message Identifier", "Data Coding Scheme"]),
  ("tracking of the presence of the UE in the area of interest, as specified in TS 23.502", ["Area of Interest List"]),
  ("report of the flight information of the Aerial UE, as specified in TS 23.502", ["Aerial UE Flight Information Reporting Control List"]),
  ("value of the IMS Voice Support Indicator", ["UE Radio Capability"]),
  ("cells and frequencies within the MBS service area, as specified in TS 23.247", ["MBS Session FSA ID List"]),
  ("whether MBS session resource sharing is possible, as specified in TS 38.300", ["Associated Session ID"]),
  ("configuration of the MBS session resources", ["Supported UE Type List"]),
  ("update of the related NG-U resources", ["MBS Session TNL Information 5GC"]),
  ("specific paging schemes", ["UE Radio Capability for Paging"]),
  ("TS 36.300", ["Paging Assistance Data for CE Capable UE"]),
  ("determining the cells where paging is performed", ["NPN Paging Assistance Information"]),
  ("human readable name of the AMF", ["Extended AMF Name", "AMF Name"]),
  ("what the IE is for", ["Warning Security Information"]), ("ACL functionality configuration", ["Xn Extended Transport Layer Addresses", "IP-Sec Transport Layer Address"]),
  ("initiation of the Xn TNL establishment", ["Xn TNL Configuration Info"]),
  ("RIM functionality, as specified in TS 38.300", ["RIM Information Transfer"]),
  ("paging", ["NB-IoT Default Paging DRX"]),
  ("the NG-RAN node supports the S-NSSAIs for the tracking area and the SNPN", ["Item"]),
  ("location of the UEs that the NG-RAN node serves, as specified in TS 23.501", ["Additional ULI"]),
  ("the NG-RAN node supports the WAB-gNB functionality", ["Additional ULI"]),
  ("registration area management of the UE", ["Supported TA List"]),
  ("association of the TNLA with the NG-C interface instance", ["Global RAN Node ID"]),
  ("identification of the target gNB, as specified in TS 38.300", ["NR CGI"]),
  ("anonymization of MDT data, as specified in TS 32.422", ["Privacy Indicator"]),
  ("the UE is a 2Rx XR UE", ["XR Device with 2Rx"]),
  ("identification of the target NG-RAN node", ["Global RAN Node ID"]),
  ("human readable name of the NG-RAN node", ["RAN Node Name", "Extended RAN Node Name"]),
  ("verification of the identity of the gNB, as specified in TS 33.545", ["Global RAN Node ID"]),
  ("optimisation of the NG-C signalling towards the NG-RAN node", ["Configured TAC Indication"]),
  ("the NG-RAN node only supports A-IoT radio", ["A-IoT Support"]),
  ("the NG-RAN node supports both A-IoT radio and NR Uu radio", ["A-IoT Support"]),
  ("TS 23.369", ["Reader Report List"]),
  ("downlink termination point for the shared NG-U transport", ["Shared NG-U Unicast TNL Information"]),
  ("identification of the UE", ["5G-S-TMSI"])]

/-! ## What a node can support

The names for `nodeSupports`, by the kind of the node. For an IE received, the name is the one of this IE; for one that only the response has, it is this one. -/
def supportable : List (String × List String) := [
  ("NG-RAN node", ["Network Instance", "Common Network Instance", "Redundant Common Network Instance", "Redundant UL NG-U UP TNL Information", "Security Indication", "Redundant PDU Session Information", "Downlink TL Container",
    "PDU Session Expected UE Activity Behaviour", "User Plane Failure Indication", "TSC Traffic Characteristics", "RAN Feedback Type", "Redundant QoS Flow Indicator", "QoS Monitoring Request",
    "QoS Monitoring Reporting Frequency", "Monitoring Request on Available Bitrate", "PDU Set QoS Parameters", "ECN Marking or Congestion Information Reporting Request", "MMSID", "Indication of Bitrate Adaptation",
    "UE Slice Maximum Bit Rate List", "Index to RAT/Frequency Selection Priority", "Extended Old AMF", "SRVCC Operation Possible", "Extended Connected Time", "Enhanced Coverage Restriction",
    "UE Differentiation Information", "CE-mode-B Restricted", "UE Radio Capability ID", "Partially Allowed NSSAI", "Masked IMEISV", "Mobile IAB Authorized", "DL PDU Set Information Marking Support Indication",
    "UL NG-U UP TNL Information", "Global RAN Node ID of Secondary NG-RAN Node", "User Location Information", "Additional Redundant UL NG-U UP TNL Information", "AMF Set ID", "IMS voice",
    "NAS Node Selection Function",
    -- 38.413 8.3. "Trace Activation" also covers the MDT Activation in it. "UE Radio Capability": to ask the UE for its capability when the message does not have it
    "Trace Activation", "MDT Location Information", "Bluetooth Measurement Configuration", "WLAN Measurement Configuration", "Sensor Measurement Configuration", "MN Only MDT Collection", "PNI-NPN Area Scope of MDT", "Network Slice Area Scope of MDT",
    "NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "NR UE Sidelink Aggregate Maximum Bit Rate", "LTE UE Sidelink Aggregate Maximum Bit Rate", "NR A2X UE PC5 Aggregate Maximum Bit Rate",
    "LTE A2X UE PC5 Aggregate Maximum Bit Rate", "PC5 QoS Parameters", "A2X PC5 QoS Parameters", "5G ProSe Authorized", "5G ProSe UE PC5 Aggregate Maximum Bit Rate", "5G ProSe PC5 QoS Parameters", "Ranging and Sidelink Positioning Service Information",
    "Management Based MDT PLMN List", "Management Based MDT PLMN Modification List", "IAB Authorized", "Network Controlled Repeater Authorized", "QMC Configuration Information", "QMC Deactivation", "Core Network Assistance Information for RRC INACTIVE",
    "UE Specific DRX", "MICO Mode Indication", "Expected UE Behaviour", "E-UTRA Paging eDRX Information", "Extended UE Identity Index Value", "UE Radio Capability for Paging", "MICO All PLMN", "NR Paging eDRX Information", "Paging Cause Indication for Voice Service",
    "PEIPS Assistance Information", "Hashed UE Identity Index Value", "CN MT Communication Handling", "LP-WUSPS Assistance Information", "Further Extended UE Identity Index Value", "LP-WUS Disable Indication", "RRC Inactive Transition Report Request",
    "Emergency Fallback Indicator", "Redirection for Voice EPS Fallback", "UE User Plane CIoT Support Indicator", "Time Synchronisation Assistance Information", "Aerial UE Subscription Information", "AMF UE NGAP ID 2", "UE Radio Capability", "NB-IoT UE Priority",
    "Paging Policy Differentiation", "DL Signalling",
    -- 38.413 8.4
    "Additional Redundant NG-U UP TNL Information", "MBS Session Setup Request List", "Source Transport Layer Address", "Source Node Transport Layer Address", "Alternative QoS Parameters Set List", "CN Packet Delay Budget Downlink", "CN Packet Delay Budget Uplink",
    "Burst Arrival Time Downlink", "UE History Information from UE", "Source Node ID", "Candidate Relay UE Information List", "Source SN to Target SN QMC Information", "MBS Active Session Information Source to Target List", "No PDU Session Indication", "Target RAN Node ID",
    "UE History Information", "Direct Forwarding Path Availability", "IAB-MT without PDU session", "Cell CAG Information", "NGAP IE Support Information Request List", "Source AMF GUAMI", "PDU Set based Handling Indicator", "ECN Marking or Congestion Information Reporting Status",
    "notification of parameters not accepted",
    -- 38.413 8.5, 8.7 to 8.18
    "Paging Cause", "NB-IoT Paging eDRX Information", "WUS Assistance Information", "UE Paging List", "IAB Supported", "Mobile IAB Supported", "Backup AMF Name", "Extended Backup AMF Name", "Onboarding Support", "AMF TNL Association to Add List", "TNL Association Usage", "TNL Address Weight Factor", "GUAMI List", "Requested TNL Information", "Aerial UE Flight Information Reporting Control List", "Associated Session ID", "Supported UE Type List", "Timer Approach for GUAMI Removal", "Additional Cancelled Location Reporting Reference ID List", "MBS Service Area"]),
  ("AMF", ["No PDU Session Indication", "IAB-MT without PDU session", "Notify Source NG-RAN Node", "RRC Resume Cause", "GW Context Release Indication", "Information on Recommended Cells and RAN Nodes for Paging", "Paging Assistance Data for CE Capable UE", "User Location Information", "Suspend Request Indication", "AMF Set ID", "Partially Allowed NSSAI", "CE-mode-B Support Indicator", "LTE-M Indication", "EDT Session", "NPN Access Information", "RedCap Indication", "eRedCap Indication",
    -- 38.413 8.5, 8.7 to 8.18
    "TAI NSAG Support List", "Additional ULI", "NR CGI", "UE Radio Capability for Paging", "UE Radio Capability – E-UTRA Format", "XR Device with 2Rx", "A-IoT Support"]),
  ("SMF", ["ECN Marking or Congestion Information Reporting Status", "Global RAN Node ID of Secondary NG-RAN Node", "PDU Set based Handling Indicator", "MBS Support Indicator", "User Plane Failure Indication Report",
    "User Plane Error Indicator", "Additional NG-U UP TNL Information", "Additional Redundant NG-U UP TNL Information", "Additional DL QoS Flow per TNL Information", "Redundant DL QoS Flow per TNL Information",
    "Additional Redundant DL QoS Flow per TNL Information", "Suspend Indicator", "DL NG-U TNL Information Reused", "Redundant DL NG-U TNL Information Reused", "MBS Session Setup Request List"]),
  ("MB-SMF", ["TAI MBS Support List"])]

/-! ## Actions

What a node does because of a message, or of another act, with `does`: the kind of the node, the action, and the names of the IEs to give as `ie`; no name: no IE. -/
def actions : List (String × String × List String) := [
  -- INITIAL CONTEXT SETUP REQUEST. The names with NR or EUTRA are written without: "MDT Activation"
  ("NG-RAN node", "attempts to execute the requested PDU session configuration", ["PDU Session Resource Setup Request List", "PDU Session Resource Setup List"]),
  ("NG-RAN node", "behaves as defined in the PDU Session Resource Setup procedure", ["PDU Session Resource Setup Request List", "PDU Session Resource Setup List"]),
  ("NG-RAN node", "stores an initial value for the Next Hop Chaining Count", []),
  ("NG-RAN node", "initiates the requested trace function", ["Trace Activation"]),
  -- TRACE START
  ("NG-RAN node", "initiates the requested trace session", []),
  ("NG-RAN node", "initiates the requested trace session and MDT session", ["MDT Activation"]),
  ("NG-RAN node", "initiates the requested MDT session", ["MDT Activation"]),
  ("NG-RAN node", "considers the MDT configuration as only applicable for the MN", ["MN Only MDT Collection"]),
  ("NG-RAN node", "considers the area scope in PNI-NPN areas as defined only by this IE", ["PNI-NPN Area Scope of MDT"]),
  ("NG-RAN node", "considers the area scope as defined only by this IE and the Area Scope of MDT IE", ["Network Slice Area Scope of MDT"]),
  ("NG-RAN node", "takes the EIA0 or NIA0 algorithm into use", ["UE Security Capabilities"]),
  ("NG-RAN node", "checks and updates it with all the radio capabilities for paging of the UE", ["UE Radio Capability for Paging"]),
  ("NG-RAN node", "uses it, once updated, for RAN paging", ["UE Radio Capability for Paging"]),
  ("NG-RAN node", "performs the requested location reporting", ["Location Reporting Request Type"]),
  ("SMF", "removes the Additional Transport Layer Information", []),
  ("AMF", "considers the NAS PDU of the request as not delivered", []),
  -- UE CONTEXT MODIFICATION REQUEST, too
  ("NG-RAN node", "takes mobility actions for the emergency service fallback", ["Emergency Fallback Indicator"]),
  ("NG-RAN node", "initiates actions so that the UE no longer accesses what is not authorized", ["NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "5G ProSe Authorized", "Ranging and Sidelink Positioning Authorized"]),
  ("NG-RAN node", "is prepared to receive the response with the new AMF UE NGAP ID", ["New AMF UE NGAP ID"]),
  -- release, suspension, resumption
  ("NG-RAN node", "stores the PSCell information in the UE context", []),
  ("NG-RAN node", "releases all related signalling and user data transport resources", []),
  ("NG-RAN node", "releases the RRC connection", []),
  ("NG-RAN node", "stops the timer TNGRELOCOverall", []),
  ("NG-RAN node", "continues to serve the UE", []),
  ("NG-RAN node", "suspends the UE context, the connection and the PDU session contexts", ["Suspend Response Indication"]),
  ("NG-RAN node", "sends the UE to RRC_IDLE", ["Suspend Response Indication"]),
  ("NG-RAN node", "removes any existing unused stored NH and NCC", ["Security Context"]),
  ("NG-RAN node", "releases the resources of what failed to resume", []),
  ("NG-RAN node", "assumes that the 5GC has released what failed to resume", []),
  ("AMF", "acts as defined in TS 23.502", []),
  -- relocation, paging
  ("NG-RAN node", "requests the UE Radio Capability information from the UE", []),
  ("NG-RAN node", "terminates the delivery of the NAS messages received from the AMF", []),
  ("NG-RAN node", "fails the RRC re-establishment", []),
  ("NG-RAN node", "locally releases the allocated NG resources", []),
  ("AMF", "locally releases the allocated NG resources", []),
  ("NG-RAN node", "performs RAN Paging for the UE", []),
  -- handover: the source NG-RAN node
  ("NG-RAN node", "starts the timer TNGRELOCprep", []),
  ("NG-RAN node", "stops the timer TNGRELOCprep", []),
  ("NG-RAN node", "starts the timer TNGRELOCOverall", []),
  ("NG-RAN node", "initiates data forwarding for the QoS flows", ["QoS Flow to be Forwarded List", "Data Forwarding Response DRB List"]),
  ("NG-RAN node", "initiates data forwarding of the PDU session split in different tunnels", ["Additional DL Forwarding UP TNL Information"]),
  ("NG-RAN node", "initiates data forwarding of the PDU session split in different tunnels, with the information received", ["Additional UL Forwarding UP TNL Information"]),
  ("NG-RAN node", "considers it as a logical error and acts as described in clause 10.4", ["PDU Session Resource Handover List"]),
  ("NG-RAN node", "considers the Handover Cancellation procedure as successfully terminated", []),
  ("NG-RAN node", "ignores the message", []),
  -- the target NG-RAN node
  ("NG-RAN node", "collects the mandatory information of the UE history for as long as the UE stays in one of its cells", ["UE History Information"]),
  ("NG-RAN node", "collects the optional information of the UE history for as long as the UE stays in one of its cells", ["UE History Information"]),
  ("NG-RAN node", "stores the information collected for future handover preparations", ["UE History Information"]),
  ("NG-RAN node", "assigns the information for direct data forwarding from the appropriate address space", ["Direct Forwarding Path Availability"]),
  ("NG-RAN node", "ignores the PDU Session Resource Setup List and takes no action to set up PDU sessions", ["No PDU Session Indication"]),
  ("NG-RAN node", "acts as defined in TS 38.401", ["S-NSSAI"]),
  -- path switch
  ("NG-RAN node", "releases the QoS flows of the PDU sessions listed", ["PDU Session Resource Released List"]),
  ("NG-RAN node", "regards the PDU sessions listed as released", ["PDU Session Resource Released List"]),
  ("NG-RAN node", "ignores the PDU Session Resource Switched List", ["PDU Session Resource Switched List"]),
  ("NG-RAN node", "continues to use the old values received from the source NG-RAN node", ["PDU Session Resource Switched List"]),
  ("AMF", "deactivates the MT communication handling", []),
  ("AMF", "considers that the UE has no PDU session", ["PDU Session Resource List", "PDU Session Resource to be Switched in Downlink List"]),
  ("AMF", "ignores the PDU Session Resource List", ["PDU Session Resource List"]),
  ("AMF", "behaves as specified in TS 23.501 for a UE without PDU session", ["PDU Session Resource List", "PDU Session Resource to be Switched in Downlink List"]),
  ("AMF", "ignores the PDU Session Resource Admitted List", ["PDU Session Resource Admitted List"])]

/-- The same for the messages of 38.413 8.5 and 8.7 to 8.20. The A-IoT CN node is the AIOTF, or the AMF. -/
def interfaceActions : List (String × String × List String) := [
  ("NG-RAN node", "pages the UE in cells of the tracking areas listed", ["TAI List for Paging"]),
  ("NG-RAN node", "generates one page for each cell of the tracking areas listed", ["TAI List for Paging"]),
  ("NG-RAN node", "performs multicast group paging of the MBS session", []),
  ("NG-RAN node", "performs multicast group paging in all paging occasions within at least one default paging cycle", []),
  ("NG-RAN node", "clears the AMF overload state information", []),
  ("NG-RAN node", "considers that the GUAMIs indicated will be unavailable", ["Unavailable GUAMI List"]),
  ("NG-RAN node", "performs AMF reselection as defined in TS 23.501", ["Unavailable GUAMI List"]),
  ("NG-RAN node", "acts as specified in TS 23.501 for the presence or the absence of the Timer Approach for GUAMI Removal IE", ["Unavailable GUAMI List"]),
  ("NG-RAN node", "assumes that the AMF is overloaded", []),
  ("NG-RAN node", "replaces the ongoing overload action with the new one", []),
  ("NG-RAN node", "replaces the applicable ongoing actions according to TS 38.300", ["GUAMI List"]),
  ("NG-RAN node", "replaces the contents of the previous overload information", []),
  ("NG-RAN node", "assumes that the overload situation at the AMF has ended", []),
  ("NG-RAN node", "resumes normal operation for the applicable traffic towards the AMF", []),
  ("NG-RAN node", "proceeds according to TS 38.300", ["GUAMI List"]),
  ("NG-RAN node", "ignores the GUAMI values for which no overload action is ongoing", ["GUAMI List"]),
  ("NG-RAN node", "initiates removal of the TNL association towards the AMF", []),
  ("NG-RAN node", "ignores the message", ["Reporting System"]),
  ("NG-RAN node", "routes the traffic to the peer NG-RAN node through its IPsec tunnel", ["Xn TNL Configuration Info"]),
  ("NG-RAN node", "prioritises its resources to process the warning message", []),
  ("NG-RAN node", "stops the trace session for the trace reference", ["NG-RAN Trace ID"]),
  ("NG-RAN node", "performs the requested location reporting control action", ["Location Reporting Request Type"]),
  ("NG-RAN node", "proceeds with the location reporting", ["Area of Interest List"]),
  ("NG-RAN node", "stops reporting UE presence for all the Location Reporting Reference IDs received", ["Additional Cancelled Location Reporting Reference ID List"]),
  ("NG-RAN node", "releases the UE TNLA binding for the UE", []),
  ("NG-RAN node", "keeps the NG-U for the UE", []),
  ("NG-RAN node", "keeps the UE context information", []),
  ("NG-RAN node", "behaves according to TS 23.502", []),
  ("NG-RAN node", "checks whether the UE radio capabilities are compatible with the network configuration for IMS voice", []),
  ("NG-RAN node", "updates the MBS service area as needed", ["MBS Service Area"]),
  ("NG-RAN node", "updates the intended service area information as specified in TS 38.300", ["MBS Service Area"]),
  ("NG-RAN node", "updates the MBS session resources and area as requested", ["MBS Session Modification Request Transfer"]),
  ("NG-RAN node", "stops broadcasting", []),
  ("NG-RAN node", "releases all MBS session resources of the broadcast session", []),
  ("NG-RAN node", "activates the MBS session resources requested before", []),
  ("NG-RAN node", "deactivates the MBS session resources requested before", []),
  ("NG-RAN node", "sets up or modifies the MBS QoS profile", ["MBS QoS Flows To Be Setup or Modified List"]),
  ("NG-RAN node", "releases the MBS QoS flows indicated", ["MBS QoS Flow To Release List"]),
  ("NG-RAN node", "starts the RAN TSS reporting for the TSCTSF that the Routing ID indicates", ["RAN TSS Request Type"]),
  ("NG-RAN node", "stops the RAN TSS reporting for the TSCTSF that the Routing ID indicates", ["RAN TSS Request Type"]),
  ("NG-RAN node", "considers the procedure as failed", []),
  ("NG-RAN node", "considers that commands will be transmitted to the A-IoT devices", ["Follow on Command Indication"]),
  ("NG-RAN node", "terminates all activities of the A-IoT session", []),
  ("NG-RAN node", "releases the context and the resources of the A-IoT session", []),
  ("NG-RAN node, AMF, AIOTF", "releases the resources on NG and Uu of the UE associations indicated", []),
  ("NG-RAN node, AMF, AIOTF", "removes the UE contexts indicated, with their NGAP IDs", []),
  ("NG-RAN node, AMF, AIOTF", "releases the resources on NG of the UE associations indicated", []),
  ("NG-RAN node, AMF, AIOTF", "removes the NGAP IDs of the UE associations indicated", []),
  ("NG-RAN node, AMF, AIOTF", "releases all allocated NG resources", []),
  ("NG-RAN node, AMF, AIOTF", "aborts any other ongoing procedure related to the UE associations indicated", []),
  ("NG-RAN node, AMF, AIOTF", "releases all the related A-IoT radio resources", []),
  ("NG-RAN node, AMF, AIOTF", "identifies the UE associations to be reset by the identifiers given", ["UE-associated Logical NG-connection List"]),
  ("NG-RAN node, AMF, AIOTF", "ignores the items without an identifier", ["UE-associated Logical NG-connection List"]),
  ("AMF", "ignores the message", ["Routing ID"]),
  ("AMF", "takes appropriate action based on the failure reason", ["Cause"]),
  ("AMF", "takes appropriate action according to TS 23.501", ["Aerial UE Flight Information Ongoing Reporting Failed"]),
  ("AMF", "acts as defined in TS 23.527", []),
  ("AMF", "acts as defined in TS 23.041", []),
  ("AMF", "considers that the broadcast is unsuccessful in all the cells of the NG-RAN node", []),
  ("AMF", "considers that the NG-RAN node had no ongoing broadcast to stop for the message", []),
  ("AMF", "realises that the NG-RAN node lacks adequate MBS session resources", []),
  ("AMF", "initiates the release of the MBS session resources", []),
  ("A-IoT CN node", "considers that the inventory of the A-IoT session is completed in the NG-RAN node", ["Inventory Complete Indication"]),
  ("MB-SMF", "considers that IP multicast is used for the shared NG-U transport", []),
  ("MB-SMF", "releases the shared NG-U transport as specified in TS 23.247", ["Shared NG-U Unicast TNL Information"]),
  ("NG-RAN node", "takes the reception time of the message into account to determine when to page the UE", ["NB-IoT Paging eDRX Information", "E-UTRA Paging eDRX Information"]),
  ("AMF", "buffers the Secondary RAT Data Usage Report Transfer for each PDU session", ["Handover Flag"]),
  ("NG-RAN node", "removes all resources associated with the interface", []),
  ("AMF", "removes all resources associated with the NG-RAN node", []),
  ("NG-RAN node", "transfers back the requested information by the Uplink RAN Configuration Transfer procedure", ["SON Information Request"]),
  ("NG-RAN node", "responds with a LOCATION REPORT", []),
  ("NG-RAN node", "provides new NG-U transport layer information to replace the failed one", ["MBS NG-U Failure Indication"]),
  ("NG-RAN node", "switches the data delivery to another 5GC", ["MBS NG-U Failure Indication"]),
  ("NG-RAN node", "provides new NG-U transport layer information via the Distribution Setup procedure", ["MBS User Plane Failure Indication"]),
  ("NG-RAN node", "releases the failed NG-U transport via the Distribution Release procedure", ["MBS User Plane Failure Indication"])]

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
/-- What this node is: `"NG-RAN node"` (a gNB, or any access node that is no ng-eNB), `"ng-eNB"` (which is an NG-RAN node too), `"AMF"`, `"SMF"`, `"MB-SMF"`, or `"AIOTF"`, for an A-IoT function with which an NG-RAN node communicates directly. -/
def nodeIs (number : Nat) (node kind : String) : Event := say number number node 0 { what := "is", detail := kind }
/-- This node supports what 38.413 asks "if supported" about the IE with this name, or does not. `"IMS voice"` and `"NAS Node Selection Function"` are such names too. -/
def nodeSupports (number : Nat) (node ie : String) (b : Bool := true) : Event := say number number node 0 { what := "supports", detail := ie, yes := b }
/-- This AMF belongs to the AMF set with this AMF Set ID. -/
def nodeInAmfSet (number : Nat) (node : String) (set : Nat) : Event := say number number node 0 { what := "is in the AMF set", numbers := [set] }
/-- This access network node is one of non-3GPP access (29.413), of this kind: `"N3IWF"`, for untrusted access, `"TNGF"`, for trusted access, `"TWIF"`, for trusted WLAN access, or `"W-AGF"`, for wireline access. For 38.413 it is an `"NG-RAN node"`: say this with `nodeIs`. -/
def nodeAccess (number : Nat) (node kind : String) : Event := nodeSupports number node ("non-3GPP access of a " ++ kind)
/-- The same message as it is on the wire: the octets of the NGAP PDU, in the encoding of 38.413 9.5, a packet of protocol `ngap`. The `sends` with the IEs of this message, if there is one, comes right after. -/
def onTheWire (number time : Nat) (source target : String) (octets : List UInt8) : Event := .packet ⟨number, time, "ngap", source, target, octets, none⟩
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
/-- The acts `does` of a course whose action is not listed for the IE given, or for none. An action that also has an IE in the list may be written without it, for the message that calls for it alone. -/
def misspeltActions (known : List (String × String × List String)) (es : List Event) : List (Nat × String) := es.filterMap fun
  | .inside n _ _ "does" o => match (getNat o).bind fun (_, o) => Act.ofOctets "does" o with
    | some a => if known.any fun (_, x, l) => x == a.detail && a.ies.all (l.contains ·.name) then none else some (n, a.detail)
    | none => some (n, "")
  | _ => none

/-! What is written is read back as it was written. -/

example : let m : Message := { name := "PDU SESSION RESOURCE NOTIFY", ies := [num "AMF UE NGAP ID" 1099511627775, raw "NAS-PDU" [0, 255], word "Cause" "x", list "L" [[num "PDU Session ID" 5, tnlFlows "T" 0 [1, 2]], []]], criticality := [("Message Type", .notify)] }
    Message.ofOctets m.octets = some m := by decide +kernel
example : let a := Act.uses (group "Security Indication" [word "Integrity Protection Indication" "required"]) "TS 23.501" (some 300) (some 0); Act.ofOctets a.what a.octets = some a := by decide +kernel
example : let a := Act.preempts 1 2 [(70000, 15)]; Act.ofOctets a.what a.octets = some a := by decide +kernel

end FiveG.Ngap
