import Std.Data.TreeMap
import FiveG.Ngap.Events

/-! What the nodes and the UEs are, after a course of events: the watches need it to find the situation in which a node acts.
No rule demands that a node agrees with this file: rules state the text by themselves, on what is found here. -/
namespace FiveG.Ngap

/-! ## Reading messages -/

def Ie.number? (i : Ie) : Option Nat := match i.value with | .number n => some n | _ => none
def Ie.word? (i : Ie) : Option String := match i.value with | .word w => some w | _ => none
def Ie.octets? (i : Ie) : Option (List UInt8) := match i.value with | .octets o => some o | _ => none

/-- The IE with this name among others. -/
def get (l : List Ie) (name : String) : Option Ie := l.find? (·.name == name)
def has (l : List Ie) (name : String) : Bool := l.any (·.name == name)
def numberIn (l : List Ie) (name : String) : Option Nat := (get l name).bind (·.number?)
def wordIn (l : List Ie) (name : String) : Option String := (get l name).bind (·.word?)
def octetsIn (l : List Ie) (name : String) : Option (List UInt8) := (get l name).bind (·.octets?)
def partsIn (l : List Ie) (name : String) : List Ie := match get l name with | some i => i.parts | none => []
/-- The items of a list, each as the IEs in it. -/
def itemsIn (l : List Ie) (name : String) : List (List Ie) := (partsIn l name).map (·.parts)

/-- The QoS Flow Identifiers of a list of QoS flows. -/
def flowsIn (l : List Ie) (name : String) : List Nat := (itemsIn l name).filterMap (numberIn · "QoS Flow Identifier")
/-- The item of a list for one QoS flow. -/
def flowItem (l : List Ie) (name : String) (flow : Nat) : Option (List Ie) := (itemsIn l name).find? (numberIn · "QoS Flow Identifier" == some flow)

/-- The IEs at the end of a path. In a list of PDU sessions or of QoS flows, only the item of this session or flow is entered; in another list, every item. `"Item"` at the end is the item itself. -/
def follow (session flow : Option Nat) : List String → List Ie → List Ie
  | [], _ => []
  | [x], l => l.filter fun i => i.name == x && (x != "Item" || mine i)
  | x :: path, l => (l.filter (·.name == x)).flatMap fun i =>
    if path != ["Item"] && has i.parts "Item" then (i.parts.filter mine).flatMap fun k => follow session flow path k.parts else follow session flow path i.parts
where mine (i : Ie) : Bool := match numberIn i.parts "PDU Session ID", numberIn i.parts "QoS Flow Identifier" with
  | some s, _ => session == some s
  | _, some f => flow == some f
  | none, none => true

/-- The names of one procedure of 38.413 8.2: its request, the list of PDU sessions in it and their transfer; its response, with the sessions for which it succeeded and those for which it failed.
From: 38.413 9.2.1 -/
structure SessionProcedure where
  request : String
  list : String
  transfer : String
  response : String
  okList : String
  okTransfer : String
  failedList : String
  failedTransfer : String
deriving DecidableEq

def setup : SessionProcedure := ⟨"PDU SESSION RESOURCE SETUP REQUEST", "PDU Session Resource Setup Request List", "PDU Session Resource Setup Request Transfer", "PDU SESSION RESOURCE SETUP RESPONSE",
  "PDU Session Resource Setup Response List", "PDU Session Resource Setup Response Transfer", "PDU Session Resource Failed to Setup List", "PDU Session Resource Setup Unsuccessful Transfer"⟩
def release : SessionProcedure := ⟨"PDU SESSION RESOURCE RELEASE COMMAND", "PDU Session Resource to Release List", "PDU Session Resource Release Command Transfer", "PDU SESSION RESOURCE RELEASE RESPONSE",
  "PDU Session Resource Released List", "PDU Session Resource Release Response Transfer", "", ""⟩
def modify : SessionProcedure := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", "PDU Session Resource Modify Request List", "PDU Session Resource Modify Request Transfer", "PDU SESSION RESOURCE MODIFY RESPONSE",
  "PDU Session Resource Modify Response List", "PDU Session Resource Modify Response Transfer", "PDU Session Resource Failed to Modify List", "PDU Session Resource Modify Unsuccessful Transfer"⟩
def indication : SessionProcedure := ⟨"PDU SESSION RESOURCE MODIFY INDICATION", "PDU Session Resource Modify Indication List", "PDU Session Resource Modify Indication Transfer", "PDU SESSION RESOURCE MODIFY CONFIRM",
  "PDU Session Resource Modify Confirm List", "PDU Session Resource Modify Confirm Transfer", "PDU Session Resource Failed to Modify List", "PDU Session Resource Modify Indication Unsuccessful Transfer"⟩
/-- The notification: it has no response. -/
def notify : SessionProcedure := ⟨"PDU SESSION RESOURCE NOTIFY", "PDU Session Resource Notify List", "PDU Session Resource Notify Transfer", "", "", "", "PDU Session Resource Released List", "PDU Session Resource Notify Released Transfer"⟩
/-- Initial Context Setup, for the PDU sessions in it: the lists are those of the setup of PDU sessions. -/
def contextSetup : SessionProcedure := { setup with request := "INITIAL CONTEXT SETUP REQUEST", response := "INITIAL CONTEXT SETUP RESPONSE" }
/-- The same when it is unsuccessful: every PDU session failed. -/
def contextSetupFailed : SessionProcedure := { contextSetup with response := "INITIAL CONTEXT SETUP FAILURE", okList := "", okTransfer := "" }
/-- Handover Resource Allocation. Its "Handover Request Transfer" contains a PDU Session Resource Setup Request Transfer. -/
def handover : SessionProcedure := ⟨"HANDOVER REQUEST", "PDU Session Resource Setup List", "Handover Request Transfer", "HANDOVER REQUEST ACKNOWLEDGE",
  "PDU Session Resource Admitted List", "Handover Request Acknowledge Transfer", "PDU Session Resource Failed to Setup List", "Handover Resource Allocation Unsuccessful Transfer"⟩
/-- Handover Preparation. -/
def preparation : SessionProcedure := ⟨"HANDOVER REQUIRED", "PDU Session Resource List", "Handover Required Transfer", "HANDOVER COMMAND",
  "PDU Session Resource Handover List", "Handover Command Transfer", "PDU Session Resource to Release List", "Handover Preparation Unsuccessful Transfer"⟩
def pathSwitch : SessionProcedure := ⟨"PATH SWITCH REQUEST", "PDU Session Resource to be Switched in Downlink List", "Path Switch Request Transfer", "PATH SWITCH REQUEST ACKNOWLEDGE",
  "PDU Session Resource Switched List", "Path Switch Request Acknowledge Transfer", "PDU Session Resource Released List", "Path Switch Request Unsuccessful Transfer"⟩
def handoverRequired : String := preparation.request
def handoverCommand : String := preparation.response
def preparationFailure : String := "HANDOVER PREPARATION FAILURE"
def handoverRequest : String := handover.request
def handoverAcknowledge : String := handover.response
def handoverFailure : String := "HANDOVER FAILURE"
def handoverNotify : String := "HANDOVER NOTIFY"
def pathSwitchRequest : String := pathSwitch.request
def pathSwitchAcknowledge : String := pathSwitch.response
def pathSwitchFailure : String := "PATH SWITCH REQUEST FAILURE"
def handoverCancel : String := "HANDOVER CANCEL"
def cancelAcknowledge : String := "HANDOVER CANCEL ACKNOWLEDGE"
def uplinkStatus : String := "UPLINK RAN STATUS TRANSFER"
def downlinkStatus : String := "DOWNLINK RAN STATUS TRANSFER"
def handoverSuccess : String := "HANDOVER SUCCESS"
def uplinkEarlyStatus : String := "UPLINK RAN EARLY STATUS TRANSFER"
def downlinkEarlyStatus : String := "DOWNLINK RAN EARLY STATUS TRANSFER"
def initialUe : String := "INITIAL UE MESSAGE"
def downlinkNas : String := "DOWNLINK NAS TRANSPORT"
def uplinkNas : String := "UPLINK NAS TRANSPORT"
def nonDelivery : String := "NAS NON DELIVERY INDICATION"
def rerouteNas : String := "REROUTE NAS REQUEST"
def releaseRequest : String := "UE CONTEXT RELEASE REQUEST"
def releaseCommand : String := "UE CONTEXT RELEASE COMMAND"
def releaseComplete : String := "UE CONTEXT RELEASE COMPLETE"
def modifyContext : String := "UE CONTEXT MODIFICATION REQUEST"
def contextModified : String := "UE CONTEXT MODIFICATION RESPONSE"
def contextNotModified : String := "UE CONTEXT MODIFICATION FAILURE"
def inactiveReport : String := "RRC INACTIVE TRANSITION REPORT"
def establishment : String := "CONNECTION ESTABLISHMENT INDICATION"
def amfRelocation : String := "AMF CP RELOCATION INDICATION"
def ranRelocation : String := "RAN CP RELOCATION INDICATION"
def retrieveInformation : String := "RETRIEVE UE INFORMATION"
def informationTransfer : String := "UE INFORMATION TRANSFER"
def suspendRequest : String := "UE CONTEXT SUSPEND REQUEST"
def suspendResponse : String := "UE CONTEXT SUSPEND RESPONSE"
def suspendFailure : String := "UE CONTEXT SUSPEND FAILURE"
def resumeRequest : String := "UE CONTEXT RESUME REQUEST"
def resumeResponse : String := "UE CONTEXT RESUME RESPONSE"
def resumeFailure : String := "UE CONTEXT RESUME FAILURE"
def mtRequest : String := "MT COMMUNICATION HANDLING REQUEST"
def mtResponse : String := "MT COMMUNICATION HANDLING RESPONSE"
def mtFailure : String := "MT COMMUNICATION HANDLING FAILURE"
def ranPaging : String := "RAN PAGING REQUEST"
def capabilityInfo : String := "UE RADIO CAPABILITY INFO INDICATION"
def capabilityCheck : String := "UE RADIO CAPABILITY CHECK REQUEST"
def traceStart : String := "TRACE START"
def setupNg : String := "NG SETUP REQUEST"
def ranUpdate : String := "RAN CONFIGURATION UPDATE"
def amfUpdate : String := "AMF CONFIGURATION UPDATE"
def resetNg : String := "NG RESET"
def resetAcknowledge : String := "NG RESET ACKNOWLEDGE"

/-- The procedures for the UE context that have a response: the request, the message that says that it succeeded, and the one that says that it did not. -/
def contextProcedures : List (String × String × Option String) := [(contextSetup.request, contextSetup.response, some contextSetupFailed.response), (releaseCommand, releaseComplete, none), (modifyContext, contextModified, some contextNotModified),
  (suspendRequest, suspendResponse, some suspendFailure), (resumeRequest, resumeResponse, some resumeFailure), (mtRequest, mtResponse, some mtFailure)]
/-- The same for the mobility of the UE. -/
def mobilityProcedures : List (String × String × Option String) := [(handoverRequired, handoverCommand, some preparationFailure), (handoverRequest, handoverAcknowledge, some handoverFailure),
  (pathSwitchRequest, pathSwitchAcknowledge, some pathSwitchFailure), (handoverCancel, cancelAcknowledge, none)]
/-- The same for the interface, for warning messages, for the radio capability of the UE, for MBS sessions, for the timing synchronisation status and for A-IoT. -/
def interfaceProcedures : List (String × String × Option String) := [(setupNg, "NG SETUP RESPONSE", some "NG SETUP FAILURE"), (ranUpdate, "RAN CONFIGURATION UPDATE ACKNOWLEDGE", some "RAN CONFIGURATION UPDATE FAILURE"),
  (amfUpdate, "AMF CONFIGURATION UPDATE ACKNOWLEDGE", some "AMF CONFIGURATION UPDATE FAILURE"), (resetNg, resetAcknowledge, none), ("NG REMOVAL REQUEST", "NG REMOVAL RESPONSE", some "NG REMOVAL FAILURE"),
  ("WRITE-REPLACE WARNING REQUEST", "WRITE-REPLACE WARNING RESPONSE", none), ("PWS CANCEL REQUEST", "PWS CANCEL RESPONSE", none), (capabilityCheck, "UE RADIO CAPABILITY CHECK RESPONSE", none),
  ("UE RADIO CAPABILITY ID MAPPING REQUEST", "UE RADIO CAPABILITY ID MAPPING RESPONSE", none), ("BROADCAST SESSION SETUP REQUEST", "BROADCAST SESSION SETUP RESPONSE", some "BROADCAST SESSION SETUP FAILURE"),
  ("BROADCAST SESSION MODIFICATION REQUEST", "BROADCAST SESSION MODIFICATION RESPONSE", some "BROADCAST SESSION MODIFICATION FAILURE"), ("BROADCAST SESSION RELEASE REQUEST", "BROADCAST SESSION RELEASE RESPONSE", none),
  ("BROADCAST SESSION TRANSPORT REQUEST", "BROADCAST SESSION TRANSPORT RESPONSE", some "BROADCAST SESSION TRANSPORT FAILURE"), ("DISTRIBUTION SETUP REQUEST", "DISTRIBUTION SETUP RESPONSE", some "DISTRIBUTION SETUP FAILURE"),
  ("DISTRIBUTION RELEASE REQUEST", "DISTRIBUTION RELEASE RESPONSE", none), ("MULTICAST SESSION ACTIVATION REQUEST", "MULTICAST SESSION ACTIVATION RESPONSE", some "MULTICAST SESSION ACTIVATION FAILURE"),
  ("MULTICAST SESSION DEACTIVATION REQUEST", "MULTICAST SESSION DEACTIVATION RESPONSE", none), ("MULTICAST SESSION UPDATE REQUEST", "MULTICAST SESSION UPDATE RESPONSE", some "MULTICAST SESSION UPDATE FAILURE"),
  ("TIMING SYNCHRONISATION STATUS REQUEST", "TIMING SYNCHRONISATION STATUS RESPONSE", some "TIMING SYNCHRONISATION STATUS FAILURE"), ("INVENTORY REQUEST", "INVENTORY RESPONSE", some "INVENTORY FAILURE"),
  ("COMMAND REQUEST", "COMMAND RESPONSE", some "COMMAND FAILURE"), ("AIOT SESSION RELEASE COMMAND", "AIOT SESSION RELEASE COMPLETE", none)]
/-- All the procedures that have a response. -/
def answeredProcedures : List (String × String × Option String) := contextProcedures ++ mobilityProcedures ++ interfaceProcedures

/-- The RAN UE NGAP ID and the AMF UE NGAP ID of a message, in the UE NGAP ID pair too. -/
def Message.identifiers (m : Message) : Option Nat × Option Nat := let l := m.ies ++ partsIn m.ies "UE NGAP ID pair"; (numberIn l "RAN UE NGAP ID", numberIn l "AMF UE NGAP ID")

/-- The PDU Session IDs of a list of PDU sessions, as they come. -/
def Message.sessionsIn (m : Message) (list : String) : List Nat := (itemsIn m.ies list).filterMap (numberIn · "PDU Session ID")
def Message.sessionItem? (m : Message) (list : String) (session : Nat) : Option (List Ie) := (itemsIn m.ies list).find? (numberIn · "PDU Session ID" == some session)
/-- The content of the transfer of a PDU session. -/
def Message.transferOf (m : Message) (list transfer : String) (session : Nat) : Option (List Ie) := ((m.sessionItem? list session).bind (get · transfer)).map (·.parts)
/-- What a request holds for a session. -/
def SessionProcedure.asked (p : SessionProcedure) (m : Message) (session : Nat) : List Ie := let l := (m.transferOf p.list p.transfer session).getD []; if p.request == handoverRequest then partsIn l setup.transfer else l
def SessionProcedure.answered (p : SessionProcedure) (m : Message) (session : Nat) : Option (List Ie) := m.transferOf p.okList p.okTransfer session
def SessionProcedure.refused (p : SessionProcedure) (m : Message) (session : Nat) : Option (List Ie) := m.transferOf p.failedList p.failedTransfer session

/-- The endpoint and the QoS flows of a QoS Flow per TNL Information. -/
def tnlOf (i : Ie) : Nat × List Nat := ((numberIn i.parts "UP Transport Layer Information").getD 0, flowsIn i.parts "Associated QoS Flow List")
/-- The NG-U transport bearers that a transfer gives, those for the redundant transmission left out. -/
def bearersIn (l : List Ie) : List (Nat × List Nat) :=
  ((get l "DL QoS Flow per TNL Information").map tnlOf).toList ++ (itemsIn l "Additional DL QoS Flow per TNL Information").filterMap fun i => (get i "QoS Flow per TNL Information").map tnlOf
/-- Those that a Handover Request Acknowledge Transfer gives. -/
def bearersAdmitted (l : List Ie) : List (Nat × List Nat) :=
  ((numberIn l "DL NG-U UP TNL Information").getD 0, flowsIn l "QoS Flow Setup Response List") :: (itemsIn l "Additional DL UP TNL Information for HO List").map fun i => ((numberIn i "Additional DL NG-U UP TNL Information").getD 0, flowsIn i "Additional QoS Flow Setup Response List")
/-- Those that a Path Switch Request Transfer gives: the QoS flows accepted are on the first one, but for those that it associates with another. -/
def bearersSwitched (l : List Ie) : List (Nat × List Nat) :=
  let more := (itemsIn l "Additional DL QoS Flow per TNL Information").filterMap fun i => (get i "QoS Flow per TNL Information").map tnlOf
  ((numberIn l "DL NG-U UP TNL Information").getD 0, (flowsIn l "QoS Flow Accepted List").filter fun f => !more.any (·.2.contains f)) :: more

/-! ## What is known -/

/-- A message sent, with the number of its event. `existing`: for a request about PDU sessions, those established just before. `connected`: the UE had a UE-associated logical NG-connection just before.
From: none, a view of a course of events -/
structure SentMessage where
  number : Nat
  source : String
  target : String
  message : Message
  existing : List Nat := []
  connected : Bool := false

/-- What is known of a node: its kind, what it supports or not, its AMF set, and the identifiers it has allocated to UEs.
From: none, a view of a course of events -/
structure NodeView where
  kind : String := ""
  supports : List (String × Bool) := []
  set : Option Nat := none
  ids : Std.TreeMap Nat Nat := ∅

/-- A change of the NG-U transport bearers of a session, by a message: before and after.
From: none, a view of a course of events -/
structure BearerChange where
  number : Nat
  message : String
  before : List (Nat × List Nat)
  after_ : List (Nat × List Nat)

/-- What is known of a PDU session: whether it is established, its QoS flows, its NG-U transport bearers with their flows, the Security Indication that holds, the last change of the bearers, the items of its QoS flows that a request gave with their QoS parameters (the last two of each QoS flow, the last one first), and the last act said of each kind, with its number.
From: none, a view of a course of events -/
structure SessionView where
  established : Bool := false
  flows : List Nat := []
  bearers : List (Nat × List Nat) := []
  security : Option Ie := none
  change : Option BearerChange := none
  given : List (Nat × List Ie) := []
  told : List (Nat × Act) := []

/-- What is known of a UE. `last`: the last message of each name. `kept`: what the NG-RAN node has stored of what later messages depend on. `ambrSent`: its UE Aggregate Maximum Bit Rate was sent. `nas`: the NAS messages from the UE that are not sent yet; `nasCount`: how many came. `told`: the last act of each kind; what is said of a NAS message that is not delivered goes once it is reported. `down`: the NAS messages that the core sent for it in a DOWNLINK NAS TRANSPORT or a PDU SESSION RESOURCE SETUP REQUEST.
`relocatedTo`: the node that sent a RAN CP RELOCATION INDICATION for it; `connection` is then with this node, and `oldConnection` is the one with the node before. `transition`: the last change of its RRC state, before and after, as long as it is not reported; one before the AMF asks for reports does not count. `reports`: how many RRC INACTIVE TRANSITION REPORTs came since the AMF last asked for them, or cancelled them; `inactiveThen`: the UE was in RRC_INACTIVE state at that time; `atOnce`: it asked with a PATH SWITCH REQUEST ACKNOWLEDGE, which also wants a report at once.
`prepared`: a second NG-RAN node that has a UE-associated logical NG-connection for the UE, or is being given one, with its RAN UE NGAP ID once it is known and the AMF UE NGAP ID: the target of a handover until its HANDOVER NOTIFY, or the node that asks for a path switch until it is acknowledged. `keptNext`: what the target of the handover has stored of the HANDOVER REQUEST, as `kept`.
From: none, a view of a course of events -/
structure UeView where
  connection : Option (Nat × Nat) := none
  last : List (String × SentMessage) := []
  sessions : Std.TreeMap Nat SessionView := ∅
  told : List (Nat × Act) := []
  kept : List Ie := []
  ambrSent : Bool := false
  nas : List (List UInt8) := []
  nasCount : Nat := 0
  down : List (List UInt8) := []
  relocatedTo : Option String := none
  oldConnection : Option (Nat × Nat) := none
  transition : Option (String × String) := none
  reports : Nat := 0
  inactiveThen : Bool := false
  atOnce : Bool := false
  prepared : Option (String × Option Nat × Nat) := none
  keptNext : List Ie := []

/-- All that is known.
From: none, a view of a course of events -/
structure World where
  nodes : List (String × NodeView) := []
  ues : Std.TreeMap Nat UeView := ∅

def World.node (w : World) (n : String) : NodeView := (w.nodes.lookup n).getD {}
def World.ue (w : World) (u : Nat) : UeView := (w.ues[u]?).getD {}
def World.setNode (w : World) (n : String) (f : NodeView → NodeView) : World :=
  if w.nodes.any (·.1 == n) then { w with nodes := w.nodes.map fun (k, v) => if k == n then (k, f v) else (k, v) } else { w with nodes := (n, f {}) :: w.nodes }
def NodeView.isRan (n : NodeView) : Bool := n.kind == "NG-RAN node" || n.kind == "ng-eNB"
def UeView.session (u : UeView) (s : Nat) : SessionView := (u.sessions[s]?).getD {}
def UeView.setSession (u : UeView) (s : Nat) (f : SessionView → SessionView) : UeView := { u with sessions := u.sessions.insert s (f (u.session s)) }
def UeView.sent (u : UeView) (name : String) : Option SentMessage := u.last.lookup name
def UeView.sentAt (u : UeView) (name : String) : Nat := ((u.sent name).map (·.number)).getD 0
/-- The messages that answer the request. -/
def SessionProcedure.answers (p : SessionProcedure) : List String := if p.request == contextSetup.request then [contextSetup.response, contextSetupFailed.response] else
  match mobilityProcedures.lookup p.request with | some (ok, failed) => ok :: failed.toList | none => [p.response]
/-- The request with this name, if none of these answers came after it. -/
def UeView.waiting (u : UeView) (request : String) (answers : List String) : Option SentMessage := (u.sent request).filter fun s => answers.all fun r => u.sentAt r < s.number || u.sentAt r == 0
/-- The request that waits for its response. -/
def UeView.pending (u : UeView) (p : SessionProcedure) : Option SentMessage := u.waiting p.request p.answers
/-- This node is the one of `prepared`. -/
def UeView.preparedAt (u : UeView) (n : String) : Bool := u.prepared.any (·.1 == n)
/-- What this node has stored for the UE of what later messages depend on. -/
def UeView.keptAt (u : UeView) (n : String) : List Ie := if u.preparedAt n && (u.sent handoverRequest).any (·.target == n) then u.keptNext else u.kept
/-- The connection that a message between these two nodes is about. -/
def UeView.connectionBetween (u : UeView) (a b : String) : Option (Nat × Nat) := if u.preparedAt a || u.preparedAt b then u.prepared.bind fun (_, r, i) => r.map (·, i) else match u.relocatedTo with | some n => if n == a || n == b then u.connection else u.oldConnection | none => u.connection

/-- The last act of this kind, about this session and flow. -/
def UeView.act (u : UeView) (what : String) (session flow : Option Nat := none) (detail : String := "") : Option (Nat × Act) :=
  (match session with | some s => (match u.sessions[s]? with | some v => v.told | none => []) | none => u.told).find? fun (_, a) => a.what == what && a.flow == flow && a.detail == detail
/-- The same, if it was said after this event. -/
def UeView.since (u : UeView) (start : Nat) (what : String) (session flow : Option Nat := none) (detail : String := "") : Option Act := ((u.act what session flow detail).filter (start < ·.1)).map (·.2)
def UeView.says (u : UeView) (start : Nat) (what : String) (session flow : Option Nat := none) (detail : String := "") : Option Bool := (u.since start what session flow detail).map (·.yes)

/-- The RRC state of the UE, if it was said. -/
def UeView.rrc (u : UeView) : Option String := (u.act "RRC state").bind fun (_, a) => wordIn a.ies "RRC State"

/-- All that was said of this kind about the QoS flows of a session after this event. -/
def UeView.flowActs (u : UeView) (start : Nat) (what : String) (session : Nat) : List (Nat × Act) := (u.session session).told.filterMap fun (n, a) => if a.what == what && start < n then a.flow.map (·, a) else none

/-! ## What an event changes -/

/-- An act replaces the last one of its kind. For `holds`, the name of the IE counts too; for a NAS message that is not delivered, the message itself; for the warnings broadcast, the area; for an NG-U transport bearer, its endpoint. -/
def aboutABearer : List String := ["bearer will carry", "sends uplink data", "considers the bearer removed"]
def remember (n : Nat) (a : Act) (l : List (Nat × Act)) : List (Nat × Act) :=
  (n, a) :: l.filter fun (_, b) => !(b.what == a.what && b.flow == a.flow && b.detail == a.detail && (a.what != "holds" || b.ies.map (·.name) == a.ies.map (·.name)) && (!["does not deliver NAS", "broadcasts warnings"].contains a.what || b.ies.head? == a.ies.head?) && (!aboutABearer.contains a.what || b.numbers.head? == a.numbers.head?))

/-- The bearers that `Act.hasBearers` writes. -/
def bearersOf : (fuel : Nat) → List Nat → List (Nat × List Nat)
  | f + 1, e :: n :: l => (e, l.take n) :: bearersOf f (l.drop n)
  | _, _ => []
def UeView.tell (u : UeView) (n : Nat) (a : Act) : UeView :=
  match a.what, a.session with
  | "has a connection", _ => { u with connection := some (a.numbers.getD 0 0, a.numbers.getD 1 0) }
  | "had sent", _ => { u with ambrSent := u.ambrSent || a.detail == "UE Aggregate Maximum Bit Rate" }
  | "has NG-U bearers", some s => let b := bearersOf a.numbers.length a.numbers; u.setSession s fun v => { v with established := true, bearers := b, flows := b.flatMap (·.2) }
  | "has a PDU session", some s => if a.yes then { u with sessions := u.sessions.insert s { established := true, flows := a.numbers.drop 1, bearers := [(a.numbers.headD 0, a.numbers.drop 1)] } } else { u with sessions := u.sessions.erase s }
  | "receives NAS from the UE", _ => { u with nas := u.nas ++ (octetsIn a.ies "NAS-PDU").toList, nasCount := u.nasCount + 1 }
  | "releases the PDU session", some s =>
    let c := (u.since (u.sentAt release.request) a.what (some s)).elim 0 (·.numbers.headD 0)
    u.setSession s fun v => { v with told := remember n { a with numbers := [c + 1] } v.told }
  | "holds", none => { u with told := remember n a u.told, kept := (if a.yes then a.ies else []) ++ u.kept.filter fun i => !a.ies.any (·.name == i.name) }
  | "holds", some s => u.setSession s fun v => { v with told := remember n a v.told, security := if a.ies.any (·.name == "Security Indication") then (if a.yes then a.ies.head? else none) else v.security }
  | "settled", _ => u
  | "RRC state", _ => let now := (wordIn a.ies "RRC State").getD ""; let old := u.rrc
    { u with told := remember n a u.told, transition := match old with | some o => if o == now then u.transition else some (o, now) | none => none }
  -- the configuration before a modification request is kept beside the one after it
  | "configuration", some s => let last := u.sentAt modify.request
    u.setSession s fun v => let (same, others) := v.told.partition fun (_, b) => b.what == a.what && b.flow == a.flow
      { v with told := (n, a) :: (same.find? fun (k, _) => k < last).toList ++ others }
  | _, none => { u with told := remember n a u.told }
  | _, some s => u.setSession s fun v => { v with told := remember n a v.told }

def without (b : List (Nat × List Nat)) (gone : List Nat) : List (Nat × List Nat) := b.map fun (e, l) => (e, l.filter fun f => !gone.contains f)
def notEmpty (b : List (Nat × List Nat)) : List (Nat × List Nat) := b.filter fun (_, l) => !l.isEmpty

/-- What a message changes for the PDU sessions of the UE. -/
def UeView.sessionsAfter (u : UeView) (n : Nat) (m : Message) : UeView :=
  let transfers (list transfer : String) := (itemsIn m.ies list).filterMap fun i => (numberIn i "PDU Session ID").map (·, partsIn i transfer)
  let changing (u : UeView) (l : List (Nat × List Ie)) (f : SessionView → List Ie → List (Nat × List Nat)) := l.foldl (fun (u : UeView) (s, t) => u.setSession s fun v => { v with change := some ⟨n, m.name, v.bearers, f v t⟩ }) u
  let giving (p : SessionProcedure) := (transfers p.list p.transfer).foldl (fun (u : UeView) (s, t) =>
    let new := (itemsIn t "QoS Flow Setup Request List" ++ itemsIn t "QoS Flow Add or Modify Request List").filterMap fun i => if has i "QoS Flow Level QoS Parameters" then (numberIn i "QoS Flow Identifier").map (·, i) else none
    if new.isEmpty then u else u.setSession s fun v =>
      let old := if p == setup && !v.established then [] else v.given
      { v with given := new ++ (new.filterMap fun (f, _) => (old.lookup f).map (f, ·)) ++ old.filter fun (f, _) => !new.any (·.1 == f) }) u
  if m.name == setup.request || m.name == contextSetup.request then giving setup
  else if m.name == setup.response || m.name == contextSetup.response then
    (transfers setup.okList setup.okTransfer).foldl (fun u (s, t) =>
      let asked := ((u.sent (if m.name == setup.response then setup.request else contextSetup.request)).map (setup.asked ·.message s)).getD []
      let b := bearersIn t
      u.setSession s fun v => { v with established := true, bearers := b, flows := b.flatMap (·.2), security := get asked "Security Indication" }) u
  else if m.name == release.response then (m.sessionsIn release.okList).foldl (fun u s => { u with sessions := u.sessions.erase s }) u
  else if m.name == modify.request then changing (giving modify) (transfers modify.list modify.transfer) fun v t => without v.bearers (flowsIn t "QoS Flow to Release List")
  else if m.name == modify.response then
    (transfers modify.okList modify.okTransfer).foldl (fun u (s, t) =>
      let asked := ((u.sent modify.request).map (modify.asked ·.message s)).getD []
      let gone := (flowsIn asked "QoS Flow to Release List").filter fun f => !(flowsIn t "QoS Flow Failed to Add or Modify List").contains f; let added := flowsIn t "QoS Flow Add or Modify Response List"
      let further := bearersIn t; let moved := further.flatMap (·.2)
      u.setSession s fun v =>
        let b := without v.bearers (gone ++ moved); let new := added.filter fun f => !moved.contains f && !b.any (·.2.contains f)
        let b := match b with | (e, l) :: r => (e, l ++ new) :: r | [] => []
        let b := match b, numberIn t "DL NG-U UP TNL Information" with | [(_, l)], some e => [(e, l)] | _, _ => b
        { v with bearers := notEmpty b ++ further, flows := (v.flows.filter fun f => !gone.contains f) ++ added.filter fun f => !v.flows.contains f, security := (get asked "Security Indication").orElse fun _ => v.security }) u
  else if m.name == notify.request then
    let u := (transfers notify.list notify.transfer).foldl (fun u (s, t) => let gone := flowsIn t "QoS Flow Released List"
      u.setSession s fun v => { v with change := some ⟨n, m.name, v.bearers, without v.bearers gone⟩, bearers := notEmpty (without v.bearers gone), flows := v.flows.filter fun f => !gone.contains f }) u
    (m.sessionsIn notify.failedList).foldl (fun u s => u.setSession s fun v => { v with established := false, flows := [], bearers := [] }) u
  else if m.name == indication.request then changing u (transfers indication.list indication.transfer) fun v t => let b := bearersIn t; b ++ (v.bearers.filter fun (e, _) => !b.any (·.1 == e)).map fun (e, _) => (e, [])
  else if m.name == indication.response then
    (transfers indication.okList indication.okTransfer).foldl (fun u (s, t) =>
      let asked := ((u.sent indication.request).map (indication.asked ·.message s)).getD []; let failed := flowsIn t "QoS Flow Failed to Modify List"
      u.setSession s fun v => { v with bearers := notEmpty (without (bearersIn asked) failed) ++ notEmpty (v.bearers.map fun (e, l) => (e, l.filter failed.contains)) }) u
  else if m.name == handoverNotify then
    match u.sent handoverAcknowledge, u.sent handoverRequest with
    | some r, some q => let l := r.message.sessionsIn handover.okList
      let u := (u.sessions.toList.filter fun (s, _) => !l.contains s).foldl (fun (u : UeView) (s, _) => { u with sessions := u.sessions.erase s }) u
      l.foldl (fun (u : UeView) s =>
        let asked := handover.asked q.message s; let b := bearersAdmitted ((handover.answered r.message s).getD [])
        let given := (itemsIn asked "QoS Flow Setup Request List").filterMap fun i => (numberIn i "QoS Flow Identifier").map (·, i)
        u.setSession s fun v => { v with established := true, bearers := b, flows := b.flatMap (·.2), security := get asked "Security Indication", given := given }) u
    | _, _ => u
  else if m.name == pathSwitchAcknowledge || m.name == pathSwitchFailure then
    let u := (m.sessionsIn pathSwitch.failedList ++ ((u.sent pathSwitchRequest).map (·.message.sessionsIn "PDU Session Resource Failed to Setup List")).getD []).foldl (fun (u : UeView) s => { u with sessions := u.sessions.erase s }) u
    (m.sessionsIn pathSwitch.okList).foldl (fun (u : UeView) s => match (u.sent pathSwitchRequest).map (pathSwitch.asked ·.message s) with
      | some asked => let b := bearersSwitched asked; u.setSession s fun v => { v with established := true, bearers := b, flows := b.flatMap (·.2) }
      | none => u) u
  else u

/-- What the NG-RAN node keeps of these messages, because later ones depend on it. -/
def keptFrom : List String := [downlinkNas, contextSetup.request, modifyContext, establishment, pathSwitchAcknowledge]
def keptIes : List String := ["Mobility Restriction List", "Enhanced Coverage Restriction", "RRC Inactive Transition Report Request", "NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "5G ProSe Authorized"]
/-- The connection after a message: see "What an event does to what exists already" in the vocabulary. -/
def UeView.connectionAfter (u : UeView) (source target : String) (m : Message) : Option (Nat × Nat) :=
  if m.name == ranRelocation then none
  else if u.preparedAt source || u.preparedAt target then
    if m.name == handoverNotify then (u.prepared.bind fun (_, r, a) => r.map (·, a)).orElse fun _ => u.connection
    else if m.name == pathSwitchAcknowledge then match numberIn m.ies "RAN UE NGAP ID", numberIn m.ies "AMF UE NGAP ID" with | some r, some a => some (r, a) | _, _ => u.connection
    else u.connection
  else if m.name == modifyContext && has m.ies "New AMF UE NGAP ID" then u.connection.map fun (r, a) => (r, (numberIn m.ies "New AMF UE NGAP ID").getD a)
  else if m.name == contextNotModified then match u.connection, u.sent modifyContext, numberIn m.ies "AMF UE NGAP ID" with
    | some (r, a), some q, some i => if numberIn q.message.ies "AMF UE NGAP ID" == some i then some (r, i) else some (r, a)
    | c, _, _ => c
  else u.connection.orElse fun _ => match numberIn m.ies "RAN UE NGAP ID", numberIn m.ies "AMF UE NGAP ID" with
    | some r, some a => if m.name == rerouteNas || u.relocatedTo.any (fun n => n != source && n != target) then none else some (r, a)
    | _, _ => none
/-- The second node that has a connection for the UE, after a message. -/
def UeView.preparedAfter (u : UeView) (source target : String) (m : Message) : Option (String × Option Nat × Nat) :=
  if m.name == handoverRequest then (numberIn m.ies "AMF UE NGAP ID").map (target, none, ·)
  else if m.name == pathSwitchRequest then (numberIn m.ies "Source AMF UE NGAP ID").map (source, numberIn m.ies "RAN UE NGAP ID", ·)
  else if m.name == handoverAcknowledge then u.prepared.map fun (n, r, a) => if n == source then (n, (numberIn m.ies "RAN UE NGAP ID").orElse fun _ => r, a) else (n, r, a)
  else if m.name == pathSwitchFailure then u.prepared.map fun (n, r, a) => if n == target then (n, r, (numberIn m.ies "AMF UE NGAP ID").getD a) else (n, r, a)
  else if [handoverFailure, handoverNotify, pathSwitchAcknowledge].contains m.name && (u.preparedAt source || u.preparedAt target) then none
  else u.prepared
/-- What a message changes for the UE. -/
def UeView.receive (u : UeView) (n : Nat) (source target : String) (m : Message) : UeView :=
  let existing := if m.name == setup.request || m.name == contextSetup.request || m.name == release.request || m.name == modify.request || m.name == indication.request then u.sessions.toList.filterMap fun (s, v) => if v.established then some s else none else []
  let kept := if keptFrom.contains m.name then m.ies.filter fun i => keptIes.contains i.name else []
  let next := if m.name == handoverRequest then m.ies.filter fun i => keptIes.contains i.name else u.keptNext
  let arrives := (m.name == handoverNotify && u.preparedAt source) || (m.name == pathSwitchAcknowledge && u.preparedAt target)
  let asks := has kept "RRC Inactive Transition Report Request" || (m.name == handoverNotify && arrives)
  let u := u.sessionsAfter n m
  { u with
    last := (m.name, ⟨n, source, target, m, existing, u.connection.isSome⟩) :: u.last.filter (·.1 != m.name)
    connection := u.connectionAfter source target m
    oldConnection := if m.name == ranRelocation || arrives then u.connection.orElse fun _ => u.oldConnection else u.oldConnection
    relocatedTo := if m.name == ranRelocation then some source else if arrives then u.prepared.map (·.1) else u.relocatedTo
    prepared := u.preparedAfter source target m
    keptNext := next
    transition := if m.name == inactiveReport || asks then none else u.transition
    reports := if m.name == inactiveReport then u.reports + 1 else if asks then 0 else u.reports
    inactiveThen := if asks then u.rrc == some "Inactive" else u.inactiveThen
    atOnce := if asks then m.name == pathSwitchAcknowledge else u.atOnce
    kept := if m.name == handoverNotify && arrives then next else kept ++ u.kept.filter fun i => !kept.any (·.name == i.name)
    down := if m.name == downlinkNas then (octetsIn m.ies "NAS-PDU").toList ++ u.down else
      if m.name == setup.request then (octetsIn m.ies "NAS-PDU").toList ++ (itemsIn m.ies setup.list).filterMap (octetsIn · "PDU Session NAS-PDU") ++ u.down else u.down
    told := if m.name == nonDelivery then u.told.filter fun (_, a) => !(a.what == "does not deliver NAS" && (octetsIn a.ies "NAS-PDU") == octetsIn m.ies "NAS-PDU") else u.told
    ambrSent := u.ambrSent || has m.ies "UE Aggregate Maximum Bit Rate"
    nas := if m.name == initialUe || m.name == uplinkNas then match octetsIn m.ies "NAS-PDU" with | some o => u.nas.erase o | none => u.nas else u.nas }

/-- What an event says, once read.
From: none, a view of a course of events
Differs: FiveG.Nas.Said, the same idea for NAS, a tuple of its own messages and acts -/
inductive Said where
  | message (source target : String) (m : Message)
  | act (node : String) (a : Act)

/-- An event with what was known before it and what is known after.
From: none, a view of a course of events
Differs: FiveG.NrPdcp.Moment, the same idea for the state of a PDCP entity; FiveG.Nas.Moment, the same idea for the state of a UE or an AMF in NAS -/
structure Moment where
  number : Nat
  ue : Nat
  said : Said
  before : World
  after_ : World

/-- The UE is gone: nothing is left of it, and its identifiers are free. -/
def World.forget (w : World) (ue : Nat) : World := { ues := w.ues.erase ue, nodes := w.nodes.map fun (k, v) => (k, { v with ids := v.ids.filter fun _ u => u != ue }) }
/-- The UE has left the node with this message, but it can still be said what a node does with it: the messages that led to it are kept. -/
def World.released (w : World) (n ue : Nat) (source target : String) (m : Message) : World :=
  let u := w.ue ue; let after := u.receive n source target m; let ran := if m.name == releaseComplete then source else target
  let free (w : World) := w.setNode ran fun v => { v with ids := v.ids.filter fun _ u => u != ue }
  if u.preparedAt ran then { free w with ues := w.ues.insert ue { after with prepared := none } } else
  if u.relocatedTo.any (· != ran) then { free w with ues := w.ues.insert ue { after with oldConnection := none } } else
    let w := w.forget ue; { w with ues := w.ues.insert ue { last := after.last.filter fun (x, _) => [releaseRequest, releaseCommand, releaseComplete, resumeRequest, resumeFailure].contains x } }
/-- The messages with which a node gives an identifier to the UE: those of the NG-RAN node, and those of the AMF. -/
def namesUe : List String × List String := ([initialUe, ranRelocation, handoverAcknowledge, pathSwitchRequest], [downlinkNas, contextSetup.request, establishment, handoverRequest, pathSwitchAcknowledge, traceStart, capabilityCheck])
def World.step (w : World) (n ue : Nat) : Said → World
  | .message source target m =>
    if m.name == releaseComplete || m.name == resumeFailure then w.released n ue source target m else
    let w := { w with ues := w.ues.insert ue ((w.ue ue).receive n source target m) }
    let give (w : World) (node : String) (id : Option Nat) := match id with | some i => w.setNode node fun v => if v.ids.contains i then v else { v with ids := v.ids.insert i ue } | none => w
    let (ran, amf) := if namesUe.1.contains m.name then (source, target) else if namesUe.2.contains m.name then (target, source) else ("", "")
    if m.name == modifyContext then give w source (numberIn m.ies "New AMF UE NGAP ID") else if ran == "" then w else give (give w ran (numberIn m.ies "RAN UE NGAP ID")) amf (numberIn m.ies "AMF UE NGAP ID")
  | .act node a =>
    if ue = 0 then w.setNode node fun v => match a.what with
      | "is" => { v with kind := a.detail }
      | "supports" => { v with supports := (a.detail, a.yes) :: v.supports.filter (·.1 != a.detail) }
      | "is in the AMF set" => { v with set := a.numbers.head? }
      | _ => v
    else
      if a.what == "leaves" then w.forget ue else
      let w := { w with ues := w.ues.insert ue ((w.ue ue).tell n a) }
      if a.what == "has a connection" then
        let id := if (w.node node).isRan then a.numbers.getD 0 0 else a.numbers.getD 1 0
        w.setNode node fun v => { v with ids := (v.ids.filter fun _ u => u != ue).insert id ue }
      else w

/-- What an event says, with its number and its UE. -/
def Said.of : Event → Option (Nat × Nat × Said)
  | .packet p => if p.proto != "ngap-ies" then none else (getNat p.data).bind fun (ue, o) => (Message.ofOctets o).map fun m => (p.number, ue, .message p.src p.dst m)
  | .inside n _ node what o => (getNat o).bind fun (ue, o) => (Act.ofOctets what o).map fun a => (n, ue, .act node a)

/-- The moments of a course of events. -/
def moments (es : List Event) : List Moment :=
  (es.foldl (fun (w, l) e => match Said.of e with
    | some (n, ue, s) => let w' := World.step w n ue s; (w', ⟨n, ue, s, w, w'⟩ :: l)
    | none => (w, l)) (({} : World), ([] : List Moment))).2.reverse

/-- The situations found in each moment, with the number of its event. -/
def observe {α : Type} (f : Moment → List α) (es : List Event) : List (Nat × α) := (moments es).flatMap fun m => (f m).map (m.number, ·)

namespace Moment
def was (m : Moment) : UeView := m.before.ue m.ue
def is (m : Moment) : UeView := m.after_.ue m.ue
/-- The message with this name, if it is what happens. -/
def sending (m : Moment) (name : String) : Option SentMessage := match m.said with | .message s t x => if x.name == name then some { number := m.number, source := s, target := t, message := x } else none | _ => none
def anySending (m : Moment) : Option SentMessage := match m.said with | .message s t x => some { number := m.number, source := s, target := t, message := x } | _ => none
/-- The node and the act, if it is one of this kind. -/
def telling (m : Moment) (what : String) : Option (String × Act) := match m.said with | .act n a => if a.what == what then some (n, a) else none | _ => none
def node (m : Moment) (n : String) : NodeView := m.before.node n
def supports (m : Moment) (n ie : String) : Bool := (m.node n).supports.lookup ie == some true
/-- What was said about a support, if anything. -/
def supportOf (m : Moment) (n ie : String) : Option Bool := (m.node n).supports.lookup ie
/-- A response, with the request that it answers. -/
def answer (m : Moment) (p : SessionProcedure) : Option (SentMessage × SentMessage) := (m.sending p.response).bind fun r => (m.was.pending p).map (·, r)
end Moment

/-- Once for each value given. -/
def each {α β : Type} (l : List α) (f : α → Option β) : List β := l.filterMap f

end FiveG.Ngap
