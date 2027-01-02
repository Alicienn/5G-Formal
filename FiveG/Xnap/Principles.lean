import FiveG.Xnap.Events

/-! XnAP, what holds for all its procedures and messages: which message answers which one (38.423 8.1), what a node does when it cannot perform, or does not support, a part of what it is asked (4.1), one procedure at a time for a UE (5.2), the signalling transport (6), and the attributes of the tables (9.0).

The events of `Events.lean` serve here too. A `does` upon a request of Class 1 says, with yes or no:
* `"performs the functions that the request asks for"`: no, when it cannot perform one that the text says it shall perform;
* `"supports the functions that it performs only if supported"`;
* `"chooses a cause that says what it cannot perform"`;
* `"tells the requesting node what it does not support"`;
* `"is done with the request"`: it will send no answer any more. It ends the request, which is then no longer under way.
An answer ends the request as well, and what was said of it. A `knows` says, before a message:
* `"the text allows this procedure beside the one under way"`;
* `"the procedure text says that this IE is included"`, with the path of the IE, before a response: no, when the text of the procedure does not ask for the IE in this case.
Two more events tell of the signalling transport under XnAP:
* `handsOver`: it gives the XnAP of a node a message of a peer, by the number of its packet. It takes the place of the one handed over before, for the next one from this peer.
* `connectionBreaks`: the signalling connection of a node to a peer breaks, and the transport tells XnAP or not. It changes nothing else.
And one of the reader of a table, `reads`: with the meaning of which specification a node takes an attribute of the tables. It changes nothing. -/
namespace FiveG.Xnap

open FiveG.Ngap (Ie Message num word putNat putText getNat getText)
open FiveG.F1ap (KnownFact headOf)

/-- The transport hands over to the XnAP of the node the message of this peer that was in the packet with this number. -/
def handsOver (number time : Nat) (node peer : String) (packet : Nat) : Event := .inside number time node "is handed a message" (putText peer ++ putNat packet)
/-- The signalling connection of the node to this peer breaks. `told`: whether XnAP is notified. -/
def connectionBreaks (number time : Nat) (node peer : String) (told : Bool) : Event := .inside number time node "signalling connection breaks" (putText peer ++ putNat (if told then 1 else 0))
/-- The node takes this attribute of the tables with the meaning that this specification gives. -/
def reads (number time : Nat) (node name spec : String) : Event := .inside number time node "reads a table" (putText name ++ putText spec)

/-! ## 8.1: the elementary procedures -/

/-- An elementary procedure of Class 1: the message that starts it, the response of its success, and the one of its failure if it has one.
From: 38.423 8.1
Differs: FiveG.F1ap.AnsweredProcedure, whose answers are one list, with no word of which one is the failure -/
structure ClassOne where
  name : String
  initiating : String
  success : String
  failure : Option String
deriving DecidableEq

/-- Table 8.1-1. -/
def classOne : List ClassOne := [
  ⟨"Handover Preparation", "HANDOVER REQUEST", "HANDOVER REQUEST ACKNOWLEDGE", some "HANDOVER PREPARATION FAILURE"⟩,
  ⟨"Retrieve UE Context", "RETRIEVE UE CONTEXT REQUEST", "RETRIEVE UE CONTEXT RESPONSE", some "RETRIEVE UE CONTEXT FAILURE"⟩,
  ⟨"S-NG-RAN node Addition Preparation", "S-NODE ADDITION REQUEST", "S-NODE ADDITION REQUEST ACKNOWLEDGE", some "S-NODE ADDITION REQUEST REJECT"⟩,
  ⟨"M-NG-RAN node initiated S-NG-RAN node Modification Preparation", "S-NODE MODIFICATION REQUEST", "S-NODE MODIFICATION REQUEST ACKNOWLEDGE", some "S-NODE MODIFICATION REQUEST REJECT"⟩,
  ⟨"S-NG-RAN node initiated S-NG-RAN node Modification", "S-NODE MODIFICATION REQUIRED", "S-NODE MODIFICATION CONFIRM", some "S-NODE MODIFICATION REFUSE"⟩,
  ⟨"S-NG-RAN node initiated S-NG-RAN node CHANGE", "S-NODE CHANGE REQUIRED", "S-NODE CHANGE CONFIRM", some "S-NODE CHANGE REFUSE"⟩,
  ⟨"M-NG-RAN node initiated S-NG-RAN node Release", "S-NODE RELEASE REQUEST", "S-NODE RELEASE REQUEST ACKNOWLEDGE", some "S-NODE RELEASE REJECT"⟩,
  ⟨"S-NG-RAN node initiated S-NG-RAN node Release", "S-NODE RELEASE REQUIRED", "S-NODE RELEASE CONFIRM", none⟩,
  ⟨"Xn Setup", "XN SETUP REQUEST", "XN SETUP RESPONSE", some "XN SETUP FAILURE"⟩,
  ⟨"NG-RAN node Configuration Update", "NG-RAN NODE CONFIGURATION UPDATE", "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE", some "NG-RAN NODE CONFIGURATION UPDATE FAILURE"⟩,
  ⟨"Cell Activation", "CELL ACTIVATION REQUEST", "CELL ACTIVATION RESPONSE", some "CELL ACTIVATION FAILURE"⟩,
  ⟨"Reset", "RESET REQUEST", "RESET RESPONSE", none⟩,
  ⟨"Xn Removal", "XN REMOVAL REQUEST", "XN REMOVAL RESPONSE", some "XN REMOVAL FAILURE"⟩,
  ⟨"E-UTRA - NR Cell Resource Coordination", "E-UTRA - NR CELL RESOURCE COORDINATION REQUEST", "E-UTRA - NR CELL RESOURCE COORDINATION RESPONSE", none⟩,
  ⟨"Resource Status Reporting Initiation", "RESOURCE STATUS REQUEST", "RESOURCE STATUS RESPONSE", some "RESOURCE STATUS FAILURE"⟩,
  ⟨"Mobility Settings Change", "MOBILITY CHANGE REQUEST", "MOBILITY CHANGE ACKNOWLEDGE", some "MOBILITY CHANGE FAILURE"⟩,
  ⟨"IAB Transport Migration Management", "IAB TRANSPORT MIGRATION MANAGEMENT REQUEST", "IAB TRANSPORT MIGRATION MANAGEMENT RESPONSE", some "IAB TRANSPORT MIGRATION MANAGEMENT REJECT"⟩,
  ⟨"IAB Transport Migration Modification", "IAB TRANSPORT MIGRATION MODIFICATION REQUEST", "IAB TRANSPORT MIGRATION MODIFICATION RESPONSE", none⟩,
  ⟨"IAB Resource Coordination", "IAB RESOURCE COORDINATION REQUEST", "IAB RESOURCE COORDINATION RESPONSE", none⟩,
  ⟨"Partial UE Context Transfer", "PARTIAL UE CONTEXT TRANSFER", "PARTIAL UE CONTEXT TRANSFER ACKNOWLEDGE", some "PARTIAL UE CONTEXT TRANSFER FAILURE"⟩,
  ⟨"Data Collection Reporting Initiation", "DATA COLLECTION REQUEST", "DATA COLLECTION RESPONSE", some "DATA COLLECTION FAILURE"⟩,
  ⟨"OD-SIB1 Configuration Provision", "OD-SIB1 CONFIGURATION PROVISION REQUEST", "OD-SIB1 CONFIGURATION PROVISION RESPONSE", some "OD-SIB1 CONFIGURATION PROVISION FAILURE"⟩,
  ⟨"LTM Configuration Update", "LTM CONFIGURATION UPDATE", "LTM CONFIGURATION UPDATE ACKNOWLEDGE", some "LTM CONFIGURATION UPDATE FAILURE"⟩,
  ⟨"CSI-RS Coordination", "CSI-RS COORDINATION REQUEST", "CSI-RS COORDINATION RESPONSE", none⟩]

/-- The messages of the procedures of Table 8.1-2, of Class 2: nothing answers them. -/
def classTwo : List String := ["HANDOVER CANCEL", "SN STATUS TRANSFER", "RAN PAGING", "XN-U ADDRESS INDICATION", "S-NODE RECONFIGURATION COMPLETE", "S-NODE COUNTER CHECK REQUEST", "UE CONTEXT RELEASE", "RRC TRANSFER", "ERROR INDICATION", "NOTIFICATION CONTROL INDICATION", "ACTIVITY NOTIFICATION", "SECONDARY RAT DATA USAGE REPORT", "TRACE START", "DEACTIVATE TRACE", "HANDOVER SUCCESS", "CONDITIONAL HANDOVER CANCEL", "EARLY STATUS TRANSFER", "FAILURE INDICATION", "HANDOVER REPORT", "SCG FAILURE INDICATION", "RESOURCE STATUS UPDATE", "ACCESS AND MOBILITY INDICATION", "CELL TRAFFIC TRACE", "RAN MULTICAST GROUP PAGING", "SCG FAILURE INFORMATION REPORT", "SCG FAILURE TRANSFER", "F1-C TRAFFIC TRANSFER", "RETRIEVE UE CONTEXT CONFIRM", "CONDITIONAL PSCELL CHANGE CANCEL", "RACH INDICATION", "DATA COLLECTION UPDATE", "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE", "CELL SWITCH NOTIFICATION", "TA INFORMATION TRANSFER", "LTM CANCEL", "CLI INDICATION"]

def successOf (request : String) : Option String := (classOne.find? (·.initiating == request)).map (·.success)
def failureOf (request : String) : Option String := (classOne.find? (·.initiating == request)).bind (·.failure)
/-- The requests that a message with this name answers. -/
def requestsOf (answer : String) : List String := (classOne.filter fun c => c.success == answer || c.failure == some answer).map (·.initiating)

/-- A response of Class 1, and the requests that its sender had received from the other node about the same thing and that were not ended.
From: 38.423 8.1
Differs: FiveG.Xnap.Reply, for a message with one given name; FiveG.F1ap.Answering, FiveG.Pfcp.Answering, for the messages of F1AP and of PFCP -/
structure ClassOneResponse where
  message : String
  asked : List String
deriving DecidableEq

/-- What waits for an answer: the node that has to answer, the one that asked, about what, and with which message.
From: none, the state of a watch -/
structure OpenRequest where
  node : String
  asker : String
  about : Nat
  request : String
deriving DecidableEq

/-- What was said of a request by the node that received it. -/
def saidOf (what : String) (data : List UInt8) : Option (Nat × String × KnownFact) :=
  match classOne.find? fun c => what == "does in XnAP: " ++ c.initiating with
  | some c => (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, c.initiating, ·)
  | none => none

/-- What still waits after an event. -/
def waitingAfter (waiting : List OpenRequest) : Event → List OpenRequest
  | .inside _ _ node what data => match saidOf what data with
    | some (about, request, f) => if f.what == "is done with the request" && f.yes then waiting.filter fun w => !(w.node == node && w.about == about && w.request == request) else waiting
    | none => waiting
  | .packet p => if p.proto == "xnap-ies" then
      match headOf p.data with
      | some (about, n, _) =>
        if classOne.any (·.initiating == n) then ⟨p.dst, p.src, about, n⟩ :: waiting.filter (· != ⟨p.dst, p.src, about, n⟩)
        else let l := requestsOf n; if l.isEmpty then waiting else waiting.filter fun w => !(w.node == p.src && w.asker == p.dst && w.about == about && l.contains w.request)
      | none => waiting
    else waiting

def responsesFrom (waiting : List OpenRequest) : List Event → List (Nat × ClassOneResponse)
  | [] => []
  | e :: r => (match e with
      | .packet p => if p.proto == "xnap-ies" then
          match headOf p.data with
          | some (about, n, _) => if (requestsOf n).isEmpty then [] else [(p.number, { message := n, asked := (waiting.filter fun w => w.node == p.src && w.asker == p.dst && w.about == about).map (·.request) })]
          | none => []
        else []
      | .inside .. => []) ++ responsesFrom (waitingAfter waiting e) r

/-- A response belongs to the request that starts its procedure. -/
abbrev respondsInItsProcedure : Rule ClassOneResponse where
  sources := [⟨"38.423", "8.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := requestsOf x.message ≠ []
  demands x := ∃ r ∈ requestsOf x.message, r ∈ x.asked
  respected := ⟨"XN SETUP RESPONSE", ["XN SETUP REQUEST"]⟩
  broken := ⟨"XN SETUP RESPONSE", ["RESET REQUEST"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def respondsInItsProcedure.watch : Watch respondsInItsProcedure where read := responsesFrom []

/-! ## 4.1: what a node cannot perform, or does not support -/

/-- What became of a request of Class 1: the answer, none if the node was done with the request without one; whether the answer has a cause; and what the node said of the request.
From: 38.423 4.1 -/
structure EndedRequest where
  request : String
  answer : Option String
  cause : Bool := false
  causeFits : Option Bool := none
  able : Option Bool := none
  supports : Option Bool := none
  tells : Bool := false
deriving DecidableEq

/-- The yes or no that was said last of this. -/
def toldOf (facts : List KnownFact) (what : String) : Option Bool := (facts.find? (·.what == what)).map (·.yes)
def outcomeOf (request : String) (answer : Option Message) (facts : List KnownFact) : EndedRequest := {
  request, answer := answer.map (·.name), cause := (answer.map fun m => m.ies.any (·.name == "Cause")).getD false
  causeFits := toldOf facts "chooses a cause that says what it cannot perform"
  able := toldOf facts "performs the functions that the request asks for"
  supports := toldOf facts "supports the functions that it performs only if supported"
  tells := toldOf facts "tells the requesting node what it does not support" == some true }

/-- What was said of the requests that wait.
From: none, the state of a watch -/
abbrev SaidOfRequests := List ((String × Nat × String) × KnownFact)

def outcomesFrom (waiting : List OpenRequest) (said : SaidOfRequests) : List Event → List (Nat × EndedRequest)
  | [] => []
  | e :: r => match e with
    | .inside number _ node what data => match saidOf what data with
      | some (about, request, f) =>
        if f.what == "is done with the request" && f.yes then
          (if waiting.any fun w => w.node == node && w.about == about && w.request == request then [(number, outcomeOf request none ((said.filter (·.1 == (node, about, request))).map (·.2)))] else []) ++
            outcomesFrom (waitingAfter waiting e) (said.filter (·.1 != (node, about, request))) r
        else outcomesFrom waiting (((node, about, request), f) :: said) r
      | none => outcomesFrom waiting said r
    | .packet p => if p.proto == "xnap-ies" then
        match headOf p.data with
        | some (about, n, l) =>
          let l' := requestsOf n
          if l'.isEmpty then outcomesFrom (waitingAfter waiting e) said r else
          let mine := waiting.filter fun w => w.node == p.src && w.asker == p.dst && w.about == about && l'.contains w.request
          mine.map (fun w => (p.number, outcomeOf w.request (Message.ofOctets l) ((said.filter (·.1 == (p.src, about, w.request))).map (·.2)))) ++
            outcomesFrom (waitingAfter waiting e) (said.filter fun s => !(mine.any fun w => s.1 == (p.src, about, w.request))) r
        | none => outcomesFrom waiting said r
      else outcomesFrom waiting said r

/-- A node that cannot perform a function that the request asks for, and that the text says it shall perform, answers with the message of the unsuccessful outcome of the procedure. Procedures without such a message are left out: the text does not say what the node does there. -/
abbrev unableAnswersWithFailure : Rule EndedRequest where
  sources := [⟨"38.423", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.able = some false ∧ failureOf x.request ≠ none
  demands x := x.answer = failureOf x.request
  respected := { request := "XN SETUP REQUEST", answer := some "XN SETUP FAILURE", able := some false, cause := true }
  broken := { request := "XN SETUP REQUEST", answer := some "XN SETUP RESPONSE", able := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unableAnswersWithFailure.watch : Watch unableAnswersWithFailure where read := outcomesFrom [] []

/-- The message of the unsuccessful outcome that it then sends has a cause, and a fitting one. -/
abbrev unableGivesFittingCause : Rule EndedRequest where
  sources := [⟨"38.423", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.able = some false ∧ failureOf x.request ≠ none ∧ x.answer = failureOf x.request
  demands x := x.cause = true ∧ x.causeFits ≠ some false
  respected := { request := "XN SETUP REQUEST", answer := some "XN SETUP FAILURE", able := some false, cause := true, causeFits := some true }
  broken := { request := "XN SETUP REQUEST", answer := some "XN SETUP FAILURE", able := some false, cause := true, causeFits := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unableGivesFittingCause.watch : Watch unableGivesFittingCause where read := outcomesFrom [] []

/-- A node that performs what it is asked, but for a function that the text asks for only if supported and that it does not support, goes on with the procedure: it answers with the message of the successful outcome. -/
abbrev unsupportedGoesOn : Rule EndedRequest where
  sources := [⟨"38.423", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supports = some false ∧ x.able = some true ∧ successOf x.request ≠ none
  demands x := x.answer = successOf x.request
  respected := { request := "XN SETUP REQUEST", answer := some "XN SETUP RESPONSE", able := some true, supports := some false }
  broken := { request := "XN SETUP REQUEST", answer := none, able := some true, supports := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedGoesOn.watch : Watch unsupportedGoesOn where read := outcomesFrom [] []

/-- It may tell the requesting node which function it does not support. -/
abbrev mayTellUnsupported : Rule EndedRequest where
  sources := [⟨"38.423", "4.1"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.supports = some false ∧ x.able = some true
  demands x := x.tells = true
  respected := { request := "XN SETUP REQUEST", answer := some "XN SETUP RESPONSE", able := some true, supports := some false, tells := true }
  broken := { request := "XN SETUP REQUEST", answer := some "XN SETUP RESPONSE", able := some true, supports := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellUnsupported.watch : Watch mayTellUnsupported where read := outcomesFrom [] []

/-- An optional IE of a response that a node sends: whether the text of the procedure says that it is included in this case, and whether it is there.
From: 38.423 4.1
Differs: FiveG.Ngap.OptionalIe, which has no word of what the text of the procedure says -/
structure OptionalInResponse where
  response : String
  ie : List String
  indicated : Bool
  included : Bool
deriving DecidableEq

/-- A response has no optional IE that the text of its procedure does not say to include. The Criticality Diagnostics IE is left to clause 10. -/
abbrev responseHasOnlyIndicatedIes : Rule OptionalInResponse where
  sources := [⟨"38.423", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.indicated = false ∧ x.ie.getLast? ≠ some "Criticality Diagnostics"
  demands x := x.included = false
  respected := ⟨"XN SETUP RESPONSE", ["AMF Region Information"], false, false⟩
  broken := ⟨"XN SETUP RESPONSE", ["AMF Region Information"], false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The responses of all the procedures. -/
def responseNames : List String := classOne.flatMap fun c => c.success :: c.failure.toList
def optionalInResponses (l : List Event) : List (Nat × OptionalInResponse) := responseNames.flatMap fun n => (sent n l).flatMap fun (number, x) =>
  (x.facts.filter (·.what == "the procedure text says that this IE is included")).map fun f => (number, { response := n, ie := f.ie, indicated := f.yes, included := x.timesOf f.ie != 0 })
def responseHasOnlyIndicatedIes.watch : Watch responseHasOnlyIndicatedIes where read := optionalInResponses

/-! ## 5.2: one procedure at a time for a UE -/

/-- A node starts a procedure about a UE: with which message, which requests about this UE still wait between it and the same peer, and whether the text of the procedure allows it beside them.
From: 38.423 5.2 -/
structure Starting where
  message : String
  underWay : List String
  allowed : Bool := false
deriving DecidableEq

def startingsFrom (waiting : List OpenRequest) (allowed : List (String × Nat × String)) : List Event → List (Nat × Starting)
  | [] => []
  | e :: r => match e with
    | .inside _ _ node what data =>
      match (classOne.map (·.initiating) ++ classTwo).find? fun n => what == "knows in XnAP: " ++ n with
      | some n => match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, ·) with
        | some (about, f) => startingsFrom waiting (if f.what == "the text allows this procedure beside the one under way" && f.yes then (node, about, n) :: allowed else allowed) r
        | none => startingsFrom waiting allowed r
      | none => startingsFrom (waitingAfter waiting e) allowed r
    | .packet p => if p.proto == "xnap-ies" then
        match headOf p.data with
        | some (about, n, _) =>
          if about != 0 && (classOne.any (·.initiating == n) || classTwo.contains n) then
            (p.number, { message := n, allowed := allowed.contains (p.src, about, n)
                         underWay := (waiting.filter fun w => w.about == about && ((w.node == p.src && w.asker == p.dst) || (w.node == p.dst && w.asker == p.src))).map (·.request) }) ::
              startingsFrom (waitingAfter waiting e) (allowed.filter (· != (p.src, about, n))) r
          else startingsFrom (waitingAfter waiting e) allowed r
        | none => startingsFrom waiting allowed r
      else startingsFrom waiting allowed r

/-- A node starts no procedure about a UE while another one about this UE is under way with the same peer, unless the text of the procedure explicitly says so: a course says it with a `knows`. The text has "one protocol peer"; that other peers do not count is a reading. -/
abbrev oneProcedureForAUe : Rule Starting where
  sources := [⟨"38.423", "5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.allowed = false
  demands x := x.underWay = []
  respected := { message := "HANDOVER REQUEST", underWay := [] }
  broken := { message := "S-NODE MODIFICATION REQUEST", underWay := ["S-NODE MODIFICATION REQUEST"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneProcedureForAUe.watch : Watch oneProcedureForAUe where read := startingsFrom [] []

/-! ## 6: the signalling transport -/

/-- The transport hands over a message of a peer: the number of its packet, and that of the message of this peer that it handed over before. The numbers grow in the order of sending.
From: 38.423 6 -/
structure HandedOver where
  peer : String
  before : Nat
  now : Nat
deriving DecidableEq

/-- The messages of a peer come to XnAP in the order in which it sent them. -/
abbrev handsOverInSequence : Rule HandedOver where
  sources := [⟨"38.423", "6"⟩]
  strength := .must
  actors := ["signalling transport"]
  applies _ := True
  demands x := x.before < x.now
  respected := ⟨"gNB1", 3, 5⟩
  broken := ⟨"gNB1", 5, 3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "A capture shows the order of the packets; the order in which the transport of the receiver hands the messages to XnAP is inside the node."
def handedOverFrom (last : List ((String × String) × Nat)) : List Event → List (Nat × HandedOver)
  | [] => []
  | .packet _ :: r => handedOverFrom last r
  | .inside number _ node what data :: r => if what == "is handed a message" then
      match (getText data).bind fun (peer, l) => (getNat l).map fun (n, _) => (peer, n) with
      | some (peer, n) => ((last.find? (·.1 == (node, peer))).map fun b => (number, ⟨peer, b.2, n⟩)).toList ++ handedOverFrom (((node, peer), n) :: last.filter (·.1 != (node, peer))) r
      | none => handedOverFrom last r
    else handedOverFrom last r
def handsOverInSequence.watch : Watch handsOverInSequence where read := handedOverFrom []

/-- The signalling connection to a peer broke: whether XnAP was notified.
From: 38.423 6 -/
structure BrokenConnection where
  notified : Bool
deriving DecidableEq

/-- When the signalling connection breaks, XnAP is notified. -/
abbrev breakIsNotified : Rule BrokenConnection where
  sources := [⟨"38.423", "6"⟩]
  strength := .must
  actors := ["signalling transport"]
  applies _ := True
  demands x := x.notified = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "Whether the transport of a node tells XnAP is inside the node."
def breakIsNotified.watch : Watch breakIsNotified where
  read l := l.flatMap fun
    | .inside number _ _ "signalling connection breaks" data => (((getText data).bind fun (_, l) => getNat l).map fun (n, _) => (number, ⟨n == 1⟩)).toList
    | _ => []

/-! ## 9.0: the attributes of the tables -/

/-- An attribute of the tables of 9.1 and 9.2, and the specification whose definition and use of it a node follows.
From: 38.423 9.0 -/
structure AttributeRead where
  name : String
  spec : String
deriving DecidableEq

/-- The presence, the range, the criticality and the assigned criticality of an IE are those that TS 38.413 defines, and are used as it says. What it says of them is left to 38.413 9.1; the rules that compare a message with its table apply it. -/
abbrev attributesAsInNgap : Rule AttributeRead where
  sources := [⟨"38.423", "9.0"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.name ∈ ["Presence", "Range", "Criticality", "Assigned Criticality"]
  demands x := x.spec = "38.413"
  respected := ⟨"Presence", "38.413"⟩
  broken := ⟨"Presence", "38.401"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "How a node reads the tables shows only in its messages, which the rules of each clause of 9.1 compare with the table."
def attributesAsInNgap.watch : Watch attributesAsInNgap where
  read l := l.flatMap fun
    | .inside number _ _ "reads a table" data => ((getText data).bind fun (a, l) => (getText l).map fun (s, _) => (number, ⟨a, s⟩)).toList
    | _ => []

/-! ## Together -/

/-- Between two nodes: a setup with a function that gNB2 does not support, of which it tells gNB1; an update that it cannot perform; then a handover for the UE 1, which ends before the next procedure for this UE begins. -/
def principlesCourse : List Event := [
  reads 1 1 "gNB1" "Presence" "38.413",
  sends 2 2 "gNB1" "gNB2" 0 { name := "XN SETUP REQUEST", ies := [num "Global NG-RAN Node ID" 1] },
  handsOver 3 3 "gNB2" "gNB1" 2,
  does 4 4 "gNB2" 0 "XN SETUP REQUEST" { what := "performs the functions that the request asks for" },
  does 5 5 "gNB2" 0 "XN SETUP REQUEST" { what := "supports the functions that it performs only if supported", yes := false },
  does 6 6 "gNB2" 0 "XN SETUP REQUEST" { what := "tells the requesting node what it does not support" },
  knows 7 7 "gNB2" 0 "XN SETUP RESPONSE" { what := "the procedure text says that this IE is included", yes := false, ie := ["AMF Region Information"] },
  sends 8 8 "gNB2" "gNB1" 0 { name := "XN SETUP RESPONSE", ies := [num "Global NG-RAN Node ID" 2] },
  sends 9 9 "gNB1" "gNB2" 0 { name := "NG-RAN NODE CONFIGURATION UPDATE", ies := [] },
  handsOver 10 10 "gNB2" "gNB1" 9,
  does 11 11 "gNB2" 0 "NG-RAN NODE CONFIGURATION UPDATE" { what := "performs the functions that the request asks for", yes := false },
  does 12 12 "gNB2" 0 "NG-RAN NODE CONFIGURATION UPDATE" { what := "chooses a cause that says what it cannot perform" },
  sends 13 13 "gNB2" "gNB1" 0 { name := "NG-RAN NODE CONFIGURATION UPDATE FAILURE", ies := [word "Cause" "Unspecified"] },
  sends 14 14 "gNB1" "gNB2" 1 { name := "HANDOVER REQUEST", ies := [num "Source NG-RAN node UE XnAP ID reference" 7] },
  sends 15 15 "gNB2" "gNB1" 1 { name := "HANDOVER REQUEST ACKNOWLEDGE", ies := [num "Source NG-RAN node UE XnAP ID" 7] },
  sends 16 16 "gNB1" "gNB2" 1 { name := "SN STATUS TRANSFER", ies := [num "Source NG-RAN node UE XnAP ID" 7] },
  connectionBreaks 17 17 "gNB1" "gNB2" true]
def principlesSubject : Subject where
  title := "XnAP: principles of the procedures, the transport and the tables"
  members := [⟨respondsInItsProcedure.watch⟩, ⟨unableAnswersWithFailure.watch⟩, ⟨unableGivesFittingCause.watch⟩, ⟨unsupportedGoesOn.watch⟩, ⟨mayTellUnsupported.watch⟩, ⟨responseHasOnlyIndicatedIes.watch⟩,
    ⟨oneProcedureForAUe.watch⟩, ⟨handsOverInSequence.watch⟩, ⟨breakIsNotified.watch⟩, ⟨attributesAsInNgap.watch⟩]
  scenario := principlesCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
