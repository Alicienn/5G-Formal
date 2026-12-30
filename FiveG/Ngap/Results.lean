import FiveG.Ngap.Requests

/-! What a response reports (38.413 8.2.1.2, 8.2.2.2, 8.2.3.2, 8.2.5.2, 8.3.1.2, 8.4.2.2) and what makes a request fail (8.2.1.4, 8.2.3.4). -/
namespace FiveG.Ngap

/-! ## Finding the situations -/

/-- The QoS flows that a request, or an indication, is about for a session. -/
def SessionProcedure.flowsAsked (p : SessionProcedure) (m : Message) (s : Nat) : List Nat := if p == indication then (bearersIn (p.asked m s)).flatMap (·.2) else (p.askedFlows m s).map (·.1)
/-- The names of the lists of QoS flows that failed. -/
def SessionProcedure.failedFlowList (p : SessionProcedure) : String := if p == setup || p == handover then "QoS Flow Failed to Setup List" else if p == modify then "QoS Flow Failed to Add or Modify List" else "QoS Flow Failed to Modify List"
/-- The QoS flows that the transfer of a response gives as successful. -/
def SessionProcedure.flowsOk (p : SessionProcedure) (t : List Ie) : List Nat :=
  if p == setup then (bearersIn t).flatMap (·.2) else if p == handover then (bearersAdmitted t).flatMap (·.2) else if p == modify then flowsIn t "QoS Flow Add or Modify Response List" else flowsIn t "QoS Flow Modify Confirm List"
def isGbrFlow (u : UeView) (s f : Nat) (item : List Ie) : Bool := match u.act "is a GBR QoS flow" (some s) (some f) with | some (_, a) => a.yes | none => has (qosOf item) "GBR QoS Flow Information"

/-! ## The lists of a response -/

/-- What a response says of the PDU sessions, or of the QoS flows of a PDU session, that its request asked for: those in the list of the successful ones, and those in the list of the failed ones. An INITIAL CONTEXT SETUP FAILURE has no list of successful ones.
From: 38.413 8.2.1.2, 38.413 8.2.3.2, 38.413 8.2.5.2, 38.413 8.3.1.2, 38.413 8.3.1.3, 38.413 8.4.2.2 -/
structure ResultLists where
  response : String
  about : String
  asked : List Nat
  successful : List Nat
  failed : List Nat
deriving DecidableEq

/-- The response, with its request, unless this is a HANDOVER REQUEST with the No PDU Session Indication IE: its list of PDU sessions counts for nothing. -/
def Moment.result (m : Moment) (p : SessionProcedure) : Option (SentMessage × SentMessage) := (m.answer p).filter fun (q, _) => !has q.message.ies "No PDU Session Indication"
/-- The result is reported for each one: it is in one of the two lists, and not in both. For an Initial Context Setup this is said of the PDU sessions; their QoS flows are left to the PDU Session Resource Setup procedure. -/
abbrev reportsEachResult : Rule ResultLists where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.response ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM", "HANDOVER REQUEST ACKNOWLEDGE"] ∨ (x.about = "PDU sessions" ∧ x.response ∈ ["INITIAL CONTEXT SETUP RESPONSE", "INITIAL CONTEXT SETUP FAILURE"])
  demands x := ∀ a ∈ x.asked, (a ∈ x.successful ∧ a ∉ x.failed) ∨ (a ∈ x.failed ∧ a ∉ x.successful)
  respected := ⟨setup.response, "PDU sessions", [5, 6], [5], [6]⟩
  broken := ⟨setup.response, "PDU sessions", [5, 6], [5], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsEachResult.watch : Watch reportsEachResult where
  read := observe fun m => [setup, modify, indication, contextSetup, contextSetupFailed, handover].flatMap fun p => match m.result p with
    | some (q, r) => ⟨p.response, "PDU sessions", q.message.sessionsIn p.list, r.message.sessionsIn p.okList, r.message.sessionsIn p.failedList⟩ ::
        (r.message.sessionsIn p.okList).map fun s => let t := (p.answered r.message s).getD []; ⟨p.response, "QoS flows", p.flowsAsked q.message s, p.flowsOk t, flowsIn t p.failedFlowList⟩
    | none => []

/-- A PDU session, or a QoS flow, that was set up or modified successfully or not, and the lists of the response in which it is.
From: 38.413 8.2.1.2, 38.413 8.2.3.2, 38.413 8.2.5.2, 38.413 8.3.1.2, 38.413 8.4.2.2 -/
structure ResultReported where
  response : String
  about : String
  succeeded : Bool
  inSuccessful : Bool
  inFailed : Bool
deriving DecidableEq

abbrev reportsTheTrueResult : Rule ResultReported where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.response ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM", "HANDOVER REQUEST ACKNOWLEDGE"] ∨ (x.about = "PDU session" ∧ x.response = "INITIAL CONTEXT SETUP RESPONSE")
  demands x := x.inSuccessful = x.succeeded ∧ x.inFailed = !x.succeeded
  respected := ⟨setup.response, "QoS flow", true, true, false⟩
  broken := ⟨setup.response, "QoS flow", false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsTheTrueResult.watch : Watch reportsTheTrueResult where
  read := observe fun m => [setup, modify, indication, contextSetup, handover].flatMap fun p => match m.result p with
    | some (q, r) => (q.message.sessionsIn p.list).eraseDups.flatMap fun s =>
        ((m.was.says q.number "accepts" (some s)).map fun b => (⟨p.response, "PDU session", b, (r.message.sessionsIn p.okList).contains s, (r.message.sessionsIn p.failedList).contains s⟩ : ResultReported)).toList ++
        match p.answered r.message s with
        | some t => each (p.flowsAsked q.message s) fun f => (m.was.says q.number "accepts" (some s) (some f)).map fun b => ⟨p.response, "QoS flow", b, (p.flowsOk t).contains f, (flowsIn t p.failedFlowList).contains f⟩
        | none => []
    | none => []

/-- The NG-U endpoint of the NG-RAN node for a PDU session set up, and the one in the response transfer: in its DL QoS Flow per TNL Information IE, or for a handover in its DL NG-U UP TNL Information IE.
From: 38.413 8.2.1.2, 38.413 8.4.2.2 -/
structure EndpointReport where
  toBeUsed : Nat
  reported : Option Nat
deriving DecidableEq

abbrev reportsItsEndpoint : Rule EndpointReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.reported = some x.toBeUsed
  respected := ⟨200, some 200⟩
  broken := ⟨200, some 201⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsItsEndpoint.watch : Watch reportsItsEndpoint where
  read := observe fun m => [setup, handover].flatMap fun p => match m.result p with
    | some (q, r) => each (r.message.sessionsIn p.okList) fun s => (m.was.since q.number "endpoint" (some s)).map fun a => let t := (p.answered r.message s).getD []
        ⟨a.numbers.headD 0, if p == handover then numberIn t "DL NG-U UP TNL Information" else (get t "DL QoS Flow per TNL Information").map (tnlOf · |>.1)⟩
    | none => []

/-! ## What makes a request fail -/

/-- A PDU session of a request to set up or modify. `timesListed`: how often its ID is in the request. `active`: the node has it already. `nonGbrFlow`: the QoS Flow Setup Request List IE has a Non-GBR QoS flow. `aggregateBitRate`: the PDU Session Aggregate Maximum Bit Rate IE is present.
From: 38.413 8.2.1.4, 38.413 8.2.3.4 -/
structure SessionToCheck where
  request : String
  timesListed : Nat
  active : Bool
  nonGbrFlow : Bool
  aggregateBitRate : Bool
  reportedFailed : Bool
deriving DecidableEq

/-- What must fail for the text. -/
def SessionToCheck.wrong (x : SessionToCheck) : Prop := 2 ≤ x.timesListed ∨ (x.request = "PDU SESSION RESOURCE SETUP REQUEST" ∧ (x.active = true ∨ (x.nonGbrFlow = true ∧ x.aggregateBitRate = false))) ∨ (x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.active = false)
instance (x : SessionToCheck) : Decidable x.wrong := by unfold SessionToCheck.wrong; infer_instance

/-- The same PDU Session ID several times, an ID in use for a setup, one that is not recognized for a modification, a Non-GBR QoS flow without the PDU Session Aggregate Maximum Bit Rate IE for a setup: the PDU session is reported as failed. -/
abbrev wrongSessionFails : Rule SessionToCheck where
  sources := [⟨"38.413", "8.2.1.4"⟩, ⟨"38.413", "8.2.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.wrong
  demands x := x.reportedFailed = true
  respected := ⟨setup.request, 2, false, false, true, true⟩
  broken := ⟨modify.request, 1, false, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def UeView.checkSession (u : UeView) (p : SessionProcedure) (q : SentMessage) (r : Message) (s : Nat) : SessionToCheck :=
  let items := (itemsIn q.message.ies p.list).filter (numberIn · "PDU Session ID" == some s)
  let lacks (i : List Ie) := let t := partsIn i p.transfer; !has t "PDU Session Aggregate Maximum Bit Rate" && (itemsIn t "QoS Flow Setup Request List").any fun f => !isGbrFlow u s ((numberIn f "QoS Flow Identifier").getD 0) f
  ⟨p.request, items.length, q.existing.contains s, items.any fun i => (itemsIn (partsIn i p.transfer) "QoS Flow Setup Request List").any fun f => !isGbrFlow u s ((numberIn f "QoS Flow Identifier").getD 0) f, !items.any lacks && items.any fun i => has (partsIn i p.transfer) "PDU Session Aggregate Maximum Bit Rate",
    (r.sessionsIn p.failedList).contains s && !(r.sessionsIn p.okList).contains s⟩
def wrongSessionFails.watch : Watch wrongSessionFails where
  read := observe fun m => [setup, modify].flatMap fun p => match m.answer p with
    | some (q, r) => (q.message.sessionsIn p.list).eraseDups.map (m.was.checkSession p q r.message)
    | none => []

/-- A QoS flow of a request to set up or modify. `gbr`: it is a GBR QoS flow. `delayCritical`: the Delay Critical IE of its Dynamic 5QI Descriptor is "delay critical". `inReleaseList`: it is also in the QoS Flow to Release List IE. `reportedFailed`: the response transfer has it in the list of the QoS flows that failed. `sessionFailed`: the whole PDU session is reported as failed.
From: 38.413 8.2.1.4, 38.413 8.2.3.4 -/
structure FlowToCheck where
  request : String
  gbr : Bool
  gbrInformation : Bool
  delayCritical : Bool
  maximumDataBurstVolume : Bool
  inReleaseList : Bool
  reportedFailed : Bool
  sessionFailed : Bool
deriving DecidableEq

def FlowToCheck.wrong (x : FlowToCheck) : Prop := (x.gbr = true ∧ x.gbrInformation = false) ∨ (x.delayCritical = true ∧ x.maximumDataBurstVolume = false) ∨ (x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.inReleaseList = true)
instance (x : FlowToCheck) : Decidable x.wrong := by unfold FlowToCheck.wrong; infer_instance

/-- A GBR QoS flow without the GBR QoS Flow Information IE, "delay critical" without the Maximum Data Burst Volume IE, for a modification a QoS flow both to add or modify and to release: the QoS flow is reported as failed. -/
abbrev wrongFlowFails : Rule FlowToCheck where
  sources := [⟨"38.413", "8.2.1.4"⟩, ⟨"38.413", "8.2.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.wrong
  demands x := x.reportedFailed = true ∨ x.sessionFailed = true
  respected := ⟨setup.request, true, false, false, false, false, true, false⟩
  broken := ⟨modify.request, true, true, false, false, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def UeView.checkFlow (u : UeView) (p : SessionProcedure) (q : SentMessage) (r : Message) (s f : Nat) (item : List Ie) : FlowToCheck :=
  let d := partsIn (qosOf item) "Dynamic 5QI Descriptor"
  ⟨p.request, isGbrFlow u s f item, has (qosOf item) "GBR QoS Flow Information", wordIn d "Delay Critical" == some "delay critical", has d "Maximum Data Burst Volume", (flowsIn (p.asked q.message s) "QoS Flow to Release List").contains f,
    ((p.answered r s).map fun t => (flowsIn t p.failedFlowList).contains f && !(p.flowsOk t).contains f).getD false, (r.sessionsIn p.failedList).contains s && !(r.sessionsIn p.okList).contains s⟩
def wrongFlowFails.watch : Watch wrongFlowFails where
  read := observe fun m => [setup, modify].flatMap fun p => match m.answer p with
    | some (q, r) => (q.message.sessionsIn p.list).eraseDups.flatMap fun s => (p.askedFlows q.message s).map fun (f, i) => m.was.checkFlow p q r.message s f i
    | none => []

/-- A QoS flow of a modification request: whether it is in both the QoS Flow to Release List IE and the QoS Flow Add or Modify Request List IE, whether it existed, and whether the node releases it.
From: 38.413 8.2.3.4 -/
structure FlowInBothLists where
  inBoth : Bool
  existed : Bool
  released : Bool
deriving DecidableEq

abbrev keepsFlowInBothLists : Rule FlowInBothLists where
  sources := [⟨"38.413", "8.2.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.inBoth = true ∧ x.existed = true
  demands x := x.released = false
  respected := ⟨true, true, false⟩
  broken := ⟨true, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsFlowInBothLists.watch : Watch keepsFlowInBothLists where
  read := observe fun m => match m.telling? "releases the QoS flow" [modify] with
    | some (_, a, s, p, r) => each a.flow.toList fun f => some ⟨(p.askedFlows r.message s).any (·.1 == f) && (flowsIn (p.asked r.message s) "QoS Flow to Release List").contains f, (m.was.session s).flows.contains f, a.yes⟩
    | none => []

/-! ## Causes -/

/-- Something reported as failed, with a cause. `occasion`: "abnormal condition" (8.2.1.4, 8.2.3.4), "protection not possible" (a required user plane protection that the node cannot perform), "handover" (the procedure was interrupted for one, or terminated because one was being prepared), "procedure of the AMF" (a handover preparation cancelled because the AMF initiated a PDU session management procedure), or "other". `fitting`: the causes that are appropriate for the failure, and precise enough to know its reason.
From: 38.413 8.2.1.2, 38.413 8.2.1.4, 38.413 8.2.3.2, 38.413 8.2.3.4, 38.413 8.2.5.2, 38.413 8.3.2.2, 38.413 8.3.4.3, 38.413 8.6.4.2, 38.413 8.4.1.2, 38.413 8.4.1.3, 38.413 8.4.2.2, 38.413 8.4.2.3, 38.413 8.4.2.4, 38.413 8.4.4.2, 38.413 8.4.4.3, 38.413 8.7.2.3, 38.413 8.7.3.3, 38.413 8.7.9.3, 38.413 8.11.1.2, 38.413 8.11.3.2, 38.413 8.12.1.3, 38.413 8.17.5.3, 38.413 8.18.1.3, 38.413 8.18.3.3, 38.413 8.18.5.3 -/
structure FailureReported where
  message : String
  about : String
  occasion : String
  cause : Option String
  fitting : List String
deriving DecidableEq

/-- The messages about the interface, about trace and location reporting, about MBS sessions and about A-IoT whose cause has to be appropriate, and the other messages that report the unsuccessful outcome of a class 1 procedure with a Cause IE of their own. -/
def failureMessages : List String := ["RAN CONFIGURATION UPDATE FAILURE", "AMF CONFIGURATION UPDATE FAILURE", "NG REMOVAL FAILURE", "TRACE FAILURE INDICATION", "LOCATION REPORTING FAILURE INDICATION", "BROADCAST SESSION TRANSPORT FAILURE",
  "DISTRIBUTION SETUP FAILURE", "MULTICAST SESSION ACTIVATION FAILURE", "MULTICAST SESSION UPDATE FAILURE", "INVENTORY FAILURE", "COMMAND FAILURE", "INITIAL CONTEXT SETUP FAILURE", "UE CONTEXT SUSPEND FAILURE",
  "UE CONTEXT RESUME FAILURE", "MT COMMUNICATION HANDLING FAILURE", "NG SETUP FAILURE", "BROADCAST SESSION SETUP FAILURE", "BROADCAST SESSION MODIFICATION FAILURE", "TIMING SYNCHRONISATION STATUS FAILURE"]

/-- The cause is appropriate in an abnormal condition, for a protection that is not possible, after an interruption for a handover, for a PDU session whose modification failed, for a UE context that is to be released or could not be updated, and for a NAS message that was not delivered; for a handover that is asked for, one that cannot be prepared, one that is cancelled because the AMF initiated a PDU session management procedure, and each PDU session released in a path switch; and for `failureMessages`. The cause of an NG SETUP FAILURE is in `answersNgSetup`, that of an ERROR INDICATION in `errorIndicationIdentifies`. -/
abbrev givesAppropriateCause : Rule FailureReported where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.1.4"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.3.4"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.6.4.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.7.2.3"⟩, ⟨"38.413", "8.7.3.3"⟩, ⟨"38.413", "8.7.9.3"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.11.3.2"⟩, ⟨"38.413", "8.12.1.3"⟩, ⟨"38.413", "8.17.5.3"⟩, ⟨"38.413", "8.18.1.3"⟩, ⟨"38.413", "8.18.3.3"⟩, ⟨"38.413", "8.18.5.3"⟩, ⟨"38.413", "8.20.1.3"⟩, ⟨"38.413", "8.20.3.3"⟩, ⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.occasion ∈ ["abnormal condition", "protection not possible", "handover", "procedure of the AMF"] ∨ x.message ∈ ["NAS NON DELIVERY INDICATION", "UE CONTEXT RELEASE REQUEST", "UE CONTEXT MODIFICATION FAILURE", "HANDOVER REQUIRED", "HANDOVER PREPARATION FAILURE", "HANDOVER FAILURE", "PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE"] ∨ x.message ∈ failureMessages ∨ (x.about = "PDU session" ∧ (x.message = "PDU SESSION RESOURCE MODIFY RESPONSE" ∨ x.message = "PDU SESSION RESOURCE MODIFY CONFIRM"))
  demands x := ∃ c ∈ x.fitting, x.cause = some c
  respected := ⟨setup.response, "PDU session", "abnormal condition", some "Multiple PDU session ID instances", ["Multiple PDU session ID instances"]⟩
  broken := ⟨modify.response, "PDU session", "abnormal condition", some "Normal Release", ["Unknown PDU session ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The messages whose own cause `Act.fits` gives, without a session. -/
def withOwnCause : List String := [releaseRequest, contextNotModified, handoverRequired, preparationFailure, handoverFailure, handoverCancel] ++ failureMessages
/-- The AMF has initiated a PDU session management procedure since the source NG-RAN node sent its HANDOVER REQUIRED, and before the preparation was terminated. -/
def UeView.metByAmf (u : UeView) : Option SentMessage := (u.waiting handoverRequired [handoverCommand, preparationFailure]).bind fun q => [setup, modify, release].findSome? fun p => (u.sent p.request).filter fun s => q.number < s.number && s.target == q.source
/-- The failures that a response reports, when it was said which causes fit. -/
def failuresReported (es : List Event) : List (Nat × FailureReported) := observe (fun m =>
    (match m.sending nonDelivery with
      | some s => match m.was.told.find? fun (_, a) => a.what == "does not deliver NAS" && octetsIn a.ies "NAS-PDU" == octetsIn s.message.ies "NAS-PDU" with
        | some (_, a) => [⟨nonDelivery, "NAS message", "other", wordIn s.message.ies "Cause", (a.ies.drop 1).filterMap (·.word?)⟩]
        | none => []
      | none => []) ++
    each withOwnCause (fun x => (m.sending x).bind fun s => ((m.was.act "causes that fit").filter fun (k, _) => withOwnCause.all (m.was.sentAt · < k)).map fun (_, a) =>
      ⟨x, if failureMessages.contains x then "procedure" else "UE context", if x == handoverCancel && m.was.metByAmf.isSome then "procedure of the AMF" else "other", wordIn s.message.ies "Cause", a.ies.filterMap (·.word?)⟩) ++
    ([pathSwitchAcknowledge, pathSwitchFailure].flatMap fun x => match m.sending x with
      | some r => each (r.message.sessionsIn pathSwitch.failedList) fun s => (m.was.since (m.was.sentAt pathSwitchRequest) "causes that fit" (some s)).map fun a => ⟨x, "PDU session", "other", wordIn ((pathSwitch.refused r.message s).getD []) "Cause", a.ies.filterMap (·.word?)⟩
      | none => []) ++
    [setup, modify, indication, handover].flatMap fun p => match m.result p with
      | some (q, r) =>
        let interrupted := (m.was.since q.number "interrupts the procedure").any (·.yes)
        (q.message.sessionsIn p.list).eraseDups.flatMap fun s =>
          let protection := p == setup && protections.any fun (kind, ie, _) => wordIn (partsIn (p.asked q.message s) "Security Indication") ie == some "required" && (m.was.act "can protect" (some s) none kind).any fun (_, b) => !b.yes
          let occasion (wrong : Bool) := if wrong && p != indication && p != handover then "abnormal condition" else if protection then "protection not possible" else if interrupted then "handover" else "other"
          let fitting (f : Option Nat) := (m.was.since q.number "causes that fit" (some s) f).map fun a => a.ies.filterMap (·.word?)
          (match p.refused r.message s, fitting none with
            | some t, some l => [⟨p.response, "PDU session", occasion (decide (m.was.checkSession p q r.message s).wrong), wordIn t "Cause", l⟩]
            | _, _ => []) ++
          match p.answered r.message s with
            | some t => each (itemsIn t p.failedFlowList) fun i => (numberIn i "QoS Flow Identifier").bind fun f => (fitting (some f)).map fun l =>
                ⟨p.response, "QoS flow", occasion (decide (m.was.checkFlow p q r.message s f (p.askedFlow q.message s f)).wrong), wordIn i "Cause", l⟩
            | none => []
      | none => []) es
def givesAppropriateCause.watch : Watch givesAppropriateCause where read := failuresReported

/-- For a setup, the cause of a PDU session or of a QoS flow that failed should be precise enough for the SMF to know the reason; for a handover, that of a PDU session. -/
abbrev givesPreciseCause : Rule FailureReported where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .should
  actors := ["NG-RAN node"]
  applies x := x.message = "PDU SESSION RESOURCE SETUP RESPONSE" ∨ (x.message = "HANDOVER REQUEST ACKNOWLEDGE" ∧ x.about = "PDU session")
  demands x := ∃ c ∈ x.fitting, x.cause = some c
  respected := ⟨setup.response, "PDU session", "abnormal condition", some "Multiple PDU session ID instances", ["Multiple PDU session ID instances"]⟩
  broken := ⟨setup.response, "QoS flow", "other", some "Unspecified", ["Radio resources not available"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPreciseCause.watch : Watch givesPreciseCause where read := failuresReported

/-- A PDU session reported as failed to be set up or modified, or refused or released by the AMF: whether its transfer has a cause.
From: 38.413 8.2.1.2, 38.413 8.2.3.2, 38.413 8.2.5.2, 38.413 8.4.2.2, 38.413 8.4.4.2, 38.413 8.4.4.3 -/
structure FailedSession where
  response : String
  cause : Option String
deriving DecidableEq

abbrev failedSessionHasACause : Rule FailedSession where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.response ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM", "HANDOVER REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE"]
  demands x := x.cause ≠ none
  respected := ⟨modify.response, some "Unknown PDU session ID"⟩
  broken := ⟨modify.response, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedSessionHasACause.watch : Watch failedSessionHasACause where
  read := observe fun m => [setup, modify, indication, handover, pathSwitch, { pathSwitch with response := pathSwitchFailure }].flatMap fun p => match m.sending p.response with
    | some r => (itemsIn r.message.ies p.failedList).map fun i => ⟨p.response, wordIn (partsIn i p.failedTransfer) "Cause"⟩
    | none => []

/-- A QoS flow for IMS voice that a node unable to support IMS voice was asked to set up. `cause`: the one with which the QoS flow, or its whole PDU session, is reported as failed; `none` if it is not reported as failed.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure ImsVoiceReport where
  response : String
  ableToSupport : Bool
  cause : Option String
deriving DecidableEq

abbrev reportsImsVoiceFallback : Rule ImsVoiceReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ableToSupport = false
  demands x := x.cause = some "IMS voice EPS fallback or RAT fallback triggered"
  respected := ⟨setup.response, false, some "IMS voice EPS fallback or RAT fallback triggered"⟩
  broken := ⟨setup.response, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsImsVoiceFallback.watch : Watch reportsImsVoiceFallback where
  read := observe fun m => [setup, modify].flatMap fun p => match m.answer p with
    | some (q, r) => (q.message.sessionsIn p.list).eraseDups.flatMap fun s => each (p.askedFlows q.message s) fun (f, _) =>
        if (m.was.act "is for IMS voice" (some s) (some f)).isNone then none else (m.supportOf r.source "IMS voice").map fun b =>
          ⟨p.response, b, match p.refused r.message s with | some t => wordIn t "Cause" | none => (flowItem ((p.answered r.message s).getD []) p.failedFlowList f).bind (wordIn · "Cause")⟩
    | none => []

/-! ## What the response has because of the request -/

/-- An IE of a request that calls for another in the response. `received`: what the request has, for the PDU session or for the QoS flow. `reply`: the IE that the response transfer has to have for it.
From: 38.413 8.2.1.2, 38.413 8.2.2.2, 38.413 8.2.3.2 -/
structure ReplyDue where
  response : String
  about : String
  received : String
  reply : String
  supported : Bool
  included : Bool
deriving DecidableEq

/-- The response, what it is about, the IE received and the IE to include. The DL PDU Set Information Marking Support Indication IE counts if it is "true". -/
def repliesDue : List (String × String × String × String) := [
  ("PDU SESSION RESOURCE SETUP RESPONSE", "PDU session", "Redundant UL NG-U UP TNL Information", "Redundant DL QoS Flow per TNL Information"), ("PDU SESSION RESOURCE SETUP RESPONSE", "PDU session", "Downlink TL Container", "Uplink TL Container"),
  ("PDU SESSION RESOURCE SETUP RESPONSE", "PDU session", "PDU Set QoS Parameters", "PDU Set based Handling Indicator"), ("PDU SESSION RESOURCE SETUP RESPONSE", "PDU session", "DL PDU Set Information Marking Support Indication", "PDU Set based Handling Indicator"),
  ("PDU SESSION RESOURCE MODIFY RESPONSE", "PDU session", "PDU Set QoS Parameters", "PDU Set based Handling Indicator"), ("PDU SESSION RESOURCE MODIFY RESPONSE", "PDU session", "DL PDU Set Information Marking Support Indication", "PDU Set based Handling Indicator"),
  ("PDU SESSION RESOURCE MODIFY RESPONSE", "QoS flow", "UL NG-U UP TNL Information", "DL NG-U UP TNL Information"), ("PDU SESSION RESOURCE MODIFY RESPONSE", "QoS flow", "Downlink TL Container", "Uplink TL Container"),
  ("PDU SESSION RESOURCE RELEASE RESPONSE", "QoS flow", "Downlink TL Container", "Uplink TL Container")]

abbrev includesTheReplyDue : Rule ReplyDue where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ (x.response, x.about, x.received, x.reply) ∈ repliesDue
  demands x := x.included = true
  respected := ⟨setup.response, "PDU session", "Downlink TL Container", "Uplink TL Container", true, true⟩
  broken := ⟨setup.response, "PDU session", "Downlink TL Container", "Uplink TL Container", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Where the IEs of QoS flows are: the list of the request and that of the response. -/
def flowLists (p : SessionProcedure) : String × String := if p == release then ("QoS Flow Additional Information List", "QoS Flow Additional Information List") else ("QoS Flow Add or Modify Request List", "QoS Flow Add or Modify Response List")
def includesTheReplyDue.watch : Watch includesTheReplyDue where
  read := observe fun m => [setup, modify, release].flatMap fun p => match m.answer p with
    | some (q, r) => (r.message.sessionsIn p.okList).eraseDups.flatMap fun s =>
        let asked := p.asked q.message s; let t := (p.answered r.message s).getD []
        (repliesDue.filter (·.1 == p.response)).flatMap fun (_, about, received, reply) =>
          if about == "PDU session" then
            let is := if received == "PDU Set QoS Parameters" then (p.askedFlows q.message s).any fun (_, i) => has (qosOf i) received else
              if received == "DL PDU Set Information Marking Support Indication" then wordIn asked received == some "true" else has asked received
            if is then [⟨p.response, about, received, reply, m.supports r.source received, has t reply⟩] else []
          else each (itemsIn asked (flowLists p).1) fun i => (numberIn i "QoS Flow Identifier").bind fun f =>
            if has i received && (p == release || (flowsIn t (flowLists p).2).contains f) then some ⟨p.response, about, received, reply, m.supports r.source received, has ((flowItem t (flowLists p).2 f).getD []) reply⟩ else none
    | none => []

/-- A QoS flow set up or modified, whose Burst Arrival Time IE is or is not in the TSC Assistance Information Uplink IE of the request, and the AN Packet Delay Budget Uplink IE for it in the response.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure DelayBudgetReport where
  response : String
  burstArrivalTime : Bool
  included : Bool
deriving DecidableEq

abbrev mayReportAnDelayBudget : Rule DelayBudgetReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.burstArrivalTime = true
  demands x := x.included = true
  respected := ⟨setup.response, true, true⟩
  broken := ⟨setup.response, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportAnDelayBudget.watch : Watch mayReportAnDelayBudget where
  read := observe fun m => [setup, modify].flatMap fun p => match m.answer p with
    | some (q, r) => (r.message.sessionsIn p.okList).flatMap fun s => let t := (p.answered r.message s).getD []
        each (p.askedFlows q.message s) fun (f, i) => if (p.flowsOk t).contains f then
          some ⟨p.response, has (partsIn (partsIn i "TSC Traffic Characteristics") "TSC Assistance Information Uplink") "Burst Arrival Time", has ((flowItem t (if p == setup then "QoS Flow TSC List" else "QoS Flow Add or Modify Response List") f).getD []) "AN Packet Delay Budget Uplink"⟩ else none
    | none => []

/-- A PDU session set up, for a handover too, whose redundancy requirement is fulfilled using a secondary NG-RAN node, with the Global RAN Node ID of this node and the one that the response transfer has.
From: 38.413 8.2.1.2, 38.413 8.4.2.2 -/
structure SecondaryNodeReport where
  type : String
  supported : Bool
  secondary : Ie
  reported : Option Ie
deriving DecidableEq

abbrev reportsSecondaryNode : Rule SecondaryNodeReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.type = "ethernet" ∧ x.supported = true
  demands x := x.reported = some x.secondary
  respected := ⟨"ethernet", true, num "Global RAN Node ID of Secondary NG-RAN Node" 2, some (num "Global RAN Node ID of Secondary NG-RAN Node" 2)⟩
  broken := ⟨"ethernet", true, num "Global RAN Node ID of Secondary NG-RAN Node" 2, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsSecondaryNode.watch : Watch reportsSecondaryNode where
  read := observe fun m => [setup, handover].flatMap fun p => match m.result p with
    | some (q, r) => each (r.message.sessionsIn p.okList) fun s => ((m.was.since q.number "redundancy by a secondary node" (some s)).bind (·.ies.head?)).bind fun i => (wordIn (p.asked q.message s) "PDU Session Type").map fun w =>
        let name := "Global RAN Node ID of Secondary NG-RAN Node"; ⟨w, m.supports r.source name, i, get ((p.answered r.message s).getD []) name⟩
    | none => []

/-- The location information of the UE in a message of the NG-RAN node.
From: 38.413 8.2.1.2, 38.413 8.2.2.2, 38.413 8.2.3.2, 38.413 8.2.4.2, 38.413 8.2.5.2 -/
structure LocationReport where
  message : String
  supported : Bool
  included : Bool
deriving DecidableEq

abbrev reportsUserLocation : Rule LocationReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ x.message ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE RELEASE RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE NOTIFY", "PDU SESSION RESOURCE MODIFY INDICATION"]
  demands x := x.included = true
  respected := ⟨setup.response, true, true⟩
  broken := ⟨notify.request, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsUserLocation.watch : Watch reportsUserLocation where
  read := observe fun m => each [setup.response, release.response, modify.response, notify.request, indication.request] fun x => (m.sending x).map fun s => ⟨x, m.supports s.source "User Location Information", has s.message.ies "User Location Information"⟩

/-! ## From the AMF to the SMF -/

/-- An IE that the AMF receives for a PDU session, what it passes on, and to whom. `smf`: the SMF associated with the PDU session. `passed`: the SMF to which it passes it and the content, `none` if it does not.
From: 38.413 8.2.1.2, 38.413 8.2.3.2, 38.413 8.2.4.2, 38.413 8.2.5.2, 38.413 8.3.1.2, 38.413 8.3.1.3, 38.413 8.4.1.2, 38.413 8.4.2.2, 38.413 8.4.4.2 -/
structure TransferToSmf where
  message : String
  received : Ie
  smf : String
  passed : Option (String × Ie)
deriving DecidableEq

/-- The AMF transfers the IE transparently, unchanged, to the SMF associated with the PDU session. -/
abbrev amfTransfersToSmf : Rule TransferToSmf where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.message ∈ ["INITIAL CONTEXT SETUP RESPONSE", "INITIAL CONTEXT SETUP FAILURE", "PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE NOTIFY", "PDU SESSION RESOURCE MODIFY INDICATION", "HANDOVER REQUIRED", "HANDOVER REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST"]
  demands x := x.passed = some (x.smf, x.received)
  respected := ⟨notify.request, group notify.transfer [], "SMF1", some ("SMF1", group notify.transfer [])⟩
  broken := ⟨notify.request, group notify.transfer [], "SMF1", some ("SMF2", group notify.transfer [])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The transfers that go to the SMF: the message, its list of PDU sessions and the name of the IE. -/
def toSmf : List (String × String × String) := [setup, modify, handover].flatMap (fun p => [(p.response, p.okList, p.okTransfer), (p.response, p.failedList, p.failedTransfer)]) ++
  [(contextSetup.response, setup.okList, setup.okTransfer), (contextSetup.response, setup.failedList, setup.failedTransfer), (contextSetupFailed.response, setup.failedList, setup.failedTransfer)] ++
  [(notify.request, notify.list, notify.transfer), (notify.request, notify.failedList, notify.failedTransfer), (indication.request, indication.list, indication.transfer),
    (handoverRequired, preparation.list, preparation.transfer), (pathSwitchRequest, pathSwitch.list, pathSwitch.transfer)]
def amfTransfersToSmf.watch : Watch amfTransfersToSmf where
  read := observe fun m => match m.telling "transfers" with
    | some (n, a) => match a.session, a.ies.head? with
      | some s, some i => each toSmf fun (message, list, name) => if name != i.name then none else ((m.was.sent message).filter (·.target == n)).bind fun x => ((x.message.sessionItem? list s).bind (get · name)).bind fun received =>
            ((m.was.session s).told.find? (·.2.what == "SMF")).map fun (_, b) => ⟨message, received, b.detail, if a.yes then some (a.detail, i) else none⟩
      | _, _ => []
    | none => []

end FiveG.Ngap
