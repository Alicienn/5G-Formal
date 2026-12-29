import FiveG.Ngap.Mobility

/-! When the messages about the mobility of the UE (38.413 8.4) are sent, which one answers, and what a node does with the packets of a DRB after a status transfer. -/
namespace FiveG.Ngap

/-! ## Handover Preparation -/

/-- A HANDOVER REQUIRED. `ongoing`: another Handover Preparation procedure is ongoing for the UE: its HANDOVER REQUIRED has no answer yet, and the source NG-RAN node has not initiated its cancellation.
From: 38.413 8.4.1.1 -/
structure PreparationStarted where
  ongoing : Bool
deriving DecidableEq

/-- There is only one Handover Preparation procedure ongoing at the same time for a UE. -/
abbrev onePreparationAtATime : Rule PreparationStarted where
  sources := [⟨"38.413", "8.4.1.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.ongoing = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onePreparationAtATime.watch : Watch onePreparationAtATime where
  read := observe fun m => match m.sending handoverRequired with | some _ => [⟨(m.was.waiting handoverRequired [handoverCommand, preparationFailure, handoverCancel]).isSome⟩] | none => []

/-- The source NG-RAN node received a request of an AMF initiated PDU session management procedure after its HANDOVER REQUIRED and before the end of the preparation, and has had the time that it needs. `cancelled`: it has initiated the Handover Cancellation since; `acknowledged`: this one is completed; `continues`: the node continues the procedure of the AMF after that.
`terminated`: it has terminated the procedure of the AMF with its response message, without a cancellation; `goesOn`: it continues with the handover procedure after that.
From: 38.413 8.4.1.2 -/
structure ProceduresMeeting where
  cancelled : Bool
  acknowledged : Bool
  continues : Bool
  terminated : Bool
  goesOn : Bool
deriving DecidableEq

/-- The node cancels the handover preparation, and continues the procedure of the AMF once the cancellation is completed; or it terminates the procedure of the AMF and continues with the handover. The causes are in the rule about the appropriate cause. -/
abbrev choosesBetweenProcedures : Rule ProceduresMeeting where
  sources := [⟨"38.413", "8.4.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := (x.cancelled = true ∧ (x.acknowledged = true → x.continues = true)) ∨ (x.cancelled = false ∧ x.terminated = true ∧ x.goesOn = true)
  respected := ⟨true, true, true, false, false⟩
  broken := ⟨false, false, false, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The last request of the AMF for PDU sessions that reached the source NG-RAN node while the preparation was ongoing, with its procedure and the number of the HANDOVER REQUIRED. -/
def UeView.metInPreparation (u : UeView) (n : String) : Option (SessionProcedure × SentMessage × Nat) := (u.sent handoverRequired).bind fun q => if q.source != n then none else [setup, modify, release].findSome? fun p =>
  (u.sent p.request).bind fun s => if s.target == n && q.number < s.number && [handoverCommand, preparationFailure, handoverCancel].all fun x => u.sentAt x < q.number || s.number < u.sentAt x then some (p, s, q.number) else none
def choosesBetweenProcedures.watch : Watch choosesBetweenProcedures where
  read := observe fun m => match m.telling "settled" with
    | none => []
    | some (n, _) => ((m.was.metInPreparation n).map fun (p, s, _) =>
        let cancel := m.was.sentAt handoverCancel; let cancelled := s.number < cancel; let done := m.was.sentAt cancelAcknowledge; let answered := m.was.sentAt p.response
        ⟨cancelled, cancelled && cancel < done, m.was.isSo done "it continues the PDU session management procedure of the AMF" == some true, !cancelled && s.number < answered, m.was.isSo answered "it continues with the handover procedure" == some true⟩).toList

/-- The timer TNGRELOCprep has expired in the source NG-RAN node, which has then had the time that it needs. `answered`: the AMF had responded to the HANDOVER REQUIRED before. `cause`: that of the HANDOVER CANCEL sent since, `none` if there is no such message; `fitting`: the causes that are appropriate for the expiry.
From: 38.413 8.4.1.3 -/
structure PreparationExpiry where
  answered : Bool
  cause : Option String
  fitting : List String
deriving DecidableEq

/-- Without a response before the expiry, the source NG-RAN node should cancel the preparation, with the appropriate cause. -/
abbrev cancelsAtExpiry : Rule PreparationExpiry where
  sources := [⟨"38.413", "8.4.1.3"⟩]
  strength := .should
  actors := ["NG-RAN node"]
  applies x := x.answered = false
  demands x := ∃ c ∈ x.fitting, x.cause = some c
  respected := ⟨false, some "TNGRELOCprep expiry", ["TNGRELOCprep expiry"]⟩
  broken := ⟨false, none, ["TNGRELOCprep expiry"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancelsAtExpiry.watch : Watch cancelsAtExpiry where
  read := observe fun m => match m.telling "settled", m.was.act "timer" none none "TNGRELOCprep", m.was.sent handoverRequired with
    | some (n, _), some (k, a), some q => if a.yes || q.source != n || k < q.number then [] else
        [⟨[handoverCommand, preparationFailure].any fun x => q.number < m.was.sentAt x && m.was.sentAt x < k, ((m.was.sent handoverCancel).filter (k < ·.number)).bind fun s => wordIn s.message.ies "Cause",
          ((m.was.since k "causes that fit").map fun f => f.ies.filterMap (·.word?)).getD ["TNGRELOCprep expiry"]⟩]
    | _, _, _ => []

/-! ## Handover Resource Allocation -/

/-- The target NG-RAN node answers a HANDOVER REQUEST that, for this reason, it cannot accept.
From: 38.413 8.4.2.4 -/
structure ImpossibleHandover where
  reason : String
  answer : String
deriving DecidableEq

/-- What makes a handover impossible: the serving PLMN cannot be determined, neither by the Mobility Restriction List IE, which is absent, nor otherwise; the target cell does not support the serving PLMN of this IE; the Allowed PNI-NPN List IE in it, or its Serving PLMN IE and Serving NID IE, do not allow access to the cell of the Target Cell ID IE. -/
def reasonsToReject : List String := ["serving PLMN not determined", "serving PLMN not supported by the target cell", "Allowed PNI-NPN List without the target cell", "Serving PLMN and Serving NID without the target cell"]

/-- The target NG-RAN node rejects the procedure with the HANDOVER FAILURE. Its cause is in the rule about the appropriate cause. -/
abbrev rejectsImpossibleHandover : Rule ImpossibleHandover where
  sources := [⟨"38.413", "8.4.2.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.reason ∈ reasonsToReject
  demands x := x.answer = "HANDOVER FAILURE"
  respected := ⟨"serving PLMN not determined", handoverFailure⟩
  broken := ⟨"Allowed PNI-NPN List without the target cell", handoverAcknowledge⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsImpossibleHandover.watch : Watch rejectsImpossibleHandover where
  read := observe fun m => [handoverAcknowledge, handoverFailure].flatMap fun x => match m.sending x, m.was.pending handover with
    | some _, some q => let name := "Mobility Restriction List"; let l := partsIn q.message.ies name; let given := has q.message.ies name; let not (fact : String) := m.was.isSo q.number fact == some false
      each [(!given && not "the serving PLMN can be determined without the Mobility Restriction List", "serving PLMN not determined"), (given && not "the target cell supports the serving PLMN", "serving PLMN not supported by the target cell"),
        (anywhere "Allowed PNI-NPN List" 6 l && not "the Allowed PNI-NPN List allows access to the target cell", "Allowed PNI-NPN List without the target cell"),
        (has l "Serving PLMN" && anywhere "Serving NID" 6 l && not "the serving PLMN and NID allow access to the target cell", "Serving PLMN and Serving NID without the target cell")] fun (b, reason) => if b then some ⟨reason, x⟩ else none
    | _, _ => []

/-- A PDU session admitted in a HANDOVER REQUEST ACKNOWLEDGE, and whether the target NG-RAN node had allocated the resources for it when it sent the message.
From: 38.413 8.4.2.2 -/
structure AdmittedSession where
  allocated : Bool
deriving DecidableEq

/-- The HANDOVER REQUEST ACKNOWLEDGE comes after the resources for the admitted PDU sessions have been allocated. -/
abbrev acknowledgesAfterAllocation : Rule AdmittedSession where
  sources := [⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.allocated = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesAfterAllocation.watch : Watch acknowledgesAfterAllocation where
  read := observe fun m => match m.result handover with
    | some (q, r) => each (r.message.sessionsIn handover.okList) fun k => (m.was.says q.number "has resources" (some k)).map fun b => ⟨b⟩
    | none => []

/-- An MBS session that the UE has joined, or that the MBS Active Session Information Source to Target List IE of the HANDOVER REQUEST has. `listed`: it is in this list. `active`: the target NG-RAN node considers it as active.
From: 38.413 8.4.2.2 -/
structure MbsSessionKnown where
  supported : Bool
  listed : Bool
  active : Bool
deriving DecidableEq

/-- If the list is there, the target NG-RAN node assumes that the MBS sessions in it are active, and that those that the UE has joined and that are not in it are inactive. -/
abbrev knowsActiveMbsSessions : Rule MbsSessionKnown where
  sources := [⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.active = x.listed
  respected := ⟨true, false, false⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knowsActiveMbsSessions.watch : Watch knowsActiveMbsSessions where
  read := observe fun m => match m.telling "considers the MBS session active", m.was.sent handoverRequest with
    | some (n, a), some q => let name := "MBS Active Session Information Source to Target List"; let c := sourceContainer q.message
      if q.target != n || !has c name then [] else (a.ies.head?).toList.map fun i => ⟨m.supports n name, (itemsIn c name).any fun x => get x "MBS Session ID" == some i, a.yes⟩
    | _, _ => []

/-! ## Handover Notification and Handover Success -/

/-- The UE and the target NG-RAN node, when this one sends the HANDOVER NOTIFY, or once it has had the time that it needs. `completed`: the UE has been identified in the target cell and the handover has been successfully completed. `notified`: the node has sent the message.
From: 38.413 8.4.3.2 -/
structure ArrivalNotified where
  completed : Bool
  notified : Bool
deriving DecidableEq

/-- The target NG-RAN node sends the HANDOVER NOTIFY when this is so, and not before. -/
abbrev notifiesTheArrival : Rule ArrivalNotified where
  sources := [⟨"38.413", "8.4.3.1"⟩, ⟨"38.413", "8.4.3.2"⟩, ⟨"38.413", "9.2.3.7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.notified = x.completed
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesTheArrival.watch : Watch notifiesTheArrival where
  read := observe fun m => let request := m.was.sent handoverRequest
    match m.sending handoverNotify, m.telling "settled", request.bind fun q => m.was.isSo q.number "the UE is identified in the target cell and the handover is completed" with
    | some _, _, some b => [⟨b, true⟩]
    | _, some (n, _), some b => if request.any (·.target == n) then [⟨b, m.was.sentAt handoverRequest < m.was.sentAt handoverNotify⟩] else []
    | _, _, _ => []

/-- A HANDOVER NOTIFY with the Notify Source NG-RAN Node IE, once the AMF has had the time that it needs. `informed`: it has sent the HANDOVER SUCCESS to the source NG-RAN node since.
From: 38.413 8.4.3.2, 38.413 8.4.8.2 -/
structure SourceInformed where
  supported : Bool
  informed : Bool
deriving DecidableEq

/-- The AMF notifies the source NG-RAN node, with the HANDOVER SUCCESS, that the UE has successfully accessed the target. -/
abbrev informsTheSource : Rule SourceInformed where
  sources := [⟨"38.413", "8.4.3.2"⟩, ⟨"38.413", "8.4.8.1"⟩, ⟨"38.413", "8.4.8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.supported = true
  demands x := x.informed = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsTheSource.watch : Watch informsTheSource where
  read := observe fun m => match m.telling "settled", m.was.sent handoverNotify, m.was.sent handoverRequired with
    | some (n, _), some s, some q => let ie := "Notify Source NG-RAN Node"
      if s.target != n || !has s.message.ies ie then [] else [⟨m.supports n ie, (m.was.sent handoverSuccess).any fun r => s.number < r.number && r.target == q.source⟩]
    | _, _, _ => []

/-! ## Path Switch Request -/

/-- A PDU session in the PDU Session Resource to be Switched in Downlink List IE of a PATH SWITCH REQUEST, how often its ID is in this list, and the answer of the AMF.
From: 38.413 8.4.4.4 -/
structure SessionSwitched where
  timesListed : Nat
  answer : String
deriving DecidableEq

/-- If several PDU Session IDs of the list have the same value, the AMF answers with the PATH SWITCH REQUEST FAILURE. -/
abbrev repeatedSessionFailsPathSwitch : Rule SessionSwitched where
  sources := [⟨"38.413", "8.4.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := 2 ≤ x.timesListed
  demands x := x.answer = "PATH SWITCH REQUEST FAILURE"
  respected := ⟨2, pathSwitchFailure⟩
  broken := ⟨2, pathSwitchAcknowledge⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatedSessionFailsPathSwitch.watch : Watch repeatedSessionFailsPathSwitch where
  read := observe fun m => pathSwitch.answers.flatMap fun x => match m.sending x, m.was.pending pathSwitch with
    | some _, some q => let l := q.message.sessionsIn pathSwitch.list; l.eraseDups.map fun k => ⟨l.count k, x⟩
    | _, _ => []

/-- A PDU session, or a QoS flow, for which the NG-RAN node could not accept QoS parameters of a PATH SWITCH REQUEST ACKNOWLEDGE, once it has had the time that it needs. `notified`: it has sent a PDU SESSION RESOURCE NOTIFY for the PDU session since.
From: 38.413 8.4.4.2 -/
structure ParametersRefused where
  supported : Bool
  notified : Bool
deriving DecidableEq

/-- The NG-RAN node, if it supports this, sends the PDU SESSION RESOURCE NOTIFY to the AMF. -/
abbrev notifiesRefusedParameters : Rule ParametersRefused where
  sources := [⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.notified = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesRefusedParameters.watch : Watch notifiesRefusedParameters where
  read := observe fun m => match m.telling "settled", m.was.sent pathSwitchAcknowledge with
    | some (n, _), some q => if q.target != n then [] else m.was.sessions.toList.flatMap fun (k, v) => (v.told.filter fun (i, a) => q.number < i && a.what == "becomes" && a.detail == "update not accepted").map fun (i, _) =>
        ⟨m.supports n "notification of parameters not accepted", (m.was.sent notify.request).any fun s => i < s.number && (s.message.sessionsIn notify.list).contains k⟩
    | _, _ => []

/-! ## Status transfers -/

/-- An UPLINK RAN STATUS TRANSFER, and the source NG-RAN node when it sends it.
From: 38.413 8.4.6.2 -/
structure RanStatusSent where
  numberingStopped : Bool
  frozen : Bool
deriving DecidableEq

/-- The source NG-RAN node has then stopped assigning PDCP-SNs to downlink SDUs, and considers the transmitter and receiver status to be frozen. -/
abbrev sendsStatusWhenFrozen : Rule RanStatusSent where
  sources := [⟨"38.413", "8.4.6.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.numberingStopped = true ∧ x.frozen = true
  respected := ⟨true, true⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsStatusWhenFrozen.watch : Watch sendsStatusWhenFrozen where
  read := observe fun m => match m.sending uplinkStatus with
    | some _ => let start := m.was.sentAt handoverRequired
      match m.was.isSo start "it has stopped assigning PDCP-SNs to downlink SDUs", m.was.isSo start "the transmitter and receiver status is frozen" with | some a, some b => [⟨a, b⟩] | _, _ => []
    | none => []

/-- An UPLINK RAN EARLY STATUS TRANSFER, and the handover for which it is sent. `served`: during a DAPS handover, the source NG-RAN node considers at least one DRB to be served by the source and the target simultaneously. `timeBased`: it has initiated a handover preparation with a time-based trigger condition.
From: 38.413 8.4.9.1, 38.413 8.4.9.2 -/
structure EarlyStatusSent where
  served : Bool
  timeBased : Bool
deriving DecidableEq

/-- The message is sent in one of these two cases. -/
abbrev sendsEarlyStatusInItsCase : Rule EarlyStatusSent where
  sources := [⟨"38.413", "8.4.9.1"⟩, ⟨"38.413", "8.4.9.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.served = true ∨ x.timeBased = true
  respected := ⟨false, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsEarlyStatusInItsCase.watch : Watch sendsEarlyStatusInItsCase where
  read := observe fun m => match m.sending uplinkEarlyStatus with
    | some _ => let start := m.was.sentAt handoverRequired; let served := m.was.numbersOf start "DRBs are served by the source and the target simultaneously"; let timeBased := m.was.isSo start "the handover preparation has a time-based trigger condition"
      if served.isNone && timeBased.isNone then [] else [⟨served.any (!·.isEmpty), timeBased == some true⟩]
    | none => []

/-- What the target NG-RAN node does, or not, with a packet of a DRB after a DOWNLINK RAN STATUS TRANSFER, or a DOWNLINK RAN EARLY STATUS TRANSFER. `prepared`: a handover of the UE is prepared at the node; `fullConfiguration`: the node uses Full Configuration for it. `count`: the COUNT of the packet; `limit`: for the first message the UL COUNT Value IE of the DRB, for the second one the DISCARD DL COUNT Value IE.
The text compares the PDCP-SN of an uplink packet with the UL COUNT Value; the comparison here is between two COUNT values, so that the order holds when the PDCP-SN starts again from 0.
From: 38.413 8.4.7.2, 38.413 8.4.10.2 -/
structure PacketHandled where
  message : String
  prepared : Bool
  fullConfiguration : Bool
  action : String
  count : Nat
  limit : Nat
  done : Bool
deriving DecidableEq

/-- An uplink packet below the UL COUNT Value is not delivered; a forwarded downlink SDU below the DISCARD DL COUNT Value is not transmitted to the UE, and is discarded if its transmission was not attempted. -/
abbrev dropsPacketsBelowTheCount : Rule PacketHandled where
  sources := [⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.4.10.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.prepared = true ∧ x.count < x.limit ∧ ((x.message = "DOWNLINK RAN STATUS TRANSFER" ∧ x.fullConfiguration = false ∧ x.action = "delivers the uplink packet") ∨
    (x.message = "DOWNLINK RAN EARLY STATUS TRANSFER" ∧ x.action ∈ ["transmits the forwarded downlink SDU", "discards the forwarded downlink SDU"]))
  demands x := x.done = (x.action == "discards the forwarded downlink SDU")
  respected := ⟨downlinkEarlyStatus, true, false, "discards the forwarded downlink SDU", 7, 9, true⟩
  broken := ⟨downlinkStatus, true, false, "delivers the uplink packet", 7, 9, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- A COUNT value: a number, or the PDCP-SN and the HFN that make it, the PDCP-SN with 12 or 18 bits. -/
def countIn (status : List Ie) (name : String) : Option Nat := (get status name).bind fun i => i.number?.orElse fun _ =>
  match numberIn i.parts "PDCP SN Length 12", numberIn i.parts "HFN for PDCP SN Length 12", numberIn i.parts "PDCP SN Length 18", numberIn i.parts "HFN for PDCP SN Length 18" with
  | some n, some h, _, _ => some (h * 4096 + n)
  | _, _, some n, some h => some (h * 262144 + n)
  | _, _, _, _ => none
def dropsPacketsBelowTheCount.watch : Watch dropsPacketsBelowTheCount where
  read := observe fun m => match m.telling "handles a packet" with
    | none => []
    | some (n, a) => let (message, status, limit) := if a.detail == "delivers the uplink packet" then (downlinkStatus, statusOf, "UL COUNT Value") else (downlinkEarlyStatus, earlyStatusOf, "DISCARD DL COUNT Value")
      (((m.was.sent message).filter (·.target == n)).bind fun s => ((status s.message).lookup (a.numbers.getD 0 0)).bind fun l => (countIn l limit).map fun c =>
        ⟨message, m.was.preparedAt n || m.was.relocatedTo == some n, m.was.isSo (m.was.sentAt handoverRequest) "it uses Full Configuration for the handover" == some true, a.detail, a.numbers.getD 1 0, c, a.yes⟩).toList

end FiveG.Ngap
