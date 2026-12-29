import FiveG.Ngap.Results

/-! How existing PDU sessions change: modification by the core (38.413 8.2.3), notification (8.2.4) and modification indication (8.2.5). -/
namespace FiveG.Ngap

/-! ## NG-U transport bearers -/

/-- The Redundant QoS Flow Indicators that a modification request gives to the QoS flows of a PDU session (`none`: a flow without one), and what the node then does.
From: 38.413 8.2.3.2 -/
structure RedundancyIndicators where
  supported : Bool
  indicators : List (Option String)
  transmitsRedundantly : Bool
  hasRedundantTunnel : Bool
deriving DecidableEq

abbrev stopsRedundantTransmission : Rule RedundancyIndicators where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ x.indicators ≠ [] ∧ ∀ i ∈ x.indicators, i = some "false"
  demands x := x.transmitsRedundantly = false ∧ x.hasRedundantTunnel = false
  respected := ⟨true, [some "false", some "false"], false, false⟩
  broken := ⟨true, [some "false", some "false"], false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsRedundantTransmission.watch : Watch stopsRedundantTransmission where
  read := observe fun m => match m.telling? "redundant transmission" [modify] with
    | some (n, a, s, p, r) => let given := (p.askedFlows r.message s).map fun (f, i) => (f, wordIn i "Redundant QoS Flow Indicator")
        [⟨m.supports n "Redundant QoS Flow Indicator", given.map (·.2) ++ ((m.was.session s).flows.filter fun f => !given.any (·.1 == f)).map fun _ => none, a.numbers.getD 0 0 == 1, a.numbers.getD 1 0 == 1⟩]
    | none => []

/-- An NG-U transport bearer that the UL NG-U UP TNL Modify List IE of a request identifies by its DL endpoint. `redundant`: the item does it with the Redundant UL and the Redundant DL NG-U UP TNL Information IEs. `given`: the UL endpoint in the item. `used`: the one to which the node now sends the uplink data of this bearer.
From: 38.413 8.2.3.2 -/
structure UplinkUpdate where
  redundant : Bool
  supported : Bool
  given : Nat
  used : Nat
deriving DecidableEq

/-- The uplink transport layer information of the bearer is updated; for the redundant transmission, if supported. -/
abbrev updatesUplinkEndpoint : Rule UplinkUpdate where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.redundant = false ∨ x.supported = true
  demands x := x.used = x.given
  respected := ⟨false, true, 101, 101⟩
  broken := ⟨false, true, 101, 100⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesUplinkEndpoint.watch : Watch updatesUplinkEndpoint where
  read := observe fun m => match m.telling? "sends uplink data" [modify] with
    | some (n, a, s, p, r) => (itemsIn (p.asked r.message s) "UL NG-U UP TNL Modify List").flatMap fun i => each [(false, "DL NG-U UP TNL Information", "UL NG-U UP TNL Information"), (true, "Redundant DL NG-U UP TNL Information", "Redundant UL NG-U UP TNL Information")] fun (red, dl, ul) =>
        if numberIn i dl == some (a.numbers.getD 0 0) then (numberIn i ul).map fun u => ⟨red, m.supports n "Redundant UL NG-U UP TNL Information", u, a.numbers.getD 1 0⟩ else none
    | none => []

/-- An NG-U transport bearer of a PDU session after a change of its QoS flows by this message. `bearers`: how many the session had. `flowsLeft`: the QoS flows that the bearer still has. `removed`: the node considers that it is removed. `available`: it considers its NG-U UP TNL information available again.
From: 38.413 8.2.3.2, 38.413 8.2.4.2, 38.413 8.2.5.2 -/
structure BearerAfterChange where
  message : String
  bearers : Nat
  flowsLeft : List Nat
  removed : Bool
  available : Bool
deriving DecidableEq

/-- The NG-RAN node and the 5GC consider a bearer without QoS flows as removed: after a modification request or a modification indication if the session had more than one, and after a notification. -/
abbrev emptyBearerIsRemoved : Rule BearerAfterChange where
  sources := [⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "SMF"]
  applies x := x.flowsLeft = [] ∧ (x.message = "PDU SESSION RESOURCE NOTIFY" ∨ (2 ≤ x.bearers ∧ (x.message = "PDU SESSION RESOURCE MODIFY REQUEST" ∨ x.message = "PDU SESSION RESOURCE MODIFY INDICATION")))
  demands x := x.removed = true ∧ x.available = true
  respected := ⟨modify.request, 2, [], true, true⟩
  broken := ⟨modify.request, 2, [], true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyBearerIsRemoved.watch : Watch emptyBearerIsRemoved where
  read := observe fun m => match m.telling "considers the bearer removed" with
    | some (_, a) => match a.session.bind fun s => (m.was.session s).change.map (s, ·) with
      | some (s, c) =>
        let e := a.numbers.getD 0 0
        let refused := c.message == indication.request && ((m.was.sent indication.request).bind fun q => m.was.outcome indication q s) != some true || c.message == modify.request && ((m.was.sent modify.request).bind fun q => m.was.outcome modify q s) == some false
        if refused then [] else match c.before.lookup e with
          | some l => if l.isEmpty then [] else [⟨c.message, c.before.length, (c.after_.lookup e).getD [], a.numbers.getD 1 0 == 1, a.numbers.getD 2 0 == 1⟩]
          | none => []
      | none => []
    | none => []

/-- A modification response that gives new DL transport layer addresses for a PDU session, in this IE. `mapping`: it also gives the corresponding UL transport layer addresses.
From: 38.413 8.2.3.2 -/
structure AddressMapping where
  addresses : String
  mapping : Bool
deriving DecidableEq

abbrev mayIndicateMapping : Rule AddressMapping where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.addresses ∈ ["DL NG-U UP TNL Information", "Additional NG-U UP TNL Information", "Additional Redundant NG-U UP TNL Information"]
  demands x := x.mapping = true
  respected := ⟨"DL NG-U UP TNL Information", true⟩
  broken := ⟨"DL NG-U UP TNL Information", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateMapping.watch : Watch mayIndicateMapping where
  read := observe fun m => match m.sending modify.response with
    | some r => (r.message.sessionsIn modify.okList).flatMap fun s => let t := (modify.answered r.message s).getD []
        each ["DL NG-U UP TNL Information", "Additional NG-U UP TNL Information", "Additional Redundant NG-U UP TNL Information"] fun x => if has t x then
          some ⟨x, if x == "DL NG-U UP TNL Information" then has t "UL NG-U UP TNL Information" else (itemsIn t x).all (has · "UL NG-U UP TNL Information")⟩ else none
    | none => []

/-! ## A failure of the user plane -/

/-- What the node decides after a User Plane Failure Indication IE for a PDU session: "notify" (trigger the PDU Session Resource Notify procedure to release the tunnel and its QoS flows), "move" (trigger the PDU Session Resource Modify Indication procedure to move the QoS flows to the other existing tunnel),
"replace" (establish a new NG-U tunnel in the place of the failed one), or "" for none of them.
From: 38.413 8.2.3.2 -/
structure FailureDecision where
  supported : Bool
  decision : String
deriving DecidableEq

abbrev reactsToTunnelFailure : Rule FailureDecision where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.decision ∈ ["notify", "move", "replace"]
  respected := ⟨true, "replace"⟩
  broken := ⟨true, ""⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactsToTunnelFailure.watch : Watch reactsToTunnelFailure where
  read := observe fun m => match m.telling? "answers the failure" [modify] with
    | some (n, a, s, p, r) => if has (p.asked r.message s) "User Plane Failure Indication" then [⟨m.supports n "User Plane Failure Indication", a.detail⟩] else []
    | none => []

/-- The transfer of a modification response after a User Plane Failure Indication IE, for the same decisions. `report`: its User Plane Failure Indication Report IE. `newAddress`: it has a new DL transport layer address.
From: 38.413 8.2.3.2 -/
structure FailureReport where
  decision : String
  report : Option String
  newAddress : Bool
deriving DecidableEq

/-- The report says what the node does, and with a new tunnel its DL address is included. -/
abbrev reportsFailureDecision : Rule FailureReport where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.decision ∈ ["notify", "move", "replace"]
  demands x := if x.decision = "notify" then x.report = some "QoS flows and tunnel to be released" else if x.decision = "move" then x.report = some "QoS flows to be moved" else x.report = some "new transport address allocated" ∧ x.newAddress = true
  respected := ⟨"replace", some "new transport address allocated", true⟩
  broken := ⟨"notify", some "QoS flows to be moved", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsFailureDecision.watch : Watch reportsFailureDecision where
  read := observe fun m => match m.answer modify with
    | some (q, r) => each (r.message.sessionsIn modify.okList) fun s => if !has (modify.asked q.message s) "User Plane Failure Indication" then none else
        let told := (m.was.session s).told.find? fun (n, a) => a.what == "answers the failure" && q.number < n
        let t := (modify.answered r.message s).getD []
        told.map fun (_, a) => ⟨a.detail, wordIn t "User Plane Failure Indication Report", has t "DL NG-U UP TNL Information" || has t "Additional NG-U UP TNL Information"⟩
    | none => []

/-- Once the node has had the time that it needs, for the decisions "notify" and "move": whether it sent the message of the procedure for this PDU session. For "replace": `uplink` is where it sends the uplink data of the new tunnel, and `given` the UL NG-U UP TNL Information IE in the User Plane Failure Indication IE.
From: 38.413 8.2.3.2 -/
structure FailureFollowUp where
  decision : String
  notified : Bool
  indicated : Bool
  given : Option Nat
  uplink : Option Nat
deriving DecidableEq

abbrev carriesOutFailureDecision : Rule FailureFollowUp where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.decision ∈ ["notify", "move"] ∨ (x.decision = "replace" ∧ x.uplink ≠ none)
  demands x := if x.decision = "notify" then x.notified = true else if x.decision = "move" then x.indicated = true else x.uplink = x.given
  respected := ⟨"notify", true, false, none, none⟩
  broken := ⟨"replace", false, false, some 110, some 100⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carriesOutFailureDecision.watch : Watch carriesOutFailureDecision where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => match (m.was.sent modify.request).filter (·.target == n) with
      | some q => each (q.message.sessionsIn modify.list).eraseDups fun s => ((m.was.session s).told.find? fun (k, a) => a.what == "answers the failure" && q.number < k).map fun (_, a) =>
          let after (p : SessionProcedure) := ((m.was.sent p.request).filter fun x => q.number < x.number).any fun x => (x.message.sessionsIn p.list).contains s || p == notify && (x.message.sessionsIn p.failedList).contains s
          let fresh := ((m.was.sent modify.response).filter (q.number < ·.number)).bind fun r => (modify.answered r.message s).bind (numberIn · "DL NG-U UP TNL Information")
          ⟨a.detail, after notify, after indication, numberIn (partsIn (modify.asked q.message s) "User Plane Failure Indication") "UL NG-U UP TNL Information",
            ((m.was.session s).told.find? fun (k, b) => b.what == "sends uplink data" && q.number < k && (fresh.isNone || b.numbers.head? == fresh)).bind (·.2.numbers[1]?)⟩
      | none => []
    | none => []

/-! ## Security and configuration -/

/-- The Security Indication that the node holds for a PDU session, before and after a modification request with a Security Indication IE.
From: 38.413 8.2.3.2 -/
structure SecurityUpdate where
  supported : Bool
  before : Ie
  received : Ie
  after_ : Ie
deriving DecidableEq

def maximumRates : List String := ["Maximum Integrity Protected Data Rate Uplink", "Maximum Integrity Protected Data Rate Downlink"]
/-- What is updated is a rate received; anything else is as before. -/
def SecurityUpdate.expected (x : SecurityUpdate) (name : String) : Option Ie := if name ∈ maximumRates ∧ has x.received.parts name = true then get x.received.parts name else get x.before.parts name

/-- Only the maximum integrity protected data rates, uplink or downlink, are updated. -/
abbrev updatesOnlyMaximumRates : Rule SecurityUpdate where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := ∀ i ∈ x.before.parts ++ x.received.parts ++ x.after_.parts, get x.after_.parts i.name = x.expected i.name
  respected := ⟨true, group "Security Indication" [word "Integrity Protection Indication" "required", num "Maximum Integrity Protected Data Rate Uplink" 64], group "Security Indication" [word "Integrity Protection Indication" "not needed", num "Maximum Integrity Protected Data Rate Uplink" 100],
    group "Security Indication" [word "Integrity Protection Indication" "required", num "Maximum Integrity Protected Data Rate Uplink" 100]⟩
  broken := ⟨true, group "Security Indication" [word "Integrity Protection Indication" "required"], group "Security Indication" [word "Integrity Protection Indication" "not needed"], group "Security Indication" [word "Integrity Protection Indication" "not needed"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesOnlyMaximumRates.watch : Watch updatesOnlyMaximumRates where
  read := observe fun m => match m.telling "holds" with
    | some (n, a) => match a.session, a.ies with
      | some s, [i] => if i.name != "Security Indication" || !a.yes then [] else match m.latest [modify] n s with
        | some (p, r) => match get (p.asked r.message s) "Security Indication", (m.was.session s).security with
          | some x, some b => [⟨m.supports n "Security Indication", b, x, i⟩]
          | _, _ => []
        | none => []
      | _, _ => []
    | none => []

/-- The configuration of a PDU session, or of a QoS flow, that failed to be modified: before the request, and now.
From: 38.413 8.2.3.2 -/
structure ConfigurationAfterFailure where
  before : Nat
  now : Nat
deriving DecidableEq

abbrev fallsBackToConfiguration : Rule ConfigurationAfterFailure where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.now = x.before
  respected := ⟨1, 1⟩
  broken := ⟨1, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallsBackToConfiguration.watch : Watch fallsBackToConfiguration where
  read := observe fun m => match m.telling? "configuration" [modify] with
    | some (_, a, s, p, r) => match (m.was.session s).told.find? fun (n, b) => b.what == a.what && b.flow == a.flow && n < r.number with
      | some (_, b) => if m.was.outcome p r s a.flow == some false || m.was.outcome p r s == some false then [⟨b.numbers.headD 0, a.numbers.headD 0⟩] else []
      | none => []
    | none => []

/-! ## Notification -/

/-- An established QoS flow of which a notification tells what happened. `event`: "released", "not fulfilled" (anymore), "fulfilled" (again), or "update not accepted" (its QoS parameters were updated during the Path Switch Request procedure and the node could not accept them).
`lists`: the lists of the PDU Session Resource Notify Transfer IE in which it is. `notificationCause`: its Notification Cause IE.
From: 38.413 8.2.4.2 -/
structure FlowNotified where
  event : String
  lists : List String
  notificationCause : Option String
deriving DecidableEq

/-- The list for each event, with the values of the Notification Cause IE that say it (38.413 9.3.4.5 writes "fullfilled"). -/
def notificationLists : List (String × String × List String) := [("released", "QoS Flow Released List", []), ("not fulfilled", "QoS Flow Notify List", ["not fulfilled", "not fulfilled DL", "not fulfilled UL"]),
  ("fulfilled", "QoS Flow Notify List", ["fulfilled", "fullfilled"]), ("update not accepted", "QoS Flow Feedback List", [])]

abbrev notifiesInTheRightList : Rule FlowNotified where
  sources := [⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "9.2.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ l ∈ notificationLists, l.1 = x.event
  demands x := ∀ l ∈ notificationLists, l.1 = x.event → l.2.1 ∈ x.lists ∧ (l.2.2 ≠ [] → ∃ c ∈ l.2.2, x.notificationCause = some c)
  respected := ⟨"not fulfilled", ["QoS Flow Notify List"], some "not fulfilled"⟩
  broken := ⟨"not fulfilled", ["QoS Flow Notify List"], some "fulfilled"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesInTheRightList.watch : Watch notifiesInTheRightList where
  read := observe fun m => match m.sending notify.request with
    | some r => m.was.sessions.toList.flatMap fun (s, v) => each v.told fun (n, a) => if a.what != "becomes" || n < m.was.sentAt notify.request then none else a.flow.bind fun f =>
        if (r.message.sessionsIn notify.failedList).contains s || (m.was.since n "becomes" (some s) none "released").isSome then none else
        let t := notify.asked r.message s
        if v.told.any fun (k, b) => b.what == "becomes" && b.flow == some f && n < k then none else
        some ⟨a.detail, ["QoS Flow Released List", "QoS Flow Notify List", "QoS Flow Feedback List"].filter fun l => (flowsIn t l).contains f, (flowItem t "QoS Flow Notify List" f).bind (wordIn · "Notification Cause")⟩
    | none => []

/-- A QoS flow in the QoS Flow Notify List IE: whether it is a GBR QoS flow, and its Notification Control IE, if they are known.
From: 38.413 8.2.4.1, 38.413 8.2.4.2 -/
structure FlowInNotifyList where
  gbr : Bool
  notificationControl : Option String
deriving DecidableEq

/-- Only GBR QoS flows for which notification control is requested are notified as not fulfilled anymore or fulfilled again. -/
abbrev notifiesOnlyWithNotificationControl : Rule FlowInNotifyList where
  sources := [⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "9.2.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.gbr = true ∧ x.notificationControl = some "notification requested"
  respected := ⟨true, some "notification requested"⟩
  broken := ⟨true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesOnlyWithNotificationControl.watch : Watch notifiesOnlyWithNotificationControl where
  read := observe fun m => match m.sending notify.request with
    | some r => (r.message.sessionsIn notify.list).flatMap fun s => each (flowsIn (notify.asked r.message s) "QoS Flow Notify List") fun f => ((m.was.session s).given.lookup f).map fun i =>
        ⟨isGbrFlow m.was s f i, wordIn (partsIn (qosOf i) "GBR QoS Flow Information") "Notification Control"⟩
    | none => []

/-- What a notification can add for a QoS flow in one of its lists.
From: 38.413 8.2.4.2 -/
structure NotificationExtra where
  list : String
  notificationCause : Option String
  extra : String
  included : Bool
deriving DecidableEq

/-- For a QoS flow not fulfilled anymore, the alternative QoS parameters set that can be fulfilled and the TSC feedback; for one whose update was not accepted, a value that the node could offer. -/
abbrev mayAddToNotification : Rule NotificationExtra where
  sources := [⟨"38.413", "8.2.4.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := (x.list = "QoS Flow Notify List" ∧ x.notificationCause ∈ [some "not fulfilled", some "not fulfilled DL", some "not fulfilled UL"] ∧ x.extra ∈ ["Current QoS Parameters Set Index", "TSC Traffic Characteristics Feedback"]) ∨
    (x.list = "QoS Flow Feedback List" ∧ x.extra = "offered value")
  demands x := x.included = true
  respected := ⟨"QoS Flow Notify List", some "not fulfilled", "Current QoS Parameters Set Index", true⟩
  broken := ⟨"QoS Flow Notify List", some "not fulfilled", "Current QoS Parameters Set Index", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAddToNotification.watch : Watch mayAddToNotification where
  read := observe fun m => match m.sending notify.request with
    | some r => (r.message.sessionsIn notify.list).flatMap fun s => let t := notify.asked r.message s
        ((itemsIn t "QoS Flow Notify List").flatMap fun i => ["Current QoS Parameters Set Index", "TSC Traffic Characteristics Feedback"].map fun x => ⟨"QoS Flow Notify List", wordIn i "Notification Cause", x, has i x⟩) ++
        (itemsIn t "QoS Flow Feedback List").map fun i => ⟨"QoS Flow Feedback List", none, "offered value", has i "CN Packet Delay Budget Downlink" || has i "CN Packet Delay Budget Uplink"⟩
    | none => []

/-- A PDU session that the node released, in a notification: whether it is in the PDU Session Resource Released List IE, and the Cause IE of its PDU Session Resource Notify Released Transfer IE.
From: 38.413 8.2.4.2 -/
structure SessionReleaseNotified where
  listed : Bool
  cause : Option String
deriving DecidableEq

abbrev notifiesReleasedSession : Rule SessionReleaseNotified where
  sources := [⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "9.2.1.7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.listed = true ∧ x.cause ≠ none
  respected := ⟨true, some "Release due to NG-RAN generated reason"⟩
  broken := ⟨true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesReleasedSession.watch : Watch notifiesReleasedSession where
  read := observe fun m => match m.sending notify.request with
    | some r => let listed := r.message.sessionsIn notify.failedList
        let released := m.was.sessions.toList.filterMap fun (s, _) => if (m.was.since (m.was.sentAt notify.request) "becomes" (some s) none "released").isSome then some s else none
        (listed ++ released.filter fun s => !listed.contains s).map fun s => ⟨listed.contains s, (notify.refused r.message s).bind (wordIn · "Cause")⟩
    | none => []

/-- A PDU session or a QoS flow that the SMF learns as not fulfilled anymore from a PDU Session Resource Notify Transfer IE, and whether it initiates the release or modify procedure on the core network side.
From: 38.413 8.2.4.2 -/
structure CoreReaction where
  notFulfilled : Bool
  initiates : Bool
deriving DecidableEq

/-- The text says what the SMF "normally" does. -/
abbrev smfNormallyReacts : Rule CoreReaction where
  sources := [⟨"38.413", "8.2.4.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.notFulfilled = true
  demands x := x.initiates = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfNormallyReacts.watch : Watch smfNormallyReacts where
  read := observe fun m => match m.telling "initiates release or modify in the core", m.was.sent notify.request with
    | some (_, a), some r => match a.session with
      | some s => if !(r.message.sessionsIn notify.list).contains s then [] else
          [⟨(itemsIn (notify.asked r.message s) "QoS Flow Notify List").any fun i => (a.flow.isNone || numberIn i "QoS Flow Identifier" == a.flow) && (["not fulfilled", "not fulfilled DL", "not fulfilled UL"].map some).contains (wordIn i "Notification Cause"), a.yes⟩]
      | none => []
    | _, _ => []

/-! ## Modification indication -/

/-- An IE with DL transport layer addresses in a PDU Session Resource Modify Indication Transfer IE that the SMF accepted, and the UL transport layer address that belongs to it in the PDU Session Resource Modify Confirm Transfer IE.
From: 38.413 8.2.5.2 -/
structure UplinkAddressConfirmed where
  received : String
  included : Bool
deriving DecidableEq

def uplinkConfirmed (es : List Event) : List (Nat × UplinkAddressConfirmed) := observe (fun m => match m.answer indication with
    | some (q, r) => (r.message.sessionsIn indication.okList).flatMap fun s => let asked := indication.asked q.message s; let t := (indication.answered r.message s).getD []
        each [("DL QoS Flow per TNL Information", "UL NG-U UP TNL Information"), ("Additional DL QoS Flow per TNL Information", "Additional NG-U UP TNL Information"), ("Redundant DL QoS Flow per TNL Information", "Redundant UL NG-U UP TNL Information"),
          ("Additional Redundant DL QoS Flow per TNL Information", "Additional Redundant NG-U UP TNL Information")] fun (x, reply) => if has asked x then some ⟨x, has t reply⟩ else none
    | none => []) es

/-- For the DL QoS Flow per TNL Information IE, the SMF provides the UL address in the UL NG-U UP TNL Information IE. -/
abbrev smfConfirmsUplinkAddress : Rule UplinkAddressConfirmed where
  sources := [⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.received = "DL QoS Flow per TNL Information"
  demands x := x.included = true
  respected := ⟨"DL QoS Flow per TNL Information", true⟩
  broken := ⟨"DL QoS Flow per TNL Information", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfConfirmsUplinkAddress.watch : Watch smfConfirmsUplinkAddress where read := uplinkConfirmed

/-- For the additional and the redundant ones, it may provide them, in the Additional NG-U UP TNL Information, Redundant UL NG-U UP TNL Information and Additional Redundant NG-U UP TNL Information IEs. -/
abbrev smfMayConfirmFurtherAddresses : Rule UplinkAddressConfirmed where
  sources := [⟨"38.413", "8.2.5.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.received ∈ ["Additional DL QoS Flow per TNL Information", "Redundant DL QoS Flow per TNL Information", "Additional Redundant DL QoS Flow per TNL Information"]
  demands x := x.included = true
  respected := ⟨"Redundant DL QoS Flow per TNL Information", true⟩
  broken := ⟨"Redundant DL QoS Flow per TNL Information", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayConfirmFurtherAddresses.watch : Watch smfMayConfirmFurtherAddresses where read := uplinkConfirmed

/-- An NG-U transport bearer of a PDU session with several, in a modification indication. `flows`: the QoS flows that it is to have. `indicated`: those that the DL QoS Flow per TNL Information IE or the Additional DL QoS Flow per TNL Information IE gives for its endpoint, `none` if neither has it.
From: 38.413 8.2.5.2 -/
structure BearerIndicated where
  bearers : Nat
  flows : List Nat
  indicated : Option (List Nat)
deriving DecidableEq

abbrev indicatesBearersWithFlows : Rule BearerIndicated where
  sources := [⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := 2 ≤ x.bearers ∧ x.flows ≠ []
  demands x := x.indicated ≠ none
  respected := ⟨2, [1], some [1]⟩
  broken := ⟨2, [1], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesBearersWithFlows.watch : Watch indicatesBearersWithFlows where
  read := observe fun m => match m.sending indication.request with
    | some r => (r.message.sessionsIn indication.list).flatMap fun s => let v := m.was.session s; let told := v.told.filterMap fun (n, a) => if a.what == "bearer will carry" && m.was.sentAt indication.request < n then some a.numbers else none
        told.map fun l => ⟨v.bearers.length, l.drop 1, (bearersIn (indication.asked r.message s)).lookup (l.headD 0)⟩
    | none => []

/-- A PDU session, or a QoS flow, whose modification was indicated and then refused in the confirm message. `releases`: the node releases the NG-RAN configuration and resources of the PDU session, or de-associates the DRB of the QoS flow. `keeps`: it keeps the transport layer information that it had before the indication, unchanged.
From: 38.413 8.2.5.2 -/
structure AfterRefusal where
  about : String
  releases : Bool
  keeps : Bool
deriving DecidableEq

abbrev releasesOrKeepsAfterRefusal : Rule AfterRefusal where
  sources := [⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.about = "PDU session" ∨ x.about = "QoS flow"
  demands x := x.releases ≠ x.keeps
  respected := ⟨"QoS flow", false, true⟩
  broken := ⟨"QoS flow", false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOrKeepsAfterRefusal.watch : Watch releasesOrKeepsAfterRefusal where
  read := observe fun m => match m.telling "after the refusal", m.was.sent indication.response with
    | some (_, a), some r => match a.session, a.flow with
      | some s, none => if (r.message.sessionsIn indication.failedList).contains s then [⟨"PDU session", a.numbers.getD 0 0 == 1, a.numbers.getD 1 0 == 1⟩] else []
      | some s, some f => if (flowsIn ((indication.answered r.message s).getD []) "QoS Flow Failed to Modify List").contains f then [⟨"QoS flow", a.numbers.getD 0 0 == 1, a.numbers.getD 1 0 == 1⟩] else []
      | _, _ => []
    | _, _ => []

/-- A modification indication that reaches the AMF, or its transfer that reaches the SMF, while a PDU Session Resource Setup or Modify procedure is ongoing or not.
From: 38.413 8.2.5.2 -/
structure IndicationMeanwhile where
  receiver : String
  ongoing : Bool
  proceeds : Bool
deriving DecidableEq

abbrev proceedsWithIndication : Rule IndicationMeanwhile where
  sources := [⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (x.receiver = "AMF" ∨ x.receiver = "SMF") ∧ x.ongoing = true
  demands x := x.proceeds = true
  respected := ⟨"AMF", true, true⟩
  broken := ⟨"SMF", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsWithIndication.watch : Watch proceedsWithIndication where
  read := observe fun m => match m.telling "proceeds with the indication", m.was.sent indication.request with
    | some (n, a), some i => [⟨(m.node n).kind, [setup, modify].any fun p => ((m.was.sent p.request).filter (·.number < i.number)).any fun _ => (m.was.pending p).isSome || i.number < m.was.sentAt p.response, a.yes⟩]
    | _, _ => []

end FiveG.Ngap
