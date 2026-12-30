import FiveG.Pfcp.Header

/-! Which SEID a header carries, and what a node answers when it cannot place a request. TS 29.244 7.2.2.4.1 and 7.2.2.4.2. -/
namespace FiveG.Pfcp

/-- The SEIDs under which the receiving PFCP entity can be reached, each with the session endpoint it stands for, and a message sent to it.
From: 29.244 5.6.2, 29.244 7.2.2.4.1 -/
structure SentToEndpoint where
  endpoints : List (Nat × Nat)
  message : Message

/-- The SEID stands for one session endpoint of the receiver, and only one. 0 stands for none: it says that the SEID is not available. -/
abbrev seidUnambiguous : Rule SentToEndpoint where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.sFlag = true ∧ x.message.seid ≠ some 0
  demands x := (x.endpoints.filter fun e => x.message.seid = some e.1).length = 1
  respected := ⟨[(9, 1), (10, 2)], aDeletion⟩
  broken := ⟨[(9, 1), (9, 2)], aDeletion⟩
  respected_ok := by decide
  broken_ok := by decide
/-- Only for a SEID that the receiver was seen to give: another one can come from before the capture. -/
def seidUnambiguous.watch : Watch seidUnambiguous where
  read es := (history es).filterMap fun (past, p) =>
    let given := ((sessionsOf p.dst (sessionsAfter past)).map (·.1)).zipIdx
    if given.any fun e => p.message.seid == some e.1 then some (p.number, ⟨given, p.message⟩) else none

/-- The interfaces of PFCP.
From: 29.244 7.3
Also: reference point -/
inductive Interface where
  | sxa | sxb | sxc | n4 | n4mb
  deriving DecidableEq

/-- What the sender of a message knows when it fills in the SEID field. `provided` is the SEID that the receiving entity gave for the session;
`lookedUp` is false for a node that answers without searching for it; `toAnotherEntity` says that the message goes to another SMF, or another PFCP entity
of the SMF, than the one that controlled the session (5.22.2, 5.22.3).
From: 29.244 7.2.2.4.1, 29.244 7.2.2.4.2 -/
structure Sending where
  interface : Interface
  message : Message
  provided : Option Nat
  lookedUp : Bool := true
  toAnotherEntity : Bool := false

/-- The peer's SEID, `none` when it is not available to the sender. -/
def Sending.peerSeid (x : Sending) : Option Nat := if x.lookedUp then x.provided else none

/-- The interface between two nodes, from the name of the user plane one. -/
def interfaceOf (a b : String) : Option Interface :=
  let is (s : String) := a == s || b == s
  if is "upf" then some .n4 else if is "mb-upf" then some .n4mb else if is "sgw-u" then some .sxa else if is "pgw-u" then some .sxb else if is "tdf-u" then some .sxc else none

/-- Session messages for which the traffic before them tells which SEID the receiver gave:
an establishment request, for which there is none yet; a report request with an Old CP F-SEID, which goes to another SMF or PFCP entity;
another request, when the two nodes have only one session; a response, from the session of its request. A response to a request that changes the F-SEID is left out. -/
def sendings (es : List Event) : List (Nat × Sending) :=
  (history es).filterMap fun (past, p) => do
    let interface ← interfaceOf p.src p.dst
    let m := p.message
    let ss := sessionsAfter past
    if m.typeValue = 50 then return (p.number, ⟨interface, m, none, true, false⟩)
    if m.typeValue = 56 && m.fseid.isSome then return (p.number, ⟨interface, m, none, true, true⟩)
    if [52, 54, 56].contains m.typeValue then
      match sessionsOf p.src (ss.filter fun x => x.cp == p.src && x.up == p.dst || x.up == p.src && x.cp == p.dst) with
      | [(_, some s)] => if associated past p.src p.dst then return (p.number, ⟨interface, m, some s, true, false⟩) else none
      | _ => none
    else if [51, 53, 55, 57].contains m.typeValue then
      let q ← requestOf past p
      let provided ← if q.message.typeValue = 50 then some q.message.fseid else if q.message.fseid.isSome then none else
        match (sessionsOf p.src ss).find? fun e => q.message.seid == some e.1 with
        | some e => some e.2
        | none => if m.cause = some 65 then some none else none
      return (p.number, ⟨interface, m, provided, !((missingMandatory q.message).isSome && m.seid == some 0), false⟩)
    else none

/-- The SEID field has the value that the receiving entity provided. -/
abbrev seidProvidedByPeer : Rule Sending where
  sources := [⟨"29.244", "7.2.2.4.1"⟩, ⟨"29.244", "5.6.2"⟩, ⟨"29.244", "6.3.4.2"⟩, ⟨"29.244", "6.3.5.2"⟩, ⟨"29.244", "7.5.6"⟩]
  strength := .must
  actors := ["sending entity", "CP function", "UP function"]
  applies x := x.message.sFlag = true ∧ x.peerSeid ≠ none
  demands x := x.message.seid = x.peerSeid
  respected := ⟨.n4, aDeletion, some 9, true, false⟩
  broken := ⟨.n4, aDeletion, some 10, true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def seidProvidedByPeer.watch : Watch seidProvidedByPeer where read := sendings

/-- A Session Establishment Request, as far as its header goes. -/
def anEstablishment : Message := compose 0x21 50 (some [0, 0, 0, 0, 0, 0, 0, 0]) [0, 0, 1] 0

/-- Without the peer's SEID, the field is there all the same, with 0. -/
abbrev seidZeroWhenNotAvailable : Rule Sending where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.nodeRelated = false ∧ x.peerSeid = none
  demands x := x.message.seid = some 0
  respected := ⟨.n4, anEstablishment, none, true, false⟩
  broken := ⟨.n4, compose 0x20 50 none [0, 0, 1] 0, none, true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def seidZeroWhenNotAvailable.watch : Watch seidZeroWhenNotAvailable where read := sendings

/-! ## 7.2.2.4.2 -/

abbrev seidZeroInEstablishment : Rule Sending where
  sources := [⟨"29.244", "7.2.2.4.2"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.typeValue = MessageKind.sessionEstablishmentRequest.value ∧ x.interface ∈ [.sxa, .sxb, .sxc, .n4] ∧ x.peerSeid = none
  demands x := x.message.seid = some 0
  respected := ⟨.n4, anEstablishment, none, true, false⟩
  broken := ⟨.n4, compose 0x21 50 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 1] 0, none, true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def seidZeroInEstablishment.watch : Watch seidZeroInEstablishment where read := sendings

/-- A Session Report Request that the UP function sends to another SMF, or to another PFCP entity of the SMF. -/
abbrev seidZeroTowardsAnotherSmf : Rule Sending where
  sources := [⟨"29.244", "7.2.2.4.2"⟩, ⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.message.typeValue = MessageKind.sessionReportRequest.value ∧ x.interface = .n4 ∧ x.toAnotherEntity = true ∧ x.peerSeid = none
  demands x := x.message.seid = some 0
  respected := ⟨.n4, compose 0x21 56 (some [0, 0, 0, 0, 0, 0, 0, 0]) [0, 0, 1] 0, none, true, true⟩
  broken := ⟨.n4, compose 0x21 56 (some [0, 0, 0, 0, 0, 0, 0, 7]) [0, 0, 1] 0, none, true, true⟩
  respected_ok := by decide
  broken_ok := by decide
def seidZeroTowardsAnotherSmf.watch : Watch seidZeroTowardsAnotherSmf where read := sendings

/-- A request that a node received, and what it did about it. `sessions` are the sessions of the node: the SEID it gave, and the one its peer gave.
`error` is there when the request contains a protocol error for which 7.6 requires a rejection, and is the cause value that 7.6 calls for.
`optionNoLookUp`: the implementation has the option not to look up the peer's SEID in that case. `lookedUp`: it looked it up this time.
From: 29.244 7.2.2.4.2, 29.244 7.6.1 -/
structure Answering where
  request : Message
  sessions : List (Nat × Option Nat)
  error : Option Nat := none
  optionNoLookUp : Bool := false
  lookedUp : Bool := true
  response : Option Message

/-- The request concerns a session, established or to be. -/
def Answering.forSession (a : Answering) : Bool := [50, 52, 54, 56].contains a.request.typeValue

/-- The request is for a session, and the node has none under the SEID of its header. An establishment is for no session yet,
and a report request with an Old CP F-SEID names its session by that IE. -/
def Answering.sessionUnknown (a : Answering) : Bool :=
  [52, 54, 56].contains a.request.typeValue && !(a.request.typeValue == 56 && a.request.fseid.isSome)
    && !a.sessions.any fun e => a.request.seid == some e.1

/-- The SEID that the peer gave: in the request itself for an establishment, else for the session of the request. -/
def Answering.remoteSeid (a : Answering) : Option Nat :=
  if a.request.typeValue = 50 then a.request.fseid else (a.sessions.find? fun e => a.request.seid == some e.1).bind (·.2)

/-- The response is the one that corresponds to the request, and passes `test`. -/
def Answering.responds (a : Answering) (test : Message → Bool) : Bool :=
  a.response.any fun r => a.request.responseKind.any (·.value == r.typeValue) && test r

/-- Requests that were answered. The errors that are recognized are the mandatory IEs missing from an association setup or an establishment.
That a node did not look up the peer's SEID shows when it answers such an error with 0 although the peer gave a SEID.
Without the association setup in the capture, a session can be older than the capture: such requests are left out, unless they open something. -/
def answerings (es : List Event) : List (Nat × Answering) :=
  (history es).filterMap fun (past, r) => do
    let q ← requestOf past r
    let a : Answering := ⟨q.message, sessionsOf r.src (sessionsAfter past), missingMandatory q.message, false, true, some r.message⟩
    let skipped := a.error.isSome && a.remoteSeid.isSome && r.message.seid == some 0
    if [5, 50].contains q.message.typeValue || associated past r.src r.dst then some (r.number, { a with optionNoLookUp := skipped, lookedUp := !skipped }) else none

/-- A Session Deletion Response with this cause. -/
def deleted (seid cause : UInt8) : Message := compose 0x21 55 (some [0, 0, 0, 0, 0, 0, 0, seid]) [0, 0, 2] 0 [0, 19, 0, 1, cause]

/-- No session for the request: the response says "Session context not found" (65), with SEID 0. A node that uses the option of the next point,
not to look up after a protocol error, does not find that out: that point forbids it this cause. -/
abbrev unknownSessionAnswer : Rule Answering where
  sources := [⟨"29.244", "7.2.2.4.2"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "6.3.5.3"⟩, ⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["node"]
  applies a := a.sessionUnknown = true ∧ (a.error ≠ none → a.optionNoLookUp = false)
  demands a := a.responds (fun r => r.cause == some 65 && r.seid == some 0) = true
  respected := ⟨aDeletion, [], none, false, true, some (deleted 0 65)⟩
  broken := ⟨aDeletion, [], none, false, true, some (deleted 9 65)⟩
  respected_ok := by decide
  broken_ok := by decide
def unknownSessionAnswer.watch : Watch unknownSessionAnswer where read := answerings

/-- A protocol error for which 7.6 requires a rejection: the request is rejected, with a cause value from 64. -/
abbrev protocolErrorRejected : Rule Answering where
  sources := [⟨"29.244", "7.2.2.4.2"⟩]
  strength := .must
  actors := ["node"]
  applies a := a.error ≠ none
  demands a := a.responds (fun r => r.cause.any (64 ≤ ·)) = true
  respected := ⟨aDeletion, [(9, some 7)], some 69, false, true, some (deleted 7 69)⟩
  broken := ⟨aDeletion, [(9, some 7)], some 69, false, true, some (deleted 7 1)⟩
  respected_ok := by decide
  broken_ok := by decide
def protocolErrorRejected.watch : Watch protocolErrorRejected where read := answerings

/-- It should look up the peer's SEID, and set the SEID and the cause by what it finds: the SEID and the cause of the error,
or 0 when there is none, with "Session context not found" when the session is unknown. An implementation with the option not to is left aside. -/
abbrev protocolErrorLookUp : Rule Answering where
  sources := [⟨"29.244", "7.2.2.4.2"⟩]
  strength := .should
  actors := ["node"]
  applies a := a.error ≠ none ∧ a.forSession = true ∧ a.optionNoLookUp = false
  demands a := a.lookedUp = true ∧ a.responds (fun r => r.seid == some (a.remoteSeid.getD 0) && r.cause == if a.sessionUnknown then some 65 else a.error) = true
  respected := ⟨aDeletion, [(9, some 7)], some 69, false, true, some (deleted 7 69)⟩
  broken := ⟨aDeletion, [(9, some 7)], some 69, false, false, some (deleted 5 69)⟩
  respected_ok := by decide
  broken_ok := by decide
def protocolErrorLookUp.watch : Watch protocolErrorLookUp where read := answerings

/-- As an implementation option, it may not look up the peer's SEID, and answer with SEID 0. -/
abbrev protocolErrorNoLookUp : Rule Answering where
  sources := [⟨"29.244", "7.2.2.4.2"⟩]
  strength := .may
  actors := ["node"]
  applies a := a.error ≠ none ∧ a.forSession = true ∧ a.optionNoLookUp = true
  demands a := a.lookedUp = false ∧ a.responds (fun r => r.seid == some 0) = true
  respected := ⟨aDeletion, [(9, some 7)], some 69, true, false, some (deleted 0 69)⟩
  broken := ⟨aDeletion, [(9, some 7)], some 69, true, true, some (deleted 7 69)⟩
  respected_ok := by decide
  broken_ok := by decide
def protocolErrorNoLookUp.watch : Watch protocolErrorNoLookUp where read := answerings

/-- In that case the cause is not "Session context not found" (65), which the text calls "Session not found" here. -/
abbrev noLookUpCause : Rule Answering where
  sources := [⟨"29.244", "7.2.2.4.2"⟩]
  strength := .must
  actors := ["node"]
  applies a := a.error ≠ none ∧ a.forSession = true ∧ a.optionNoLookUp = true ∧ a.lookedUp = false ∧ a.responds (fun r => r.seid == some 0) = true
  demands a := a.responds (fun r => r.cause != some 65) = true
  respected := ⟨aDeletion, [(9, some 7)], some 69, true, false, some (deleted 0 69)⟩
  broken := ⟨aDeletion, [(9, some 7)], some 69, true, false, some (deleted 0 65)⟩
  respected_ok := by decide
  broken_ok := by decide
def noLookUpCause.watch : Watch noLookUpCause where read := answerings

end FiveG.Pfcp
