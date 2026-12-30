import FiveG.Pfcp.InformationElements

/-! What a PFCP entity does with messages and elements that are unknown, unexpected or wrong: 29.244 7.6. The answer to a version that is not supported is in `NodeExchanges.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 7.6.3, 7.6.6, 7.6.7 Requests that must be refused -/

/-- A request with an error that its octets show, and the answer to it. `cause`: 66 for mandatory elements that are missing, 68 for a wrong length. `types`: the elements that are missing, or the one whose length goes beyond the message; `[]` when it is the length of the message itself that is wrong. `told`: the cause of the answer, `none` without answer; `offending`: the type in its Offending IE.
From: 29.244 7.6.3, 29.244 7.6.6, 29.244 7.6.7 -/
structure FaultyRequest where
  request : MessageKind
  cause : Nat
  types : List Nat := []
  told : Option Nat
  offending : Option Nat := none
deriving DecidableEq
/-- The type of the element where the walk through the elements stops. `fuel` bounds the walk. -/
def brokenElement : Nat → Octets → Option Nat
  | 0, _ => none
  | fuel + 1, o => let n := 4 + number ((o.drop 2).take 2); if o.isEmpty then none else if o.length < n then some (number (o.take 2)) else brokenElement fuel (o.drop n)
/-- The mandatory elements of a request, at the level of the message. -/
def mandatoryTypes (m : Message) : List Nat := match m.kind? with
  | some .sessionEstablishmentRequest => [60, 57, 1, 3]
  | some .sessionReportRequest => [39]
  | some k => if m.nodeRelated then ((Container.message k).rows.filter fun r => r.need = .mandatory).map (·.type) else []
  | none => []
def faultyRequests (s : PfcpStep) : List FaultyRequest :=
  let judge (q : Travelling) (a : Option Message) : List FaultyRequest := match q.message.kind? with
    | none => []
    | some k =>
      let o := (q.message.field .elements).getD []
      let told := a.map fun r => r.cause.getD 0
      let offending := (a.bind (·.element 40)).map fun o => number (o.take 2)
      let missing := (mandatoryTypes q.message).filter fun t => (q.message.element t).isNone
      if k = .heartbeatRequest || !isRequest q.message || q.message.version != 1 then []
      else if q.message.octets.length != q.message.lengthField + 4 then [⟨k, 68, [], told, offending⟩]
      else match brokenElement o.length o with
        | some t => [⟨k, 68, [t], told, offending⟩]
        | none => if missing.isEmpty then [] else [⟨k, 66, missing, told, offending⟩]
  match s.happens with
  | .passes m (some q) => judge q (some m.message)
  | .unanswered q => judge q none
  | _ => []

/-- A request whose length does not fit the UDP packet is answered with the cause "Invalid length", 68. So is one with an element whose length is wrong, with the type of this element; and one without a mandatory element is answered with "Mandatory IE missing", 66, and the type of the missing one. Heartbeat Requests are left aside, because the text sets them apart for the elements and their response has no Cause. -/
abbrev faultyRequestsAreRefused : Rule FaultyRequest where
  sources := [⟨"29.244", "7.6.3"⟩, ⟨"29.244", "7.6.6"⟩, ⟨"29.244", "7.6.7"⟩, ⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.request ≠ .heartbeatRequest
  demands x := x.told = some x.cause ∧ (x.types ≠ [] → ∃ t ∈ x.offending, t ∈ x.types)
  respected := ⟨.sessionEstablishmentRequest, 66, [57, 1, 3], some 66, some 57⟩
  broken := ⟨.sessionEstablishmentRequest, 66, [57, 1, 3], some 1, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def faultyRequestsAreRefused.watch : Watch faultyRequestsAreRefused where read := observe faultyRequests

/-! ## 7.6 What the receiver does -/

/-- What the rule below is about, and when. -/
def messagesAreDiscarded.table : List (RuleDeed × List Circumstance) := [(.discardsSilently, [.unsupportedVersion]), (.discardsSilently, [.tooShort]), (.discardsSilently, [.unknownMessageType]), (.discardsSilently, [.unexpectedRequest]), (.logsTheFault, [.unexpectedRequest])]
/-- A PFCP entity silently discards a message with a version that it does not support, one too short for its header, one with an unknown type, and a request that is not expected over this interface or in this direction; it logs the last. -/
abbrev messagesAreDiscarded : Rule (Handling [.discardsSilently, .logsTheFault]) where
  sources := [⟨"29.244", "7.6.2"⟩, ⟨"29.244", "7.6.3"⟩, ⟨"29.244", "7.6.4"⟩, ⟨"29.244", "7.6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due messagesAreDiscarded.table = true
  demands x := x.done = true
  respected := ⟨.discardsSilently, [.unsupportedVersion], true⟩
  broken := ⟨.logsTheFault, [.unexpectedRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesAreDiscarded.watch : Watch messagesAreDiscarded where read := observe (handlings [.discardsSilently, .logsTheFault])

/-- What the rule below is about, and when. -/
def elementsAreDiscarded.table : List (RuleDeed × List Circumstance) := [(.dropsTheElement, [.unknownElement]), (.processesTheRest, [.unknownElement]), (.dropsTheElement, [.unexpectedElement]), (.logsTheFault, [.unexpectedElement]), (.processesTheRest, [.unexpectedElement]), (.dropsTheElement, [.wrongOptional]), (.processesTheRest, [.wrongOptional]), (.takesItAsInvalid, [.reservedValue]), (.processesTheRest, [.spareValue]), (.takesOnlyTheFirst, [.repeatedUnforeseen]), (.takesTheNumberSpecified, [.repeatedTooOften])]
/-- A receiver discards an element that is unknown, not defined for the message, or optional with a wrong value, and processes the rest; it logs the second case. It treats a reserved value as invalid, and goes on in spite of spare values. Of an element that comes too often, it handles the first one, or as many as are specified. -/
abbrev elementsAreDiscarded : Rule (Handling [.dropsTheElement, .processesTheRest, .logsTheFault, .takesItAsInvalid, .takesOnlyTheFirst, .takesTheNumberSpecified]) where
  sources := [⟨"29.244", "7.6.1"⟩, ⟨"29.244", "7.6.8"⟩, ⟨"29.244", "7.6.9"⟩, ⟨"29.244", "7.6.10"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due elementsAreDiscarded.table = true
  demands x := x.done = true
  respected := ⟨.dropsTheElement, [.unknownElement], true⟩
  broken := ⟨.takesTheNumberSpecified, [.repeatedTooOften], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsAreDiscarded.watch : Watch elementsAreDiscarded where read := observe (handlings [.dropsTheElement, .processesTheRest, .logsTheFault, .takesItAsInvalid, .takesOnlyTheFirst, .takesTheNumberSpecified])

/-- What the rule below is about, and when. -/
def presenceIsChecked.table : List (RuleDeed × List Circumstance) := [(.checksTheMandatory, [.requestReceived]), (.checksTheConditional, [.requestReceived]), (.checksTheMandatory, [.acceptanceReceived]), (.checksTheConditional, [.acceptanceReceived])]
/-- A PFCP entity checks that the mandatory elements, and as far as it can the conditional ones, are in each request, and in each response that does not refuse the request. -/
abbrev presenceIsChecked : Rule (Handling [.checksTheMandatory, .checksTheConditional]) where
  sources := [⟨"29.244", "7.6.6"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due presenceIsChecked.table = true
  demands x := x.done = true
  respected := ⟨.checksTheMandatory, [.requestReceived], true⟩
  broken := ⟨.checksTheConditional, [.acceptanceReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsChecked.watch : Watch presenceIsChecked where read := observe (handlings [.checksTheMandatory, .checksTheConditional])

/-- What the rule below is about, and when. -/
def wrongRepliesEndTheRequest.table : List (RuleDeed × List Circumstance) := [(.stopsRepeating, [.wrongReply]), (.notifiesTheUpperLayer, [.wrongReply]), (.notifiesTheUpperLayer, [.incorrectReply]), (.notifiesTheUpperLayer, [.missingToldByPeer])]
/-- After an erroneous response, even one that it discards, a PFCP entity stops the retransmissions of the request and notifies the layer above. It also notifies it of a response with a semantically invalid element, and of one that says "Mandatory IE missing". -/
abbrev wrongRepliesEndTheRequest : Rule (Handling [.stopsRepeating, .notifiesTheUpperLayer]) where
  sources := [⟨"29.244", "7.6.1"⟩, ⟨"29.244", "7.6.3"⟩, ⟨"29.244", "7.6.6"⟩, ⟨"29.244", "7.6.8"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due wrongRepliesEndTheRequest.table = true
  demands x := x.done = true
  respected := ⟨.stopsRepeating, [.wrongReply], true⟩
  broken := ⟨.notifiesTheUpperLayer, [.missingToldByPeer], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongRepliesEndTheRequest.watch : Watch wrongRepliesEndTheRequest where read := observe (handlings [.stopsRepeating, .notifiesTheUpperLayer])

/-- What the rule below is about, and when. -/
def wrongRequestsAreAnswered.table : List (RuleDeed × List Circumstance) := [(.answersConditionalMissing, [.conditionalMissingInRequest]), (.discardsTheRequest, [.incorrectInRequest]), (.answersIncorrect, [.incorrectInRequest])]
/-- A request without a conditional element whose condition can be checked is answered with "Conditional IE missing" and the type of the element. One with an invalid value in a mandatory element, or in a conditional one that can be verified, is discarded and answered with "Mandatory IE incorrect" and the type and instance of the element. -/
abbrev wrongRequestsAreAnswered : Rule (Handling [.answersConditionalMissing, .discardsTheRequest, .answersIncorrect]) where
  sources := [⟨"29.244", "7.6.6"⟩, ⟨"29.244", "7.6.8"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due wrongRequestsAreAnswered.table = true
  demands x := x.done = true
  respected := ⟨.answersConditionalMissing, [.conditionalMissingInRequest], true⟩
  broken := ⟨.answersIncorrect, [.incorrectInRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongRequestsAreAnswered.watch : Watch wrongRequestsAreAnswered where read := observe (handlings [.answersConditionalMissing, .discardsTheRequest, .answersIncorrect])

/-- A receiver does not check the content of a spare field. -/
abbrev spareIsNotChecked : Rule (Handling [.checksTheSpare]) where
  sources := [⟨"29.244", "7.6.8"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .spareField ∈ x.known
  demands x := x.done = false
  respected := ⟨.checksTheSpare, [.spareField], false⟩
  broken := ⟨.checksTheSpare, [.spareField], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareIsNotChecked.watch : Watch spareIsNotChecked where read := observe (handlings [.checksTheSpare])

/-- What the rule below is about, and when. -/
def protocolErrorsShouldBeLogged.table : List (RuleDeed × List Circumstance) := [(.logsTheFault, [.protocolErrorFound]), (.logsTheFault, [.incorrectInRequest]), (.logsTheFault, [.incorrectReply]), (.logsTheFault, [.reservedValue]), (.logsTheFault, [.wrongReply]), (.logsTheFault, [.conditionalMissingInRequest])]
/-- A PFCP entity that detects a protocol error logs it, with the erroneous message. -/
abbrev protocolErrorsShouldBeLogged : Rule (Handling [.logsTheFault]) where
  sources := [⟨"29.244", "7.6.1"⟩, ⟨"29.244", "7.6.3"⟩, ⟨"29.244", "7.6.6"⟩, ⟨"29.244", "7.6.8"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := x.due protocolErrorsShouldBeLogged.table = true
  demands x := x.done = true
  respected := ⟨.logsTheFault, [.protocolErrorFound], true⟩
  broken := ⟨.logsTheFault, [.conditionalMissingInRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protocolErrorsShouldBeLogged.watch : Watch protocolErrorsShouldBeLogged where read := observe (handlings [.logsTheFault])

/-- What the rule below is about, and when. -/
def errorsMayBeCounted.table : List (RuleDeed × List Circumstance) := [(.countsTheFault, [.protocolErrorFound]), (.logsTheFault, [.unexpectedResponse])]
/-- It may also count protocol errors, and log a response for which no request waits. -/
abbrev errorsMayBeCounted : Rule (Handling [.countsTheFault, .logsTheFault]) where
  sources := [⟨"29.244", "7.6.1"⟩, ⟨"29.244", "7.6.5"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.due errorsMayBeCounted.table = true
  demands x := x.done = true
  respected := ⟨.countsTheFault, [.protocolErrorFound], true⟩
  broken := ⟨.logsTheFault, [.unexpectedResponse], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorsMayBeCounted.watch : Watch errorsMayBeCounted where read := observe (handlings [.countsTheFault, .logsTheFault])

end FiveG.Pfcp
