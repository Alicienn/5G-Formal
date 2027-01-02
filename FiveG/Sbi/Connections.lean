import FiveG.Sbi.Statuses

/-! HTTP/2 connections, request retries and the detection of duplicates (29.500 5.2.1, 5.2.4, 5.2.5, 5.2.6, 5.2.8). -/
namespace FiveG.Sbi
open SbiState (idempotencyKey targetOf)

/-! ## Connections -/

/-- A connection that an HTTP endpoint has to a peer. `peer`: the peer, as a host and a port.
From: 29.500 5.2.1, 29.500 5.2.6 -/
structure ConnectionMade where
  peer : String
  version : String
deriving DecidableEq

/-- HTTP/2 is used on the service based interfaces. -/
abbrev http2IsUsed : Rule ConnectionMade where
  sources := [⟨"29.500", "5.2.1"⟩, ⟨"29.500", "5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.version = "2"
  respected := ⟨"udm1.example.com:443", "2"⟩
  broken := ⟨"udm1.example.com:443", "1.1"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def http2IsUsed.watch : Watch http2IsUsed where read := inActs fun _ a => match a with | .connects _ p v => [⟨p, v⟩] | _ => []

/-- The peer of a connection is identified by a host and a port. -/
abbrev peerIsAHostAndAPort : Rule ConnectionMade where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := (host ++ ":" ++ some1 Char.isDigit).accepts x.peer = true
  respected := ⟨"udm1.example.com:443", "2"⟩
  broken := ⟨"udm1.example.com", "2"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerIsAHostAndAPort.watch : Watch peerIsAHostAndAPort where read := inActs fun _ a => match a with | .connects _ p v => [⟨p, v⟩] | _ => []

/-- The capabilities that 29.500 5.2.4 and 5.2.6 require. An HTTP/2 endpoint can have at least two connections to a peer at a time. -/
def isRequiredForConnections : SbiCapability → Bool
  | .handlesErrors _ | .requestResponse | .gracefulShutdown | .testsConnection false | .pingIsConfigurable => true
  | .connectionsToPeer n => n ≤ 2
  | _ => false
/-- An endpoint supports HTTP/2 connection errors and stream errors, the request and response exchange, at least two connections to a peer at a time, a graceful shutdown with a GOAWAY frame whose error code is NO_ERROR, and, as a client, the test of a connection with a PING frame. When and how often it sends PING frames can be configured by the operator. -/
abbrev connectionsAreSupported : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.4"⟩, ⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := isRequiredForConnections x.capability = true
  demands x := x.has = true
  respected := ⟨.nf, .connectionsToPeer 2, true⟩
  broken := ⟨.nf, .handlesErrors true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionsAreSupported.watch : Watch connectionsAreSupported where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- HTTP/2 Server Push may be supported. An endpoint acting as a server may test with a PING frame whether a connection is active. -/
abbrev pushAndServerTestsAreOptional : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.5"⟩, ⟨"29.500", "5.2.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.capability = .serverPush ∨ x.capability = .testsConnection true
  demands x := x.has = true
  respected := ⟨.nf, .serverPush, true⟩
  broken := ⟨.nf, .serverPush, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pushAndServerTestsAreOptional.watch : Watch pushAndServerTestsAreOptional where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- Something that a node could do on a connection, or with a request, and whether it did it.
From: 29.500 5.2.5, 29.500 5.2.6, 29.500 5.2.8 -/
structure OccasionTaken where
  taken : Bool
deriving DecidableEq
/-- On a connection, an NF service producer may push resources to an NF service consumer. -/
abbrev producerMayPush : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.5"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayPush.watch : Watch producerMayPush where read := inActs fun _ a => match a with | .connects .. => [⟨false⟩] | .pushes _ => [⟨true⟩] | _ => []

/-- On a connection, an NF service consumer may disable HTTP/2 Server Push by setting SETTINGS_ENABLE_PUSH to 0. -/
abbrev consumerMayDisablePush : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.5"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerMayDisablePush.watch : Watch consumerMayDisablePush where read := inActs fun _ a => match a with | .connects .. => [⟨false⟩] | .pushDisabled _ => [⟨true⟩] | _ => []

/-- When the stream identifiers of a connection are exhausted, the endpoint establishes another connection to this peer. -/
abbrev exhaustedConnectionIsReplaced : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exhaustedConnectionIsReplaced.watch : Watch exhaustedConnectionIsReplaced where read := inActs fun s a => match a with | .connects _ p _ => if (s.before.dueAt s.node).contains (.connection p) then [⟨true⟩] else [] | .settled => ((s.before.dueAt s.node).filterMap fun | .connection _ => some ⟨false⟩ | _ => none) | _ => []

/-- An endpoint, as a client or as a server, responds to the PING frames that it receives, as RFC 9113 6.7 says. -/
abbrev pingIsAcknowledged : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pingIsAcknowledged.watch : Watch pingIsAcknowledged where read := inActs fun s a => match a with | .acknowledgesPing c => if (s.before.dueAt s.node).contains (.acknowledgement c) then [⟨true⟩] else [] | .settled => ((s.before.dueAt s.node).filterMap fun | .acknowledgement _ => some ⟨false⟩ | _ => none) | _ => []

/-- When an HTTP server detects the failure of a connection, it follows the connection error handling of RFC 9113 5.4.1. -/
abbrev failureIsHandledAsAnError : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsHandledAsAnError.watch : Watch failureIsHandledAsAnError where read := inActs fun _ a => match a with | .connectionFails _ b => [⟨b⟩] | _ => []

/-- When the end of a connection is judged. `exhausted`: it has no stream identifier left; the number is that of the other connections to this peer that have some. `shutsDownGracefully`: it is shut down gracefully; the number is the error code of the GOAWAY frame. `closed`: it is closed after a GOAWAY frame; the number is that of the streams, not above its Last-Stream-Id, that are not completed.
From: 29.500 5.2.6 -/
inductive ConnectionEnd where
  | exhausted
  | shutsDownGracefully
  | closed
deriving DecidableEq
/-- The end of a connection, with the number that this moment has.
From: 29.500 5.2.6 -/
structure ConnectionCount where
  moment : ConnectionEnd
  count : Nat
deriving DecidableEq
/-- When the stream identifiers of a connection are exhausted, another connection to the same peer still has some: the NF avoids that all are exhausted at the same time. -/
abbrev notAllConnectionsAreExhausted : Rule ConnectionCount where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.moment = .exhausted
  demands x := 0 < x.count
  respected := ⟨.exhausted, 1⟩
  broken := ⟨.exhausted, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notAllConnectionsAreExhausted.watch : Watch notAllConnectionsAreExhausted where read := inActs fun s a => match a with | .streamsExhausted c => (s.before.link? s.node c).toList.flatMap (fun l => if l.exhausted then [] else [⟨.exhausted, s.before.usableTo s.node l.peer - 1⟩]) | _ => []

/-- The GOAWAY frame of a graceful shutdown has the error code NO_ERROR, which is 0. -/
abbrev shutdownIsWithoutError : Rule ConnectionCount where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.moment = .shutsDownGracefully
  demands x := x.count = 0
  respected := ⟨.shutsDownGracefully, 0⟩
  broken := ⟨.shutsDownGracefully, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shutdownIsWithoutError.watch : Watch shutdownIsWithoutError where read := inActs fun _ a => match a with | .shutsDownGracefully _ n => [⟨.shutsDownGracefully, n⟩] | _ => []

/-- After the GOAWAY frame of a graceful shutdown, with NO_ERROR, its sender and its receiver leave the connection open until all the streams in progress that are not above its Last-Stream-Id are completed. A connection closed after a GOAWAY frame with an error code is not judged. -/
abbrev streamsInProgressAreFinished : Rule ConnectionCount where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.moment = .closed
  demands x := x.count = 0
  respected := ⟨.closed, 0⟩
  broken := ⟨.closed, 3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamsInProgressAreFinished.watch : Watch streamsInProgressAreFinished where read := inActs fun s a => match a with | .closes c n => if (s.before.link? s.node c).any (·.graceful) then [⟨.closed, n⟩] else [] | _ => []

/-- A PING frame that a node sends. `sinceLast`: the microseconds since the last one that it sent on this connection.
From: 29.500 5.2.6 -/
structure PingSent where
  sinceLast : Option Nat
deriving DecidableEq
/-- PING frames are not sent more often than every 60 s on a path. -/
abbrev pingEverySixtySeconds : Rule PingSent where
  sources := [⟨"29.500", "5.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sinceLast.isSome = true
  demands x := ∀ t ∈ x.sinceLast, 60000000 ≤ t
  respected := ⟨some 60000000⟩
  broken := ⟨some 59999999⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pingEverySixtySeconds.watch : Watch pingEverySixtySeconds where read := inActs fun s a => match a with | .sendsPing c => (s.before.link? s.node c).toList.map (fun l => ⟨l.lastPing.map (s.time - ·)⟩) | _ => []

/-! ## Retries -/

/-- A method that is idempotent (RFC 9110 9.2.2). -/
def isIdempotent (method : String) : Bool := ["GET", "HEAD", "OPTIONS", "TRACE", "PUT", "DELETE"].contains method

/-- A request that a client sends, seen as one of a row of attempts. `previous`: the headers of the attempt that it repeats, and those of its response, if there is one; `none` when it repeats nothing. `earlier`: the headers of the request that asked for the first attempt: this first one, and at an SCP the request that it carries on.
`count`: how many times the request has been sent again, this time included. `limit`: the limit of the client, if it was told; `some none` when it has no limit. `toAlternative`: it goes to another server than the attempt before. `otherServer`: the server of this attempt is overloaded; whether there is an alternative.
From: 29.500 5.2.8, 29.500 5.2.3.3.8, 29.500 5.2.3.3.13
Also: retransmission, repeated request -/
structure Attempt where
  method : String := "GET"
  headers : List (String × String) := []
  previous : Option (List (String × String) × Option (List (String × String))) := none
  earlier : List (List (String × String)) := []
  count : Nat := 0
  limit : Option (Option Nat) := none
  toAlternative : Bool := false
  otherServer : Option Bool := none
deriving DecidableEq
def attempts (s : SbiStep) : List Attempt := match s.event with
  | .message _ m => match s.message? with
    | none => []
    | some x => if !x.isRequest then [] else
      let old := (m.facts.findSome? fun | .retryOf e => some e | _ => none).bind s.exchange?
      let first := old.bind fun e => s.exchange? e.first
      [{ method := x.request.method, headers := x.headers, previous := old.map fun e => (e.request.headers, e.response.map (·.headers)),
         earlier := (first.map (·.request.headers)).toList ++ (((first.bind (·.relays)).bind s.exchange?).map (·.request.headers)).toList,
         count := match old with | some e => ((s.before.retries.get? e.first).getD 0) + 1 | none => 0, limit := s.before.limits.get? (textKey [s.node]),
         toAlternative := x.facts.contains .toAlternative, otherServer := x.facts.findSome? fun | .firstServerOverloaded b => some b | _ => none }]
  | _ => []
/-- A retry of a POST request with everything that is asked of it. -/
def fullAttempt : Attempt :=
  let h := [("3gpp-sbi-request-info", "idempotency-key=k1"), ("if-match", "\"1\"")]
  { method := "POST", headers := h, previous := some (h, some [("3gpp-sbi-response-info", "no-retry=false")]), earlier := [h], count := 1, limit := some (some 3), toAlternative := true, otherServer := some true }

/-- A client may retry at any time a request that uses an idempotent method, unless 3gpp-Sbi-Retry-Info forbids it. -/
abbrev idempotentRequestsMayBeRetried : Rule Attempt where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := isIdempotent x.method = true ∧ ∀ h ∈ x.headers :: x.earlier, (headerIn h "3gpp-sbi-retry-info").isSome = false
  demands x := x.previous.isSome = true
  respected := { fullAttempt with method := "PUT" }
  broken := { method := "PUT" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idempotentRequestsMayBeRetried.watch : Watch idempotentRequestsMayBeRetried where read := observe attempts

/-- Conditional requests may be used to avoid that the retry of a non-idempotent request, sent before the response to the first one, changes the state of the resource in an unspecified way. -/
abbrev conditionalRequestsMayProtect : Rule Attempt where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := isIdempotent x.method = false
  demands x := ∃ h ∈ x.headers, h.1 ∈ ["if-match", "if-none-match", "if-modified-since", "if-unmodified-since"]
  respected := fullAttempt
  broken := { method := "POST" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalRequestsMayProtect.watch : Watch conditionalRequestsMayProtect where read := observe attempts

/-- The number of retries of a request is limited, and the client does not go above its limit. -/
abbrev retriesAreLimited : Rule Attempt where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.previous.isSome = true ∧ x.limit.isSome = true
  demands x := ∃ l ∈ x.limit, ∃ n ∈ l, x.count ≤ n
  respected := fullAttempt
  broken := { method := "PUT", previous := some ([], none), count := 4, limit := some (some 3) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesAreLimited.watch : Watch retriesAreLimited where read := observe attempts

/-- If the first server is overloaded, the client retries at an alternative server. -/
abbrev alternativeServerIsPreferred : Rule Attempt where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.previous.isSome = true ∧ x.otherServer = some true
  demands x := x.toAlternative = true
  respected := fullAttempt
  broken := { method := "PUT", previous := some ([], none), count := 1, otherServer := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeServerIsPreferred.watch : Watch alternativeServerIsPreferred where read := observe attempts

/-- A request that an SCP sends for one with 3gpp-Sbi-Retry-Info. `retried`: it repeats another one that the SCP has sent for it.
From: 29.500 5.2.3.3.13
Also: 3gpp-Sbi-Retry-Info header -/
structure SentOnce where
  retried : Bool
deriving DecidableEq
/-- An SCP sends a request with 3gpp-Sbi-Retry-Info: no-retries only once: it does not retry it, neither at the same NF service instance nor at another one. -/
abbrev noRetriesMeansOnce : Rule SentOnce where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.13"⟩]
  strength := .must
  actors := ["SCP"]
  applies _ := True
  demands x := x.retried = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetriesMeansOnce.watch : Watch noRetriesMeansOnce where read := observe fun s => match s.message? with
  | some x => if x.sender.kind != .scp then [] else (attempts s).filterMap fun a => if (a.headers :: a.earlier ++ x.carried.toList).any fun h => (headerIn h "3gpp-sbi-retry-info").isSome then some ⟨a.previous.isSome⟩ else none
  | none => []

/-- If the response to a request has no-retry=true in 3gpp-Sbi-Response-Info, the request is not retried at an alternative NF instance. -/
abbrev noRetryAtAlternatives : Rule Attempt where
  sources := [⟨"29.500", "5.2.3.3.8"⟩, ⟨"29.500", "5.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := ∃ p ∈ x.previous, ∃ r ∈ p.2, (headerIn r "3gpp-sbi-response-info").isSome = true
  demands x := ∀ p ∈ x.previous, ∀ r ∈ p.2, "true" ∈ valuesOf (parametersIn r "3gpp-sbi-response-info") "no-retry" → x.toAlternative = false
  respected := fullAttempt
  broken := { method := "PUT", previous := some ([], some [("3gpp-sbi-response-info", "no-retry=true")]), count := 1, toAlternative := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetryAtAlternatives.watch : Watch noRetryAtAlternatives where read := observe attempts

/-- When a client retries a request that had an idempotency key, at the same server or at an alternative NF, the request has the same key. -/
abbrev keyStaysTheSame : Rule Attempt where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ p ∈ x.previous, (idempotencyKey p.1).isSome = true
  demands x := ∀ p ∈ x.previous, idempotencyKey x.headers = idempotencyKey p.1
  respected := fullAttempt
  broken := { method := "POST", previous := some ([("3gpp-sbi-request-info", "idempotency-key=k1")], none), headers := [("3gpp-sbi-request-info", "idempotency-key=k2")], count := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyStaysTheSame.watch : Watch keyStaysTheSame where read := observe attempts

/-- An NF acting as a client retries a non-idempotent request that was not processed: its stream is above the Last-Stream-Id of a GOAWAY frame, or was reset with REFUSED_STREAM. -/
abbrev unprocessedRequestIsRetried : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprocessedRequestIsRetried.watch : Watch unprocessedRequestIsRetried where read := observe fun s =>
  let due := (s.before.dueAt s.node).filterMap fun | .retry e => (s.exchange? e).bind fun x => if isIdempotent x.request.method then none else some e | _ => none
  match s.event with
  | .message _ m => (m.facts.filterMap fun | .retryOf e => if due.contains e then some ⟨true⟩ else none | _ => none)
  | .act .settled => due.map fun _ => ⟨false⟩
  | _ => []

/-- When all the possible servers are overloaded, retries are disabled automatically. -/
abbrev retriesStopInGeneralOverload : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesStopInGeneralOverload.watch : Watch retriesStopInGeneralOverload where read := inActs fun _ a => match a with | .serversOverloaded b => [⟨b⟩] | _ => []

/-- If a request is retried through a new TCP connection after the failure of the first one, mechanisms of the API may be used to reconcile the state of the resources. -/
abbrev stateMayBeReconciled : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stateMayBeReconciled.watch : Watch stateMayBeReconciled where read := inActs fun _ a => match a with | .does _ .reconcilesState b => [⟨b⟩] | _ => []

/-- A later request for a resource or context, after an error response with 3gpp-Sbi-Response-Info. `server`: the instance that sent this response. `target`: the one to which the later request goes.
From: 29.500 5.2.3.3.8 -/
structure ContextFollowed where
  info : List Parameter
  server : String
  target : String
deriving DecidableEq
def contextsFollowed (s : SbiStep) : List ContextFollowed := match s.message? with
  | none => []
  | some x => if !x.isRequest then [] else x.facts.filterMap fun
    | .sameContextAs e => (s.exchange? e).bind fun o => o.response.bind fun r => if r.status < 400 then none else some ⟨parametersIn r.headers "3gpp-sbi-response-info", targetOf o.request o.facts, targetOf x.request x.facts⟩
    | _ => none
/-- If an error response has context-transferred=true, the later requests for this resource or context go to the server instance that sent the response. -/
abbrev contextIsFollowed : Rule ContextFollowed where
  sources := [⟨"29.500", "5.2.3.3.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := "true" ∈ valuesOf x.info "context-transferred"
  demands x := x.target = x.server
  respected := ⟨parsed "context-transferred=true", "b", "b"⟩
  broken := ⟨parsed "context-transferred=true", "b", "a"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIsFollowed.watch : Watch contextIsFollowed where read := observe contextsFollowed

/-! ## Detection of duplicates -/

/-- A request that an NF originates as an HTTP client. `detects`: the NF supports the detection of duplicated request messages. `reused`: its idempotency key was first in another request, of which it is not a retransmission.
From: 29.500 5.2.8 -/
structure KeySent where
  method : String
  detects : Bool
  key : Option String
  reused : Bool := false
deriving DecidableEq
def keysSent (s : SbiStep) : List KeySent := match s.event, s.message? with
  | .message _ m, some x => if !x.isRequest || !x.originates || x.sender.kind != .nf then [] else
    let key := idempotencyKey x.headers
    let first := ((m.facts.findSome? fun | .retryOf e => some e | _ => none).bind fun e => (s.exchange? e).map (·.first)).getD m.exchange
    [{ method := x.request.method, detects := x.sender.detectsDuplicates, key := key, reused := (key.bind fun k => s.before.keys.get? (textKey [s.node, k])).any (· != first) }]
  | _, _ => []

/-- A client or a server may support the detection of duplicated request messages. -/
abbrev duplicatesMayBeDetected : Rule OccasionTaken where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicatesMayBeDetected.watch : Watch duplicatesMayBeDetected where read := inMessages fun x => if x.sender.kind == .nf then [⟨x.sender.detectsDuplicates⟩] else []

/-- A client that supports the detection of duplicated request messages puts an idempotency key in 3gpp-Sbi-Request-Info in each non-idempotent request, for example a POST. -/
abbrev nonIdempotentRequestHasAKey : Rule KeySent where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.detects = true ∧ isIdempotent x.method = false
  demands x := x.key.isSome = true
  respected := ⟨"POST", true, some "k1", false⟩
  broken := ⟨"POST", true, none, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonIdempotentRequestHasAKey.watch : Watch nonIdempotentRequestHasAKey where read := observe keysSent

/-- An idempotency key is unique: it is not used again with another request, except a retransmission of the same one. -/
abbrev keyIsNotReused : Rule KeySent where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.key.isSome = true
  demands x := x.reused = false
  respected := ⟨"POST", true, some "k1", false⟩
  broken := ⟨"POST", true, some "k1", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyIsNotReused.watch : Watch keyIsNotReused where read := observe keysSent

/-- The SCP forwards the idempotency key that it received from the client unmodified towards the target NF, whether or not it selects or reselects the target. -/
abbrev scpForwardsTheKey : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.relay.kind = .scp ∧ x.sent.isRequest = true ∧ (idempotencyKey x.received).isSome = true
  demands x := idempotencyKey x.sent.headers = idempotencyKey x.received
  respected := scpRelays [("3gpp-sbi-request-info", "idempotency-key=k1"), ("user-agent", "AMF"), ("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-nf-peer-info", "srcinst=a")] [("3gpp-sbi-request-info", "idempotency-key=k1"), ("user-agent", "AMF"), ("via", "2.0 SCP-scp1.example.com"), ("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-nf-peer-info", "srcinst=a; srcscp=SCP-scp1.example.com")]
  broken := scpRelays [("3gpp-sbi-request-info", "idempotency-key=k1")] [("3gpp-sbi-request-info", "idempotency-key=k2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpForwardsTheKey.watch : Watch scpForwardsTheKey where read := inMessages relayedMessages

/-- What a server that supports the detection of duplicated request messages does with a request that has an idempotency key. `duplicate`: it found that the request is a duplicate.
From: 29.500 5.2.8 -/
structure KeyReceived where
  duplicate : Bool
  deed : SbiDeed
  done : Bool
deriving DecidableEq
/-- A server that supports the detection of duplicated request messages may use the idempotency key to determine whether a request is duplicated, and if it is, answer from the current state of the resource or session context, as the original request has been processed. It may consider a key as expired after a timer that the operator configures. -/
abbrev serverMayUseTheKey : Rule KeyReceived where
  sources := [⟨"29.500", "5.2.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.deed ∈ [.recognizesDuplicate, .forgetsKey] ∨ x.deed = .answersFromState ∧ x.duplicate = true
  demands x := x.done = true
  respected := ⟨true, .answersFromState, true⟩
  broken := ⟨true, .recognizesDuplicate, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverMayUseTheKey.watch : Watch serverMayUseTheKey where read := inActs fun s a => match a with | .does e d b => if s.config.detectsDuplicates && (s.received e).any fun h => (idempotencyKey h).isSome then [⟨(s.found (some e)).contains .duplicate, d, b⟩] else [] | _ => []

/-- Two priorities, of which a node takes the first as the higher one.
From: 29.500 5.2.3.2.2 -/
structure PrioritiesRanked where
  higher : Nat
  lower : Nat
deriving DecidableEq
/-- A message with 3gpp-Sbi-Message-Priority 0 has the highest priority. -/
abbrev zeroIsTheHighestPriority : Rule PrioritiesRanked where
  sources := [⟨"29.500", "5.2.3.2.2"⟩, ⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.higher ≠ x.lower ∧ (x.higher = 0 ∨ x.lower = 0)
  demands x := x.higher = 0
  respected := ⟨0, 5⟩
  broken := ⟨5, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroIsTheHighestPriority.watch : Watch zeroIsTheHighestPriority where read := inActs fun _ a => match a with | .ranks a b => [⟨a, b⟩] | _ => []

end FiveG.Sbi
