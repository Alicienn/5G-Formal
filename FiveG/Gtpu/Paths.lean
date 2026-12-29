import FiveG.Gtpu.Answers

/-! Echo Requests on a path, and the reliable delivery of signalling messages (29.281 4.3.1, 7.2.1, 11, 12). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- An Echo Request that a node sends. `repeated`: it repeats one that still waits for its response. `sinceLast`: the microseconds since the last new one on this path. `usedLately`: its Sequence Number was used on this path by one of the last 65535 requests. `clash`: a request to another node that still waits for its response was sent with this number from the same address and port.
`onlyForwarding`: all the tunnels between the two nodes are for forwarding data. `inUse`: at least one tunnel uses the path.
From: 29.281 7.2.1, 29.281 4.3.1, 29.281 11 -/
structure EchoOccasion where
  repeated : Bool := false
  sinceLast : Option Nat := none
  usedLately : Bool := false
  clash : Bool := false
  inUse : Bool := true
  onlyForwarding : Bool := false
  numbered : Bool := true
deriving DecidableEq
/-- The tunnels on which G-PDUs go from the address of one node to the address of the other. -/
def tunnelsBetween (s : GtpuNode) (target : Octets) : List Tunnel := s.tunnels.toList.filterMap fun (_, t) => if t.there.any (·.address == target) then some t else none
def echoOccasions (s : GtpuStep) : List EchoOccasion := s.sent.flatMap fun x => if x.message.type != 1 then [] else
  let n := x.message.sequence.getD 0; let p := (s.before.paths.get? (keyOf [addressKey x.datagram.source, addressKey x.datagram.target])).getD {}; let l := tunnelsBetween s.before x.datagram.target
  let again := s.before.repeats x.datagram x.message
  [{ repeated := again, sinceLast := p.last.map (s.time - ·), usedLately := (p.used.get? n).any fun c => p.count - c < 65535, clash := !again && (s.before.waiting.get? (keyOf [addressKey x.datagram.source, x.datagram.sourcePort, n])).isSome,
     inUse := !l.isEmpty, onlyForwarding := !l.isEmpty && l.all (·.use != .normal), numbered := x.message.sequence.isSome }]

/-- On each path, an Echo Request is not sent more often than every 60 s. Sending again one that waits for its response, with the same Sequence Number, does not count. -/
abbrev echoEverySixtySeconds : Rule EchoOccasion where
  sources := [⟨"29.281", "7.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.repeated = false ∧ x.sinceLast.isSome = true
  demands x := ∀ t ∈ x.sinceLast, 60000000 ≤ t
  respected := { sinceLast := some 60000000 }
  broken := { sinceLast := some 59999999 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoEverySixtySeconds.watch : Watch echoEverySixtySeconds where read := observe echoOccasions

/-- A node may send an Echo Request on each path in use. -/
abbrev mayProbePaths : Rule EchoOccasion where
  sources := [⟨"29.281", "7.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.inUse = true
  respected := { sinceLast := some 60000000 }
  broken := { inUse := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayProbePaths.watch : Watch mayProbePaths where read := observe echoOccasions

/-- No Echo Request is sent for a tunnel set up between two nodes to forward user traffic, except if the forwarded data and the normal data go over the same path. -/
abbrev noEchoForForwarding : Rule EchoOccasion where
  sources := [⟨"29.281", "7.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.onlyForwarding = false
  respected := { sinceLast := some 60000000 }
  broken := { onlyForwarding := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEchoForForwarding.watch : Watch noEchoForForwarding where read := observe echoOccasions

/-- The Sequence Number of a request defines it without ambiguity on its path: among the 65536 numbers, it is not one that a request before it used since they were gone through once. -/
abbrev requestNumberIsNew : Rule EchoOccasion where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.repeated = false
  demands x := x.numbered = true ∧ x.usedLately = false
  respected := { sinceLast := some 60000000 }
  broken := { usedLately := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestNumberIsNew.watch : Watch requestNumberIsNew where read := observe echoOccasions

/-- The Sequence Number is different for each request that waits for its response, among all those sent from the same IP address and UDP port. -/
abbrev requestNumberIsUnique : Rule EchoOccasion where
  sources := [⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.repeated = false
  demands x := x.numbered = true ∧ x.clash = false
  respected := { sinceLast := some 60000000 }
  broken := { clash := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestNumberIsUnique.watch : Watch requestNumberIsUnique where read := observe echoOccasions

/-- A signalling request for which a response is defined is sent with a Sequence Number. -/
abbrev requestIsNumbered : Rule EchoOccasion where
  sources := [⟨"29.281", "11"⟩, ⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.numbered = true
  respected := { sinceLast := some 60000000 }
  broken := { numbered := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestIsNumbered.watch : Watch requestIsNumbered where read := observe echoOccasions

/-- What a node keeps and starts for a message, when it says so. `type`: of the last message that it sent to this address with this number. `answered`: its response came. `held`: it is kept in the list of the path. `started`: T3-RESPONSE is started.
From: 29.281 11 -/
structure RequestCare where
  type : Nat
  answered : Bool
  held : Option Bool := none
  started : Option Bool := none
deriving DecidableEq
def requestCares (s : GtpuStep) : List RequestCare :=
  let see (a : Octets) (n : Nat) (h t : Option Bool) : List RequestCare := match s.before.requests.get? (keyOf [addressKey a, n]) with
    | some r => [⟨1, r.answered, h, t⟩]
    | none => (s.before.lastTypes.get? (keyOf [addressKey a, n])).toList.map fun type => ⟨type, false, h, t⟩
  match s.act with
  | .holdsRequest a n b => see a n (some b) none
  | .startsT3 a n b => see a n none (some b)
  | _ => []

/-- A request for which a response is defined is kept in the list of its path until the response is received. -/
abbrev requestIsHeld : Rule RequestCare where
  sources := [⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 1 ∧ x.held.isSome = true
  demands x := x.held = some (!x.answered)
  respected := ⟨1, false, some true, none⟩
  broken := ⟨1, false, some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestIsHeld.watch : Watch requestIsHeld where read := observe requestCares

/-- T3-RESPONSE is started when a signalling request for which a response is defined is sent, and for no other message. -/
abbrev t3StartsWithRequest : Rule RequestCare where
  sources := [⟨"29.281", "11"⟩, ⟨"29.281", "12.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.answered = false ∧ x.started.isSome = true
  demands x := x.started = some (decide (x.type = 1))
  respected := ⟨1, false, none, some true⟩
  broken := ⟨1, false, none, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3StartsWithRequest.watch : Watch t3StartsWithRequest where read := observe requestCares

/-- The expiry of T3-RESPONSE for a request. `attempts`: how many times it was sent before. `most`: N3-REQUESTS. `again`: it is sent again. `told`: the upper layer is told that the transfer is not successful; `none`: the course does not say.
From: 29.281 11, 29.281 12.3 -/
structure T3Expiry where
  attempts : Nat
  most : Nat
  again : Option Bool
  told : Option Bool := none
deriving DecidableEq
def t3Expiries (s : GtpuStep) : List T3Expiry :=
  match s.act with
  | .tellsFailure a n b => if s.cause != .t3Expires a n then [] else match s.before.requests.get? (keyOf [addressKey a, n]), s.before.config.attempts with
    | some r, some m => if r.answered then [] else [⟨r.attempts, m, none, some b⟩]
    | _, _ => []
  | .settled => ((s.missed .retransmission).filterMap (·.trigger)).flatMap fun d => match d.sequence.bind fun n => s.before.requests.get? (keyOf [addressKey d.target, n]), s.before.config.attempts with
    | some r, some m => if r.answered then [] else [⟨r.attempts, m, some false, none⟩]
    | _, _ => []
  | _ => s.sent.flatMap fun x => if x.message.type == 1 && s.before.repeats x.datagram x.message then match s.before.requests.get? (keyOf [addressKey x.datagram.target, x.message.sequence.getD 0]), s.before.config.attempts with
      | some r, some m => [⟨r.attempts, m, some true, none⟩]
      | _, _ => []
    else []

/-- When T3-RESPONSE expires, the request is sent again if it was sent less than N3-REQUESTS times, and not otherwise. -/
abbrev resendsUpToN3 : Rule T3Expiry where
  sources := [⟨"29.281", "11"⟩, ⟨"29.281", "12.3"⟩, ⟨"29.281", "7.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.again.isSome = true
  demands x := x.again = some (decide (x.attempts < x.most))
  respected := ⟨1, 5, some true, none⟩
  broken := ⟨5, 5, some true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resendsUpToN3.watch : Watch resendsUpToN3 where read := observe t3Expiries

/-- If the transfer of a signalling message is not successful, the upper layer is told; not before. -/
abbrev failureIsTold : Rule T3Expiry where
  sources := [⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.told.isSome = true
  demands x := x.told = some (decide (x.most ≤ x.attempts))
  respected := ⟨5, 5, none, some true⟩
  broken := ⟨5, 5, none, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsTold.watch : Watch failureIsTold where read := observe t3Expiries

/-- The N3-REQUESTS of a node.
From: 29.281 12.3 -/
structure RequestLimit where
  most : Nat
deriving DecidableEq
def requestLimits (s : GtpuStep) : List RequestLimit := match s.act with | .configured c => (c.attempts.map (⟨·⟩)).toList | _ => []

/-- The recommended value of N3-REQUESTS is 5. -/
abbrev n3RecommendedValue : Rule RequestLimit where
  sources := [⟨"29.281", "12.3"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.most = 5
  respected := ⟨5⟩
  broken := ⟨3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3RecommendedValue.watch : Watch n3RecommendedValue where read := observe requestLimits

/-- Two responses to the same request, received twice in a row from the same address and port.
From: 29.281 11 -/
structure TwoResponses where
  first : Octets
  second : Octets
deriving DecidableEq
def twoResponses (s : GtpuStep) : List TwoResponses := s.sent.flatMap fun x => if x.message.type != 2 then [] else match s.before.answers.get? (keyOf [addressKey x.datagram.target, x.datagram.targetPort]), x.answers.bind (·.trigger) with
  | some a, some q => if a.request == q.payload then [⟨a.response, x.datagram.payload⟩] else []
  | _, _ => []

/-- All response messages for the same request have the same information. -/
abbrev sameResponseEachTime : Rule TwoResponses where
  sources := [⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.second = x.first
  respected := ⟨echoResponse 5, echoResponse 5⟩
  broken := ⟨echoResponse 5, echoResponse 5 (element 255 [0, 1])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameResponseEachTime.watch : Watch sameResponseEachTime where read := observe twoResponses

/-- An Echo Response received. `sent`: a request with its Sequence Number was sent to its source. `before`: a response to this request came before. `discarded`: it is.
From: 29.281 11 -/
structure ResponseReceived where
  sent : Bool
  before : Bool
  discarded : Bool
deriving DecidableEq
def responsesReceived (s : GtpuStep) : List ResponseReceived := match s.act, s.brought with
  | .discards b, some m => if m.message.type != 2 then [] else let r := s.start.requests.get? (keyOf [addressKey m.datagram.source, m.message.sequence.getD 0]); [⟨r.isSome, r.any (·.answered), b⟩]
  | _, _ => []

/-- A duplicated response is discarded. -/
abbrev duplicateResponseDiscarded : Rule ResponseReceived where
  sources := [⟨"29.281", "11"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.sent = true ∧ x.before = true
  demands x := x.discarded = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicateResponseDiscarded.watch : Watch duplicateResponseDiscarded where read := observe responsesReceived

/-- A response without a matching request that waits for it should be considered as a duplicate, and so discarded. -/
abbrev strayResponseDiscarded : Rule ResponseReceived where
  sources := [⟨"29.281", "11"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.sent = false
  demands x := x.discarded = true
  respected := ⟨false, false, true⟩
  broken := ⟨false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strayResponseDiscarded.watch : Watch strayResponseDiscarded where read := observe responsesReceived

end FiveG.Gtpu
