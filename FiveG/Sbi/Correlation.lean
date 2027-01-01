import FiveG.Sbi.Decisions

/-! Communication options, requests that arrive late, and the correlation of messages (29.500 6.9, 6.11, 6.13). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## The content encodings that a server accepts -/

def asksFor (sender : SbiNode) (request : Http.Request) (facts : List SbiFact) : SbiSent := { sender := sender, next := some (if sender = anAmf then aUdm else anAmf), request := request, asked := facts, facts := facts }
def answersTo (request : Http.Request) (status : Nat) (headers : List (String × String)) (facts : List SbiFact) (asked : List SbiFact := []) : SbiSent :=
  { sender := aUdm, next := some anAmf, request := request, asked := asked, response := some (aResponse status headers), facts := facts }
def anOptions : Http.Request := { aGet with method := "OPTIONS" }
/-- The codings that the header names, without their weights. -/
def codingsIn (value : Option String) : List String := match value with | some v => (elementsOf v).filterMap fun e => (e.head?).map (·.1) | none => []
/-- The header names each encoding that the sender supports. -/
def namesTheEncodings {h : String} (x : About h) : Bool := x.value.isSome && (x.known "content encoding supported in requests").all (codingsIn x.value).contains

/-- A producer that supports specific content encodings, such as gzip, in requests for a resource names them in Accept-Encoding of the response 200 to an OPTIONS request for it. -/
abbrev optionsAnswerNamesTheEncodings : Rule (About "accept-encoding") where
  sources := [⟨"29.500", "6.9.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.sent.request.method = "OPTIONS" ∧ x.sent.status = 200 ∧ x.is .encodingsSupportedInRequests = true ∧ ¬ x.is .encodingNotSupported = true
  demands x := namesTheEncodings x = true
  respected := { sent := answersTo anOptions 200 [("accept-encoding", "gzip")] [.holds .encodingsSupportedInRequests true, .known "content encoding supported in requests" "gzip"] }
  broken := { sent := answersTo anOptions 200 [] [.holds .encodingsSupportedInRequests true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsAnswerNamesTheEncodings.watch : Watch optionsAnswerNamesTheEncodings where read := about "accept-encoding"

/-- A producer that receives a request with a content encoding that it does not support rejects it with 415, and Accept-Encoding gives the encodings that it supports in requests. -/
abbrev unsupportedEncodingIsRefused : Rule (About "accept-encoding") where
  sources := [⟨"29.500", "6.9.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.is .encodingNotSupported = true
  demands x := x.sent.status = 415 ∧ namesTheEncodings x = true
  respected := { sent := answersTo aPost 415 [("accept-encoding", "gzip")] [.holds .encodingNotSupported true, .known "content encoding supported in requests" "gzip"] }
  broken := { sent := answersTo aPost 415 [] [.holds .encodingNotSupported true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedEncodingIsRefused.watch : Watch unsupportedEncodingIsRefused where read := about "accept-encoding"

/-- A producer that supports specific content encodings in requests for the resource may name them in Accept-Encoding of a 2xx response to another request than OPTIONS. -/
abbrev successMayNameTheEncodings : Rule (About "accept-encoding") where
  sources := [⟨"29.500", "6.9.2.1"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.sent.request.method ≠ "OPTIONS" ∧ 200 ≤ x.sent.status ∧ x.sent.status < 300 ∧ x.is .encodingsSupportedInRequests = true ∧ ¬ x.is .encodingNotSupported = true
  demands x := namesTheEncodings x = true
  respected := { sent := answersTo aPost 204 [("accept-encoding", "gzip")] [.holds .encodingsSupportedInRequests true] }
  broken := { sent := answersTo aPost 204 [] [.holds .encodingsSupportedInRequests true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successMayNameTheEncodings.watch : Watch successMayNameTheEncodings where read := about "accept-encoding"

/-- A consumer may name in Accept-Encoding of a request the content encodings that it supports in the response. -/
abbrev requestMayNameTheEncodings : Rule (About "accept-encoding") where
  sources := [⟨"29.500", "6.9.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.is .encodingsSupportedInResponses = true
  demands x := codingsIn x.value ≠ []
  respected := { sent := asksFor anAmf (aGet [("accept-encoding", "gzip;q=1.0")]) [.holds .encodingsSupportedInResponses true] }
  broken := { sent := asksFor anAmf aGet [.holds .encodingsSupportedInResponses true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayNameTheEncodings.watch : Watch requestMayNameTheEncodings where read := about "accept-encoding"

/-! ## When a request times out at the client -/

/-- The milliseconds since midnight in a 3gpp-Sbi-Sender-Timestamp such as `Sun, 04 Aug 2019 08:49:37.845 GMT`. -/
def millisecondsOf (timestamp : String) : Option Nat :=
  let c := timestamp.toList.drop 17
  match decimalNumber (c.take 2), decimalNumber ((c.drop 3).take 2), decimalNumber ((c.drop 6).take 2), decimalNumber ((c.drop 9).take 3) with
  | some h, some m, some s, some ms => some (((h * 60 + m) * 60 + s) * 1000 + ms)
  | _, _, _, _ => none
/-- The timestamp and the maximum response time, in milliseconds, of a request that has both. -/
def timesIn (headers : List (String × String)) : Option (Nat × Nat) := match (headerIn headers "3gpp-sbi-sender-timestamp").bind millisecondsOf, (headerIn headers "3gpp-sbi-max-rsp-time").bind fun v => decimalNumber v.toList with
  | some a, some b => some (a, b)
  | _, _ => none
/-- The time of the day, in milliseconds, at which the request times out at its client. -/
def timeoutIn (headers : List (String × String)) : Option Nat := (timesIn headers).map fun (a, b) => (a + b) % 86400000
def timed (time : String) (most : String) : List (String × String) := [("3gpp-sbi-sender-timestamp", "Sun, 04 Aug 2019 " ++ time ++ " GMT"), ("3gpp-sbi-max-rsp-time", most)]
def relaying (relay : SbiNode) (received sent : List (String × String)) (facts : List SbiFact := []) : SbiSent :=
  { sender := relay, next := some aUdm, request := aGet sent, asked := facts, facts := facts, carried := some received }

/-- A client that originates a request may give in 3gpp-Sbi-Sender-Timestamp the time at which it originates it, and in 3gpp-Sbi-Max-Rsp-Time the longest time to complete its processing. -/
abbrev requestMayTellItsTimeout : Rule (About "time of a request") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ x.is .usesLateDetection = true
  demands x := (timesIn x.sent.headers).isSome = true
  respected := { sent := asksFor anAmf (aGet (timed "08:49:37.845" "10000")) [.holds .usesLateDetection true] }
  broken := { sent := asksFor anAmf aGet [.holds .usesLateDetection true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayTellItsTimeout.watch : Watch requestMayTellItsTimeout where read := about "time of a request"

/-- A client that sends again a request that had 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time gives the time at which it sends it again as the new timestamp, and the longest time to complete the processing of the new request. -/
abbrev resentRequestHasNewTimes : Rule (About "time of a request") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ e ∈ x.repeats, (timesIn e.headers).isSome = true
  demands x := (timesIn x.sent.headers).isSome = true ∧ ∀ e ∈ x.repeats, x.sent.header "3gpp-sbi-sender-timestamp" ≠ headerIn e.headers "3gpp-sbi-sender-timestamp"
  respected := { sent := asksFor anAmf (aGet (timed "08:49:48.000" "8000")) [], repeats := some { headers := timed "08:49:37.845" "10000" } }
  broken := { sent := asksFor anAmf (aGet (timed "08:49:37.845" "10000")) [], repeats := some { headers := timed "08:49:37.845" "10000" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resentRequestHasNewTimes.watch : Watch resentRequestHasNewTimes where read := about "time of a request"

/-- An SCP or a SEPP may forward 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time unmodified. -/
abbrev relayMayKeepTheTimes : Rule (About "times kept by a relay") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .may
  actors := ["SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.kind ≠ .nf ∧ ∃ l ∈ x.sent.carried, (timesIn l).isSome = true
  demands x := ∀ h ∈ ["3gpp-sbi-sender-timestamp", "3gpp-sbi-max-rsp-time"], x.sent.header h = x.sent.receivedHeader h
  respected := { sent := relaying anScp (timed "08:49:37.845" "10000") (timed "08:49:37.845" "10000") }
  broken := { sent := relaying anScp (timed "08:49:37.845" "10000") (timed "08:49:38.845" "9000") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayMayKeepTheTimes.watch : Watch relayMayKeepTheTimes where read := about "times kept by a relay"

/-- An SCP or a SEPP that sets 3gpp-Sbi-Sender-Timestamp to the time at which it forwards the request adjusts 3gpp-Sbi-Max-Rsp-Time, so that both still say until when the client waits for the response. -/
abbrev relayKeepsTheTimeout : Rule (About "time of a request") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.kind ≠ .nf ∧ x.sent.hasHeader "3gpp-sbi-sender-timestamp" = true ∧ ∃ l ∈ x.sent.carried, (timesIn l).isSome = true ∧ headerIn l "3gpp-sbi-sender-timestamp" ≠ x.sent.header "3gpp-sbi-sender-timestamp"
  demands x := (timeoutIn x.sent.headers).isSome = true ∧ ∀ l ∈ x.sent.carried, timeoutIn x.sent.headers = timeoutIn l
  respected := { sent := relaying anScp (timed "08:49:37.845" "10000") (timed "08:49:38.845" "9000") }
  broken := { sent := relaying anScp (timed "08:49:37.845" "10000") (timed "08:49:38.845" "10000") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayKeepsTheTimeout.watch : Watch relayKeepsTheTimeout where read := about "time of a request"

/-- A server that has to invoke an upstream service before it goes on with a request that had both headers may include them in its request to the upstream producer. -/
abbrev upstreamRequestMayHaveTimes : Rule (About "time of a request") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ x.known "milliseconds of the original request" ≠ []
  demands x := (timesIn x.sent.headers).isSome = true
  respected := { sent := asksFor anAmf (aGet (timed "08:49:38.845" "8000")) [.known "milliseconds of the original request" "10000"] }
  broken := { sent := asksFor anAmf aGet [.known "milliseconds of the original request" "10000"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upstreamRequestMayHaveTimes.watch : Watch upstreamRequestMayHaveTimes where read := about "time of a request"

/-- If this request to the upstream producer has 3gpp-Sbi-Max-Rsp-Time, its value is smaller than the one that the server received in the original request. -/
abbrev upstreamTimeIsShorter : Rule (About "time of a request") where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ x.known "milliseconds of the original request" ≠ [] ∧ x.sent.hasHeader "3gpp-sbi-max-rsp-time" = true
  demands x := ∀ v ∈ x.known "milliseconds of the original request", ∀ w ∈ x.sent.header "3gpp-sbi-max-rsp-time", (decimalNumber w.toList).getD 0 < (decimalNumber v.toList).getD 0
  respected := { sent := asksFor anAmf (aGet (timed "08:49:38.845" "8000")) [.known "milliseconds of the original request" "10000"] }
  broken := { sent := asksFor anAmf (aGet (timed "08:49:38.845" "10000")) [.known "milliseconds of the original request" "10000"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upstreamTimeIsShorter.watch : Watch upstreamTimeIsShorter where read := about "time of a request"

/-! ## The UE in 3gpp-Sbi-Correlation-Info -/

/-- The UE identifiers in the header, each with its type before the hyphen. -/
def identifiersIn (value : Option String) : List (String × String) := match value with | some v => correlations v | none => []
def supi : String := "imsi-345012123123123"
def aboutUe (value : String) : List (String × String) := [("3gpp-sbi-correlation-info", value)]

/-- If it supports it and the policy of the operator has it used, a consumer or a producer may identify in 3gpp-Sbi-Correlation-Info the UE to which a request or a response is related, except in an error response to a request that did not have the header. -/
abbrev ueMayBeNamed : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.1"⟩, ⟨"29.500", "6.13.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.originates = true ∧ x.is .correlationIsConfigured = true ∧ ¬ (x.sent.isError = true ∧ x.asked = none)
  demands x := identifiersIn x.value ≠ []
  respected := { sent := asksFor anAmf (aGet (aboutUe supi)) [.holds .correlationIsConfigured true] }
  broken := { sent := asksFor anAmf aGet [.holds .correlationIsConfigured true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayBeNamed.watch : Watch ueMayBeNamed where read := about "3gpp-sbi-correlation-info"

/-- 3gpp-Sbi-Correlation-Info has at least one UE identifier, and no more than one of each type. -/
abbrev oneIdentifierOfEachType : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.originates = true ∧ x.value.isSome = true ∧ ¬ (x.sent.isError = true ∧ x.asked = none)
  demands x := identifiersIn x.value ≠ [] ∧ ((identifiersIn x.value).map (·.1)).Nodup
  respected := { sent := asksFor anAmf (aGet (aboutUe (supi ++ "; msisdn-1234567"))) [] }
  broken := { sent := asksFor anAmf (aGet (aboutUe (supi ++ "; imsi-345012123123124"))) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneIdentifierOfEachType.watch : Watch oneIdentifierOfEachType where read := about "3gpp-sbi-correlation-info"

/-- In a request, the client puts the SUPI in 3gpp-Sbi-Correlation-Info when it is available, and otherwise a UE identity that it knows. -/
abbrev supiIsPreferred : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ x.value.isSome = true ∧ (x.known "SUPI" ≠ [] ∨ x.known "UE identifier" ≠ [])
  demands x := ∃ u ∈ if x.known "SUPI" ≠ [] then x.known "SUPI" else x.known "UE identifier", ∃ i ∈ correlations u, i ∈ identifiersIn x.value
  respected := { sent := asksFor anAmf (aGet (aboutUe supi)) [.known "SUPI" supi, .known "UE identifier" "msisdn-1234567"] }
  broken := { sent := asksFor anAmf (aGet (aboutUe "msisdn-1234567")) [.known "SUPI" supi, .known "UE identifier" "msisdn-1234567"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiIsPreferred.watch : Watch supiIsPreferred where read := about "3gpp-sbi-correlation-info"

/-- In its response to a request with 3gpp-Sbi-Correlation-Info, successful or not, the server may include the header with the same UE identity. -/
abbrev responseMayNameTheSameUe : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.asked.isSome = true
  demands x := x.value = x.asked
  respected := { sent := answersTo (aGet (aboutUe supi)) 404 (aboutUe supi) [] }
  broken := { sent := answersTo (aGet (aboutUe supi)) 404 [] [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseMayNameTheSameUe.watch : Watch responseMayNameTheSameUe where read := about "3gpp-sbi-correlation-info"

/-- The server may include 3gpp-Sbi-Correlation-Info in a successful response also when the request did not have it. -/
abbrev successMayNameTheUe : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.originates = true ∧ 200 ≤ x.sent.status ∧ x.sent.status < 300 ∧ x.asked = none
  demands x := x.value.isSome = true
  respected := { sent := answersTo aGet 204 (aboutUe supi) [] }
  broken := { sent := answersTo aGet 204 [] [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successMayNameTheUe.watch : Watch successMayNameTheUe where read := about "3gpp-sbi-correlation-info"

/-- The server does not include 3gpp-Sbi-Correlation-Info in an error response if the request did not have it. -/
abbrev errorDoesNotNameTheUe : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.originates = true ∧ x.sent.isError = true ∧ x.asked = none
  demands x := x.value = none
  respected := { sent := answersTo aGet 404 [] [] }
  broken := { sent := answersTo aGet 404 (aboutUe supi) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorDoesNotNameTheUe.watch : Watch errorDoesNotNameTheUe where read := about "3gpp-sbi-correlation-info"

/-- The notification requests for a subscription have 3gpp-Sbi-Correlation-Info with the UE identifier stored with it. -/
abbrev notificationsNameTheStoredUe : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.sent.isCallbackRequest = true ∧ x.sent.originates = true ∧ x.known "stored UE identifier" ≠ []
  demands x := ∀ u ∈ x.known "stored UE identifier", ∀ i ∈ correlations u, i ∈ identifiersIn x.value
  respected := { sent := asksFor aUdm (aPost (aboutUe supi)) [.callback "Nudm_SDM_Notification" 2, .known "stored UE identifier" supi] }
  broken := { sent := asksFor aUdm aPost [.callback "Nudm_SDM_Notification" 2, .known "stored UE identifier" supi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsNameTheStoredUe.watch : Watch notificationsNameTheStoredUe where read := about "3gpp-sbi-correlation-info"

/-- An SCP that forwards a request or a response with 3gpp-Sbi-Correlation-Info forwards this header unmodified. -/
abbrev scpKeepsTheCorrelation : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.received.isSome = true
  demands x := x.value = x.received
  respected := { sent := relaying anScp (aboutUe supi) (aboutUe supi) }
  broken := { sent := relaying anScp (aboutUe supi) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpKeepsTheCorrelation.watch : Watch scpKeepsTheCorrelation where read := about "3gpp-sbi-correlation-info"

/-- Between PLMNs, a SEPP may remove 3gpp-Sbi-Correlation-Info by the policy of the operator and regulation, and 3gpp-Sbi-NF-Peer-Info by the policy of the operator. -/
abbrev seppMayRemoveTheCorrelation : Rule (About "correlation between PLMNs") where
  sources := [⟨"29.500", "6.13.2.2"⟩, ⟨"29.500", "6.13.3.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .operatorPolicyAllows = true ∧ ∃ h ∈ ["3gpp-sbi-correlation-info", "3gpp-sbi-nf-peer-info"], (x.sent.receivedHeader h).isSome = true
  demands x := ∃ h ∈ ["3gpp-sbi-correlation-info", "3gpp-sbi-nf-peer-info"], (x.sent.receivedHeader h).isSome = true ∧ x.sent.header h = none
  respected := { sent := relaying aSepp (aboutUe supi) [] [.known "target network" "999-01", .holds .operatorPolicyAllows true] }
  broken := { sent := relaying aSepp (aboutUe supi) (aboutUe supi) [.known "target network" "999-01", .holds .operatorPolicyAllows true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppMayRemoveTheCorrelation.watch : Watch seppMayRemoveTheCorrelation where read := about "correlation between PLMNs"

/-! ## The peers in 3gpp-Sbi-NF-Peer-Info -/

def peer {h : String} (x : About h) (name : String) : List String := valuesOf (x.sent.parameters "3gpp-sbi-nf-peer-info") name
/-- What the request gives, for a response. -/
def peerAsked {h : String} (x : About h) (name : String) : List String := valuesOf (parametersIn x.sent.request.headers "3gpp-sbi-nf-peer-info") name
def peers (text : String) : List (String × String) := [("3gpp-sbi-nf-peer-info", text)]
/-- The destination that the request names is not the server that answers. -/
def wasForAnother {h : String} (x : About h) : Bool := (peerAsked x "dstinst").any (· != x.sent.sender.instanceId) || (peerAsked x "dstservinst").any fun i => (x.known "own service instance").any (· != i)
/-- The names of an SCP and of a SEPP in this header. -/
def relayName (n : SbiNode) : String := (if n.kind == .scp then "SCP-" else "SEPP-") ++ n.fqdn

/-- A request or a response of an NF has 3gpp-Sbi-NF-Peer-Info with its NF instance ID or NF service instance ID as source, also a response to a request without this header. A request has the NF instance ID, or the NF service instance ID, of the destination if it is available, and otherwise its FQDN if it is known. -/
abbrev messagesNameTheirNfs : Rule (About "3gpp-sbi-nf-peer-info") where
  sources := [⟨"29.500", "6.13.3.1"⟩, ⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.sent.originates = true
  demands x := (peer x "srcinst" ≠ [] ∨ peer x "srcservinst" ≠ []) ∧ (x.sent.isRequest = true → if x.known "target instance" ≠ [] ∨ x.known "target service instance" ≠ [] then (∀ i ∈ peer x "dstinst", i ∈ x.known "target instance") ∧ (peer x "dstinst" ≠ [] ∨ peer x "dstservinst" ≠ []) else ∀ f ∈ x.known "FQDN of the destination", f ∈ peer x "dstfqdn")
  respected := { sent := asksFor anAmf (aGet (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceB))) [.known "target instance" instanceB] }
  broken := { sent := asksFor anAmf (aGet (peers ("srcinst=" ++ instanceA))) [.known "target instance" instanceB] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesNameTheirNfs.watch : Watch messagesNameTheirNfs where read := about "3gpp-sbi-nf-peer-info"

/-- The response to a request with 3gpp-Sbi-NF-Peer-Info has the header with the source and the destination swapped: the instances of the source of the request are the destination, and those of its destination are the source. If the request gave the FQDN of the destination NF, it is the FQDN of the source in the response. If the request was not for the instance that answers, the source is that of `newInstanceIsTold`. -/
abbrev responseSwapsThePeers : Rule (About "3gpp-sbi-nf-peer-info") where
  sources := [⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.asked.isSome = true
  demands x := ∀ p ∈ [("srcinst", "dstinst"), ("srcservinst", "dstservinst"), ("dstfqdn", "srcfqdn")] ++ (if wasForAnother x then [] else [("dstinst", "srcinst"), ("dstservinst", "srcservinst")]), ∀ v ∈ peerAsked x p.1, v ∈ peer x p.2
  respected := { sent := answersTo (aGet (peers ("srcinst=" ++ instanceA ++ "; dstfqdn=udm1.example.com"))) 204 (peers ("srcinst=" ++ instanceB ++ "; srcfqdn=udm1.example.com; dstinst=" ++ instanceA)) [] }
  broken := { sent := answersTo (aGet (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceB))) 204 (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceB)) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseSwapsThePeers.watch : Watch responseSwapsThePeers where read := about "3gpp-sbi-nf-peer-info"

/-- If the destination in the request is not the NF instance or NF service instance that answers, for example because its identifier has changed, the response has the present identifiers. -/
abbrev newInstanceIsTold : Rule (About "3gpp-sbi-nf-peer-info") where
  sources := [⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.asked.isSome = true ∧ wasForAnother x = true
  demands x := (∀ i ∈ peerAsked x "dstinst", i ≠ x.sent.sender.instanceId → peer x "srcinst" = [x.sent.sender.instanceId]) ∧ ∀ i ∈ peerAsked x "dstservinst", ∀ j ∈ x.known "own service instance", i ≠ j → peer x "srcservinst" = [j]
  respected := { sent := answersTo (aGet (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceA))) 204 (peers ("srcinst=" ++ instanceB ++ "; dstinst=" ++ instanceA)) [] }
  broken := { sent := answersTo (aGet (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceA))) 204 (peers ("srcinst=" ++ instanceA ++ "; dstinst=" ++ instanceA)) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newInstanceIsTold.watch : Watch newInstanceIsTold where read := about "3gpp-sbi-nf-peer-info"

/-- When it forwards a message with 3gpp-Sbi-NF-Peer-Info, an SCP sets srcscp to itself and dstscp to the SCP that comes next, and leaves out dstscp if none does. A SEPP that sends the message to an SCP sets dstscp to it. -/
abbrev relaysNameTheScps : Rule (About "3gpp-sbi-nf-peer-info") where
  sources := [⟨"29.500", "6.13.3.2"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.kind = .scp ∨ x.kind = .sepp ∧ x.sent.nextIs .scp = true) ∧ x.received.isSome = true ∧ x.value.isSome = true ∧ x.sent.next.isSome = true
  demands x := (x.kind = .scp → peer x "srcscp" = [relayName x.sent.sender]) ∧ peer x "dstscp" = if x.sent.nextIs .scp then x.sent.next.toList.map relayName else []
  respected := { sent := relaying anScp (peers ("srcinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com")) (peers ("srcinst=" ++ instanceA ++ "; srcscp=SCP-scp1.example.com")) }
  broken := { sent := relaying anScp (peers ("srcinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com")) (peers ("srcinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysNameTheScps.watch : Watch relaysNameTheScps where read := about "3gpp-sbi-nf-peer-info"

/-- An SCP or a SEPP that generates an error response to a request with 3gpp-Sbi-NF-Peer-Info puts the header in it: the source is the SCP or the SEPP, and the destination is the source that the request gave. -/
abbrev relayErrorNamesTheRelay : Rule (About "3gpp-sbi-nf-peer-info") where
  sources := [⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["SCP", "SEPP"]
  applies x := (x.kind = .scp ∨ x.kind = .sepp) ∧ x.sent.isError = true ∧ x.sent.originates = true ∧ x.asked.isSome = true
  demands x := peer x (if x.kind = .scp then "srcscp" else "srcsepp") = [relayName x.sent.sender] ∧ ∀ p ∈ [("srcinst", "dstinst"), ("srcservinst", "dstservinst")], ∀ v ∈ peerAsked x p.1, v ∈ peer x p.2
  respected := { sent := { answersTo (aGet (peers ("srcinst=" ++ instanceA))) 400 (peers ("srcscp=SCP-scp1.example.com; dstinst=" ++ instanceA)) [] with sender := anScp } }
  broken := { sent := { answersTo (aGet (peers ("srcinst=" ++ instanceA))) 400 [] [] with sender := anScp } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayErrorNamesTheRelay.watch : Watch relayErrorNamesTheRelay where read := about "3gpp-sbi-nf-peer-info"

/-! ## Decisions -/

/-- A consumer may use the OPTIONS method to determine the communication options that a producer supports for a target resource, such as the content encodings in requests. -/
abbrev optionsMayBeAsked : Rule (Decided .sendsOptions) where
  sources := [⟨"29.500", "6.9.1"⟩, ⟨"29.500", "6.9.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .wantsToKnowEncodings = true
  demands x := x.done = true
  respected := { circumstances := [(.wantsToKnowEncodings, true)], done := true }
  broken := { circumstances := [(.wantsToKnowEncodings, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsMayBeAsked.watch : Watch optionsMayBeAsked where read := decided .sendsOptions

/-- The receiver of Accept-Encoding may determine from it the content encodings that the peer supports: a consumer, those in requests for the resource; a producer, those in the response. -/
abbrev acceptEncodingMayTeach : Rule (Decided .learnsFromAcceptEncoding) where
  sources := [⟨"29.500", "6.9.1"⟩, ⟨"29.500", "6.9.2.1"⟩, ⟨"29.500", "6.9.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .acceptEncodingReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.acceptEncodingReceived, true)], done := true }
  broken := { circumstances := [(.acceptEncodingReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptEncodingMayTeach.watch : Watch acceptEncodingMayTeach where read := decided .learnsFromAcceptEncoding

/-- A producer may determine the content encodings that the consumer supports in notification requests from 3gpp-Sbi-Notif-Accepted-Encoding in the subscription request. -/
abbrev notifEncodingMayTeach : Rule (Decided .learnsFromNotifEncoding) where
  sources := [⟨"29.500", "6.9.2.1"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .notifEncodingReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.notifEncodingReceived, true)], done := true }
  broken := { circumstances := [(.notifEncodingReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifEncodingMayTeach.watch : Watch notifEncodingMayTeach where read := decided .learnsFromNotifEncoding

/-- For the detection of late requests, the HTTP client and the HTTP server are NTP synchronized. -/
abbrev clocksAreSynchronized : Rule (Decided .isNtpSynchronized) where
  sources := [⟨"29.500", "6.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .detectsLateRequests = true
  demands x := x.done = true
  respected := { circumstances := [(.detectsLateRequests, true)], done := true }
  broken := { circumstances := [(.detectsLateRequests, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clocksAreSynchronized.watch : Watch clocksAreSynchronized where read := decided .isNtpSynchronized

/-- The detection of late requests may be used, if the policy of the operator allows it, between NFs of the same PLMN and of different PLMNs. -/
abbrev lateDetectionMayBeUsed : Rule (Decided .appliesLateDetection) where
  sources := [⟨"29.500", "6.11.1"⟩, ⟨"29.500", "6.11.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .operatorPolicyAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.insidePlmn, true), (.operatorPolicyAllows, true)], done := true }
  broken := { circumstances := [(.insidePlmn, true), (.operatorPolicyAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateDetectionMayBeUsed.watch : Watch lateDetectionMayBeUsed where read := decided .appliesLateDetection

/-- The detection of late requests is not used where the policy of the operator does not allow it. -/
abbrev lateDetectionNeedsThePolicy : Rule (Decided .appliesLateDetection) where
  sources := [⟨"29.500", "6.11.1"⟩, ⟨"29.500", "6.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isNot .operatorPolicyAllows = true
  demands x := x.done = false
  respected := { circumstances := [(.insidePlmn, false), (.operatorPolicyAllows, false)], done := false }
  broken := { circumstances := [(.insidePlmn, false), (.operatorPolicyAllows, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateDetectionNeedsThePolicy.watch : Watch lateDetectionNeedsThePolicy where read := decided .appliesLateDetection

/-- A server that receives a request with 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time checks that it has not already timed out at the client that originated it. -/
abbrev timeoutIsChecked : Rule (Decided .checksTimeout) where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .timesReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.timesReceived, true)], done := true }
  broken := { circumstances := [(.timesReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeoutIsChecked.watch : Watch timeoutIsChecked where read := decided .checksTimeout

/-- The server may do similar checks during the processing of the request, for example when it receives the response of an upstream NF service. -/
abbrev timeoutMayBeCheckedAgain : Rule (Decided .checksTimeoutAgain) where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .timesReceived = true ∧ x.is .processingContinues = true
  demands x := x.done = true
  respected := { circumstances := [(.timesReceived, true), (.processingContinues, true)], done := true }
  broken := { circumstances := [(.timesReceived, true), (.processingContinues, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeoutMayBeCheckedAgain.watch : Watch timeoutMayBeCheckedAgain where read := decided .checksTimeoutAgain

/-- Based on its local configuration, the server may reject a request that is known to have timed out, or drop it. -/
abbrev lateRequestMayBeRefused : Rule (Decided .rejectsOrDrops) where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .timedOutAtClient = true ∧ x.is .localConfigurationAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.timedOutAtClient, true), (.localConfigurationAllows, true)], done := true }
  broken := { circumstances := [(.timedOutAtClient, true), (.localConfigurationAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateRequestMayBeRefused.watch : Watch lateRequestMayBeRefused where read := decided .rejectsOrDrops

/-- A server that rejects or drops a request that has timed out initiates the release of the resources that it created for it at an upstream entity. -/
abbrev upstreamResourcesAreReleased : Rule (Decided .releasesUpstreamResources) where
  sources := [⟨"29.500", "6.11.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .refusedForTimeout = true ∧ x.is .upstreamResourcesCreated = true
  demands x := x.done = true
  respected := { circumstances := [(.refusedForTimeout, true), (.upstreamResourcesCreated, true)], done := true }
  broken := { circumstances := [(.refusedForTimeout, true), (.upstreamResourcesCreated, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upstreamResourcesAreReleased.watch : Watch upstreamResourcesAreReleased where read := decided .releasesUpstreamResources

/-- A server that supports 3gpp-Sbi-Correlation-Info stores the UE identifier received in it with a request that creates a subscription. -/
abbrev ueIdentifierIsStored : Rule (Decided .storesUeIdentifier) where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .supportsCorrelation = true ∧ x.is .receivesSubscription = true ∧ x.is .ueIdentifierReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.supportsCorrelation, true), (.receivesSubscription, true), (.ueIdentifierReceived, true)], done := true }
  broken := { circumstances := [(.supportsCorrelation, true), (.receivesSubscription, true), (.ueIdentifierReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdentifierIsStored.watch : Watch ueIdentifierIsStored where read := decided .storesUeIdentifier

/-- An NF that selects a UE identifier for 3gpp-Sbi-Correlation-Info complies with the requirements specific to the interface and with the security requirements. -/
abbrev ueIdentifierRespectsSecurity : Rule (Decided .followsSecurityForIdentifier) where
  sources := [⟨"29.500", "6.13.2.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .choosesUeIdentifier = true
  demands x := x.done = true
  respected := { circumstances := [(.choosesUeIdentifier, true)], done := true }
  broken := { circumstances := [(.choosesUeIdentifier, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdentifierRespectsSecurity.watch : Watch ueIdentifierRespectsSecurity where read := decided .followsSecurityForIdentifier

/-- Based on the policy of the operator and on regulation, some UE identifiers may be not allowed in 3gpp-Sbi-Correlation-Info for certain messages. -/
abbrev identifiersMayBeForbidden : Rule (Decided .forbidsIdentifier) where
  sources := [⟨"29.500", "6.13.2.1"⟩]
  strength := .may
  actors := ["operator"]
  applies x := x.is .supportsCorrelation = true
  demands x := x.done = true
  respected := { circumstances := [(.supportsCorrelation, true)], done := true }
  broken := { circumstances := [(.supportsCorrelation, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiersMayBeForbidden.watch : Watch identifiersMayBeForbidden where read := decided .forbidsIdentifier

/-- In indirect communication, an SCP that received a request with 3gpp-Sbi-Correlation-Info includes the header unmodified in the NF discovery request that it sends to the NRF for it, and in the request that it sends to an alternative NF. -/
abbrev scpCopiesTheCorrelation : Rule (Decided .copiesCorrelationInfo) where
  sources := [⟨"29.500", "6.13.2.2"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .indirectCommunication = true ∧ x.is .correlationInfoReceived = true ∧ (x.is .initiatesDiscovery = true ∨ x.is .sendsToAlternative = true)
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.indirectCommunication, true), (.correlationInfoReceived, true), (.initiatesDiscovery, true)], done := true }
  broken := { kind := .scp, circumstances := [(.indirectCommunication, true), (.correlationInfoReceived, true), (.initiatesDiscovery, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpCopiesTheCorrelation.watch : Watch scpCopiesTheCorrelation where read := decided .copiesCorrelationInfo

end FiveG.Sbi
