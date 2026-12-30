import FiveG.Sbi.Correlation

/-! The protocols under the service based interfaces (29.500 5.3 to 5.5) and the purpose of signalling between PLMNs (29.500 6.14). What every node supports is in `requiredFeatures` of `Decisions.lean`. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

/-! ## Transport, serialization and definition of the APIs (29.500 5.3, 5.4, 5.5) -/

/-- An NF that registers no port number in the NRF is ready to accept connections on the default ports: TCP 80 for "http" URIs, TCP 443 for "https" URIs. -/
abbrev defaultPortsAreOpen : Rule (Decided .listensOnDefaultPorts) where
  sources := [⟨"29.500", "5.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.is .registersNoPort = true
  demands x := x.done = true
  respected := { circumstances := [(.registersNoPort, true)], done := true }
  broken := { circumstances := [(.registersNoPort, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultPortsAreOpen.watch : Watch defaultPortsAreOpen where read := decided .listensOnDefaultPorts

/-- A specification of 3GPP defines its API with the OpenAPI Specification as interface definition language. -/
abbrev apisAreWrittenInOpenApi : Rule (Decided .definesApiWithOpenApi) where
  sources := [⟨"29.500", "5.5"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies _ := True
  demands x := x.done = true
  respected := { done := true }
  broken := { done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apisAreWrittenInOpenApi.watch : Watch apisAreWrittenInOpenApi where read := decided .definesApiWithOpenApi

/-- The media type is JSON: "application/json", or a type with the suffix "+json" such as "application/problem+json". -/
def isJsonType (t : String) : Bool := t == "application/json" || t.toList.drop (t.length - 5) == "+json".toList
/-- The message has content of a JSON media type. -/
def SbiSent.hasJsonContent (x : SbiSent) : Bool := !x.body.isEmpty && (Http.mediaType x.headers).any isJsonType

/-- These bytes follow the structure of UTF-8: a byte below 128 alone, or a leading byte followed by the number of continuation bytes that it announces. `left`: how many continuation bytes are still due. Called with 0. -/
def wellEncoded : (left : Nat) → List UInt8 → Bool
  | left, [] => left == 0
  | left + 1, b :: r => 128 ≤ b && b < 192 && wellEncoded left r
  | 0, b :: r =>
    if b < 128 then wellEncoded 0 r
    else if 194 ≤ b && b < 224 then wellEncoded 1 r
    else if 224 ≤ b && b < 240 then wellEncoded 2 r
    else if 240 ≤ b && b < 245 then wellEncoded 3 r
    else false

/-- The content of a message of a JSON media type is a JSON text, as RFC 8259 defines it. -/
abbrev contentIsJson : Rule (About "JSON content") where
  sources := [⟨"29.500", "5.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.hasJsonContent = true
  demands x := (Json.read x.sent.body).isSome = true
  respected := { sent := asksFor anAmf (aPost []) [] }
  broken := { sent := asksFor anAmf { aPost [] with body := ascii "{\"a\":" } [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentIsJson.watch : Watch contentIsJson where read := about "JSON content"

/-- The strings of JSON content are encoded in UTF-8. Outside its strings, a JSON text is made of ASCII characters only, so the whole content follows UTF-8. -/
abbrev jsonStringsAreUtf8 : Rule (About "JSON content") where
  sources := [⟨"29.500", "5.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.hasJsonContent = true
  demands x := wellEncoded 0 x.sent.body = true
  respected := { sent := asksFor anAmf { aPost [] with body := [123, 34, 97, 34, 58, 34, 195, 169, 34, 125] } [] }
  broken := { sent := asksFor anAmf { aPost [] with body := [123, 34, 97, 34, 58, 34, 233, 34, 125] } [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jsonStringsAreUtf8.watch : Watch jsonStringsAreUtf8 where read := about "JSON content"

/-! ## The purpose of signalling between PLMNs (29.500 6.14) -/

/-- The sender puts 3gpp-Sbi-Interplmn-Purpose in the request itself: it did not receive it with the request that it carries on. -/
def About.putsPurpose {h : String} (x : About h) : Bool := x.sent.isRequest && x.value.isSome && x.received.isNone

/-- A request to another PLMN than the source one may carry its intended purpose in 3gpp-Sbi-Interplmn-Purpose: in a service request that an NF consumer originates, and in one that an SCP sends on with delegated discovery (model D). -/
abbrev purposeMayBeGiven : Rule (About "3gpp-sbi-interplmn-purpose") where
  sources := [⟨"29.500", "6.14.2"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.sent.isRequest = true ∧ x.sent.toOtherNetwork = true ∧
    ((x.kind = .nf ∧ x.sent.isServiceRequest = true ∧ x.sent.originates = true) ∨ (x.kind = .scp ∧ routeOf x.sent.facts = some .delegated))
  demands x := x.value.isSome = true
  respected := { sent := asksFor anAmf (aGet [("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA")]) [.known "target network" "999-01"] }
  broken := { sent := asksFor anAmf (aGet []) [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def purposeMayBeGiven.watch : Watch purposeMayBeGiven where read := about "3gpp-sbi-interplmn-purpose"

/-- The text of 3gpp-Sbi-Interplmn-Purpose after its colon, without the white space around it. -/
def purposeDetail (value : String) : List Char := Http.trim ((value.toList.dropWhile (· != ':')).drop 1)
/-- Beside the purpose, the sender may associate more information with it, to say exactly what the purpose is: after the colon of 3gpp-Sbi-Interplmn-Purpose. -/
abbrev purposeMayBeDetailed : Rule (About "3gpp-sbi-interplmn-purpose") where
  sources := [⟨"29.500", "6.14.2"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.putsPurpose = true
  demands x := ∀ v ∈ x.value, purposeDetail v ≠ []
  respected := { sent := asksFor anAmf (aGet [("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA")]) [.known "target network" "999-01"] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-interplmn-purpose", "ROAMING:")]) [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def purposeMayBeDetailed.watch : Watch purposeMayBeDetailed where read := about "3gpp-sbi-interplmn-purpose"

/-- The 3gpp-Sbi-Interplmn-Purpose of the request that a SEPP received: that of the request that it carries on, or that of the request that it answers. -/
def About.purposeReceived {h : String} (x : About h) : Option String :=
  if x.sent.isRequest then x.sent.receivedHeader "3gpp-sbi-interplmn-purpose" else headerIn x.sent.request.headers "3gpp-sbi-interplmn-purpose"
/-- The purposes that a SEPP takes for the request: "INTER_PLMN_MOBILITY" between AMFs or SMFs of two visited PLMNs; otherwise the one received, and without it "ROAMING" and "INTER_PLMN_MOBILITY". -/
def About.consideredPurposes {h : String} (x : About h) : List String :=
  if (x.known "between visited networks").contains "true" then ["INTER_PLMN_MOBILITY"]
  else (x.purposeReceived.map fun v => [purposeIn v]).getD ["ROAMING", "INTER_PLMN_MOBILITY"]
/-- One of the purposes taken is among those that the SEPP allows, in any case. -/
def About.purposeAllowed {h : String} (x : About h) : Bool := x.consideredPurposes.any fun p => (x.known "allowed purpose between PLMNs").any (sameText p)
/-- The SEPP answers the request itself with 403 and the cause REQUESTED_PURPOSE_NOT_ALLOWED. -/
def About.refusesThePurpose {h : String} (x : About h) : Bool := !x.sent.isRequest && x.sent.originates && x.sent.status == 403 && x.cause == some "REQUESTED_PURPOSE_NOT_ALLOWED"

/-- A SEPP that allows `allowed` answers 403 with REQUESTED_PURPOSE_NOT_ALLOWED to a request with this purpose, or without purpose if it is empty. -/
def seppRefusal (purpose allowed : String) : SbiSent :=
  { sender := aSepp, request := aGet (if purpose == "" then [] else [("3gpp-sbi-interplmn-purpose", purpose)]), asked := [.known "target network" "999-01"],
    response := some (aResponse 403 [] "{\"cause\":\"REQUESTED_PURPOSE_NOT_ALLOWED\"}"), facts := [.known "allowed purpose between PLMNs" allowed] }
/-- A SEPP that receives a request from an NF consumer or an SCP of its network for another network, or from its peer SEPP, takes the purpose of 3gpp-Sbi-Interplmn-Purpose; without this header, it takes the request as roaming and inter-PLMN mobility, and a request between AMFs or SMFs of two visited PLMNs as inter-PLMN mobility (`consideredPurposes`).
If one of these purposes is among those that it allows between the source and the target network, configured for a request of its network, negotiated with its peer for a request from the peer SEPP, it goes on with the request; otherwise it rejects it with 403 and REQUESTED_PURPOSE_NOT_ALLOWED. Judged when the SEPP sends the request on, or answers it with this cause. -/
abbrev seppDecidesByThePurpose : Rule (About "purpose at the SEPP") where
  sources := [⟨"29.500", "6.14.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.known "allowed purpose between PLMNs" ≠ [] ∧ ((x.sent.isRequest = true ∧ x.sent.relayed = true) ∨ x.refusesThePurpose = true)
  demands x := x.refusesThePurpose = !x.purposeAllowed
  respected := ⟨seppRefusal "SMS_INTERCONNECT" "ROAMING", none⟩
  broken := ⟨seppRefusal "" "INTER_PLMN_MOBILITY", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppDecidesByThePurpose.watch : Watch seppDecidesByThePurpose where read := about "purpose at the SEPP"

/-! ## Subject -/

/-- A SEPP that allows roaming carries on a request without purpose from its network. -/
def purposeAtTheSepp : About "purpose at the SEPP" :=
  let facts : List SbiFact := [.known "allowed purpose between PLMNs" "ROAMING", .known "target network" "999-01"]
  ⟨{ sender := aSepp, request := aGet [], asked := facts, facts := facts, carried := some [("host", "udm1.example.com")] }, none⟩

def protocolScenario : List Event := List.flatten
  [courseOf 1 defaultPortsAreOpen.respected, courseOf 2 apisAreWrittenInOpenApi.respected, courseOfMessage 3 contentIsJson.respected, courseOfMessage 4 jsonStringsAreUtf8.respected,
   courseOfMessage 5 purposeMayBeGiven.respected, courseOfMessage 6 seppDecidesByThePurpose.respected, courseOfMessage 7 purposeAtTheSepp]

def protocolSubject : Subject where
  title := "5G services: transport, serialization and the purpose between PLMNs"
  members := [⟨defaultPortsAreOpen.watch⟩, ⟨apisAreWrittenInOpenApi.watch⟩, ⟨contentIsJson.watch⟩, ⟨jsonStringsAreUtf8.watch⟩, ⟨purposeMayBeGiven.watch⟩,
    ⟨purposeMayBeDetailed.watch⟩, ⟨seppDecidesByThePurpose.watch⟩]
  scenario := protocolScenario
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
