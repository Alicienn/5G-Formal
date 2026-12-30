import FiveG.Http
/-! 24.560: a source AIMLE client asks another AIMLE client to take over an AI/ML task. -/
namespace FiveG.Aiml

/-- What the check of the source AIMLE client gave.
From: 24.560 5.12.2.3.2 -/
inductive Check where
  | permitted
  | refused
deriving DecidableEq

/-- A request for a direct AI/ML task transfer, as a source AIMLE client sent it to an AIMLE client, and what followed.
`taskOperation` and `taskInformation`: the types of the operation and of the information that the task to transfer really has, when they are known.
`check`: the authentication and authorization check, `none` if the AIMLE client made none. `failed`: a failure occurred while it processed the request.
`needsRedirection`: it determined that the request has to go to another AIMLE client.
`nextRequest`: what the source AIMLE client sent after a redirection.
From: 24.560 5.12.2.3.2 -/
structure DirectTransfer where
  request : Http.Request
  taskOperation : Option String := none
  taskInformation : Option String := none
  check : Option Check := none
  failed : Bool := false
  needsRedirection : Bool := false
  response : Option Http.Response := none
  nextRequest : Option Http.Request := none

/-- The values of AimlOperation, 24.560 6.3.6.3.5. -/
def operations : List String :=
  ["MODEL_INFERENCE", "MODEL_OFFLOAD", "MODEL_SPLIT", "MODEL_TRANSFER", "MODEL_TRAINING", "CONTINUE_PERFORM_INTERMEDIATE"]

/-- The values of AimlInfoType, 24.560 6.11.6.3.3. -/
def informationTypes : List String := ["INTERMEDIATE_AIML_OP_RESULTS", "INTERMEDIATE_AIML_OP_STATUS", "FIRST_MATCH"]

/-- ValTargetUe, 29.549 7.3.1.4.2.3: either a VAL user or a VAL UE. -/
def isValTargetUe (j : Json) : Bool :=
  j.isObject && j.atMostOne "valUserId" Json.isString && j.atMostOne "valUeId" Json.isString && (j.has "valUserId" != j.has "valUeId")

/-- TimeWindow, 29.122 5.2.1.2.3. -/
def isTimeWindow (j : Json) : Bool := j.isObject && j.one "startTime" Json.isDateTime && j.one "stopTime" Json.isDateTime

/-- AimleClientDirectTransferReq, 24.560 6.11.6.2.4. -/
def isDirectTransferReq (j : Json) : Bool :=
  j.isObject && j.one "requestorId" isValTargetUe && j.one "aimlTaskType" (Json.isOneOf operations) && j.one "aimlInfoType" (Json.isOneOf informationTypes)
  && j.atMostOne "aimlTaskTransferTime" isTimeWindow && j.atMostOne "timeValidity" isTimeWindow

/-- The attribute is one string: this one, if the right one is known. -/
def says (v : Json) (known : Option String) : Bool := v.string?.any fun s => known.all (· == s)

def DirectTransfer.body (t : DirectTransfer) : Json := t.request.json

/-- The status codes of 29.122 table 5.2.6-1 that apply to POST. Their responses carry a ProblemDetails. -/
def problemCodes : List Nat := [400, 401, 403, 404, 411, 413, 415, 429, 500, 503]

/-- An error status code; with one of `problemCodes`, a ProblemDetails object under its own media type. -/
def isErrorAnswer (r : Http.Response) : Bool :=
  400 ≤ r.status && r.status ≤ 599
  && (!problemCodes.contains r.status || (Http.mediaType r.headers == some "application/problem+json" && r.json.isObject))

def isRedirect (r : Http.Response) : Bool := r.status == 307 || r.status == 308

/-- The URI in the Location header. -/
def location (r : Http.Response) : Option Http.Uri := (Http.header r.headers "location").bind Http.Uri.read

/-- 307 or 308, with a Location header that gives another URI than the one asked. -/
def DirectTransfer.redirected (t : DirectTransfer) : Bool :=
  t.response.any fun r => isRedirect r && (location r).any (· != t.request.uri)

/-- A request that aims at the operation: its URI says so, or the client noted it just before. -/
def aims (es : List Event) (x : Http.Exchange) : Bool :=
  x.request.path.contains "request-direct"
  || (x.request.path.contains "aimlec-task-transfer" && x.request.path.getLast? != some "request")
  || (Http.notes es).any (·.what == "requests direct AI/ML task transfer") && (Http.notesBefore es x).any (·.what == "requests direct AI/ML task transfer")

def transferOf (es : List Event) (x : Http.Exchange) : DirectTransfer :=
  let before := Http.notesBefore es x
  let during := match x.answer with | some (m, _) => Http.notesBetween es x.server x.number m | none => []
  let noted (what : String) : Bool := during.any (·.what == what)
  let later : List Http.Request := match x.answer with
    | some (m, _) => ((Http.exchanges es).filter fun (y : Http.Exchange) => y.client == x.client && m < y.number).map (·.request)
    | none => []
  let there := (x.answer.bind fun (_, r) => location r)
  { request := x.request
    taskOperation := (Http.lastData before "type of the AI/ML operation to be transferred").map textOf
    taskInformation := (Http.lastData before "type of the AI/ML information to be transferred").map textOf
    check := if noted "source AIMLE client refused" then some .refused else if noted "source AIMLE client permitted" then some .permitted else none
    failed := noted "failure while processing the request"
    needsRedirection := noted "request needs to be redirected"
    response := x.answer.map (·.2)
    nextRequest := (later.find? fun r => some r.uri = there).or later.head? }

def transfers (es : List Event) : List (Http.Exchange × DirectTransfer) :=
  ((Http.exchanges es).filter (aims es)).map fun x => (x, transferOf es x)

/-- The request is judged. -/
def readRequests (es : List Event) : List (Nat × DirectTransfer) := (transfers es).map fun (x, t) => (x.number, t)

/-- The final response is judged. -/
def readResponses (es : List Event) : List (Nat × DirectTransfer) := (transfers es).filterMap fun (x, t) => x.answer.map fun (m, _) => (m, t)

/-- The same, when the capture tells what happens inside the AIMLE client: else a check could have been made without a trace. -/
def readChecks (es : List Event) : List (Nat × DirectTransfer) :=
  (transfers es).filterMap fun (x, t) => if Http.tells es x.server then x.answer.map fun (m, _) => (m, t) else none

/-- The same, when the source AIMLE client sent something afterwards. -/
def readFollowUps (es : List Event) : List (Nat × DirectTransfer) := (readResponses es).filter fun (_, t) => t.nextRequest.isSome

def operationPath : List String := ["aimlec-task-transfer", "v1", "request-direct"]
def bodyText : String :=
  "{\"requestorId\":{\"valUeId\":\"ue1\"},\"aimlTaskType\":\"MODEL_TRAINING\",\"aimlInfoType\":\"INTERMEDIATE_AIML_OP_STATUS\",\"aimlTaskTransferTime\":{\"startTime\":\"2026-12-29T10:00:00Z\",\"stopTime\":\"2026-12-29T11:00:00Z\"}}"
def goodRequest : Http.Request :=
  {method := "POST", path := operationPath, headers := [("host", "client2.example"), ("content-type", "application/json")], body := ascii bodyText}
def bodyWithout : Http.Request := {goodRequest with body := ascii "{\"requestorId\":{\"valUeId\":\"ue1\"}}"}
def goodTransfer : DirectTransfer where
  request := goodRequest
  taskOperation := some "MODEL_TRAINING"
  taskInformation := some "INTERMEDIATE_AIML_OP_STATUS"
  check := some .permitted
  response := some {status := 204}
def moved : Http.Response := {status := 307, headers := [("location", "https://client3.example/aimlec-task-transfer/v1/request-direct")]}
def refusal : Http.Response := {status := 403, headers := [("content-type", "application/problem+json")], body := ascii "{\"status\":403}"}

/-- POST on {apiRoot}/aimlec-task-transfer/<apiVersion>/request-direct. The root may have a path of its own. The version is "v1" by 6.11.1. -/
abbrev transferRequestLine : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩, ⟨"24.560", "6.11.1"⟩]
  strength := .must
  actors := ["source AIMLE client"]
  applies _ := True
  demands t := t.request.method = "POST" ∧ ["aimlec-task-transfer", "v1", "request-direct"].isSuffixOf t.request.path ∧ t.request.query = none
  respected := goodTransfer
  broken := {goodTransfer with request := {goodRequest with path := ["aimlec-task-transfer", "v1", "request"]}}
  respected_ok := by decide
  broken_ok := by decide
def transferRequestLine.watch : Watch transferRequestLine where read := readRequests

/-- The body is an AimleClientDirectTransferReq. -/
abbrev transferRequestBody : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩, ⟨"24.560", "6.11.6.2.4"⟩]
  strength := .must
  actors := ["source AIMLE client"]
  applies _ := True
  demands t := isDirectTransferReq t.body
  respected := goodTransfer
  broken := {goodTransfer with request := bodyWithout}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferRequestBody.watch : Watch transferRequestBody where read := readRequests

/-- Item 1: the type of the operation to be transferred. -/
abbrev givesTaskType : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .must
  actors := ["source AIMLE client"]
  applies _ := True
  demands t := t.body.one "aimlTaskType" fun v => Json.isOneOf operations v && says v t.taskOperation
  respected := goodTransfer
  broken := {goodTransfer with taskOperation := some "MODEL_SPLIT"}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesTaskType.watch : Watch givesTaskType where read := readRequests

/-- Item 2: the type of the information in the task to be transferred. -/
abbrev givesInfoType : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .must
  actors := ["source AIMLE client"]
  applies _ := True
  demands t := t.body.one "aimlInfoType" fun v => Json.isOneOf informationTypes v && says v t.taskInformation
  respected := goodTransfer
  broken := {goodTransfer with request := bodyWithout}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesInfoType.watch : Watch givesInfoType where read := readRequests

/-- Item 3: the requested time may be given. -/
abbrev mayGiveTransferTime : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .may
  actors := ["source AIMLE client"]
  applies _ := True
  demands t := t.body.one "aimlTaskTransferTime" isTimeWindow
  respected := goodTransfer
  broken := {goodTransfer with request := bodyWithout}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveTransferTime.watch : Watch mayGiveTransferTime where read := readRequests

/-- Upon receipt, the AIMLE client checks whether the source is permitted. -/
abbrev checksSource : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .must
  actors := ["AIMLE client"]
  applies _ := True
  demands t := t.check.isSome
  respected := goodTransfer
  broken := {goodTransfer with check := none}
  respected_ok := by decide
  broken_ok := by decide
def checksSource.watch : Watch checksSource where read := readChecks

/-- Not authorized, or a failure: error handling and an error status code. The last paragraph of the clause lets a request that needs it be redirected instead. -/
abbrev answersError : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩, ⟨"24.560", "6.11.7.1"⟩, ⟨"29.122", "5.2.6"⟩]
  strength := .must
  actors := ["AIMLE client"]
  applies t := t.check = some .refused ∨ t.failed = true
  demands t := t.response.any isErrorAnswer ∨ (t.needsRedirection = true ∧ t.redirected = true)
  respected := {goodTransfer with check := some .refused, response := some refusal}
  broken := {goodTransfer with check := some .refused}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersError.watch : Watch answersError where read := readResponses

/-- Authorized: 204 No Content, unless the request needs to be redirected and is. -/
abbrev answersNoContent : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .must
  actors := ["AIMLE client"]
  applies t := t.check = some .permitted ∧ t.failed = false
  demands t := t.response.any (·.status == 204) ∨ (t.needsRedirection = true ∧ t.redirected = true)
  respected := goodTransfer
  broken := {goodTransfer with response := some {status := 200}}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersNoContent.watch : Watch answersNoContent where read := readResponses

/-- A request that needs to be redirected may be answered with 307 or 308 and the URI of another AIMLE client. -/
abbrev mayRedirect : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩]
  strength := .may
  actors := ["AIMLE client"]
  applies t := t.needsRedirection = true
  demands t := t.redirected
  respected := {goodTransfer with needsRedirection := true, response := some moved}
  broken := {goodTransfer with needsRedirection := true}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRedirect.watch : Watch mayRedirect where read := readResponses

/-- A 307 or 308 gives the alternative URI in its Location header. -/
abbrev redirectGivesLocation : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩, ⟨"29.122", "5.2.10"⟩]
  strength := .must
  actors := ["AIMLE client"]
  applies t := t.response.any isRedirect
  demands t := t.response.any fun r => (location r).any (· != t.request.uri)
  respected := {goodTransfer with needsRedirection := true, response := some moved}
  broken := {goodTransfer with needsRedirection := true, response := some {status := 308}}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectGivesLocation.watch : Watch redirectGivesLocation where read := readResponses

/-- The POST request should then be sent to that URI. -/
abbrev followsRedirect : Rule DirectTransfer where
  sources := [⟨"24.560", "5.12.2.3.2"⟩, ⟨"29.122", "5.2.10"⟩]
  strength := .should
  actors := ["source AIMLE client"]
  applies t := t.redirected
  demands t := t.nextRequest.any fun n => n.method == "POST" && t.response.any (fun r => location r == some n.uri) && n.body == t.request.body
  respected := {goodTransfer with needsRedirection := true, response := some moved, nextRequest := some {goodRequest with headers := [("host", "client3.example")]}}
  broken := {goodTransfer with needsRedirection := true, response := some moved, nextRequest := some goodRequest}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followsRedirect.watch : Watch followsRedirect where read := readFollowUps

def errorOrRedirect : DirectTransfer := {goodTransfer with check := some .refused, needsRedirection := true, response := some moved}
def errorAgreesWithRedirect : Agree answersError mayRedirect := ⟨errorOrRedirect, by decide +kernel⟩
def errorAgreesWithLocation : Agree answersError redirectGivesLocation := ⟨errorOrRedirect, by decide +kernel⟩
theorem errorApartFromNoContent : Apart answersError answersNoContent := ⟨by
  intro t h k
  rcases h with h | h
  · rw [k.1] at h; cases h
  · rw [k.2] at h; cases h⟩

def requestHead (host : String) : String :=
  "POST /aimlec-task-transfer/v1/request-direct HTTP/1.1\r\nHost: " ++ host ++ "\r\nContent-Type: application/json"

/-- A request redirected, sent again and accepted, then one refused. -/
def transferScenario : List Event := [
  .inside 1 1 "client1" "type of the AI/ML operation to be transferred" (ascii "MODEL_TRAINING"),
  .inside 2 2 "client1" "type of the AI/ML information to be transferred" (ascii "INTERMEDIATE_AIML_OP_STATUS"),
  Http.write 3 "client1" "client2" (requestHead "client2.example") bodyText,
  .inside 4 4 "client2" "source AIMLE client permitted" [],
  .inside 5 5 "client2" "request needs to be redirected" [],
  Http.write 6 "client2" "client1" "HTTP/1.1 307 Temporary Redirect\r\nLocation: https://client3.example/aimlec-task-transfer/v1/request-direct" "",
  Http.write 7 "client1" "client3" (requestHead "client3.example") bodyText,
  .inside 8 8 "client3" "source AIMLE client permitted" [],
  Http.write 9 "client3" "client1" "HTTP/1.1 204 No Content" "",
  Http.write 10 "client4" "client2" (requestHead "client2.example") bodyText,
  .inside 11 11 "client2" "source AIMLE client refused" [],
  Http.write 12 "client2" "client4" "HTTP/1.1 403 Forbidden\r\nContent-Type: application/problem+json" "{\"status\":403}"]

def directTaskTransfer : Subject where
  title := "AIMLE: direct transfer of an AI/ML task between clients"
  members := [⟨transferRequestLine.watch⟩, ⟨transferRequestBody.watch⟩, ⟨givesTaskType.watch⟩, ⟨givesInfoType.watch⟩, ⟨mayGiveTransferTime.watch⟩, ⟨checksSource.watch⟩,
    ⟨answersError.watch⟩, ⟨answersNoContent.watch⟩, ⟨mayRedirect.watch⟩, ⟨redirectGivesLocation.watch⟩, ⟨followsRedirect.watch⟩]
  scenario := transferScenario
  together := Or.inr (by decide +kernel)

end FiveG.Aiml
