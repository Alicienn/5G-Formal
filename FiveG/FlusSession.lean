import FiveG.Http
/-! 26.238: a FLUS source replaces the whole configuration of a FLUS session at the FLUS sink.
The clause calls the same two nodes FLUS source and Control Source, FLUS sink and Control Sink: every rule names both. -/
namespace FiveG.Flus

/-- What the sink found out about the session that a request wants to modify. `canUpdate`: it exists and can be updated, and `done` tells whether it was, from the values of the request.
From: 26.238 7.4.2.2 -/
inductive Finding where
  | notFound
  | cannotUpdate
  | canUpdate (done : Bool)
deriving DecidableEq

/-- A request of the source for the full modification of a session, and what became of it.
`session`: the identifier of the session to modify, `representation`: its updated complete representation, `sinkFqdn`: the name of the sink, when they are known apart from the request.
`finding`: `none` if the sink did not check whether the session exists.
`otherCode`: a status code of IETF RFC 7231, outside the table of the clause, that the sink found appropriate.
From: 26.238 7.4.2.2 -/
structure FullUpdate where
  request : Http.Request
  session : Option String := none
  representation : Option Json := none
  sinkFqdn : Option String := none
  finding : Option Finding := none
  otherCode : Option Nat := none
  response : Option Http.Response := none

/-- The response to a full modification of the session whose identifier is `session`.
From: 26.238 7.4.2.2 -/
structure UpdateAnswer where
  session : String
  response : Http.Response

/-- The status codes that IETF RFC 7231 lists in clause 6.1, without the four of the table of 7.4.2.2. -/
def otherCodes : List Nat :=
  [100, 101, 201, 202, 203, 205, 206, 300, 301, 302, 303, 304, 305, 307, 400, 401, 402, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 426,
   500, 501, 502, 503, 504, 505]

def FullUpdate.status (u : FullUpdate) : Option Nat := u.response.map (·.status)

/-- The sink answers with the other code that it found appropriate, as the note of the table allows. -/
def FullUpdate.answersOther (u : FullUpdate) : Bool := u.otherCode.any fun c => otherCodes.contains c && u.status == some c

/-- `word` stands somewhere in the text, with no letter or digit next to it. `free`: the character before is neither. -/
def standsIn (word : List Char) : List Char → (free : Bool) → Bool
  | [], _ => false
  | c :: r, free =>
    (free && word.isPrefixOf (c :: r) && !(((c :: r).drop word.length).head?.any Char.isAlphanum)) || standsIn word r (!c.isAlphanum)

/-- A PUT on a path of the FLUS API, or what the source sends just after it noted that it wants a full modification. -/
def aims (es : List Event) (x : Http.Exchange) : Bool :=
  (x.request.method == "PUT" && x.request.path.contains "flus") || (Http.notes es).any (·.what == "full modification of the FLUS session") && (Http.notesBefore es x).any (·.what == "full modification of the FLUS session")

def updateOf (es : List Event) (x : Http.Exchange) : FullUpdate :=
  let before := Http.notesBefore es x
  let during := match x.answer with | some (m, _) => Http.notesBetween es x.server x.number m | none => []
  let noted (what : String) : Bool := during.any (·.what == what)
  let status := x.answer.map fun (_, r) => r.status
  { request := x.request
    session := (Http.lastData before "full modification of the FLUS session").map textOf
    representation := (Http.lastData before "updated representation of the FLUS session").bind Json.read
    sinkFqdn := (Http.lastData ((Http.notes es).filter (·.node == x.server)) "FQDN of the FLUS sink").map textOf
    finding :=
      if noted "FLUS session not found" then some .notFound
      else if noted "FLUS session cannot be updated" then some .cannotUpdate
      else if noted "FLUS session updated" then some (.canUpdate true)
      else if noted "FLUS session found" then some (.canUpdate false)
      else none
    otherCode := status.bind fun c => if otherCodes.contains c then some c else none
    response := x.answer.map (·.2) }

def fullUpdates (es : List Event) : List (Http.Exchange × FullUpdate) := ((Http.exchanges es).filter (aims es)).map fun x => (x, updateOf es x)

/-- The request is judged. -/
def readRequests (es : List Event) : List (Nat × FullUpdate) := (fullUpdates es).map fun (x, u) => (x.number, u)

/-- The final response is judged. -/
def readResponses (es : List Event) : List (Nat × FullUpdate) := (fullUpdates es).filterMap fun (x, u) => x.answer.map fun (m, _) => (m, u)

/-- The same, when the capture tells what happens inside the sink: else it could have checked without a trace. -/
def readChecks (es : List Event) : List (Nat × FullUpdate) :=
  (fullUpdates es).filterMap fun (x, u) => if Http.tells es x.server then x.answer.map fun (m, _) => (m, u) else none

def readAnswers (es : List Event) : List (Nat × UpdateAnswer) :=
  (fullUpdates es).filterMap fun (x, u) => x.answer.map fun (m, r) => (m, ⟨u.session.getD (x.request.path.getLast?.getD ""), r⟩)

def bodyText : String := "{\"fu_instantiation\":\"urn:x:rtp\"}"
def goodRequest : Http.Request where
  method := "PUT"
  path := ["flus", "v1.0", "sessions", "17"]
  headers := [("host", "sink.example.com"), ("content-type", "application/json"), ("content-length", "32")]
  body := ascii bodyText
def goodUpdate : FullUpdate where
  request := goodRequest
  session := some "17"
  representation := some (.object [("fu_instantiation", .string "urn:x:rtp")])
  sinkFqdn := some "sink.example.com"
  finding := some (.canUpdate true)
  response := some {status := 200, body := ascii "{\"id\":17}"}

/-- An HTTP PUT, on the resource of the session to modify. -/
abbrev putOnSession : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS source", "Control Source"]
  applies _ := True
  demands u := u.request.method = "PUT" ∧ ["flus", "v1.0", "sessions"].isSuffixOf u.request.path.dropLast ∧ u.request.query = none
    ∧ u.request.path.getLast? ≠ some "" ∧ u.session.all fun id => u.request.path.getLast? == some id
  respected := goodUpdate
  broken := {goodUpdate with session := some "18"}
  respected_ok := by decide
  broken_ok := by decide
def putOnSession.watch : Watch putOnSession where read := readRequests

/-- The Host field is the FQDN of the sink. -/
abbrev hostIsSink : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS source", "Control Source"]
  applies u := u.sinkFqdn.isSome
  demands u := u.sinkFqdn.any fun name => Http.hostName u.request.headers == some (String.ofList (Http.lower name.toList))
  respected := goodUpdate
  broken := {goodUpdate with sinkFqdn := some "other.example.com"}
  respected_ok := by decide
  broken_ok := by decide
def hostIsSink.watch : Watch hostIsSink where read := readRequests

/-- The Content-Type field gives the MIME type of the body, JSON. -/
abbrev contentTypeJson : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS source", "Control Source"]
  applies _ := True
  demands u := Http.mediaType u.request.headers = some "application/json"
  respected := goodUpdate
  broken := {goodUpdate with request := {goodRequest with headers := [("content-type", "text/plain")]}}
  respected_ok := by decide
  broken_ok := by decide
def contentTypeJson.watch : Watch contentTypeJson where read := readRequests

/-- The Content-Length field is the length of the body. -/
abbrev contentLengthOfBody : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS source", "Control Source"]
  applies _ := True
  demands u := Http.contentLength u.request.headers = some u.request.body.length
  respected := goodUpdate
  broken := {goodUpdate with request := {goodRequest with headers := [("content-length", "31")]}}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentLengthOfBody.watch : Watch contentLengthOfBody where read := readRequests

/-- The body is the updated complete representation of the session: an object, and the whole of what the session is to be, when that is known. -/
abbrev bodyIsWholeSession : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS source", "Control Source"]
  applies _ := True
  demands u := u.request.json.isObject ∧ u.representation.all fun whole => u.request.json.same whole
  respected := goodUpdate
  broken := {goodUpdate with representation := some (.object [("fu_instantiation", .string "urn:x:rtp"), ("processing_description", .object [])])}
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyIsWholeSession.watch : Watch bodyIsWholeSession where read := readRequests

/-- The sink checks whether the session exists. -/
abbrev checksSession : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies _ := True
  demands u := u.finding.isSome
  respected := goodUpdate
  broken := {goodUpdate with finding := none}
  respected_ok := by decide
  broken_ok := by decide
def checksSession.watch : Watch checksSession where read := readChecks

/-- If it exists, the sink may update its properties from the values of the request. -/
abbrev mayUpdate : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .may
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.finding = some (.canUpdate true) ∨ u.finding = some (.canUpdate false)
  demands u := u.finding = some (.canUpdate true)
  respected := goodUpdate
  broken := {goodUpdate with finding := some (.canUpdate false)}
  respected_ok := by decide
  broken_ok := by decide
def mayUpdate.watch : Watch mayUpdate where read := readResponses

/-- Updated: 200 OK, or 204 No Content as the alternative, or another code as the note of the table allows. -/
abbrev answersSuccess : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.finding = some (.canUpdate true)
  demands u := u.status = some 200 ∨ u.status = some 204 ∨ u.answersOther
  respected := goodUpdate
  broken := {goodUpdate with response := some {status := 403}}
  respected_ok := by decide
  broken_ok := by decide
def answersSuccess.watch : Watch answersSuccess where read := readResponses

/-- Where 200 OK is due, 204 No Content without any content may be sent instead. -/
abbrev mayAnswerNoContent : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .may
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.finding = some (.canUpdate true) ∧ u.otherCode = none
  demands u := u.response.any fun r => r.status == 204 && r.body.isEmpty
  respected := {goodUpdate with response := some {status := 204}}
  broken := goodUpdate
  respected_ok := by decide
  broken_ok := by decide
def mayAnswerNoContent.watch : Watch mayAnswerNoContent where read := readResponses

/-- The session cannot be updated: 403, or another code as the note of the table allows. -/
abbrev answersForbidden : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.finding = some .cannotUpdate
  demands u := u.status = some 403 ∨ u.answersOther
  respected := {goodUpdate with finding := some .cannotUpdate, response := some {status := 403}}
  broken := {goodUpdate with finding := some .cannotUpdate}
  respected_ok := by decide
  broken_ok := by decide
def answersForbidden.watch : Watch answersForbidden where read := readResponses

/-- The session is not found: 404, or another code as the note of the table allows. -/
abbrev answersNotFound : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.finding = some .notFound
  demands u := u.status = some 404 ∨ u.answersOther
  respected := {goodUpdate with finding := some .notFound, response := some {status := 404}}
  broken := {goodUpdate with finding := some .notFound, response := some {status := 403}}
  respected_ok := by decide
  broken_ok := by decide
def answersNotFound.watch : Watch answersNotFound where read := readResponses

/-- The note of the table: another code of IETF RFC 7231 that is appropriate may be sent. -/
abbrev mayAnswerOther : Rule FullUpdate where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .may
  actors := ["FLUS sink", "Control Sink"]
  applies u := u.otherCode.any otherCodes.contains
  demands u := u.answersOther
  respected := {goodUpdate with finding := some .cannotUpdate, otherCode := some 503, response := some {status := 503}}
  broken := {goodUpdate with finding := some .cannotUpdate, otherCode := some 503, response := some {status := 403}}
  respected_ok := by decide
  broken_ok := by decide
def mayAnswerOther.watch : Watch mayAnswerOther where read := readResponses

/-- A 200 OK carries the identifier of the session. The clause does not say in which form: anywhere in the body will do. -/
abbrev okNamesSession : Rule UpdateAnswer where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies a := a.response.status = 200
  demands a := standsIn a.session.toList (utf8 a.response.body 0 0) true
  respected := ⟨"17", {status := 200, body := ascii "{\"id\":17}"}⟩
  broken := ⟨"17", {status := 200, body := ascii "{\"id\":171}"}⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def okNamesSession.watch : Watch okNamesSession where read := readAnswers

/-- A 204 No Content has no body. -/
abbrev noContentIsEmpty : Rule UpdateAnswer where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies a := a.response.status = 204
  demands a := a.response.body.isEmpty
  respected := ⟨"17", {status := 204}⟩
  broken := ⟨"17", {status := 204, body := [49]}⟩
  respected_ok := by decide
  broken_ok := by decide
def noContentIsEmpty.watch : Watch noContentIsEmpty where read := readAnswers

/-- A 403 may carry a text that says why. -/
abbrev forbiddenMaySayWhy : Rule UpdateAnswer where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .may
  actors := ["FLUS sink", "Control Sink"]
  applies a := a.response.status = 403
  demands a := ¬ a.response.body.isEmpty
  respected := ⟨"17", {status := 403, body := ascii "session is locked"}⟩
  broken := ⟨"17", {status := 403}⟩
  respected_ok := by decide
  broken_ok := by decide
def forbiddenMaySayWhy.watch : Watch forbiddenMaySayWhy where read := readAnswers

/-- A 404 has no content. -/
abbrev notFoundIsEmpty : Rule UpdateAnswer where
  sources := [⟨"26.238", "7.4.2.2"⟩]
  strength := .must
  actors := ["FLUS sink", "Control Sink"]
  applies a := a.response.status = 404
  demands a := a.response.body.isEmpty
  respected := ⟨"17", {status := 404}⟩
  broken := ⟨"17", {status := 404, body := ascii "no such session"}⟩
  respected_ok := by decide
  broken_ok := by decide
def notFoundIsEmpty.watch : Watch notFoundIsEmpty where read := readAnswers

theorem updateApartFromForbidden : Apart mayUpdate answersForbidden := ⟨by intro u h k; rcases h with h | h <;> (rw [k] at h; cases h)⟩
theorem updateApartFromNotFound : Apart mayUpdate answersNotFound := ⟨by intro u h k; rcases h with h | h <;> (rw [k] at h; cases h)⟩
theorem successApartFromForbidden : Apart answersSuccess answersForbidden := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem successApartFromNotFound : Apart answersSuccess answersNotFound := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem noContentApartFromForbidden : Apart mayAnswerNoContent answersForbidden := ⟨fun _ h k => absurd (h.1.symm.trans k) (by decide)⟩
theorem noContentApartFromNotFound : Apart mayAnswerNoContent answersNotFound := ⟨fun _ h k => absurd (h.1.symm.trans k) (by decide)⟩
theorem forbiddenApartFromNotFound : Apart answersForbidden answersNotFound := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem noContentApartFromOther : Apart mayAnswerNoContent mayAnswerOther := ⟨by intro u h k; simp [h.2] at k⟩
def acceptedLater : FullUpdate := {goodUpdate with otherCode := some 202, response := some {status := 202}}
def updateAgreesWithOther : Agree mayUpdate mayAnswerOther := ⟨acceptedLater, by decide⟩
def successAgreesWithOther : Agree answersSuccess mayAnswerOther := ⟨acceptedLater, by decide⟩
def notFoundAgreesWithOther : Agree answersNotFound mayAnswerOther :=
  ⟨{goodUpdate with finding := some .notFound, otherCode := some 410, response := some {status := 410}}, by decide⟩
theorem okApartFromNoContent : Apart okNamesSession noContentIsEmpty := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem okApartFromForbidden : Apart okNamesSession forbiddenMaySayWhy := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem okApartFromNotFoundAnswer : Apart okNamesSession notFoundIsEmpty := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem emptyApartFromForbidden : Apart noContentIsEmpty forbiddenMaySayWhy := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem emptyApartFromNotFound : Apart noContentIsEmpty notFoundIsEmpty := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem whyApartFromNotFound : Apart forbiddenMaySayWhy notFoundIsEmpty := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩

def put (number : Nat) (id : String) : Event :=
  Http.write number "source" "sink" ("PUT /flus/v1.0/sessions/" ++ id ++ " HTTP/1.1\r\nHost: sink.example.com\r\nContent-Type: application/json\r\nContent-Length: 32") bodyText

/-- Five updates: two succeed, one is impossible, one is about an unknown session, one comes at a bad time. -/
def updateScenario : List Event := [
  .inside 1 1 "sink" "FQDN of the FLUS sink" (ascii "sink.example.com"),
  .inside 2 2 "source" "full modification of the FLUS session" (ascii "17"),
  .inside 3 3 "source" "updated representation of the FLUS session" (ascii bodyText),
  put 4 "17",
  .inside 5 5 "sink" "FLUS session updated" [],
  Http.write 6 "sink" "source" "HTTP/1.1 200 OK\r\nContent-Type: application/json" "{\"id\":17}",
  put 7 "17",
  .inside 8 8 "sink" "FLUS session updated" [],
  Http.write 9 "sink" "source" "HTTP/1.1 204 No Content" "",
  put 10 "18",
  .inside 11 11 "sink" "FLUS session cannot be updated" [],
  Http.write 12 "sink" "source" "HTTP/1.1 403 Forbidden\r\nContent-Type: text/plain" "session is locked",
  put 13 "19",
  .inside 14 14 "sink" "FLUS session not found" [],
  Http.write 15 "sink" "source" "HTTP/1.1 404 Not Found" "",
  put 16 "17",
  .inside 17 17 "sink" "FLUS session cannot be updated" [],
  Http.write 18 "sink" "source" "HTTP/1.1 503 Service Unavailable" ""]

def fullModification : Subject where
  title := "FLUS: full modification of a session"
  members := [⟨putOnSession.watch⟩, ⟨hostIsSink.watch⟩, ⟨contentTypeJson.watch⟩, ⟨contentLengthOfBody.watch⟩, ⟨bodyIsWholeSession.watch⟩, ⟨checksSession.watch⟩, ⟨mayUpdate.watch⟩,
    ⟨answersSuccess.watch⟩, ⟨mayAnswerNoContent.watch⟩, ⟨answersForbidden.watch⟩, ⟨answersNotFound.watch⟩, ⟨mayAnswerOther.watch⟩,
    ⟨okNamesSession.watch⟩, ⟨noContentIsEmpty.watch⟩, ⟨forbiddenMaySayWhy.watch⟩, ⟨notFoundIsEmpty.watch⟩]
  scenario := updateScenario
  together := Or.inr (by decide +kernel)

end FiveG.Flus
