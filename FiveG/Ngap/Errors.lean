import FiveG.Ngap.State

/-! What a node does when a message that it receives has an error (38.413 10): it cannot be decoded, has IEs that the node does not comprehend, lacks IEs, is falsely constructed, or makes no sense in the state of the node.
What the node finds is said with `detects`, and nothing is deduced from the message itself: a course can be about any version of the specification. A logical error for which another clause says what to do is left to that clause. -/
namespace FiveG.Ngap

/-! ## The errors of a message -/

/-- How a node treats something wrong in a message.
From: 38.413 10.1 -/
structure ErrorTreated where
  finding : String
  class_ : String
deriving DecidableEq

/-- What is a Transfer Syntax Error, an Abstract Syntax Error or a Logical Error. A message that cannot be decoded, with a value or a list outside its ASN.1 definition, is a Transfer Syntax Error. A value that this definition allows, but not the logical range, is an Abstract Syntax Error, like an IE that is unknown, missing against its presence, in wrong order, too often there,
or there although its condition is not met. An IE or a procedure that is not supported counts as not comprehended, whatever else of the same version is. A message that is comprehended but not valid, or not compatible with the state of the receiver, is a Logical Error. -/
abbrev treatsErrorsByClass : Rule ErrorTreated where
  sources := [⟨"38.413", "10.1"⟩, ⟨"38.413", "10.2"⟩, ⟨"38.413", "10.3.1"⟩, ⟨"38.413", "10.3.2"⟩, ⟨"38.413", "10.3.3"⟩, ⟨"38.413", "10.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := findings.lookup x.finding ≠ none
  demands x := findings.lookup x.finding = some x.class_
  respected := ⟨"logical range violated", "Abstract Syntax Error"⟩
  broken := ⟨"value outside the range of the ASN.1 definition", "Abstract Syntax Error"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsErrorsByClass.watch : Watch treatsErrorsByClass where
  read := observe fun m => match m.telling "treats as an error" with | some (_, a) => (a.ies.head?.bind (·.word?)).toList.map (⟨a.detail, ·⟩) | none => []

/-- The errors that are handled in the same way.
From: 38.413 10.2, 38.413 10.3.4, 38.413 10.3.5, 38.413 10.3.6, 38.413 10.4 -/
inductive ErrorKind where
  | transferSyntax
  | procedureCode
  | typeOfMessage
  | notComprehended
  | missing
  | falselyConstructed
  | logical
deriving DecidableEq

def kindOfError (finding : String) : ErrorKind :=
  if ["unknown IE ID", "logical range violated", "IE for a functionality that is not supported"].contains finding then .notComprehended
  else if ["mandatory IE missing", "conditional IE missing though its condition is met"].contains finding then .missing
  else if ["IE in wrong order", "too many occurrences of an IE", "conditional IE present though its condition is not met"].contains finding then .falselyConstructed
  else if finding == "Procedure Code not comprehended" then .procedureCode else if finding == "Type of Message not decodable" then .typeOfMessage
  else if findings.lookup finding == some "Logical Error" then .logical else .transferSyntax

/-- An error that a node found in a message: its kind, the IE ID of the IE that it is about, and the criticality that counts.
From: 38.413 10.3.1, 38.413 10.3.2 -/
structure ErrorFound where
  kind : ErrorKind
  id : Nat := 0
  criticality : IeCriticality := .reject
deriving DecidableEq

/-- How a message reports errors: its cause, and what its Criticality Diagnostics IE has, with an item for each IE: its IE ID, IE Criticality and Type of Error.
From: 38.413 9.3.1.3, 38.413 10.1 -/
structure ReportOfErrors where
  cause : Option String := none
  procedureCode : Bool := false
  triggeringMessage : Bool := false
  procedureCriticality : Bool := false
  items : List (Nat × String × String) := []
  others : Bool := false
deriving DecidableEq

/-- What a node did about the errors of the last message that it received, once it had the time to. `name`: this message. `request`: it initiates a procedure; `failure`, `response`: the procedure has a message for an unsuccessful outcome, for the outcome. `canFail`, `canRespond`: the node has what these need; `canReturn`: it can determine to whom to send a message.
`did`: its reactions, as far as they are known. `failed`, `responded`, `indicated`: how it reported errors in the failure message, in the response and in an ERROR INDICATION, if it sent them.
From: 38.413 10.3.4.2, 38.413 10.3.5, 38.413 10.3.6, 38.413 10.4, 38.413 10.5 -/
structure ErrorsHandled where
  name : String
  request : Bool
  failure : Bool
  response : Bool
  errors : List ErrorFound
  canFail : Bool := true
  canRespond : Bool := true
  canReturn : Bool := true
  did : List (String × Bool) := []
  failed : Option ReportOfErrors := none
  responded : Option ReportOfErrors := none
  indicated : Option ReportOfErrors := none
deriving DecidableEq

namespace ErrorsHandled
/-- It is known that the node did it; that it did not. -/
def does (x : ErrorsHandled) (reaction : String) : Bool := x.did.lookup reaction == some true
def doesNot (x : ErrorsHandled) (reaction : String) : Bool := x.did.lookup reaction == some false
/-- The error is about an IE that is not comprehended or is missing, and has this criticality. -/
def has (x : ErrorsHandled) (c : IeCriticality) : Bool := x.errors.any fun e => (e.kind == .notComprehended || e.kind == .missing) && e.criticality == c
def hasKind (x : ErrorsHandled) (k : ErrorKind) : Bool := x.errors.any (·.kind == k)
/-- A logical error for which no other clause says what to do. -/
def logical (x : ErrorsHandled) : Bool := x.hasKind .logical && !x.does "follows another clause for the logical error"
/-- The errors "ignore and notify" cannot be reported in the response, for lack of information. -/
def cannotNotify (x : ErrorsHandled) : Bool := x.has .notify && x.request && x.response && !x.canRespond
/-- An error rejects the message: an IE with the criticality "reject", or a falsely constructed message. -/
def rejects (x : ErrorsHandled) : Bool := x.has .reject || x.hasKind .falselyConstructed
/-- An error of the message ends its procedure. -/
def ends (x : ErrorsHandled) : Bool := x.rejects || x.logical || x.cannotNotify
/-- Errors that keep the message from being read are the only ones handled then. -/
def readable (x : ErrorsHandled) : Bool := !x.hasKind .transferSyntax && !x.hasKind .procedureCode && !x.hasKind .typeOfMessage
end ErrorsHandled

def errorIndication : String := "ERROR INDICATION"

/-! ## Errors that end the procedure -/

def lacking : ErrorsHandled := ⟨handoverRequest, true, true, true, [{ kind := .missing, id := 10 }], true, true, true, [("executes functional requests of the message", false)], some { cause := some "Abstract syntax error (reject)", items := [(10, "reject", "missing")] }, none, none⟩

/-- A message that initiates a procedure and has an IE not comprehended or missing with the criticality "reject", or is falsely constructed, or has a logical error: the node reports it with the message for the unsuccessful outcome, if the procedure has one and the node has what this message needs. Otherwise it terminates the procedure and sends an ERROR INDICATION;
so it does too when an "ignore and notify" error cannot be reported in the response for lack of information. After a rejection it executes none of the functional requests of the message.
The text does not say what follows a logical error when the message for the unsuccessful outcome cannot be filled: this is not judged. -/
abbrev rejectsOrTerminates : Rule ErrorsHandled where
  sources := [⟨"38.413", "9.3.1.148"⟩, ⟨"38.413", "9.3.1.149"⟩, ⟨"38.413", "10.3.1"⟩, ⟨"38.413", "10.3.2"⟩, ⟨"38.413", "10.3.4.2"⟩, ⟨"38.413", "10.3.5"⟩, ⟨"38.413", "10.3.6"⟩, ⟨"38.413", "10.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.readable = true ∧ x.request = true ∧ x.name ≠ errorIndication ∧ x.canReturn = true ∧ x.ends = true ∧ (x.rejects = false → x.logical = true → x.failure = true → x.canFail = true)
  demands x :=
    (if x.failure = true ∧ x.canFail = true ∧ (x.rejects = true ∨ x.logical = true) then x.failed ≠ none else x.indicated ≠ none ∧ x.failed = none ∧ x.doesNot "terminates the procedure" = false) ∧
    x.responded = none ∧ (x.rejects = true → x.failure = true → x.does "executes functional requests of the message" = false)
  respected := lacking
  broken := { lacking with failed := none, indicated := some {} }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- The errors after which the node considers the procedure as unsuccessfully terminated and initiates local error handling: those of a response message that would reject it or are logical; any error of an ERROR INDICATION, which starts no Error Indication procedure in its turn; and any error to be answered by a message whose receiver cannot be determined. This goes before all the rest. -/
abbrev handlesLocally : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.3.4.2"⟩, ⟨"38.413", "10.3.5"⟩, ⟨"38.413", "10.3.6"⟩, ⟨"38.413", "10.4"⟩, ⟨"38.413", "10.5"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := (x.name = errorIndication ∧ x.errors ≠ []) ∨ (x.readable = true ∧ x.request = false ∧ (x.rejects = true ∨ x.logical = true)) ∨ (x.canReturn = false ∧ (x.ends = true ∨ x.has .notify = true ∨ x.hasKind .typeOfMessage = true ∨ x.errors.any (fun e => e.kind == .procedureCode && e.criticality != .ignore) = true))
  demands x := x.doesNot "initiates local error handling" = false ∧ (x.name ≠ errorIndication → x.doesNot "considers the procedure as unsuccessfully terminated" = false) ∧ (x.name = errorIndication → x.indicated = none)
  respected := ⟨handoverCommand, false, false, false, [{ kind := .notComprehended, id := 300 }], true, true, true, [("initiates local error handling", true), ("considers the procedure as unsuccessfully terminated", true)], none, none, none⟩
  broken := ⟨errorIndication, true, false, false, [{ kind := .logical }], true, true, true, [("initiates local error handling", true)], none, none, some {}⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-! ## Errors after which the procedure goes on -/

/-- When all the errors of a message are IEs not comprehended or missing with the criticality "ignore" or "ignore and notify", the node does not use the content of these IEs and continues with the procedure with the IEs that it understands. It reports those with "ignore and notify": in the response message, if the message initiates a procedure that has one; otherwise, and for a response message, with an ERROR INDICATION.
For "ignore" alone it starts no Error Indication procedure.
An IE for a functionality that the receiver does not support is such an error (10.3.2): so a node that supports the procedure but not a function asked of it "if supported" goes on with the procedure, and may tell the sender, as 4.1 says. When that IE has the criticality "reject", 10.3.4.2 has the procedure rejected instead (38.413/108). -/
abbrev ignoresAndContinues : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.3.1"⟩, ⟨"38.413", "10.3.2"⟩, ⟨"38.413", "10.3.4.2"⟩, ⟨"38.413", "10.3.5"⟩, ⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.readable = true ∧ x.name ≠ errorIndication ∧ x.canReturn = true ∧ x.ends = false ∧ (x.has .ignore = true ∨ x.has .notify = true)
  demands x := x.doesNot "continues with the procedure" = false ∧ x.does "uses the content of the IEs in error" = false ∧
    (if x.has .notify = true then (if x.request = true ∧ x.response = true then x.responded ≠ none ∨ x.failed ≠ none else x.indicated ≠ none) else x.indicated = none)
  respected := ⟨handoverRequest, true, true, true, [{ kind := .notComprehended, id := 300, criticality := .notify }], true, true, true, [("continues with the procedure", true)], none, some { items := [(300, "notify", "not understood")] }, none⟩
  broken := ⟨downlinkNas, true, false, false, [{ kind := .missing, id := 300, criticality := .notify }], true, true, true, [("continues with the procedure", true)], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-! ## Errors that keep the message from being read -/

/-- A message whose Procedure Code is not comprehended is rejected with an ERROR INDICATION if its criticality is "reject"; with "ignore and notify" the node ignores the procedure and sends an ERROR INDICATION; with "ignore" it ignores it, and sends none. In no case does it execute what the message asks. When the Type of Message cannot be decoded, it sends an ERROR INDICATION with a cause. -/
abbrev handlesUnknownProcedures : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.3.2"⟩, ⟨"38.413", "10.3.4.1"⟩, ⟨"38.413", "10.3.4.1A"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.name ≠ errorIndication ∧ x.canReturn = true ∧ x.hasKind .transferSyntax = false ∧ x.readable = false
  demands x := x.does "executes functional requests of the message" = false ∧ (x.hasKind .typeOfMessage = true → ∃ r ∈ x.indicated, r.cause ≠ none) ∧
    ∀ e ∈ x.errors, e.kind = .procedureCode → (e.criticality ≠ .ignore → x.indicated ≠ none) ∧ (e.criticality = .ignore → x.hasKind .typeOfMessage = false → x.indicated = none) ∧ (e.criticality ≠ .reject → x.doesNot "ignores the procedure" = false)
  respected := ⟨"", true, false, false, [{ kind := .procedureCode, criticality := .ignore }], true, true, true, [("ignores the procedure", true)], none, none, none⟩
  broken := ⟨"", true, false, false, [{ kind := .procedureCode, criticality := .notify }], true, true, true, [("ignores the procedure", true)], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- After a Transfer Syntax Error, except in an ERROR INDICATION, the receiver should send an ERROR INDICATION with the cause for this error. -/
abbrev indicatesTransferSyntaxErrors : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.2"⟩]
  strength := .should
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.name ≠ errorIndication ∧ x.canReturn = true ∧ x.hasKind .transferSyntax = true
  demands x := ∃ r ∈ x.indicated, r.cause = some "Transfer syntax error"
  respected := ⟨"", true, false, false, [{ kind := .transferSyntax }], true, true, true, [], none, none, some { cause := some "Transfer syntax error" }⟩
  broken := ⟨"", true, false, false, [{ kind := .transferSyntax }], true, true, true, [], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-! ## What a report says -/

def criticalityWord : IeCriticality → String | .reject => "reject" | .ignore => "ignore" | .notify => "notify"
/-- The items for the IEs to be reported: not those with the criticality "ignore". -/
def ErrorsHandled.itemsNeeded (x : ErrorsHandled) : List (Nat × String × String) := x.errors.filterMap fun e =>
  if e.criticality == .ignore then none else match e.kind with | .notComprehended => some (e.id, criticalityWord e.criticality, "not understood") | .missing => some (e.id, criticalityWord e.criticality, "missing") | _ => none
/-- An item of the report is about an IE with the criticality "ignore". -/
def ErrorsHandled.reportsIgnored (x : ErrorsHandled) (r : ReportOfErrors) : Bool := x.errors.any fun e => e.criticality == .ignore && (e.kind == .notComprehended || e.kind == .missing) && r.items.any (·.1 == e.id)
def ErrorsHandled.reports (x : ErrorsHandled) : List ReportOfErrors := x.failed.toList ++ x.responded.toList ++ x.indicated.toList

/-- The message that reports errors has in its Criticality Diagnostics IE an item for each IE not comprehended or missing with the criticality "reject" or "ignore and notify", and for no IE with the criticality "ignore". In an ERROR INDICATION, the Criticality Diagnostics IE also has the Procedure Code, the Triggering Message and the Procedure Criticality, for such an IE and for a Procedure Code that is not comprehended,
and the Procedure Code and the Triggering Message for a logical error. -/
abbrev reportsWhatWasWrong : Rule ErrorsHandled where
  sources := [⟨"38.413", "9.3.1.3"⟩, ⟨"38.413", "10.1"⟩, ⟨"38.413", "10.3.4.1"⟩, ⟨"38.413", "10.3.4.2"⟩, ⟨"38.413", "10.3.5"⟩, ⟨"38.413", "10.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.name ≠ errorIndication ∧ x.reports ≠ [] ∧ x.hasKind .transferSyntax = false ∧ x.errors ≠ []
  demands x := (∀ r ∈ x.reports, (∀ i ∈ x.itemsNeeded, i ∈ r.items) ∧ x.reportsIgnored r = false) ∧
    ∀ r ∈ x.indicated, (x.itemsNeeded ≠ [] ∨ x.hasKind .procedureCode = true → r.procedureCode = true ∧ r.triggeringMessage = true ∧ r.procedureCriticality = true) ∧ (x.logical = true → r.procedureCode = true ∧ r.triggeringMessage = true)
  respected := lacking
  broken := { lacking with failed := some { cause := some "Abstract syntax error (reject)" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- The causes of the protocol that say which error a message had. -/
def syntaxCauses : List String := ["Transfer syntax error", "Abstract syntax error (reject)", "Abstract syntax error (ignore and notify)", "Abstract syntax error (falsely constructed message)"]
/-- The errors that ended the procedure allow this cause. A falsely constructed message has a cause of its own, an IE with "reject" another; for a logical error the text only gives typical values, "Semantic error" and "Message not compatible with receiver state": any cause will do that does not name another error. -/
def ErrorsHandled.allowsCause (x : ErrorsHandled) (c : String) : Bool :=
  (x.hasKind .falselyConstructed && c == "Abstract syntax error (falsely constructed message)") || (x.has .reject && c == "Abstract syntax error (reject)") || (x.logical && !syntaxCauses.contains c) || (x.cannotNotify && !x.rejects && c == "Abstract syntax error (ignore and notify)")

/-- The cause that a node returns when an error ends the procedure reflects this error, even if errors with "ignore and notify" were found in the same procedure. For a falsely constructed message it is "Abstract syntax error (falsely constructed message)", and for a logical error an appropriate value: in these two cases the message has a cause. -/
abbrev causeReflectsTheEndingError : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.3.6"⟩, ⟨"38.413", "10.4"⟩, ⟨"38.413", "10.5"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.readable = true ∧ x.name ≠ errorIndication ∧ x.request = true ∧ x.ends = true ∧ (x.failed ≠ none ∨ x.indicated ≠ none)
  demands x := ∀ r ∈ x.failed.toList ++ x.indicated.toList, (∀ c ∈ r.cause, x.allowsCause c = true) ∧ (x.hasKind .falselyConstructed = true ∨ x.logical = true → r.cause ≠ none)
  respected := lacking
  broken := { lacking with errors := [{ kind := .falselyConstructed }, { kind := .missing, id := 10, criticality := .notify }], failed := some { cause := some "Abstract syntax error (ignore and notify)" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- What clauses 10.2 to 10.4 ask for in a message that reports an error is a minimum: the message may have other optional IEs too, if they are available, a response message included. -/
abbrev mayReportMore : Rule ErrorsHandled where
  sources := [⟨"38.413", "10.1"⟩]
  strength := .may
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.errors ≠ [] ∧ x.reports ≠ []
  demands x := ∃ r ∈ x.reports, r.others = true
  respected := { lacking with failed := some { cause := some "Abstract syntax error (reject)", items := [(10, "reject", "missing")], others := true } }
  broken := lacking
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-! ## Reading these situations -/

/-- What the IEs of a message say of errors. `others`: it has IEs beside the identifiers of the UE, the Cause and the Criticality Diagnostics. -/
def reportIn (l : List Ie) : ReportOfErrors :=
  let d := partsIn l "Criticality Diagnostics"
  { cause := wordIn l "Cause", procedureCode := Ngap.has d "Procedure Code", triggeringMessage := Ngap.has d "Triggering Message", procedureCriticality := Ngap.has d "Procedure Criticality",
    items := (itemsIn d "Information Element Criticality Diagnostics").filterMap fun i => match numberIn i "IE ID", wordIn i "IE Criticality", wordIn i "Type of Error" with | some n, some c, some t => some (n, c, t) | _, _, _ => none
    others := l.any fun i => !["AMF UE NGAP ID", "RAN UE NGAP ID", "Cause", "Criticality Diagnostics"].contains i.name }
/-- The errors said of a message that came with this number. -/
def UeView.errorsSince (u : UeView) (start : Nat) : List ErrorFound := (u.told.filter fun (n, a) => start < n && a.what == "detects").reverse.filterMap fun (_, a) => a.ies.head?.map fun i =>
  ⟨kindOfError i.name, i.number?.getD 0, match a.numbers.headD 0 with | 0 => .reject | 1 => .ignore | _ => .notify⟩
/-- The last message that this node received about the UE. -/
def UeView.lastReceived (u : UeView) (node : String) : Option SentMessage := u.last.foldl (fun b (_, s) => if s.target != node then b else match b with | some y => if y.number < s.number then some s else b | none => some s) none
/-- The errors of the last message to the node that says that it has settled, and what it did. -/
def errorsHandled (m : Moment) : List ErrorsHandled := match m.telling "settled" with
  | none => []
  | some (node, _) => match m.was.lastReceived node with
    | none => []
    | some s =>
      let u := m.was; let errors := u.errorsSince s.number
      if errors.isEmpty then [] else
      let name := s.message.name
      let procedure := answeredProcedures.find? (·.1 == name)
      let ok := procedure.map (·.2.1); let failure := procedure.bind (·.2.2)
      let can (n : Option String) := match n with | some n => (u.says s.number "has what it needs to answer" none none n).getD true | none => true
      let sent (n : Option String) := ((n.bind u.sent).filter fun r => r.source == node && s.number < r.number).map fun r => reportIn r.message.ies
      [{ name, request := !answeredProcedures.any fun (_, a, b) => a == name || b == some name, failure := failure.isSome, response := ok.isSome, errors, canFail := can failure, canRespond := can ok, canReturn := can (some errorIndication),
         did := (u.told.filter fun (n, a) => s.number < n && a.what == "reacts").map fun (_, a) => (a.detail, a.yes), failed := sent failure, responded := sent ok, indicated := sent (some errorIndication) }]

def rejectsOrTerminates.watch : Watch rejectsOrTerminates where read := observe errorsHandled
def handlesLocally.watch : Watch handlesLocally where read := observe errorsHandled
def ignoresAndContinues.watch : Watch ignoresAndContinues where read := observe errorsHandled
def handlesUnknownProcedures.watch : Watch handlesUnknownProcedures where read := observe errorsHandled
def indicatesTransferSyntaxErrors.watch : Watch indicatesTransferSyntaxErrors where read := observe errorsHandled
def reportsWhatWasWrong.watch : Watch reportsWhatWasWrong where read := observe errorsHandled
def causeReflectsTheEndingError.watch : Watch causeReflectsTheEndingError where read := observe errorsHandled
def mayReportMore.watch : Watch mayReportMore where read := observe errorsHandled

/-! ## Reading on, and the order of the IEs -/

/-- Something that a node does while it reads a message, or does not.
From: 38.413 10.3.1, 38.413 10.3.6 -/
structure MessageRead where
  act : String
  done : Bool
deriving DecidableEq

/-- After an Abstract Syntax Error the receiver reads the rest of the message, so as to act on every error. When it determines whether the order of the IEs is correct, it only considers those that its version of the specification has. -/
abbrev readsTheWholeMessage : Rule MessageRead where
  sources := [⟨"38.413", "10.3.1"⟩, ⟨"38.413", "10.3.6"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.act = "reads the remaining message" ∨ x.act = "judges the order with an IE that its version does not specify"
  demands x := x.done = decide (x.act = "reads the remaining message")
  respected := ⟨"reads the remaining message", true⟩
  broken := ⟨"judges the order with an IE that its version does not specify", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The first one is read when an Abstract Syntax Error was found in the last message to the node. -/
def readsTheWholeMessage.watch : Watch readsTheWholeMessage where
  read := observe fun m => match m.telling "reacts" with
    | none => []
    | some (node, a) => if a.detail == "judges the order with an IE that its version does not specify" then [⟨a.detail, a.yes⟩] else
      if a.detail != "reads the remaining message" then [] else match m.was.lastReceived node with
        | some s => if (m.was.errorsSince s.number).any fun e => [ErrorKind.notComprehended, .missing, .falselyConstructed].contains e.kind then [⟨a.detail, a.yes⟩] else []
        | none => []

/-! ## AP IDs -/

/-- What the node did that received a message with an erroneous AP ID. `name`: this message; `last`: it was the last one for the UE-associated logical connection. `received`: the AP IDs of the message; `indicated`: those of the ERROR INDICATION that it sent, if it sent one, and `cause`: this one has a cause, which is not known to be inappropriate.
From: 38.413 10.6 -/
structure ApIdError where
  name : String
  last : Bool
  received : List (String × Nat)
  indicated : Option (List (String × Nat))
  cause : Bool
deriving DecidableEq

/-- A first returned message with an unknown local AP ID, or a later one with an unknown local or an inconsistent remote AP ID, makes the node that receives it send an ERROR INDICATION with the AP IDs received and an appropriate cause. The last message for the connection does not, nor does an ERROR INDICATION, whose errors never start this procedure. -/
abbrev indicatesApIdErrors : Rule ApIdError where
  sources := [⟨"38.413", "10.5"⟩, ⟨"38.413", "10.6"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.name ≠ errorIndication
  demands x := if x.last = true then x.indicated = none else x.cause = true ∧ ∃ l ∈ x.indicated, ∀ i ∈ x.received, i ∈ l
  respected := ⟨downlinkNas, false, [("AMF UE NGAP ID", 7), ("RAN UE NGAP ID", 9)], some [("AMF UE NGAP ID", 7), ("RAN UE NGAP ID", 9)], true⟩
  broken := ⟨downlinkNas, false, [("AMF UE NGAP ID", 7), ("RAN UE NGAP ID", 9)], some [("AMF UE NGAP ID", 7)], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apIdsOf (m : Message) : List (String × Nat) := let l := m.ies ++ partsIn m.ies "UE NGAP ID pair"; ["AMF UE NGAP ID", "RAN UE NGAP ID"].filterMap fun n => (numberIn l n).map (n, ·)
/-- The stage of the connection makes the AP ID an error: for the first returned message, only an unknown local AP ID does. -/
def apIdIsWrong (a : Act) : Bool := a.numbers.getD 0 0 == 1 || (a.detail != "first returned" && a.numbers.getD 1 0 == 1)
/-- The last act of this kind, whatever its details. -/
def UeView.latest (u : UeView) (what : String) : Option (Nat × Act) := u.told.find? (·.2.what == what)
def indicatesApIdErrors.watch : Watch indicatesApIdErrors where
  read := observe fun m => match m.telling "settled" with
    | none => []
    | some (node, _) => match m.was.lastReceived node, m.was.latest "erroneous AP ID" with
      | some s, some (n, a) => if n < s.number || !apIdIsWrong a then [] else
        let e := (m.was.sent errorIndication).filter fun r => r.source == node && s.number < r.number
        let fitting := (m.was.since s.number "causes that fit").map fun f => f.ies.any fun c => c.word? == e.bind fun r => wordIn r.message.ies "Cause"
        [⟨s.message.name, a.detail == "last", apIdsOf s.message, e.map fun r => apIdsOf r.message, e.any (fun r => has r.message.ies "Cause") && fitting != some false⟩]
      | _, _ => []

/-- One of the two nodes, after a message with an erroneous AP ID: `receiver`, the one that received this message, or the other, which got the ERROR INDICATION; `last`: the message was the last one for the connection.
From: 38.413 10.6 -/
structure ApIdRelease where
  receiver : Bool
  last : Bool
  released : Bool
deriving DecidableEq

/-- Both nodes locally release the UE-associated logical connections, for the same NG interface, that have the erroneous AP IDs as a local or remote identifier. If the message was the last one for the connection, this is asked of the node that received it only. -/
abbrev releasesErroneousConnections : Rule ApIdRelease where
  sources := [⟨"38.413", "10.6"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.receiver = true ∨ x.last = false
  demands x := x.released = true
  respected := ⟨false, false, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The receiver is the node that no ERROR INDICATION reached since the error was found. -/
def releasesErroneousConnections.watch : Watch releasesErroneousConnections where
  read := observe fun m => match m.telling "reacts" with
    | none => []
    | some (node, a) => if a.detail != "locally releases the connections with the erroneous AP IDs" then [] else match m.was.latest "erroneous AP ID" with
      | some (n, e) => if apIdIsWrong e then [⟨!(m.was.sent errorIndication).any fun r => r.target == node && n < r.number, e.detail == "last", a.yes⟩] else []
      | none => []

end FiveG.Ngap
