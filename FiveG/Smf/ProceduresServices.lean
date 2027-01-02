import FiveG.Amf.ProceduresServices
import FiveG.Smf.Transport
import FiveG.Smf.Api
import FiveG.Smf.Errors
import FiveG.Smf.Duties

/-! What the rules on the procedures of the SMF have in common (29.502 5): the tables of what a message contains in a case of a procedure, of the codes of a success, of the refusals, and of what a node does; and how a message and a deed are compared with their rows. The procedure that a request belongs to is a circumstance that its sender tells, in the words of the tables; the operation is read from the message, as `FiveG/Smf/Service.lean` says. -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed Mark marked amfMessages)

/-! ## The tables -/

/-- A thing that a message has: the ways at whose end it may stand, and the values that it may have, with no value for any. A way is the one of `FiveG.Amf.Mark`, so that `["(header)", "location"]` is a header.
From: none, it is how these tables point into a message -/
abbrev Spot := List (List String) × List String
/-- The message whose content a row gives: a request, a success with any code, a success with this code, or an error.
From: none, it is how these tables name a message -/
inductive StepMessage where
  | request | success | code (status : Nat) | error
deriving DecidableEq
/-- What the messages of some operations contain in a case of a procedure. `cases`: what the sender knows, as alternatives of conjunctions; `fails`: what it knows not to be so, all of it; `shows`, `asks`: what the message itself, and the request that it answers, have to show; `has`: the things that are there together.
From: 29.502 5
Differs: FiveG.Amf.ProcedureContent, whose operations are those of the services of the AMF, and which has one thing in each row -/
structure StepContent where
  ops : List SmfOp
  turn : StepMessage
  cases : List (List String) := [[]]
  fails : List String := []
  shows : List Mark := []
  asks : List Mark := []
  has : List Spot
/-- The codes of the successful answer to some operations in a case; `cases`, `asks` as above.
From: 29.502 5
Differs: FiveG.Amf.ProcedureAnswer, whose operations are those of the services of the AMF -/
structure StepAnswer where
  ops : List SmfOp
  cases : List (List String) := [[]]
  asks : List Mark := []
  codes : List Nat
/-- A case of a procedure in which a request is refused, with the code and the application errors of which the answer gives one; no application error when the text names none.
From: 29.502 5
Differs: FiveG.Amf.ProcedureRefusal, whose operations are those of the services of the AMF; FiveG.Smf.SessionFailure, which ties each error to its reason in any procedure -/
structure StepRefusal where
  ops : List SmfOp
  cases : List (List String)
  asks : List Mark := []
  code : Nat
  causes : List String := []
/-- What a node does, or does not, in some cases. `fails`: what it knows not to be so, all of it.
From: 29.502 5
Differs: FiveG.CommonData.CommonDuty, which has no circumstance that fails -/
structure StepDuty where
  deed : String
  cases : List (List String)
  fails : List String := []

/-! ## Questions to a message and to a deed -/

def knowsAll (told : List (String × Bool)) (cases : List (List String)) (fails : List String) : Bool := cases.any (allHold told) && fails.all fun c => told.contains (c, false)
def StepMessage.fits : StepMessage → Nat → Bool
  | .request, s => s == 0
  | .success, s => 200 ≤ s && s < 300
  | .code c, s => s == c
  | .error, s => 400 ≤ s
/-- The thing is there, at the end of one of its ways and with one of its values. -/
def hasSpot {a : String} (x : AmfSent a) (s : Spot) : Bool := s.1.any fun w => if s.2.isEmpty then x.shows (w, "") else s.2.any fun v => x.shows (w, v)
/-- The rows whose case is this message, sent by a network function. -/
def stepsOf {a : String} (x : AmfSent a) (l : List StepContent) : List StepContent := if !x.byNf then [] else let here := l.filter fun r => r.turn.fits x.status && knowsAll x.told r.cases r.fails
  if here.isEmpty then [] else let op := opIn x; here.filter fun r => op.any r.ops.contains && r.shows.all x.shows && r.asks.all x.asked
/-- All the things of the row are there. -/
def hasAllOf {a : String} (x : AmfSent a) (r : StepContent) : Bool := r.has.all (hasSpot x)
/-- None of the things of the row is there. -/
def hasNoneOf {a : String} (x : AmfSent a) (r : StepContent) : Bool := r.has.all fun s => !hasSpot x s
/-- The request succeeds, as its answer shows or as the node that answers knows. -/
def succeedsIn {a : String} (x : AmfSent a) : Bool := x.byNf && !x.isRequest && (x.succeeds || x.is FiveG.Amf.isAccepted)
def codesFor {a : String} (x : AmfSent a) (l : List StepAnswer) : List StepAnswer := if !succeedsIn x then [] else let here := l.filter fun r => knowsAll x.told r.cases []
  if here.isEmpty then [] else let op := opIn x; here.filter fun r => op.any r.ops.contains && r.asks.all x.asked
/-- The refusals whose case is this answer, unless it sends its client elsewhere. -/
def refusalsFor {a : String} (x : AmfSent a) (l : List StepRefusal) : List StepRefusal := if !x.byNf || x.isRequest || (300 ≤ x.status && x.status < 400) then [] else let here := l.filter fun r => knowsAll x.told r.cases []
  if here.isEmpty then [] else let op := opIn x; here.filter fun r => op.any r.ops.contains && r.asks.all x.asked
def refusesSo {a : String} (x : AmfSent a) (r : StepRefusal) : Bool := x.status == r.code && (r.causes.isEmpty || (errorGiven x).any r.causes.contains)
/-- The operations that a table ties to the purpose of this request. -/
def meantOps {a : String} (x : AmfSent a) (l : List (String × SmfOp)) : List SmfOp := if !x.byNf || !x.isRequest then [] else (l.filter fun (c, _) => x.is c).map (·.2)
/-- A table has the deed, in circumstances that are so. -/
def isStep {a : String} (x : AmfDeed a) (l : List StepDuty) : Bool := x.isNf && l.any fun d => d.deed == x.deed && knowsAll x.told d.cases d.fails

/-! ## Failures -/

/-- The request fails or is redirected, in one of these operations. -/
def failsIn {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := x.byNf && !x.isRequest && (300 ≤ x.status || x.is FiveG.Amf.isRefused) && isAbout x l
/-- The code is one that the table of the operation lists, or an error code that 29.500 makes mandatory for the method, as a note under each table says. -/
def failsWithAListedCode {a : String} (x : AmfSent a) : Bool := (opIn x).any fun o => 300 ≤ x.status && ((bodyOf o x.status).isSome || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory))
/-- The application errors that a procedure asks for and that the table of its operation does not list: that of a default EPS bearer that the UE reports as inactive, in a move from EPS at the anchor SMF.
From: 29.502 5.2.2.7.2 -/
def namedByAProcedure : List (SmfOp × Nat × String) := [(.createSession, 403, "DEFAULT_EPS_BEARER_INACTIVE")]
/-- An error is explained in its body: by the error type of the operation where the code has it (`ownTypeCodes`), with the problem details in `error`, and by problem details otherwise; their cause is one that the table of the operation lists for the code, one of `unlistedFailures` or one of `namedByAProcedure`. Only an error outside of the logic of the service may come without a body, with a code of `emptyCodes`. -/
def explainsItself {a : String} (x : AmfSent a) : Bool :=
  (x.sent.body.isEmpty && mayBeEmpty x && !x.isNot outsideTheLogic) ||
  ((if hasOwnType x then ((opIn x).bind SmfOp.errorType).any (sessionBook.fitsType · x.json) else x.json.isObject) && (errorGiven x).any fun c =>
    causeIsInItsRow x || namedByAProcedure.any (fun n => (opIn x) == some n.1 && x.status == n.2.1 && c == n.2.2) || unlistedFailures.any (·.cause == c) || serverCauses.any fun s => s.cause == c && s.codes.contains x.status)

/-! ## Examples -/

def asJson : List (String × String) := [("content-type", "application/json")]

end FiveG.Smf
