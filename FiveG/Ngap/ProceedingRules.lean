import FiveG.Ngap.ContextScenarios
import FiveG.Ngap.Requests

/-! When a node goes on with a procedure of 38.413, and when it may break it off: a functionality asked for only "if supported" that the receiver does not support (4.1), and the interruption for a handover (8.2.1.2, 8.2.3.2). -/
namespace FiveG.Ngap

/-! ## 4.1: a functionality that is not supported -/

/-- A request with IEs that ask for a functionality only if it is supported, where the receiver was said not to support them, and can otherwise do what is asked. `unsupported`: these IEs. `answer`: the message with which it answers; none if it had all the time it needs and sent nothing.
From: 38.413 4.1 -/
structure UnsupportedAsked where
  request : String
  unsupported : List String
  answer : Option String
deriving DecidableEq

/-- The names of these IEs and of those inside them, down to this depth. -/
def namesWithin : Nat → List Ie → List String
  | 0, _ => []
  | d + 1, l => l.flatMap fun i => i.name :: namesWithin d i.parts

/-- The receiver goes on with the procedure as if the functionality had not been asked for: it answers with the message of the successful outcome, neither with the one of the unsuccessful outcome nor with silence. The functionality that the text asks for without "if supported" is not meant here: failing at it is a failure of the procedure. -/
abbrev unsupportedDoesNotStop : Rule UnsupportedAsked where
  sources := [⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.unsupported ≠ []
  demands x := ∃ p ∈ answeredProcedures, p.1 = x.request ∧ x.answer = some p.2.1
  respected := ⟨modifyContext, ["RRC Inactive Transition Report Request"], some contextModified⟩
  broken := ⟨modifyContext, ["RRC Inactive Transition Report Request"], some contextNotModified⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedAsked (m : Moment) : List UnsupportedAsked := answeredProcedures.flatMap fun (request, ok, failed) => match m.was.waiting request (ok :: failed.toList) with
  | none => []
  | some q =>
    let names := (((supportable.filter fun e => e.1 == (m.node q.target).kind || (e.1 == "NG-RAN node" && (m.node q.target).kind == "ng-eNB")).flatMap (·.2)).filter fun n => m.supportOf q.target n == some false)
    let asked := if names.isEmpty then [] else (names.filter (namesWithin 8 q.message.ies).contains)
    if asked.isEmpty || m.was.says q.number "can do what is asked" none none request != some true then [] else
    match (ok :: failed.toList).find? fun r => (m.sending r).isSome, m.telling "settled" with
    | some r, _ => [⟨request, asked, some r⟩]
    | none, some (n, _) => if n == q.target then [⟨request, asked, none⟩] else []
    | none, none => []
def unsupportedDoesNotStop.watch : Watch unsupportedDoesNotStop where read := observe unsupportedAsked

/-! ## 8.2.1.2, 8.2.3.2: an interruption without a handover -/

/-- The NG-RAN node interrupted a setup or a modification of PDU sessions that it had not answered yet. `necessary`: a handover of the UE became necessary after the request.
From: 38.413 8.2.1.2, 38.413 8.2.3.2
Differs: FiveG.Ngap.HandoverMeanwhile, only an interruption that took place, seen by the rule that objects to it -/
structure Interruption where
  request : String
  necessary : Bool
deriving DecidableEq

/-- A necessary handover is the one reason for which the text lets the node interrupt the procedure: without it, the node does not. A course that reports an interruption therefore says `needsHandover` before it. -/
abbrev interruptsOnlyForHandover : Rule Interruption where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.necessary = true
  respected := ⟨setup.request, true⟩
  broken := ⟨modify.request, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interruptsOnlyForHandover.watch : Watch interruptsOnlyForHandover where
  read := observe fun m => match m.telling "interrupts the procedure" with
    | some (n, a) => if !a.yes then [] else each [setup, modify] fun p => ((m.was.pending p).filter (·.target == n)).map fun q => ⟨p.request, (m.was.since q.number "handover is necessary").isSome⟩
    | none => []

/-! ## Together -/

/-- A UE context is modified by a node that does not support one of the functionalities asked for; then a handover becomes necessary while a PDU session is set up, and another time while it is modified. -/
def proceedingScenario : List Event := inOrder (theNodes [] [] [] ++ [fun n => nodeSupports n "gNB" "RRC Inactive Transition Report Request" false] ++ ran [.connection 5 70, .hasSession 5 [1] 200, .rrcState "Connected"] ++
  [toRan modifyContext [reporting single]] ++ ran [.succeeds modifyContext] ++ [toAmf contextModified []] ++
  [toRan setup.request [list setup.list [setupItem 9 [ambr 4, list "QoS Flow Setup Request List" [flow 1 [plainQos]]]]]] ++ ran [.needsHandover, .interrupts, .fits ["Xn handover triggered"] (some 9)] ++
  [toAmf setup.response [list setup.failedList [sessionItem 9 setup.failedTransfer [word "Cause" "Xn handover triggered"]], location]] ++ ran [.triggersHandover, .settled] ++
  [toRan modify.request [list modify.list [modifyItem 5 [ambr 6]]]] ++ ran [.needsHandover, .interrupts, .fits ["Xn handover triggered"] (some 5)] ++
  [toAmf modify.response [list modify.failedList [sessionItem 5 modify.failedTransfer [word "Cause" "Xn handover triggered"]], location]] ++ ran [.triggersHandover, .settled])

def proceedingSubject : Subject where
  title := "NGAP: going on with a procedure, and breaking it off"
  members := [⟨unsupportedDoesNotStop.watch⟩, ⟨interruptsOnlyForHandover.watch⟩, ⟨mayInterruptForHandover.watch⟩, ⟨closesInterruptedProcedure.watch⟩, ⟨answersWithTheOutcome.watch⟩]
  scenario := proceedingScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
