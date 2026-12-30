import FiveG.Mac.Headroom
import FiveG.Mac.Initialization

/-! Words shared by the control procedures of a MAC entity (38.321 5.7 to 5.19): discontinuous reception, transmission without dynamic scheduling, activation of cells and of duplication,
reconfiguration and reset, erroneous data, measurement gaps, bandwidth parts, supplementary uplink, beam failure, the MAC CEs and data inactivity.
They continue `FiveG/Mac/Events.lean` and `FiveG/Mac/Transfer.lean`: the same six sayings, the same `Memory`.

## How a course says it

* **Causes.** What reaches the entity: a PDCCH, a MAC CE (`receivesCe`), an indication or a request of upper layers (`fromUpper`), an indication of lower layers (`fromLower`), a timer that expires (`expires`), an occasion that comes (`reaches`).
* **Facts.** What RRC configured (`configured`), what the entity knows, and the state that the text names as a condition: a cell activated (`activeCell`), a BWP active (`activeBwp`), a procedure ongoing. They hold until `ceases`.
* **Deeds.** Outputs (`indicates`, `instructs`, `transmits`, `monitors`, `reports`) are complete: not written, not done. The others are optional: `omits` says that one was not done.
  A state that a deed changes, such as a cell that is activated, is said again as a fact after the deed, as `pendingFact` is in `Transfer.lean`: the memory changes only by the words of `Events.lean`.

## Answers

An answer is one thing that reaches the entity, or one deed that starts a step of the text, with what the entity did and omitted after it, until the next cause or the next such deed.
Its kind is a name: each procedure names its own kinds, and two rules about different kinds never judge the same situation. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- One answer of a MAC entity, of the kind named by `kind`. `m`: what is known when it starts (after the cause, or before the deed). `act`: the cause or the deed; `cause`: the cause in force.
`did`, `omitted`: what the entity did and omitted after it, in order.
From: none, it is one step of a course of events with what follows it
Differs: FiveG.Mac.Reaction, the same for the situations of 38.321 5.3 to 5.6, sorted by a closed list where these are sorted by a name that each procedure gives; FiveG.Gtpu.Answer, what a GTP-U node sends back -/
structure Answer (kind : String) where
  m : Memory
  act : Act
  cause : Act
  did : List Act := []
  omitted : List Act := []

/-- The answers of one kind: each step that `starts` picks, with the deeds after it until the next cause or the next step it picks. -/
def answering (kind : String) (starts : Step → Bool) (s : Step) (r : List Step) : List (Answer kind) :=
  if starts s then
    let after := r.takeWhile fun t => t.saying != .cause && !starts t
    [{ m := if s.saying == .cause then s.after else s.before, act := s.act, cause := s.cause,
       did := (after.filter (·.saying == .deed)).map (·.act), omitted := (after.filter (·.saying == .omission)).map (·.act) }]
  else []

/-- What the entity gives out: written whenever it is done. Monitoring the PDCCH, reporting and transmitting are outputs too. -/
def shown (a : Act) : Bool := given a || a.verb == "monitors" || a.verb == "reports"

namespace Answer
/-- A deed like `p` was done. -/
def does {k : String} (x : Answer k) (p : Act) : Bool := x.did.any p.like
/-- A deed like `p` was said not to be done. -/
def skips {k : String} (x : Answer k) (p : Act) : Bool := x.omitted.any p.like
/-- `p` is done as far as the course lets us know: an output is written, another deed is not said to be omitted. -/
def fulfils {k : String} (x : Answer k) (p : Act) : Bool := if shown p then x.does p else !x.skips p
/-- All of `need` is done, as far as the course lets us know. -/
def meets {k : String} (x : Answer k) (need : List Act) : Bool := need.all x.fulfils
/-- None of `forbid` is done. -/
def avoids {k : String} (x : Answer k) (forbid : List Act) : Bool := forbid.all fun p => !x.does p
/-- `p` is done when `c` holds, and not done otherwise. -/
def exactly {k : String} (x : Answer k) (p : Act) (c : Bool) : Bool := if c then x.fulfils p else !x.does p
/-- Something like one of these was said, done or omitted. -/
def says {k : String} (x : Answer k) (l : List Act) : Bool := l.any fun p => x.does p || x.skips p
end Answer

/-- A situation of a kind where the entity did all of `did`: for the examples of rules. -/
def answer (kind : String) (act : Act) (did : List Act) (m : Memory := {}) (omitted : List Act := []) : Answer kind := { m, act, cause := act, did, omitted }

/-! ## Shared words -/

/-- A cell is activated: a fact, said after the deed that activates it, and ended with `ceases` when it is deactivated. A cell that is not said to be activated is deactivated. -/
def activeCell (c : String) : Act := fact "an activated Serving Cell" "" c
/-- This BWP is the active one of the cell, in this direction (`downlink`, `uplink`): `activeBwp "SCell1" downlink "BWP 2"`. -/
def activeBwp (c dir bwp : String) : Act := fact ("the active " ++ dir ++ " BWP") bwp c
def downlink := "DL"
def uplinkDir := "UL"
/-- Lower layers indicate something: `fromLower what about`. -/
def fromLower (what : String) (about : String := "") : Act := { verb := "is told by lower layers", name := what, about }
/-- An occasion comes, at a time that the text defines: `reaches what about`. -/
def reaches (what : String) (about : String := "") (numbers : List Int := []) : Act := { verb := "reaches", name := what, about, numbers }
/-- It activates or deactivates something: a cell, a BWP, a resource. -/
def activates (what : String) (about : String := "") : Act := { verb := "activates", name := what, about }
def deactivates (what : String) (about : String := "") : Act := { verb := "deactivates", name := what, about }
/-- It suspends something, such as a configured uplink grant Type 1. -/
def suspends (what : String) (about : String := "") : Act := { verb := "suspends", name := what, about }
/-- It resets a counter, a list or a value. What is triggered and cancelled is said with `triggersReport` and `cancelsReport` of `Reports.lean`. -/
def resets (what : String) (about : String := "") : Act := { verb := "resets", name := what, about }
/-- It reports something to the network, such as CSI: an output. -/
def reports (what : String) (about : String := "") : Act := { verb := "reports", name := what, about }

/-! Timers that several procedures start or stop. -/
def sCellDeactivationTimer := "sCellDeactivationTimer"
def bwpInactivityTimer := "bwp-InactivityTimer"
def beamFailureDetectionTimer := "beamFailureDetectionTimer"
def dataInactivityTimer := "dataInactivityTimer"

example : (answer "test" (expires bwpInactivityTimer "PCell") [stops sCellDeactivationTimer "PCell"]).meets [stops sCellDeactivationTimer "PCell"] = true := by decide +kernel

end FiveG.Mac
