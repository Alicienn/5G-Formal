import FiveG.Pfcp.ClauseAdditions

/-! A PFCP request is not sent again before its time (29.244 6.4). That it is sent again after T1, and how many times, is in `Delivery.lean`. -/
namespace FiveG.Pfcp

/-- The sender of a request sends it again only once T1 has expired without the response: as long as T1 runs, or when the response came, it does not. -/
abbrev repetitionWaitsForT1 : Rule (Handling [.sendsItAgain]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := Circumstance.t1Expired ∉ x.known
  demands x := x.done = false
  respected := ⟨.sendsItAgain, [.requestWaits, .triesLeft], false⟩
  broken := ⟨.sendsItAgain, [.requestWaits, .triesLeft], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repetitionWaitsForT1.watch : Watch repetitionWaitsForT1 where read := observe (handlings [.sendsItAgain])

/-- A request whose T1 still runs, then has expired, for the last time in the end. -/
def repetitionCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.handles .sendsItAgain [.requestWaits, .triesLeft] false), does "smf" (.handles .sendsItAgain [.t1Expired, .triesLeft] true), does "smf" (.handles .sendsItAgain [.t1Expired, .noTriesLeft] false)])

def repetitionSubject : Subject where
  title := "PFCP: when a request is sent again"
  members := [⟨repetitionWaitsForT1.watch⟩, ⟨requestsAreNotRepeatedForEver.watch⟩, ⟨requestsAreHeldAndRepeated.watch⟩]
  scenario := repetitionCourse
  together := Or.inr (by decide +kernel)

theorem repetitionWaitsForT1_or_requestsAreNotRepeatedForEver : Apart repetitionWaitsForT1 requestsAreNotRepeatedForEver := ⟨fun x h k => by simp_all⟩

end FiveG.Pfcp
