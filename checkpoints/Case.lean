/-! The form of an official test, translated into courses of events. tools/checkpoint.py puts this text before each translation. -/
namespace FiveG.Checkpoint

/-- A behaviour that the test must catch: what is wrong in it, and the events, from the start. -/
structure Forbidden where
  what : String
  events : List Event

/-- One official test. `cites`: the clauses that it says it checks, such as `"38.322 5.2.2.2.3"`.
`expected`: a whole course where the system under test does what the test expects. `forbidden`: one course for each verdict of the test, wrong at that point only.
`left`: what the test checks and no event can say. -/
structure Case where
  id : String
  cites : List String
  expected : List Event
  forbidden : List Forbidden
  left : List String := []

end FiveG.Checkpoint
