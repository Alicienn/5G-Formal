import FiveG.Pfcp.Delivery

/-! The information elements of a message: 29.244 7.2.3. Which elements each node related message has is in `NodeElements.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 7.2.1, 7.2.3.3 How elements stand in a message -/

/-- The types of the elements that contain others: those that clause 8.1.2 describes by a table of clause 7. -/
def groupedTypes : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 51, 54, 58, 59, 68, 77, 78, 79, 80, 83, 85, 86, 87, 99, 102, 105, 118, 127, 128, 129, 130, 132, 143, 147, 165, 166, 167, 168, 169, 175, 176, 183, 187, 189, 190, 195, 199, 200, 201, 203, 205, 211, 212, 213, 214, 216, 218, 220, 221, 225, 226, 227, 233, 238, 239, 240, 242, 247, 252, 254, 255, 256, 261, 263, 264, 267, 270, 271, 272, 276, 277, 279, 290, 295, 300, 301, 302, 303, 304, 310, 311, 316, 323, 324, 331, 334, 340, 341, 355, 356, 361, 362, 363, 378, 383, 386, 397, 399, 400, 401]

/-- The octets are elements from the first to the last, each with its type and length in 4 octets, and so are those in the grouped elements. `fuel` bounds the depth. -/
def elementsFitInside : Nat → Octets → Bool
  | 0, _ => true
  | fuel + 1, o => elementsFit o.length o && (elementsOf o).all fun e => !groupedTypes.contains e.1 || elementsFitInside fuel e.2

/-- Each element has a header of 4 octets, also inside a grouped one; the length of a grouped element is the sum of the lengths of the elements in it, with their headers. -/
abbrev elementsHaveTheirLength : Rule Message where
  sources := [⟨"29.244", "7.2.3.3"⟩, ⟨"29.244", "8.1.1"⟩, ⟨"29.244", "8.1.2"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands x := elementsFitInside 4 ((x.field .elements).getD []) = true
  respected := aHeartbeat
  broken := compose 0x20 1 none [0, 0, 1] 0 [0, 96, 0, 9, 1, 2, 3, 4]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsHaveTheirLength.watch : Watch elementsHaveTheirLength where read := messages

/-- After its header, a message may have information elements, as its type allows; so may each message of a bundle. -/
abbrev messagesMayHaveElements : Rule Message where
  sources := [⟨"29.244", "7.2.1"⟩, ⟨"29.244", "7.2.1A"⟩]
  strength := .may
  actors := ["any"]
  applies _ := True
  demands x := x.field .elements ≠ none
  respected := aHeartbeat
  broken := aDeletion
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesMayHaveElements.watch : Watch messagesMayHaveElements where read := messages

/-! ## 7.2.3.2 Responses that refuse -/

/-- A response whose cause refuses the request. `types`: the types of its elements; `offending`: the content of its Offending IE.
From: 29.244 7.2.3.2 -/
structure RefusalSent where
  response : MessageKind
  cause : Nat
  types : List Nat
  offending : Option Octets := none
deriving DecidableEq
def refusalsSent (s : PfcpStep) : List RefusalSent := match s.happens with
  | .passes m _ => match m.message.kind?, m.message.cause with
    | some k, some c => if c < 64 || isRequest m.message then [] else let l := m.message.all; [⟨k, c, l.map (·.1), l.first 40⟩]
    | _, _ => []
  | _ => []
def RefusalSent.forSession (x : RefusalSent) : Bool := 50 ≤ x.response.value

/-- A response that refuses its request has at the level of the message only its Cause, and besides it the Node ID and the Offending IE as its table wants them; in session related messages there may also be Load Control Information, Overload Control Information and a Failed Rule ID. -/
abbrev refusalHasOnlyItsCause : Rule RefusalSent where
  sources := [⟨"29.244", "7.2.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := ∀ t ∈ x.types, t ∈ [19, 60, 40] ∨ x.forSession = true ∧ t ∈ [51, 54, 114]
  respected := ⟨.sessionEstablishmentResponse, 66, [60, 19, 40, 114], some [0, 57]⟩
  broken := ⟨.sessionEstablishmentResponse, 66, [60, 19, 40, 57], some [0, 57]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalHasOnlyItsCause.watch : Watch refusalHasOnlyItsCause where read := observe refusalsSent

/-- A session related response that refuses its request may have Load Control Information, Overload Control Information and a Failed Rule ID. -/
abbrev refusalMayTellMore : Rule RefusalSent where
  sources := [⟨"29.244", "7.2.3.2"⟩, ⟨"29.244", "7.6.6"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.forSession = true
  demands x := ∃ t ∈ x.types, t ∈ [51, 54, 114]
  respected := ⟨.sessionEstablishmentResponse, 66, [60, 19, 40, 114], some [0, 57]⟩
  broken := ⟨.sessionEstablishmentResponse, 66, [60, 19, 40], some [0, 57]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalMayTellMore.watch : Watch refusalMayTellMore where read := observe refusalsSent

/-- A response that says that a mandatory or conditional element is missing, or that a mandatory one is incorrect, gives the type of this element in its Offending IE. -/
abbrev missingElementIsNamed : Rule RefusalSent where
  sources := [⟨"29.244", "7.2.3.2"⟩, ⟨"29.244", "7.6.6"⟩, ⟨"29.244", "7.6.8"⟩, ⟨"29.244", "8.2.22"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.cause ∈ [66, 67, 69]
  demands x := x.offending.any (2 ≤ ·.length) = true
  respected := ⟨.sessionEstablishmentResponse, 66, [60, 19, 40, 114], some [0, 57]⟩
  broken := ⟨.sessionEstablishmentResponse, 66, [60, 19], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingElementIsNamed.watch : Watch missingElementIsNamed where read := observe refusalsSent

/-! ## 7.2.3.2 What the presence of an element means -/

/-- How a receiver takes the presence of an element in a grouped one: `outer`, `inner`: as the tables say it for the two; `taken`: for the receiver.
From: 29.244 7.2.3.2 -/
structure PresenceTaken where
  outer : Presence
  inner : Presence
  taken : Presence
deriving DecidableEq
def presencesTaken (s : PfcpStep) : List PresenceTaken := match s.happens with | .acts _ (.takesPresence a b c) => [⟨a, b, c⟩] | _ => []
def PresenceTaken.expected (x : PresenceTaken) : Presence :=
  let needed := x.inner = .mandatory || x.inner = .conditional
  if x.outer = .mandatory then x.inner else if needed && x.outer = .conditional then .conditional else if needed && x.outer = .conditionalOptional then .conditionalOptional else .optional

/-- The receiver takes the elements in a mandatory grouped element as its table says. In a conditional one, the mandatory and conditional elements are conditional; in a conditional-optional one, they are conditional-optional; in both, the others are optional. In an optional one, all are optional. -/
abbrev presenceFollowsTheGroup : Rule PresenceTaken where
  sources := [⟨"29.244", "7.2.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.taken = x.expected
  respected := ⟨.conditional, .mandatory, .conditional⟩
  broken := ⟨.optional, .mandatory, .mandatory⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceFollowsTheGroup.watch : Watch presenceFollowsTheGroup where read := observe presencesTaken

/-- What the rule below is about, and when. -/
def missingElementsStopTheProcedure.table : List (RuleDeed × List Circumstance) := [(.givesConditionalOptional, [.conditionMet]), (.abortsTheProcedure, [.mandatoryMissing]), (.abortsTheProcedure, [.conditionalMissing])]
/-- A sender includes a conditional-optional element when its condition is met. A receiver aborts the procedure when a mandatory element is missing, or a conditional one that it needs and whose condition it can check. -/
abbrev missingElementsStopTheProcedure : Rule (Handling [.givesConditionalOptional, .abortsTheProcedure]) where
  sources := [⟨"29.244", "7.2.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due missingElementsStopTheProcedure.table = true
  demands x := x.done = true
  respected := ⟨.givesConditionalOptional, [.conditionMet], true⟩
  broken := ⟨.abortsTheProcedure, [.conditionalMissing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingElementsStopTheProcedure.watch : Watch missingElementsStopTheProcedure where read := observe (handlings [.givesConditionalOptional, .abortsTheProcedure])

/-- What the rule below is about, and when. -/
def absenceIsNoError.table : List (RuleDeed × List Circumstance) := [(.takesItAsAnError, [.conditionalOptionalAbsent]), (.takesItAsAnError, [.optionalAbsent])]
/-- The absence of a conditional-optional or an optional element causes no error handling. -/
abbrev absenceIsNoError : Rule (Handling [.takesItAsAnError]) where
  sources := [⟨"29.244", "7.2.3.2"⟩, ⟨"29.244", "7.6.6"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due absenceIsNoError.table = true
  demands x := x.done = false
  respected := ⟨.takesItAsAnError, [.conditionalOptionalAbsent], false⟩
  broken := ⟨.takesItAsAnError, [.optionalAbsent], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absenceIsNoError.watch : Watch absenceIsNoError where read := observe (handlings [.takesItAsAnError])

/-- When the Cause of a grouped element says that it was not handled correctly, the other elements of the group may be left out. -/
abbrev refusedGroupMayBeShort : Rule (Handling [.leavesOutTheOthers]) where
  sources := [⟨"29.244", "7.2.3.2"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := .groupRefused ∈ x.known
  demands x := x.done = true
  respected := ⟨.leavesOutTheOthers, [.groupRefused], true⟩
  broken := ⟨.leavesOutTheOthers, [.groupRefused], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedGroupMayBeShort.watch : Watch refusedGroupMayBeShort where read := observe (handlings [.leavesOutTheOthers])

end FiveG.Pfcp
