import FiveG.Nas.State.Policy

/-! The handling of unknown, unforeseen and erroneous data of the UE policy delivery protocol (24.501 D.8). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## Erroneous UPDS data -/

def policyMessageComes := genCause "the UE or the network receives a UPDS message"
def policyIeComes := genCause "the UE or the network receives a UPDS message with an IE to judge"
def upTooShort := fact "too short to hold a complete message type"
def answerPtiUnused := fact "a MANAGE UE POLICY COMPLETE or COMMAND REJECT whose PTI matches none in use"
def ptiReserved := fact "with a PTI of a reserved value"
def upTypeUnknown := fact "of a message type that the protocol does not define in this direction or the receiver does not implement"
def stateMismatch := fact "not compatible with the state of the protocol"
def upImperativeError := fact "with an error in its imperative part"
def mandatoryMissing := fact "without a mandatory IE"
def mandatoryBad := fact "with a syntactically incorrect mandatory IE"
def unknownRequired := fact "with an unknown IE encoded as comprehension required"
def orderRequired := fact "with an out of sequence IE encoded as comprehension required"
def conditionalBad := fact "with a conditional IE that is missing, unexpected or syntactically incorrect"
def semanticBad := fact "with semantically incorrect contents"
def foreseenReaction := fact "for which D.2 foresees a reaction"
def ieUnknown := fact "unknown in the message and not encoded as comprehension required"
def ieOutOfOrder := fact "out of sequence and not encoded as comprehension required"
def ieRepeated := fact "that came before in the message, which does not allow its repetition"
def ieFirst := fact "the first of its kind where the message does not allow a repetition"
def ieBeyondLimit := fact "a repetition beyond the limit that the message allows"
def ieWithinLimit := fact "a repetition within the limit that the message allows"
def optionalBad := fact "optional and syntactically incorrect"
def ignoresPolicyMessage := genDeed "ignores the UPDS message"
def upTreatsOrIgnores := genDeed "tries to treat the message, in its own way, or ignores it"
def ignoresPolicyIe := genDeed "ignores the IE"
def handlesPolicyIe := genDeed "handles the contents of the IE"
def upTreatsAsAbsent := genDeed "treats the IE as not present in the message"
def followsD2 := genDeed "performs the reactions that D.2 foresees"
def followsPrecedence := genDeed "applies D.8.1 to D.8.8 in order of precedence"

def errorsInOrderCases : List StepCase :=
  [([], [], [followsPrecedence])]

/-- The receiver applies the clauses on errors in order of precedence. -/
abbrev errorsInOrder : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase errorsInOrderCases
  demands x := x.done = true
  respected := { facts := [], deed := followsPrecedence, done := true }
  broken := { facts := [], deed := followsPrecedence, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorsInOrder.watch : Watch errorsInOrder where read := fun es => onlyAbout (errorsInOrderCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es ++ pcfSteps policyMessageComes .whole es)

def shortIgnoredCases : List StepCase :=
  [([upTooShort], [], [ignoresPolicyMessage])]

/-- The receiver ignores a message too short to hold a complete message type. -/
abbrev shortIgnored : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.2.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase shortIgnoredCases
  demands x := x.done = true
  respected := { facts := [(upTooShort, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(upTooShort, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortIgnored.watch : Watch shortIgnored where read := fun es => onlyAbout (shortIgnoredCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es ++ pcfSteps policyMessageComes .whole es)

def badPtiAtNetworkCases : List StepCase :=
  [([answerPtiUnused], [], [ignoresPolicyMessage]),
   ([ptiReserved], [], [ignoresPolicyMessage])]

/-- The network ignores a MANAGE UE POLICY COMPLETE or COMMAND REJECT whose PTI matches none in use, and any message with a reserved PTI. -/
abbrev badPtiAtNetwork : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase badPtiAtNetworkCases
  demands x := x.done = true
  respected := { facts := [(answerPtiUnused, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(answerPtiUnused, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badPtiAtNetwork.watch : Watch badPtiAtNetwork where read := fun es => onlyAbout (badPtiAtNetworkCases.flatMap (·.2.2)) (pcfSteps policyMessageComes .whole es)

def badPtiAtUeCases : List StepCase :=
  [([ptiReserved], [], [ignoresPolicyMessage])]

/-- The UE ignores a message with a reserved PTI. -/
abbrev badPtiAtUe : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase badPtiAtUeCases
  demands x := x.done = true
  respected := { facts := [(ptiReserved, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(ptiReserved, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badPtiAtUe.watch : Watch badPtiAtUe where read := fun es => onlyAbout (badPtiAtUeCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es)

def unknownTypeIgnoredCases : List StepCase :=
  [([upTypeUnknown], [], [ignoresPolicyMessage])]

/-- The receiver ignores a message of a type that is not defined or that it does not implement. -/
abbrev unknownTypeIgnored : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.4"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase unknownTypeIgnoredCases
  demands x := x.done = true
  respected := { facts := [(upTypeUnknown, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(upTypeUnknown, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownTypeIgnored.watch : Watch unknownTypeIgnored where read := fun es => onlyAbout (unknownTypeIgnoredCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es ++ pcfSteps policyMessageComes .whole es)

def mismatchIgnoredCases : List StepCase :=
  [([stateMismatch], [], [ignoresPolicyMessage])]

/-- The UE ignores a message that is not compatible with the state of the protocol. -/
abbrev mismatchIgnored : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mismatchIgnoredCases
  demands x := x.done = true
  respected := { facts := [(stateMismatch, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(stateMismatch, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchIgnored.watch : Watch mismatchIgnored where read := fun es => onlyAbout (mismatchIgnoredCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es)

def mandatoryAtUeCases : List StepCase :=
  [([upImperativeError], [], [ignoresPolicyMessage]),
   ([mandatoryMissing], [], [ignoresPolicyMessage]),
   ([mandatoryBad], [], [ignoresPolicyMessage]),
   ([unknownRequired], [], [ignoresPolicyMessage]),
   ([orderRequired], [], [ignoresPolicyMessage]),
   ([conditionalBad], [], [ignoresPolicyMessage])]

/-- The UE ignores a message with an error in its imperative part, without a mandatory IE or with an incorrect one, with an unknown or out of sequence IE encoded as comprehension required, or with a conditional IE missing, unexpected or incorrect. -/
abbrev mandatoryAtUe : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.5.1"⟩, ⟨"24.501", "D.8.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mandatoryAtUeCases
  demands x := x.done = true
  respected := { facts := [(upImperativeError, true)], deed := ignoresPolicyMessage, done := true }
  broken := { facts := [(upImperativeError, true)], deed := ignoresPolicyMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryAtUe.watch : Watch mandatoryAtUe where read := fun es => onlyAbout (mandatoryAtUeCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es)

def mandatoryAtNetworkCases : List StepCase :=
  [([upImperativeError], [], [upTreatsOrIgnores]),
   ([mandatoryMissing], [], [upTreatsOrIgnores]),
   ([mandatoryBad], [], [upTreatsOrIgnores]),
   ([unknownRequired], [], [upTreatsOrIgnores]),
   ([orderRequired], [], [upTreatsOrIgnores]),
   ([conditionalBad], [], [upTreatsOrIgnores])]

/-- For such a message the network tries to treat it, in its own way, or ignores it. -/
abbrev mandatoryAtNetwork : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.5.1"⟩, ⟨"24.501", "D.8.7.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase mandatoryAtNetworkCases
  demands x := x.done = true
  respected := { facts := [(upImperativeError, true)], deed := upTreatsOrIgnores, done := true }
  broken := { facts := [(upImperativeError, true)], deed := upTreatsOrIgnores, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryAtNetwork.watch : Watch mandatoryAtNetwork where read := fun es => onlyAbout (mandatoryAtNetworkCases.flatMap (·.2.2)) (pcfSteps policyMessageComes .whole es)

def semanticAtUeCases : List StepCase :=
  [([semanticBad, foreseenReaction], [], [followsD2]),
   ([semanticBad], [foreseenReaction], [ignoresPolicyMessage])]

/-- For a message with semantically incorrect contents the UE performs the reactions that D.2 foresees, and ignores the message when there are none. -/
abbrev semanticAtUe : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase semanticAtUeCases
  demands x := x.done = true
  respected := { facts := [(semanticBad, true), (foreseenReaction, true)], deed := followsD2, done := true }
  broken := { facts := [(semanticBad, true), (foreseenReaction, true)], deed := followsD2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def semanticAtUe.watch : Watch semanticAtUe where read := fun es => onlyAbout (semanticAtUeCases.flatMap (·.2.2)) (ueSteps policyMessageComes .whole es)

/-- For a message with semantically incorrect contents the network should do the same. -/
abbrev semanticAtNetwork : Rule (Step policyMessageComes) where
  sources := [⟨"24.501", "D.8.8"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase semanticAtUeCases
  demands x := x.done = true
  respected := { facts := [(semanticBad, true), (foreseenReaction, true)], deed := followsD2, done := true }
  broken := { facts := [(semanticBad, true), (foreseenReaction, true)], deed := followsD2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def semanticAtNetwork.watch : Watch semanticAtNetwork where read := fun es => onlyAbout (semanticAtUeCases.flatMap (·.2.2)) (pcfSteps policyMessageComes .whole es)

def unknownIeIgnoredCases : List StepCase :=
  [([ieUnknown], [], [ignoresPolicyIe])]

/-- The receiver ignores an IE that is unknown in the message and not encoded as comprehension required. -/
abbrev unknownIeIgnored : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.6.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase unknownIeIgnoredCases
  demands x := x.done = true
  respected := { facts := [(ieUnknown, true)], deed := ignoresPolicyIe, done := true }
  broken := { facts := [(ieUnknown, true)], deed := ignoresPolicyIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownIeIgnored.watch : Watch unknownIeIgnored where read := fun es => onlyAbout (unknownIeIgnoredCases.flatMap (·.2.2)) (ueSteps policyIeComes .whole es ++ pcfSteps policyIeComes .whole es)

def orderAtUeCases : List StepCase :=
  [([ieOutOfOrder], [], [ignoresPolicyIe])]

/-- The UE ignores an IE out of sequence that is not encoded as comprehension required. -/
abbrev orderAtUe : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase orderAtUeCases
  demands x := x.done = true
  respected := { facts := [(ieOutOfOrder, true)], deed := ignoresPolicyIe, done := true }
  broken := { facts := [(ieOutOfOrder, true)], deed := ignoresPolicyIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def orderAtUe.watch : Watch orderAtUe where read := fun es => onlyAbout (orderAtUeCases.flatMap (·.2.2)) (ueSteps policyIeComes .whole es)

/-- The network should ignore an IE out of sequence that is not encoded as comprehension required. -/
abbrev orderAtNetwork : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.6.2"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase orderAtUeCases
  demands x := x.done = true
  respected := { facts := [(ieOutOfOrder, true)], deed := ignoresPolicyIe, done := true }
  broken := { facts := [(ieOutOfOrder, true)], deed := ignoresPolicyIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def orderAtNetwork.watch : Watch orderAtNetwork where read := fun es => onlyAbout (orderAtUeCases.flatMap (·.2.2)) (pcfSteps policyIeComes .whole es)

def repeatsAtUeCases : List StepCase :=
  [([ieFirst], [ieRepeated], [handlesPolicyIe]),
   ([ieWithinLimit], [ieBeyondLimit], [handlesPolicyIe]),
   ([ieRepeated], [], [ignoresPolicyIe]),
   ([ieBeyondLimit], [], [ignoresPolicyIe])]

/-- The UE handles the first IE of a kind, and those within the limit where a repetition is specified, and ignores the repetitions that are not specified or exceed the limit. -/
abbrev repeatsAtUe : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsAtUeCases
  demands x := x.done = true
  respected := { facts := [(ieFirst, true), (ieRepeated, false)], deed := handlesPolicyIe, done := true }
  broken := { facts := [(ieFirst, true), (ieRepeated, false)], deed := handlesPolicyIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsAtUe.watch : Watch repeatsAtUe where read := fun es => onlyAbout (repeatsAtUeCases.flatMap (·.2.2)) (ueSteps policyIeComes .whole es)

/-- The network should do the same with repeated IEs. -/
abbrev repeatsAtNetwork : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.6.3"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase repeatsAtUeCases
  demands x := x.done = true
  respected := { facts := [(ieFirst, true), (ieRepeated, false)], deed := handlesPolicyIe, done := true }
  broken := { facts := [(ieFirst, true), (ieRepeated, false)], deed := handlesPolicyIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsAtNetwork.watch : Watch repeatsAtNetwork where read := fun es => onlyAbout (repeatsAtUeCases.flatMap (·.2.2)) (pcfSteps policyIeComes .whole es)

def badOptionalAbsentCases : List StepCase :=
  [([optionalBad], [], [upTreatsAsAbsent])]

/-- The receiver treats an optional IE that is syntactically incorrect as not present in the message. -/
abbrev badOptionalAbsent : Rule (Step policyIeComes) where
  sources := [⟨"24.501", "D.8.7.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase badOptionalAbsentCases
  demands x := x.done = true
  respected := { facts := [(optionalBad, true)], deed := upTreatsAsAbsent, done := true }
  broken := { facts := [(optionalBad, true)], deed := upTreatsAsAbsent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badOptionalAbsent.watch : Watch badOptionalAbsent where read := fun es => onlyAbout (badOptionalAbsentCases.flatMap (·.2.2)) (ueSteps policyIeComes .whole es ++ pcfSteps policyIeComes .whole es)

end FiveG.Nas
