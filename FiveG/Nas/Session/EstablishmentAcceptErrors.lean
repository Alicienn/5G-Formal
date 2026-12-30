import FiveG.Nas.Session.EstablishmentVocabulary

/-! How the UE handles the errors it finds in the QoS rules, QoS flow descriptions and mapped EPS bearer contexts of the PDU SESSION ESTABLISHMENT ACCEPT (24.501 6.4.1.3). -/
namespace FiveG.Nas

def answersSemanticQosInAcceptCases : List StepCase :=
  [([detects acceptSemanticQos 4], [ruleIsDefault], [estAsksDeletion "QoS rule" 83]),
   ([detects acceptSemanticQos 5], [ruleIsDefault], [estAsksDeletion "QoS rule" 83]),
   ([detects acceptSemanticQos 7], [ruleIsDefault], [estAsksDeletion "QoS rule" 83]),
   ([detects acceptSemanticQos 6], [existingRuleDefault, newRuleDefault], [goesOn, deletesOldRule]),
   ([detects acceptSemanticQos 6, existingRuleDefault], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 6, newRuleDefault], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 8], [], [estAsksDeletion "QoS flow description" 83]),
   ([detects acceptSemanticQos 9], [], [estAsksDeletion "QoS flow description" 83]),
   ([detects acceptSemanticQos 10], [], [estAsksDeletion "QoS flow description" 83]),
   ([detectsAccept8a], [], [goesOn, deletesOldDescription]),
   ([detects acceptSemanticQos 1], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 2], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 3], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 11], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 4, ruleIsDefault], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 5, ruleIsDefault], [], [asksReleaseWith 83]),
   ([detects acceptSemanticQos 7, ruleIsDefault], [], [asksReleaseWith 83])]

/-- Semantic errors in the QoS operations of the accept: in cases 4, 5 and 7 for a non-default QoS rule, the UE asks with #83 to delete the QoS rule; in case 6, with an existing QoS rule that is not the default one and a new one that is not either, it diagnoses no error, processes the request and then deletes the old QoS rule, and otherwise releases the PDU session with #83; in cases 8, 9 and 10, it asks with #83 to delete the QoS flow description; in case 8a it diagnoses no error, processes the request and then deletes the old description; in the other cases, 4, 5 and 7 for the default QoS rule included, it releases the PDU session with #83. -/
abbrev answersSemanticQosInAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersSemanticQosInAcceptCases
  demands x := x.done = true
  respected := { facts := [(detects acceptSemanticQos 4, true), (ruleIsDefault, false)], deed := estAsksDeletion "QoS rule" 83, done := true }
  broken := { facts := [(detects acceptSemanticQos 4, true), (ruleIsDefault, false)], deed := estAsksDeletion "QoS rule" 83, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersSemanticQosInAccept.watch : Watch answersSemanticQosInAccept where read := fun es => onlyAbout (answersSemanticQosInAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def answersSyntacticQosInAcceptCases : List StepCase :=
  [([detects acceptSyntacticQos 1, ruleIsDefault], [], [asksReleaseWith 84]),
   ([detects acceptSyntacticQos 3, ruleIsDefault], [], [asksReleaseWith 84]),
   ([detects acceptSyntacticQos 4, ruleIsDefault], [], [asksReleaseWith 84]),
   ([detects acceptSyntacticQos 1], [ruleIsDefault], [estAsksDeletion "QoS rule, QoS flow description or both" 84]),
   ([detects acceptSyntacticQos 3], [ruleIsDefault], [estAsksDeletion "QoS rule, QoS flow description or both" 84]),
   ([detects acceptSyntacticQos 4], [ruleIsDefault], [estAsksDeletion "QoS rule, QoS flow description or both" 84]),
   ([detects acceptSyntacticQos 2, ruleIsDefault], [], [estAsksDeletion "all the packet filters of the default QoS rule" 84]),
   ([detects acceptSyntacticQos 5, defaultFlowLacking], [], [asksReleaseWith 84]),
   ([detects acceptSyntacticQos 5], [defaultFlowLacking], [estAsksDeletion "QoS flow description lacking parameters and its QoS rules" 84])]

/-- Syntactical errors in the QoS operations of the accept: in cases 1, 3 and 4, the UE releases the PDU session with #84 for the default QoS rule, and otherwise asks with #84 to delete the QoS rule, the QoS flow description or both; in case 2, about the default QoS rule, it asks with #84 to delete all the packet filters of the default QoS rule; in case 5, it releases the PDU session with #84 when the description lacking parameters is that of the default QoS rule, and otherwise asks with #84 to delete this description and its QoS rules. -/
abbrev answersSyntacticQosInAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersSyntacticQosInAcceptCases
  demands x := x.done = true
  respected := { facts := [(detects acceptSyntacticQos 1, true), (ruleIsDefault, true)], deed := asksReleaseWith 84, done := true }
  broken := { facts := [(detects acceptSyntacticQos 1, true), (ruleIsDefault, true)], deed := asksReleaseWith 84, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersSyntacticQosInAccept.watch : Watch answersSyntacticQosInAccept where read := fun es => onlyAbout (answersSyntacticQosInAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def answersFilterErrorsInAcceptCases : List StepCase :=
  [([detects acceptSemanticFilter 1, ruleIsDefault], [], [asksReleaseWith 44]),
   ([detects acceptSemanticFilter 1], [ruleIsDefault], [estAsksDeletion "QoS rule" 44]),
   ([detects acceptSyntacticFilter 1, ruleIsDefault], [], [asksReleaseWith 45]),
   ([detects acceptSyntacticFilter 2, ruleIsDefault], [], [asksReleaseWith 45]),
   ([detects acceptSyntacticFilter 1], [ruleIsDefault], [estAsksDeletion "QoS rule" 45]),
   ([detects acceptSyntacticFilter 2], [ruleIsDefault], [estAsksDeletion "QoS rule" 45])]

/-- Semantic errors in the packet filters of the accept: the UE releases the PDU session with #44 for the default QoS rule, and otherwise asks with #44 to delete the QoS rule; syntactical errors, cases 1 and 2: likewise with #45. -/
abbrev answersFilterErrorsInAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersFilterErrorsInAcceptCases
  demands x := x.done = true
  respected := { facts := [(detects acceptSemanticFilter 1, true), (ruleIsDefault, true)], deed := asksReleaseWith 44, done := true }
  broken := { facts := [(detects acceptSemanticFilter 1, true), (ruleIsDefault, true)], deed := asksReleaseWith 44, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersFilterErrorsInAccept.watch : Watch answersFilterErrorsInAccept where read := fun es => onlyAbout (answersFilterErrorsInAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def answersMappedErrorsInAcceptCases : List StepCase :=
  [([detects acceptMappedSemantic 1], [], [estAsksDeletion "mapped EPS bearer context" 85]),
   ([detects acceptMappedSemantic 3], [], [estAsksDeletion "mapped EPS bearer context" 85]),
   ([detects acceptMappedSemantic 2, bearerOfThisSession], [], [goesOn, deletesOldBearer]),
   ([detects acceptMappedSemantic 2], [bearerOfThisSession], [estAsksDeletion "mapped EPS bearer context" 85]),
   ([detects acceptTftSemantic 1], [], [estAsksDeletion "mapped EPS bearer context" 41]),
   ([detects acceptTftSyntactic 1], [], [estAsksDeletion "mapped EPS bearer context" 42]),
   ([detects acceptTftSyntactic 2], [], [estAsksDeletion "mapped EPS bearer context" 42]),
   ([detects acceptTftFilterSemantic 1], [], [estAsksDeletion "mapped EPS bearer context" 44]),
   ([detects acceptTftFilterSemantic 2], [], [estAsksDeletion "mapped EPS bearer context" 44]),
   ([detects acceptTftFilterSyntactic 1], [], [estAsksDeletion "mapped EPS bearer context" 45]),
   ([detects acceptTftFilterSyntactic 3], [], [estAsksDeletion "mapped EPS bearer context" 45]),
   ([detects acceptTftFilterSyntactic 2, ofDefaultBearer], [], [estAsksDeletion "mapped EPS bearer context" 45]),
   ([detects acceptTftFilterSyntactic 2], [ofDefaultBearer], [goesOn, deletesOldFilters])]

/-- Errors in a mapped EPS bearer context of the accept: in case 2 of the mapped EPS bearer operation, when the existing context belongs to the PDU session being established, the UE diagnoses no error, processes the request and then deletes the old context; in the other cases it asks with #85 to delete the mapped EPS bearer context. In its TFT, it asks so with #41 for a semantic error in the TFT operation, #42 for a syntactical one, #44 for a semantic error in packet filters, and #45 for a syntactical one in cases i and iii, or in case ii when an old packet filter belongs to the default EPS bearer context; in case ii otherwise it diagnoses no error and deletes the old packet filters of the same precedence. -/
abbrev answersMappedErrorsInAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersMappedErrorsInAcceptCases
  demands x := x.done = true
  respected := { facts := [(detects acceptMappedSemantic 1, true)], deed := estAsksDeletion "mapped EPS bearer context" 85, done := true }
  broken := { facts := [(detects acceptMappedSemantic 1, true)], deed := estAsksDeletion "mapped EPS bearer context" 85, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersMappedErrorsInAccept.watch : Watch answersMappedErrorsInAccept where read := fun es => onlyAbout (answersMappedErrorsInAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def mayJoinDeletionsCases : List StepCase :=
  [([severalErrors], [], [singleDeletionRequest])]

/-- With several errors among mapped EPS bearer contexts, QoS rules and QoS flow descriptions, the UE may ask for the deletion of all in a single PDU SESSION MODIFICATION REQUEST with a single 5GSM cause. -/
abbrev mayJoinDeletions : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayJoinDeletionsCases
  demands x := x.done = true
  respected := { facts := [(severalErrors, true)], deed := singleDeletionRequest, done := true }
  broken := { facts := [(severalErrors, true)], deed := singleDeletionRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayJoinDeletions.watch : Watch mayJoinDeletions where read := fun es => onlyAbout (mayJoinDeletionsCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

end FiveG.Nas
