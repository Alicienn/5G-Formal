import FiveG.Nas.Session.Vocabulary

/-! QoS rules and QoS flow descriptions carried in ESM messages with the N26 interface: what the network may give, how the UE stores and checks them, and the 5GSM cause of each error (24.501 6.1.4.1). -/
namespace FiveG.Nas

def mayGiveQosInEsmCases : List StepCase :=
  [([esmIs modifyBearerRequest], [], [mayGiveRulesParameter]),
   ([esmIs activateDefaultRequest], [], [mayGiveRulesParameter]),
   ([esmIs activateDedicatedRequest], [], [mayGiveRulesParameter])]

/-- The network may give QoS rules, and QoS flow descriptions of the EPS bearer context concerned, in the PCO or ePCO of a MODIFY EPS BEARER CONTEXT REQUEST, an ACTIVATE DEFAULT or an ACTIVATE DEDICATED EPS BEARER CONTEXT REQUEST, each in one parameter of either length. -/
abbrev mayGiveQosInEsm : Rule (Step givesQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveQosInEsmCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true)], deed := mayGiveRulesParameter, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true)], deed := mayGiveRulesParameter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveQosInEsm.watch : Watch mayGiveQosInEsm where read := fun es => onlyAbout (mayGiveQosInEsmCases.flatMap (·.2.2)) (networkSteps givesQosInEsm .whole es)

def noTwoParametersInEsmCases : List StepCase :=
  [([esmIs modifyBearerRequest], [], [bothKindsOfParameter]),
   ([esmIs activateDefaultRequest], [], [bothKindsOfParameter]),
   ([esmIs activateDedicatedRequest], [], [bothKindsOfParameter])]

/-- It does not give the QoS rules, nor the QoS flow descriptions, in both parameters, the one of one length and the one of two. -/
abbrev noTwoParametersInEsm : Rule (Step givesQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noTwoParametersInEsmCases
  demands x := x.done = false
  respected := { facts := [(esmIs modifyBearerRequest, true)], deed := bothKindsOfParameter, done := false }
  broken := { facts := [(esmIs modifyBearerRequest, true)], deed := bothKindsOfParameter, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTwoParametersInEsm.watch : Watch noTwoParametersInEsm where read := fun es => onlyAbout (noTwoParametersInEsmCases.flatMap (·.2.2)) (networkSteps givesQosInEsm .whole es)

def replacesAmbrFromModifyCases : List StepCase :=
  [([], [], [replacesAmbr])]

/-- A new session-AMBR in a MODIFY EPS BEARER CONTEXT REQUEST replaces the old one in its association with the default EPS bearer context. -/
abbrev replacesAmbrFromModify : Rule (Step getsAmbrInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesAmbrFromModifyCases
  demands x := x.done = true
  respected := { facts := [], deed := replacesAmbr, done := true }
  broken := { facts := [], deed := replacesAmbr, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesAmbrFromModify.watch : Watch replacesAmbrFromModify where read := fun es => onlyAbout (replacesAmbrFromModifyCases.flatMap (·.2.2)) (ueSteps getsAmbrInEsm .whole es)

def storesDescriptionOfBearerCases : List StepCase :=
  [([esmIs modifyBearerRequest, ebiOfThisBearer], [], [storesForBearer]),
   ([esmIs activateDefaultRequest, ebiOfThisBearer], [], [storesForBearer]),
   ([esmIs activateDedicatedRequest, ebiOfThisBearer], [], [storesForBearer]),
   ([esmIs modifyBearerRequest], [ebiOfThisBearer], [deletesDescription, answersWithCause 84]),
   ([esmIs activateDefaultRequest], [ebiOfThisBearer], [deletesDescription, answersWithCause 84]),
   ([esmIs activateDedicatedRequest], [ebiOfThisBearer], [deletesDescription, answersWithCause 84])]

/-- A QoS flow description given, or whose EPS bearer identity changes, in such a message is stored with its QoS rules for the EPS bearer context concerned, for a later change to N1 mode, if its EPS bearer identity is the one of this context or absent; otherwise the UE deletes it locally with its QoS rules and answers with the 5GSM cause #84 in the PCO or ePCO of the accept. -/
abbrev storesDescriptionOfBearer : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesDescriptionOfBearerCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true), (ebiOfThisBearer, true)], deed := storesForBearer, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true), (ebiOfThisBearer, true)], deed := storesForBearer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesDescriptionOfBearer.watch : Watch storesDescriptionOfBearer where read := fun es => onlyAbout (storesDescriptionOfBearerCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def processesQosInOrderCases : List StepCase :=
  [([esmIs modifyBearerRequest], [], [processesInOrder]),
   ([esmIs activateDefaultRequest], [], [processesInOrder]),
   ([esmIs activateDedicatedRequest], [], [processesInOrder])]

/-- The UE processes the QoS rules, and the QoS flow descriptions, one after the other from the first. -/
abbrev processesQosInOrder : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase processesQosInOrderCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true)], deed := processesInOrder, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true)], deed := processesInOrder, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesQosInOrder.watch : Watch processesQosInOrder where read := fun es => onlyAbout (processesQosInOrderCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def oneCauseParameterCases : List StepCase :=
  [([esmIs modifyBearerRequest, severalErrors], [], [severalCauses]),
   ([esmIs activateDefaultRequest, severalErrors], [], [severalCauses]),
   ([esmIs activateDedicatedRequest, severalErrors], [], [severalCauses])]

/-- Finding several errors that ask for a 5GSM cause, the UE puts a single 5GSM cause parameter in the accept: it does not put several. -/
abbrev oneCauseParameter : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneCauseParameterCases
  demands x := x.done = false
  respected := { facts := [(esmIs modifyBearerRequest, true), (severalErrors, true)], deed := severalCauses, done := false }
  broken := { facts := [(esmIs modifyBearerRequest, true), (severalErrors, true)], deed := severalCauses, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCauseParameter.watch : Watch oneCauseParameter where read := fun es => onlyAbout (oneCauseParameterCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifySemanticErrorsCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects semanticQos 1], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 2], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 3], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 4], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 8], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 11], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 13], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 14], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 15], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 16], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 17], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 18], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 19], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 20], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 5, oldRuleNotDefault, oldRuleOfThisBearer], [], [goesOn, deletesOldRule]),
   ([esmIs modifyBearerRequest, detects semanticQos 5], [oldRuleNotDefault], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 5], [oldRuleOfThisBearer], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 6], [ruleIsDefault], [deletesTheRule]),
   ([esmIs modifyBearerRequest, detects semanticQos 6, ruleIsDefault], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 7], [existingRuleDefault, newRuleDefault], [goesOn, deletesOldRule]),
   ([esmIs modifyBearerRequest, detects semanticQos 7, existingRuleDefault], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 7, newRuleDefault], [], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 9], [], [goesOn, ruleDeleted]),
   ([esmIs modifyBearerRequest, detects semanticQos 10], [], [goesOn, deletesOldDescription]),
   ([esmIs modifyBearerRequest, detects semanticQos 12], [], [goesOn, descriptionDeleted])]

/-- For the semantic errors in QoS operations of a MODIFY EPS BEARER CONTEXT REQUEST, the UE answers with #83, except: in case 5 an old non-default rule of this EPS bearer context, in case 7 an existing and a new rule that are not default, in cases 9, 10 and 12, the request goes on and the old rule or description goes, or the one to delete counts as deleted; in case 6 a non-default rule is deleted. -/
abbrev modifySemanticErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifySemanticErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects semanticQos 1, true)], deed := answersWithCause 83, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects semanticQos 1, true)], deed := answersWithCause 83, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifySemanticErrors.watch : Watch modifySemanticErrors where read := fun es => onlyAbout (modifySemanticErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifyQuietSemanticCasesCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects semanticQos 5, ebiOfThisBearer, oldRuleNotDefault, oldRuleOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 6, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20, ruleIsDefault], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 7, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20, existingRuleDefault, newRuleDefault], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 9, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 10, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20], [answersWithCause 83]),
   ([esmIs modifyBearerRequest, detects semanticQos 12, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20], [answersWithCause 83])]

/-- In those exceptions, with no other error found that asks for #83, the UE gives no #83. -/
abbrev modifyQuietSemanticCases : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifyQuietSemanticCasesCases
  demands x := x.done = false
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects semanticQos 5, true), (ebiOfThisBearer, true), (oldRuleNotDefault, true), (oldRuleOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects semanticQos 1, false), (detects semanticQos 2, false), (detects semanticQos 3, false), (detects semanticQos 4, false), (detects semanticQos 6, false), (detects semanticQos 7, false), (detects semanticQos 8, false), (detects semanticQos 11, false), (detects semanticQos 13, false), (detects semanticQos 14, false), (detects semanticQos 15, false), (detects semanticQos 16, false), (detects semanticQos 17, false), (detects semanticQos 18, false), (detects semanticQos 19, false), (detects semanticQos 20, false)], deed := answersWithCause 83, done := false }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects semanticQos 5, true), (ebiOfThisBearer, true), (oldRuleNotDefault, true), (oldRuleOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects semanticQos 1, false), (detects semanticQos 2, false), (detects semanticQos 3, false), (detects semanticQos 4, false), (detects semanticQos 6, false), (detects semanticQos 7, false), (detects semanticQos 8, false), (detects semanticQos 11, false), (detects semanticQos 13, false), (detects semanticQos 14, false), (detects semanticQos 15, false), (detects semanticQos 16, false), (detects semanticQos 17, false), (detects semanticQos 18, false), (detects semanticQos 19, false), (detects semanticQos 20, false)], deed := answersWithCause 83, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifyQuietSemanticCases.watch : Watch modifyQuietSemanticCases where read := fun es => onlyAbout (modifyQuietSemanticCasesCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifySyntacticErrorsCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects syntacticQos 1], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 2], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 5], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 6], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 7], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 8], [], [answersWithCause 84]),
   ([esmIs modifyBearerRequest, detects syntacticQos 3], [], [goesOn]),
   ([esmIs modifyBearerRequest, detects syntacticQos 3, noFilterErrors], [], [filterDeleted])]

/-- For the syntactical errors in QoS operations of a MODIFY EPS BEARER CONTEXT REQUEST, the UE answers with #84; in case 3 the deletion goes on, and the packet filter counts as deleted if no error in packet filters was found. -/
abbrev modifySyntacticErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifySyntacticErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticQos 1, true)], deed := answersWithCause 84, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticQos 1, true)], deed := answersWithCause 84, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifySyntacticErrors.watch : Watch modifySyntacticErrors where read := fun es => onlyAbout (modifySyntacticErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifyQuietSyntacticCaseCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects syntacticQos 3, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects syntacticQos 1, detects syntacticQos 2, detects syntacticQos 5, detects syntacticQos 6, detects syntacticQos 7, detects syntacticQos 8], [answersWithCause 84])]

/-- In case 3, with no other error found that asks for #84, it gives no #84. -/
abbrev modifyQuietSyntacticCase : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifyQuietSyntacticCaseCases
  demands x := x.done = false
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticQos 3, true), (ebiOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects syntacticQos 1, false), (detects syntacticQos 2, false), (detects syntacticQos 5, false), (detects syntacticQos 6, false), (detects syntacticQos 7, false), (detects syntacticQos 8, false)], deed := answersWithCause 84, done := false }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticQos 3, true), (ebiOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects syntacticQos 1, false), (detects syntacticQos 2, false), (detects syntacticQos 5, false), (detects syntacticQos 6, false), (detects syntacticQos 7, false), (detects syntacticQos 8, false)], deed := answersWithCause 84, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifyQuietSyntacticCase.watch : Watch modifyQuietSyntacticCase where read := fun es => onlyAbout (modifyQuietSyntacticCaseCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifyFilterErrorsCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects semanticFilter 1], [], [answersWithCause 44]),
   ([esmIs modifyBearerRequest, detects syntacticFilter 1, filterIdsTwiceInMessage], [], [answersWithCause 45]),
   ([esmIs modifyBearerRequest, detects syntacticFilter 1], [filterIdsTwiceInMessage], [goesOn, deletesOldFilters]),
   ([esmIs modifyBearerRequest, detects syntacticFilter 2], [], [answersWithCause 45]),
   ([esmIs modifyBearerRequest, detects syntacticFilter 3], [], [answersWithCause 45])]

/-- A semantic error in packet filters gets #44, a syntactical one #45; except identical packet filter identifiers in the resulting QoS rule that do not both come in the message: the message goes on and the old packet filters of these identifiers go. -/
abbrev modifyFilterErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifyFilterErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects semanticFilter 1, true)], deed := answersWithCause 44, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects semanticFilter 1, true)], deed := answersWithCause 44, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifyFilterErrors.watch : Watch modifyFilterErrors where read := fun es => onlyAbout (modifyFilterErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def modifyQuietFilterCaseCases : List StepCase :=
  [([esmIs modifyBearerRequest, detects syntacticFilter 1, ebiOfThisBearer], [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects syntacticFilter 2, detects syntacticFilter 3, filterIdsTwiceInMessage], [answersWithCause 45])]

/-- In that exception, with no other error found that asks for #45, the UE gives no #45. -/
abbrev modifyQuietFilterCase : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modifyQuietFilterCaseCases
  demands x := x.done = false
  respected := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticFilter 1, true), (ebiOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects syntacticFilter 2, false), (detects syntacticFilter 3, false), (filterIdsTwiceInMessage, false)], deed := answersWithCause 45, done := false }
  broken := { facts := [(esmIs modifyBearerRequest, true), (detects syntacticFilter 1, true), (ebiOfThisBearer, true), (esmIs activateDefaultRequest, false), (esmIs activateDedicatedRequest, false), (detects syntacticFilter 2, false), (detects syntacticFilter 3, false), (filterIdsTwiceInMessage, false)], deed := answersWithCause 45, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifyQuietFilterCase.watch : Watch modifyQuietFilterCase where read := fun es => onlyAbout (modifyQuietFilterCaseCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def activateSemanticErrorsCases : List StepCase :=
  [([esmIs activateDefaultRequest, detects semanticQos 1], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 3], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 5], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 6], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 10], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 1], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 3], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 5], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 6], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 10], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 2], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 7], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 8], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 9], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 4], [ruleIsDefault], [deletesTheRule]),
   ([esmIs activateDedicatedRequest, detects semanticQos 4], [ruleIsDefault], [deletesTheRule]),
   ([esmIs activateDefaultRequest, detects semanticQos 4, ruleIsDefault], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 4, ruleIsDefault], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 11], [], [goesOn, deletesOldDescription]),
   ([esmIs activateDedicatedRequest, detects semanticQos 11], [], [goesOn, deletesOldDescription]),
   ([esmIs activateDefaultRequest, detects semanticQos 12], [existingRuleDefault, newRuleDefault], [goesOn, deletesOldRule]),
   ([esmIs activateDedicatedRequest, detects semanticQos 12], [existingRuleDefault, newRuleDefault], [goesOn, deletesOldRule]),
   ([esmIs activateDefaultRequest, detects semanticQos 12, existingRuleDefault], [], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 12, newRuleDefault], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 12, existingRuleDefault], [], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 12, newRuleDefault], [], [answersWithCause 83])]

/-- For the semantic errors in QoS operations of an ACTIVATE DEFAULT or DEDICATED EPS BEARER CONTEXT REQUEST, the UE answers with #83, except: in case 4 a non-default rule is deleted; in case 11, and in case 12 with an existing and a new rule that are not default, the creation goes on and the old description or rule goes. -/
abbrev activateSemanticErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase activateSemanticErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs activateDefaultRequest, true), (detects semanticQos 1, true)], deed := answersWithCause 83, done := true }
  broken := { facts := [(esmIs activateDefaultRequest, true), (detects semanticQos 1, true)], deed := answersWithCause 83, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activateSemanticErrors.watch : Watch activateSemanticErrors where read := fun es => onlyAbout (activateSemanticErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def activateQuietSemanticCasesCases : List StepCase :=
  [([esmIs activateDefaultRequest, detects semanticQos 4, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12, ruleIsDefault], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 4, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12, ruleIsDefault], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 11, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 11, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12], [answersWithCause 83]),
   ([esmIs activateDefaultRequest, detects semanticQos 12, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, existingRuleDefault, newRuleDefault], [answersWithCause 83]),
   ([esmIs activateDedicatedRequest, detects semanticQos 12, ebiOfThisBearer], [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, existingRuleDefault, newRuleDefault], [answersWithCause 83])]

/-- In those exceptions, with no other error found that asks for #83, the UE gives no #83. -/
abbrev activateQuietSemanticCases : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase activateQuietSemanticCasesCases
  demands x := x.done = false
  respected := { facts := [(esmIs activateDefaultRequest, true), (detects semanticQos 4, true), (ebiOfThisBearer, true), (esmIs modifyBearerRequest, false), (esmIs activateDedicatedRequest, false), (detects semanticQos 1, false), (detects semanticQos 2, false), (detects semanticQos 3, false), (detects semanticQos 5, false), (detects semanticQos 6, false), (detects semanticQos 7, false), (detects semanticQos 8, false), (detects semanticQos 9, false), (detects semanticQos 10, false), (detects semanticQos 12, false), (ruleIsDefault, false)], deed := answersWithCause 83, done := false }
  broken := { facts := [(esmIs activateDefaultRequest, true), (detects semanticQos 4, true), (ebiOfThisBearer, true), (esmIs modifyBearerRequest, false), (esmIs activateDedicatedRequest, false), (detects semanticQos 1, false), (detects semanticQos 2, false), (detects semanticQos 3, false), (detects semanticQos 5, false), (detects semanticQos 6, false), (detects semanticQos 7, false), (detects semanticQos 8, false), (detects semanticQos 9, false), (detects semanticQos 10, false), (detects semanticQos 12, false), (ruleIsDefault, false)], deed := answersWithCause 83, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activateQuietSemanticCases.watch : Watch activateQuietSemanticCases where read := fun es => onlyAbout (activateQuietSemanticCasesCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def activateSyntacticErrorsCases : List StepCase :=
  [([esmIs activateDefaultRequest, detects syntacticQos 1], [], [answersWithCause 84]),
   ([esmIs activateDefaultRequest, detects syntacticQos 3], [], [answersWithCause 84]),
   ([esmIs activateDefaultRequest, detects syntacticQos 4], [], [answersWithCause 84]),
   ([esmIs activateDefaultRequest, detects syntacticQos 5], [], [answersWithCause 84]),
   ([esmIs activateDedicatedRequest, detects syntacticQos 1], [], [answersWithCause 84]),
   ([esmIs activateDedicatedRequest, detects syntacticQos 3], [], [answersWithCause 84]),
   ([esmIs activateDedicatedRequest, detects syntacticQos 4], [], [answersWithCause 84]),
   ([esmIs activateDedicatedRequest, detects syntacticQos 5], [], [answersWithCause 84])]

/-- Their syntactical errors in QoS operations get #84. -/
abbrev activateSyntacticErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase activateSyntacticErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs activateDefaultRequest, true), (detects syntacticQos 1, true)], deed := answersWithCause 84, done := true }
  broken := { facts := [(esmIs activateDefaultRequest, true), (detects syntacticQos 1, true)], deed := answersWithCause 84, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activateSyntacticErrors.watch : Watch activateSyntacticErrors where read := fun es => onlyAbout (activateSyntacticErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

def activateFilterErrorsCases : List StepCase :=
  [([esmIs activateDefaultRequest, detects semanticFilter 1], [], [answersWithCause 44]),
   ([esmIs activateDedicatedRequest, detects semanticFilter 1], [], [answersWithCause 44]),
   ([esmIs activateDefaultRequest, detects syntacticFilter 1], [], [deletesTheRule, answersWithCause 45]),
   ([esmIs activateDefaultRequest, detects syntacticFilter 2], [], [deletesTheRule, answersWithCause 45]),
   ([esmIs activateDedicatedRequest, detects syntacticFilter 1], [], [deletesTheRule, answersWithCause 45]),
   ([esmIs activateDedicatedRequest, detects syntacticFilter 2], [], [deletesTheRule, answersWithCause 45])]

/-- A semantic error in their packet filters gets #44; a syntactical one, the deletion of the QoS rule and #45. -/
abbrev activateFilterErrors : Rule (Step getsQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase activateFilterErrorsCases
  demands x := x.done = true
  respected := { facts := [(esmIs activateDefaultRequest, true), (detects semanticFilter 1, true)], deed := answersWithCause 44, done := true }
  broken := { facts := [(esmIs activateDefaultRequest, true), (detects semanticFilter 1, true)], deed := answersWithCause 44, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activateFilterErrors.watch : Watch activateFilterErrors where read := fun es => onlyAbout (activateFilterErrorsCases.flatMap (·.2.2)) (ueSteps getsQosInEsm .whole es)

end FiveG.Nas
