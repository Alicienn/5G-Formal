import FiveG.Nas.Session.EsmQos
import FiveG.Nas.Story

/-! The subjects of qoS rules and QoS flow descriptions carried in ESM messages with the N26 interface: what the network may give, how the UE stores and checks them, and the 5GSM cause of each error (24.501 6.1.4.1). -/
namespace FiveG.Nas

def smEsmQos1aScenario : List Event :=
  story 1000 "E0ar0x0" (know [isNetwork, esmIs modifyBearerRequest] ++ on givesQosInEsm [mayGiveRulesParameter] ++ ends)
  ++   story 1100 "E0ar0x1" (know [isNetwork, esmIs activateDefaultRequest] ++ on givesQosInEsm [mayGiveRulesParameter] ++ ends)
  ++   story 1200 "E0ar0x2" (know [isNetwork, esmIs activateDedicatedRequest] ++ on givesQosInEsm [mayGiveRulesParameter] ++ ends)
  ++   story 2000 "E0ar1x0" (know [isNetwork, esmIs modifyBearerRequest] ++ on givesQosInEsm [] [bothKindsOfParameter] ++ ends)
  ++   story 2100 "E0ar1x1" (know [isNetwork, esmIs activateDefaultRequest] ++ on givesQosInEsm [] [bothKindsOfParameter] ++ ends)
  ++   story 2200 "E0ar1x2" (know [isNetwork, esmIs activateDedicatedRequest] ++ on givesQosInEsm [] [bothKindsOfParameter] ++ ends)
  ++   story 3000 "E0ar2x0" (know [isUe] ++ on getsAmbrInEsm [replacesAmbr] ++ ends)
  ++   story 4000 "E0ar3x0" (know [isUe, esmIs modifyBearerRequest, ebiOfThisBearer] ++ on getsQosInEsm [storesForBearer] ++ ends)
  ++   story 4100 "E0ar3x1" (know [isUe, esmIs activateDefaultRequest, ebiOfThisBearer] ++ on getsQosInEsm [storesForBearer] ++ ends)
  ++   story 4200 "E0ar3x2" (know [isUe, esmIs activateDedicatedRequest, ebiOfThisBearer] ++ on getsQosInEsm [storesForBearer] ++ ends)
  ++   story 4300 "E0ar3x3" (know [isUe, esmIs modifyBearerRequest] ++ lack [ebiOfThisBearer] ++ on getsQosInEsm [deletesDescription, answersWithCause 84] ++ ends)
  ++   story 4400 "E0ar3x4" (know [isUe, esmIs activateDefaultRequest] ++ lack [ebiOfThisBearer] ++ on getsQosInEsm [deletesDescription, answersWithCause 84] ++ ends)
  ++   story 4500 "E0ar3x5" (know [isUe, esmIs activateDedicatedRequest] ++ lack [ebiOfThisBearer] ++ on getsQosInEsm [deletesDescription, answersWithCause 84] ++ ends)
  ++   story 5000 "E0ar4x0" (know [isUe, esmIs modifyBearerRequest] ++ on getsQosInEsm [processesInOrder] ++ ends)
  ++   story 5100 "E0ar4x1" (know [isUe, esmIs activateDefaultRequest] ++ on getsQosInEsm [processesInOrder] ++ ends)
  ++   story 5200 "E0ar4x2" (know [isUe, esmIs activateDedicatedRequest] ++ on getsQosInEsm [processesInOrder] ++ ends)
  ++   story 6000 "E0ar5x0" (know [isUe, esmIs modifyBearerRequest, severalErrors] ++ on getsQosInEsm [] [severalCauses] ++ ends)
  ++   story 6100 "E0ar5x1" (know [isUe, esmIs activateDefaultRequest, severalErrors] ++ on getsQosInEsm [] [severalCauses] ++ ends)
  ++   story 6200 "E0ar5x2" (know [isUe, esmIs activateDedicatedRequest, severalErrors] ++ on getsQosInEsm [] [severalCauses] ++ ends)

def smEsmQos1aSubject : Subject where
  title := "5GSM and ESM with N26: QoS in ESM messages"
  members := [⟨mayGiveQosInEsm.watch⟩, ⟨noTwoParametersInEsm.watch⟩, ⟨replacesAmbrFromModify.watch⟩, ⟨storesDescriptionOfBearer.watch⟩, ⟨processesQosInOrder.watch⟩, ⟨oneCauseParameter.watch⟩]
  scenario := smEsmQos1aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos2aScenario : List Event :=
  story 1000 "E1ar0x0" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 1] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1100 "E1ar0x1" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 2] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1200 "E1ar0x2" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 3] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1300 "E1ar0x3" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 4] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1400 "E1ar0x4" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 8] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1500 "E1ar0x5" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 11] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1600 "E1ar0x6" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 13] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1700 "E1ar0x7" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 14] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1800 "E1ar0x8" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 15] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1900 "E1ar0x9" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 16] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2000 "E1ar0x10" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 17] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2100 "E1ar0x11" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 18] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2200 "E1ar0x12" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 19] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2300 "E1ar0x13" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 20] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2400 "E1ar0x14" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 5, oldRuleNotDefault, oldRuleOfThisBearer] ++ on getsQosInEsm [goesOn, deletesOldRule] ++ ends)
  ++   story 2500 "E1ar0x15" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 5] ++ lack [oldRuleNotDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2600 "E1ar0x16" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 5] ++ lack [oldRuleOfThisBearer] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2700 "E1ar0x17" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 6] ++ lack [ruleIsDefault] ++ on getsQosInEsm [deletesTheRule] ++ ends)
  ++   story 2800 "E1ar0x18" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 6, ruleIsDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2900 "E1ar0x19" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 7] ++ lack [existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [goesOn, deletesOldRule] ++ ends)
  ++   story 3000 "E1ar0x20" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 7, existingRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 3100 "E1ar0x21" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 7, newRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 3200 "E1ar0x22" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 9] ++ on getsQosInEsm [goesOn, ruleDeleted] ++ ends)
  ++   story 3300 "E1ar0x23" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 10] ++ on getsQosInEsm [goesOn, deletesOldDescription] ++ ends)
  ++   story 3400 "E1ar0x24" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 12] ++ on getsQosInEsm [goesOn, descriptionDeleted] ++ ends)

def smEsmQos2aSubject : Subject where
  title := "5GSM and ESM with N26: semantic errors in QoS operations of a MODIFY EPS BEARER CONTEXT REQUEST"
  members := [⟨modifySemanticErrors.watch⟩]
  scenario := smEsmQos2aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos3aScenario : List Event :=
  story 1000 "E2ar0x0" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 5, ebiOfThisBearer, oldRuleNotDefault, oldRuleOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1100 "E2ar0x1" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 6, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20, ruleIsDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1200 "E2ar0x2" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 7, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20, existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1300 "E2ar0x3" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 9, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1400 "E2ar0x4" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 10, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1500 "E2ar0x5" (know [isUe, esmIs modifyBearerRequest, detects semanticQos 12, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 11, detects semanticQos 13, detects semanticQos 14, detects semanticQos 15, detects semanticQos 16, detects semanticQos 17, detects semanticQos 18, detects semanticQos 19, detects semanticQos 20] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)

def smEsmQos3aSubject : Subject where
  title := "5GSM and ESM with N26: semantic cases of a MODIFY EPS BEARER CONTEXT REQUEST that are no error"
  members := [⟨modifyQuietSemanticCases.watch⟩]
  scenario := smEsmQos3aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos4aScenario : List Event :=
  story 1000 "E3ar0x0" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 1] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1100 "E3ar0x1" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 2] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1200 "E3ar0x2" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 5] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1300 "E3ar0x3" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 6] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1400 "E3ar0x4" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 7] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1500 "E3ar0x5" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 8] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1600 "E3ar0x6" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 3] ++ on getsQosInEsm [goesOn] ++ ends)
  ++   story 1700 "E3ar0x7" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 3, noFilterErrors] ++ on getsQosInEsm [filterDeleted] ++ ends)
  ++   story 2000 "E3ar1x0" (know [isUe, esmIs modifyBearerRequest, detects syntacticQos 3, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects syntacticQos 1, detects syntacticQos 2, detects syntacticQos 5, detects syntacticQos 6, detects syntacticQos 7, detects syntacticQos 8] ++ on getsQosInEsm [] [answersWithCause 84] ++ ends)

def smEsmQos4aSubject : Subject where
  title := "5GSM and ESM with N26: syntactical errors in QoS operations of a MODIFY EPS BEARER CONTEXT REQUEST"
  members := [⟨modifySyntacticErrors.watch⟩, ⟨modifyQuietSyntacticCase.watch⟩]
  scenario := smEsmQos4aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos5aScenario : List Event :=
  story 1000 "E4ar0x0" (know [isUe, esmIs modifyBearerRequest, detects semanticFilter 1] ++ on getsQosInEsm [answersWithCause 44] ++ ends)
  ++   story 1100 "E4ar0x1" (know [isUe, esmIs modifyBearerRequest, detects syntacticFilter 1, filterIdsTwiceInMessage] ++ on getsQosInEsm [answersWithCause 45] ++ ends)
  ++   story 1200 "E4ar0x2" (know [isUe, esmIs modifyBearerRequest, detects syntacticFilter 1] ++ lack [filterIdsTwiceInMessage] ++ on getsQosInEsm [goesOn, deletesOldFilters] ++ ends)
  ++   story 1300 "E4ar0x3" (know [isUe, esmIs modifyBearerRequest, detects syntacticFilter 2] ++ on getsQosInEsm [answersWithCause 45] ++ ends)
  ++   story 1400 "E4ar0x4" (know [isUe, esmIs modifyBearerRequest, detects syntacticFilter 3] ++ on getsQosInEsm [answersWithCause 45] ++ ends)
  ++   story 2000 "E4ar1x0" (know [isUe, esmIs modifyBearerRequest, detects syntacticFilter 1, ebiOfThisBearer] ++ lack [esmIs activateDefaultRequest, esmIs activateDedicatedRequest, detects syntacticFilter 2, detects syntacticFilter 3, filterIdsTwiceInMessage] ++ on getsQosInEsm [] [answersWithCause 45] ++ ends)

def smEsmQos5aSubject : Subject where
  title := "5GSM and ESM with N26: errors in packet filters of a MODIFY EPS BEARER CONTEXT REQUEST"
  members := [⟨modifyFilterErrors.watch⟩, ⟨modifyQuietFilterCase.watch⟩]
  scenario := smEsmQos5aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos6aScenario : List Event :=
  story 1000 "E5ar0x0" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 1] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1100 "E5ar0x1" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 3] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1200 "E5ar0x2" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 5] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1300 "E5ar0x3" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 6] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1400 "E5ar0x4" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 10] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1500 "E5ar0x5" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 1] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1600 "E5ar0x6" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 3] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1700 "E5ar0x7" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 5] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1800 "E5ar0x8" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 6] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 1900 "E5ar0x9" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 10] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2000 "E5ar0x10" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 2] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2100 "E5ar0x11" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 7] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2200 "E5ar0x12" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 8] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2300 "E5ar0x13" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 9] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2400 "E5ar0x14" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 4] ++ lack [ruleIsDefault] ++ on getsQosInEsm [deletesTheRule] ++ ends)
  ++   story 2500 "E5ar0x15" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 4] ++ lack [ruleIsDefault] ++ on getsQosInEsm [deletesTheRule] ++ ends)
  ++   story 2600 "E5ar0x16" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 4, ruleIsDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2700 "E5ar0x17" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 4, ruleIsDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 2800 "E5ar0x18" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 11] ++ on getsQosInEsm [goesOn, deletesOldDescription] ++ ends)
  ++   story 2900 "E5ar0x19" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 11] ++ on getsQosInEsm [goesOn, deletesOldDescription] ++ ends)
  ++   story 3000 "E5ar0x20" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 12] ++ lack [existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [goesOn, deletesOldRule] ++ ends)
  ++   story 3100 "E5ar0x21" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 12] ++ lack [existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [goesOn, deletesOldRule] ++ ends)
  ++   story 3200 "E5ar0x22" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 12, existingRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 3300 "E5ar0x23" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 12, newRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 3400 "E5ar0x24" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 12, existingRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)
  ++   story 3500 "E5ar0x25" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 12, newRuleDefault] ++ on getsQosInEsm [answersWithCause 83] ++ ends)

def smEsmQos6aSubject : Subject where
  title := "5GSM and ESM with N26: semantic errors in QoS operations of an ACTIVATE DEFAULT or DEDICATED EPS BEARER CONTEXT REQUEST"
  members := [⟨activateSemanticErrors.watch⟩]
  scenario := smEsmQos6aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos7aScenario : List Event :=
  story 1000 "E6ar0x0" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 4, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12, ruleIsDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1100 "E6ar0x1" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 4, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12, ruleIsDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1200 "E6ar0x2" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 11, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1300 "E6ar0x3" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 11, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, detects semanticQos 12] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1400 "E6ar0x4" (know [isUe, esmIs activateDefaultRequest, detects semanticQos 12, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDedicatedRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)
  ++   story 1500 "E6ar0x5" (know [isUe, esmIs activateDedicatedRequest, detects semanticQos 12, ebiOfThisBearer] ++ lack [esmIs modifyBearerRequest, esmIs activateDefaultRequest, detects semanticQos 1, detects semanticQos 2, detects semanticQos 3, detects semanticQos 4, detects semanticQos 5, detects semanticQos 6, detects semanticQos 7, detects semanticQos 8, detects semanticQos 9, detects semanticQos 10, existingRuleDefault, newRuleDefault] ++ on getsQosInEsm [] [answersWithCause 83] ++ ends)

def smEsmQos7aSubject : Subject where
  title := "5GSM and ESM with N26: semantic cases of an ACTIVATE DEFAULT or DEDICATED EPS BEARER CONTEXT REQUEST that are no error"
  members := [⟨activateQuietSemanticCases.watch⟩]
  scenario := smEsmQos7aScenario
  together := Or.inr (by decide +kernel)

def smEsmQos8aScenario : List Event :=
  story 1000 "E7ar0x0" (know [isUe, esmIs activateDefaultRequest, detects syntacticQos 1] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1100 "E7ar0x1" (know [isUe, esmIs activateDefaultRequest, detects syntacticQos 3] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1200 "E7ar0x2" (know [isUe, esmIs activateDefaultRequest, detects syntacticQos 4] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1300 "E7ar0x3" (know [isUe, esmIs activateDefaultRequest, detects syntacticQos 5] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1400 "E7ar0x4" (know [isUe, esmIs activateDedicatedRequest, detects syntacticQos 1] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1500 "E7ar0x5" (know [isUe, esmIs activateDedicatedRequest, detects syntacticQos 3] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1600 "E7ar0x6" (know [isUe, esmIs activateDedicatedRequest, detects syntacticQos 4] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 1700 "E7ar0x7" (know [isUe, esmIs activateDedicatedRequest, detects syntacticQos 5] ++ on getsQosInEsm [answersWithCause 84] ++ ends)
  ++   story 2000 "E7ar1x0" (know [isUe, esmIs activateDefaultRequest, detects semanticFilter 1] ++ on getsQosInEsm [answersWithCause 44] ++ ends)
  ++   story 2100 "E7ar1x1" (know [isUe, esmIs activateDedicatedRequest, detects semanticFilter 1] ++ on getsQosInEsm [answersWithCause 44] ++ ends)
  ++   story 2200 "E7ar1x2" (know [isUe, esmIs activateDefaultRequest, detects syntacticFilter 1] ++ on getsQosInEsm [deletesTheRule, answersWithCause 45] ++ ends)
  ++   story 2300 "E7ar1x3" (know [isUe, esmIs activateDefaultRequest, detects syntacticFilter 2] ++ on getsQosInEsm [deletesTheRule, answersWithCause 45] ++ ends)
  ++   story 2400 "E7ar1x4" (know [isUe, esmIs activateDedicatedRequest, detects syntacticFilter 1] ++ on getsQosInEsm [deletesTheRule, answersWithCause 45] ++ ends)
  ++   story 2500 "E7ar1x5" (know [isUe, esmIs activateDedicatedRequest, detects syntacticFilter 2] ++ on getsQosInEsm [deletesTheRule, answersWithCause 45] ++ ends)

def smEsmQos8aSubject : Subject where
  title := "5GSM and ESM with N26: other errors in an ACTIVATE DEFAULT or DEDICATED EPS BEARER CONTEXT REQUEST"
  members := [⟨activateSyntacticErrors.watch⟩, ⟨activateFilterErrors.watch⟩]
  scenario := smEsmQos8aScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
