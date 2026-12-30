import FiveG.Nas.Session.EstablishmentAcceptErrors
import FiveG.Nas.Story

/-! The subjects of EstablishmentAcceptErrors.lean: 5GSM: errors the UE finds in the PDU SESSION ESTABLISHMENT ACCEPT (24.501 6.4.1.3). -/
namespace FiveG.Nas

def establishmentAcceptErrors1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, detects acceptSemanticQos 4] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 83] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isUe, detects acceptSemanticQos 5] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 83] ++ ends)
  ++ story 1200 "Est1r0x2" (know [isUe, detects acceptSemanticQos 7] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 83] ++ ends)
  ++ story 1300 "Est1r0x3" (know [isUe, detects acceptSemanticQos 6] ++ lack [existingRuleDefault, newRuleDefault] ++ on getsEstablishmentAccept [goesOn, deletesOldRule] ++ ends)
  ++ story 1400 "Est1r0x4" (know [isUe, detects acceptSemanticQos 6, existingRuleDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 1500 "Est1r0x5" (know [isUe, detects acceptSemanticQos 6, newRuleDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 1600 "Est1r0x6" (know [isUe, detects acceptSemanticQos 8] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "QoS flow description" 83] ++ ends)
  ++ story 1700 "Est1r0x7" (know [isUe, detects acceptSemanticQos 9] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "QoS flow description" 83] ++ ends)
  ++ story 1800 "Est1r0x8" (know [isUe, detects acceptSemanticQos 10] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "QoS flow description" 83] ++ ends)
  ++ story 1900 "Est1r0x9" (know [isUe, detectsAccept8a] ++ lack [] ++ on getsEstablishmentAccept [goesOn, deletesOldDescription] ++ ends)
  ++ story 2000 "Est1r0x10" (know [isUe, detects acceptSemanticQos 1] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2100 "Est1r0x11" (know [isUe, detects acceptSemanticQos 2] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2200 "Est1r0x12" (know [isUe, detects acceptSemanticQos 3] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2300 "Est1r0x13" (know [isUe, detects acceptSemanticQos 11] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2400 "Est1r0x14" (know [isUe, detects acceptSemanticQos 4, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2500 "Est1r0x15" (know [isUe, detects acceptSemanticQos 5, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)
  ++ story 2600 "Est1r0x16" (know [isUe, detects acceptSemanticQos 7, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 83] ++ ends)

def establishmentAcceptErrors1Subject : Subject where
  title := "5GSM: errors the UE finds in the PDU SESSION ESTABLISHMENT ACCEPT, part 1"
  members := [⟨answersSemanticQosInAccept.watch⟩]
  scenario := establishmentAcceptErrors1Scenario
  together := Or.inr (by decide +kernel)

def establishmentAcceptErrors2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, detects acceptSyntacticQos 1, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 84] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, detects acceptSyntacticQos 3, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 84] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isUe, detects acceptSyntacticQos 4, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 84] ++ ends)
  ++ story 1300 "Est2r0x3" (know [isUe, detects acceptSyntacticQos 1] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule, QoS flow description or both" 84] ++ ends)
  ++ story 1400 "Est2r0x4" (know [isUe, detects acceptSyntacticQos 3] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule, QoS flow description or both" 84] ++ ends)
  ++ story 1500 "Est2r0x5" (know [isUe, detects acceptSyntacticQos 4] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule, QoS flow description or both" 84] ++ ends)
  ++ story 1600 "Est2r0x6" (know [isUe, detects acceptSyntacticQos 2, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "all the packet filters of the default QoS rule" 84] ++ ends)
  ++ story 1700 "Est2r0x7" (know [isUe, detects acceptSyntacticQos 5, defaultFlowLacking] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 84] ++ ends)
  ++ story 1800 "Est2r0x8" (know [isUe, detects acceptSyntacticQos 5] ++ lack [defaultFlowLacking] ++ on getsEstablishmentAccept [estAsksDeletion "QoS flow description lacking parameters and its QoS rules" 84] ++ ends)
  ++ story 1900 "Est2r1x0" (know [isUe, detects acceptSemanticFilter 1, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 44] ++ ends)
  ++ story 2000 "Est2r1x1" (know [isUe, detects acceptSemanticFilter 1] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 44] ++ ends)
  ++ story 2100 "Est2r1x2" (know [isUe, detects acceptSyntacticFilter 1, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 45] ++ ends)
  ++ story 2200 "Est2r1x3" (know [isUe, detects acceptSyntacticFilter 2, ruleIsDefault] ++ lack [] ++ on getsEstablishmentAccept [asksReleaseWith 45] ++ ends)
  ++ story 2300 "Est2r1x4" (know [isUe, detects acceptSyntacticFilter 1] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 45] ++ ends)
  ++ story 2400 "Est2r1x5" (know [isUe, detects acceptSyntacticFilter 2] ++ lack [ruleIsDefault] ++ on getsEstablishmentAccept [estAsksDeletion "QoS rule" 45] ++ ends)

def establishmentAcceptErrors2Subject : Subject where
  title := "5GSM: errors the UE finds in the PDU SESSION ESTABLISHMENT ACCEPT, part 2"
  members := [⟨answersSyntacticQosInAccept.watch⟩, ⟨answersFilterErrorsInAccept.watch⟩]
  scenario := establishmentAcceptErrors2Scenario
  together := Or.inr (by decide +kernel)

def establishmentAcceptErrors3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isUe, detects acceptMappedSemantic 1] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 85] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isUe, detects acceptMappedSemantic 3] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 85] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isUe, detects acceptMappedSemantic 2, bearerOfThisSession] ++ lack [] ++ on getsEstablishmentAccept [goesOn, deletesOldBearer] ++ ends)
  ++ story 1300 "Est3r0x3" (know [isUe, detects acceptMappedSemantic 2] ++ lack [bearerOfThisSession] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 85] ++ ends)
  ++ story 1400 "Est3r0x4" (know [isUe, detects acceptTftSemantic 1] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 41] ++ ends)
  ++ story 1500 "Est3r0x5" (know [isUe, detects acceptTftSyntactic 1] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 42] ++ ends)
  ++ story 1600 "Est3r0x6" (know [isUe, detects acceptTftSyntactic 2] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 42] ++ ends)
  ++ story 1700 "Est3r0x7" (know [isUe, detects acceptTftFilterSemantic 1] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 44] ++ ends)
  ++ story 1800 "Est3r0x8" (know [isUe, detects acceptTftFilterSemantic 2] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 44] ++ ends)
  ++ story 1900 "Est3r0x9" (know [isUe, detects acceptTftFilterSyntactic 1] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 45] ++ ends)
  ++ story 2000 "Est3r0x10" (know [isUe, detects acceptTftFilterSyntactic 3] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 45] ++ ends)
  ++ story 2100 "Est3r0x11" (know [isUe, detects acceptTftFilterSyntactic 2, ofDefaultBearer] ++ lack [] ++ on getsEstablishmentAccept [estAsksDeletion "mapped EPS bearer context" 45] ++ ends)
  ++ story 2200 "Est3r0x12" (know [isUe, detects acceptTftFilterSyntactic 2] ++ lack [ofDefaultBearer] ++ on getsEstablishmentAccept [goesOn, deletesOldFilters] ++ ends)
  ++ story 2300 "Est3r1x0" (know [isUe, severalErrors] ++ lack [] ++ on getsEstablishmentAccept [singleDeletionRequest] ++ ends)

def establishmentAcceptErrors3Subject : Subject where
  title := "5GSM: errors the UE finds in the PDU SESSION ESTABLISHMENT ACCEPT, part 3"
  members := [⟨answersMappedErrorsInAccept.watch⟩, ⟨mayJoinDeletions.watch⟩]
  scenario := establishmentAcceptErrors3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
