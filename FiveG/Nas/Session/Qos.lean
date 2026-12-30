import FiveG.Nas.Session.Vocabulary

/-! Quality of service of a PDU session: signalled and derived QoS rules, QoS flow descriptions, session-AMBR, UL packet matching, reflective QoS and the MA PDU session (24.501 6.2.5). -/
namespace FiveG.Nas

def filtersNeverEmptyCases : List StepCase :=
  [([ipOrEthernet, ruleIsDefault, ruleHas noFilter], [], [provides]),
   ([ipOrEthernet, ruleHas noFilter], [ruleIsDefault], [provides])]

/-- In a PDU session of an IP or Ethernet type, no QoS rule, default or not, is given an empty set of packet filters. -/
abbrev filtersNeverEmpty : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase filtersNeverEmptyCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (ruleIsDefault, true), (ruleHas noFilter, true)], deed := provides, done := false }
  broken := { facts := [(ipOrEthernet, true), (ruleIsDefault, true), (ruleHas noFilter, true)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filtersNeverEmpty.watch : Watch filtersNeverEmpty where read := fun es => onlyAbout (filtersNeverEmptyCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def matchAllMeansLastPrecedenceCases : List StepCase :=
  [([ruleIsDefault, ruleHas matchAllUl], [], [setsSm "precedence of the default QoS rule" "the highest precedence value"]),
   ([ruleIsDefault, ruleHas matchAllBoth], [], [setsSm "precedence of the default QoS rule" "the highest precedence value"])]

/-- A default QoS rule with a match-all packet filter has the highest precedence value. -/
abbrev matchAllMeansLastPrecedence : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase matchAllMeansLastPrecedenceCases
  demands x := x.done = true
  respected := { facts := [(ruleIsDefault, true), (ruleHas matchAllUl, true)], deed := setsSm "precedence of the default QoS rule" "the highest precedence value", done := true }
  broken := { facts := [(ruleIsDefault, true), (ruleHas matchAllUl, true)], deed := setsSm "precedence of the default QoS rule" "the highest precedence value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchAllMeansLastPrecedence.watch : Watch matchAllMeansLastPrecedence where read := fun es => onlyAbout (matchAllMeansLastPrecedenceCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def oneUplinkChoiceInDefaultCases : List StepCase :=
  [([ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas matchAllBoth], [], [provides]),
   ([ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas otherUlFilter], [], [provides]),
   ([ipOrEthernet, ruleIsDefault, ruleHas matchAllUl, ruleHas otherBothFilter], [], [provides]),
   ([ipOrEthernet, ruleIsDefault, ruleHas matchAllBoth, ruleHas otherUlFilter], [], [provides]),
   ([ipOrEthernet, ruleIsDefault, ruleHas matchAllBoth, ruleHas otherBothFilter], [], [provides])]

/-- Beside its DL filters, a default QoS rule has one of these only: a match-all filter for UL, a match-all filter for UL and DL, other UL filters, other UL and DL filters, or other filters of both kinds. A match-all filter goes with no other filter for UL. -/
abbrev oneUplinkChoiceInDefault : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase oneUplinkChoiceInDefaultCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (ruleIsDefault, true), (ruleHas matchAllUl, true), (ruleHas matchAllBoth, true)], deed := provides, done := false }
  broken := { facts := [(ipOrEthernet, true), (ruleIsDefault, true), (ruleHas matchAllUl, true), (ruleHas matchAllBoth, true)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneUplinkChoiceInDefault.watch : Watch oneUplinkChoiceInDefault where read := fun es => onlyAbout (oneUplinkChoiceInDefaultCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def noMatchAllInOtherRulesCases : List StepCase :=
  [([ipOrEthernet, ruleHas matchAllUl], [ruleIsDefault], [provides]),
   ([ipOrEthernet, ruleHas matchAllBoth], [ruleIsDefault], [provides])]

/-- A QoS rule that is not the default one has no match-all packet filter. -/
abbrev noMatchAllInOtherRules : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noMatchAllInOtherRulesCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (ruleHas matchAllUl, true), (ruleIsDefault, false)], deed := provides, done := false }
  broken := { facts := [(ipOrEthernet, true), (ruleHas matchAllUl, true), (ruleIsDefault, false)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMatchAllInOtherRules.watch : Watch noMatchAllInOtherRules where read := fun es => onlyAbout (noMatchAllInOtherRulesCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def unstructuredHasOneEmptyRuleCases : List StepCase :=
  [([sessionType "Unstructured", newRule, withOtherRule], [], [provides]),
   ([sessionType "Unstructured", ruleHas matchAllUl], [], [provides]),
   ([sessionType "Unstructured", ruleHas matchAllBoth], [], [provides]),
   ([sessionType "Unstructured", ruleHas otherUlFilter], [], [provides]),
   ([sessionType "Unstructured", ruleHas otherBothFilter], [], [provides]),
   ([sessionType "Unstructured", ruleHas anyFilter], [], [provides])]

/-- An Unstructured PDU session has a single QoS rule, without packet filter. -/
abbrev unstructuredHasOneEmptyRule : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase unstructuredHasOneEmptyRuleCases
  demands x := x.done = false
  respected := { facts := [(sessionType "Unstructured", true), (newRule, true), (withOtherRule, true)], deed := provides, done := false }
  broken := { facts := [(sessionType "Unstructured", true), (newRule, true), (withOtherRule, true)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unstructuredHasOneEmptyRule.watch : Watch unstructuredHasOneEmptyRule where read := fun es => onlyAbout (unstructuredHasOneEmptyRuleCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def onlyDefaultRuleInNbN1Cases : List StepCase :=
  [([ueInNbN1, newRule], [ruleIsDefault], [provides])]

/-- In NB-N1 mode a PDU session has the default QoS rule only. -/
abbrev onlyDefaultRuleInNbN1 : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase onlyDefaultRuleInNbN1Cases
  demands x := x.done = false
  respected := { facts := [(ueInNbN1, true), (newRule, true), (ruleIsDefault, false)], deed := provides, done := false }
  broken := { facts := [(ueInNbN1, true), (newRule, true), (ruleIsDefault, false)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyDefaultRuleInNbN1.watch : Watch onlyDefaultRuleInNbN1 where read := fun es => onlyAbout (onlyDefaultRuleInNbN1Cases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def qrisAreUniqueCases : List StepCase :=
  [([newRule, ruleHas qriOfAnother], [], [provides])]

/-- Each signalled QoS rule of a PDU session has a QRI of its own. -/
abbrev qrisAreUnique : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase qrisAreUniqueCases
  demands x := x.done = false
  respected := { facts := [(newRule, true), (ruleHas qriOfAnother, true)], deed := provides, done := false }
  broken := { facts := [(newRule, true), (ruleHas qriOfAnother, true)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qrisAreUnique.watch : Watch qrisAreUnique where read := fun es => onlyAbout (qrisAreUniqueCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def oneDefaultRuleCases : List StepCase :=
  [([newRule, ruleIsDefault, otherDefaultRule], [], [provides])]

/-- A PDU session has one default QoS rule only. -/
abbrev oneDefaultRule : Rule (Step providesQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase oneDefaultRuleCases
  demands x := x.done = false
  respected := { facts := [(newRule, true), (ruleIsDefault, true), (otherDefaultRule, true)], deed := provides, done := false }
  broken := { facts := [(newRule, true), (ruleIsDefault, true), (otherDefaultRule, true)], deed := provides, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneDefaultRule.watch : Watch oneDefaultRule where read := fun es => onlyAbout (oneDefaultRuleCases.flatMap (·.2.2)) (networkSteps providesQosRule .whole es)

def defaultRuleAtEstablishmentCases : List StepCase :=
  [([], [], [providesDefaultRule])]

/-- A PDU session has at least one signalled QoS rule, the default one, from its establishment. -/
abbrev defaultRuleAtEstablishment : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase defaultRuleAtEstablishmentCases
  demands x := x.done = true
  respected := { facts := [], deed := providesDefaultRule, done := true }
  broken := { facts := [], deed := providesDefaultRule, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultRuleAtEstablishment.watch : Watch defaultRuleAtEstablishment where read := fun es => onlyAbout (defaultRuleAtEstablishmentCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def precedenceOfRequestedRuleCases : List StepCase :=
  [([], [], [precedence70to99])]

/-- A new signalled QoS rule that the UE requests has a precedence value outside 70 to 99. -/
abbrev precedenceOfRequestedRule : Rule (Step requestsQosRule) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase precedenceOfRequestedRuleCases
  demands x := x.done = false
  respected := { facts := [], deed := precedence70to99, done := false }
  broken := { facts := [], deed := precedence70to99, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceOfRequestedRule.watch : Watch precedenceOfRequestedRule where read := fun es => onlyAbout (precedenceOfRequestedRuleCases.flatMap (·.2.2)) (ueSteps requestsQosRule .whole es)

def nbN1KeepsDefaultRuleOnlyCases : List StepCase :=
  [([keptActive, hasNonDefaultRules], [], [deletesNonDefaultByModification])]

/-- When the SMF finds that the UE moved into a tracking area in NB-N1 mode from WB-N1 mode, WB-S1 mode or NR connected to 5GCN, it starts the modification of 6.3.3.2 that deletes the QoS rules other than the default one, for each PDU session kept active. -/
abbrev nbN1KeepsDefaultRuleOnly : Rule (Step movesIntoNbN1 .session) where
  sources := [⟨"24.501", "6.2.5.1.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase nbN1KeepsDefaultRuleOnlyCases
  demands x := x.done = true
  respected := { facts := [(keptActive, true), (hasNonDefaultRules, true)], deed := deletesNonDefaultByModification, done := true }
  broken := { facts := [(keptActive, true), (hasNonDefaultRules, true)], deed := deletesNonDefaultByModification, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nbN1KeepsDefaultRuleOnly.watch : Watch nbN1KeepsDefaultRuleOnly where read := fun es => onlyAbout (nbN1KeepsDefaultRuleOnlyCases.flatMap (·.2.2)) (networkSteps movesIntoNbN1 .session es)

def gbrFlowRatesCases : List StepCase :=
  [([gbrFlow], [], [includesGbrRates])]

/-- The description of a GBR QoS flow has its GFBR and MFBR for UL and DL. -/
abbrev gbrFlowRates : Rule (Step providesFlowDescription) where
  sources := [⟨"24.501", "6.2.5.1.1.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase gbrFlowRatesCases
  demands x := x.done = true
  respected := { facts := [(gbrFlow, true)], deed := includesGbrRates, done := true }
  broken := { facts := [(gbrFlow, true)], deed := includesGbrRates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gbrFlowRates.watch : Watch gbrFlowRates where read := fun es => onlyAbout (gbrFlowRatesCases.flatMap (·.2.2)) (networkSteps providesFlowDescription .whole es)

def fiveQiWhenNotQfiCases : List StepCase :=
  [([qfiNot5qi], [], [includes5qi])]

/-- The description has the 5QI when the QFI differs from it. -/
abbrev fiveQiWhenNotQfi : Rule (Step providesFlowDescription) where
  sources := [⟨"24.501", "6.2.5.1.1.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase fiveQiWhenNotQfiCases
  demands x := x.done = true
  respected := { facts := [(qfiNot5qi, true)], deed := includes5qi, done := true }
  broken := { facts := [(qfiNot5qi, true)], deed := includes5qi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveQiWhenNotQfi.watch : Watch fiveQiWhenNotQfi where read := fun es => onlyAbout (fiveQiWhenNotQfiCases.flatMap (·.2.2)) (networkSteps providesFlowDescription .whole es)

def ebiOnlyWhenMappableCases : List StepCase :=
  [([], [mappableToBearer], [includesEbi])]

/-- An EPS bearer identity is in the description only if the QoS flow can be mapped to an EPS bearer. -/
abbrev ebiOnlyWhenMappable : Rule (Step providesFlowDescription) where
  sources := [⟨"24.501", "6.2.5.1.1.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ebiOnlyWhenMappableCases
  demands x := x.done = false
  respected := { facts := [(mappableToBearer, false)], deed := includesEbi, done := false }
  broken := { facts := [(mappableToBearer, false)], deed := includesEbi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ebiOnlyWhenMappable.watch : Watch ebiOnlyWhenMappable where read := fun es => onlyAbout (ebiOnlyWhenMappableCases.flatMap (·.2.2)) (networkSteps providesFlowDescription .whole es)

def mayGiveEbiCases : List StepCase :=
  [([mappableToBearer], [], [includesEbi])]

/-- It may be there for a QoS flow that can be mapped to an EPS bearer. -/
abbrev mayGiveEbi : Rule (Step providesFlowDescription) where
  sources := [⟨"24.501", "6.2.5.1.1.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveEbiCases
  demands x := x.done = true
  respected := { facts := [(mappableToBearer, true)], deed := includesEbi, done := true }
  broken := { facts := [(mappableToBearer, true)], deed := includesEbi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveEbi.watch : Watch mayGiveEbi where read := fun es => onlyAbout (mayGiveEbiCases.flatMap (·.2.2)) (networkSteps providesFlowDescription .whole es)

def averagingWindowOfGbrCases : List StepCase :=
  [([standard5qi], [], [windowOf5qi]),
   ([], [standard5qi], [twoSecondWindow])]

/-- A GBR QoS flow described without averaging window uses the one of its 5QI in table 5.7.4-1 of 23.501, or two seconds for a 5QI not in it. -/
abbrev averagingWindowOfGbr : Rule (Step usesGbrFlow) where
  sources := [⟨"24.501", "6.2.5.1.1.4"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase averagingWindowOfGbrCases
  demands x := x.done = true
  respected := { facts := [(standard5qi, true)], deed := windowOf5qi, done := true }
  broken := { facts := [(standard5qi, true)], deed := windowOf5qi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowOfGbr.watch : Watch averagingWindowOfGbr where read := fun es => onlyAbout (averagingWindowOfGbrCases.flatMap (·.2.2)) (ueSteps usesGbrFlow .whole es ++ networkSteps usesGbrFlow .whole es)

def ambrWindowOfTwoSecondsCases : List StepCase :=
  [([], [], [twoSecondWindow])]

/-- The UE enforces the UL limit of the session-AMBR over an averaging window of two seconds. -/
abbrev ambrWindowOfTwoSeconds : Rule (Step enforcesAmbr) where
  sources := [⟨"24.501", "6.2.5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ambrWindowOfTwoSecondsCases
  demands x := x.done = true
  respected := { facts := [], deed := twoSecondWindow, done := true }
  broken := { facts := [], deed := twoSecondWindow, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambrWindowOfTwoSeconds.watch : Watch ambrWindowOfTwoSeconds where read := fun es => onlyAbout (ambrWindowOfTwoSecondsCases.flatMap (·.2.2)) (ueSteps enforcesAmbr .whole es)

def matchesRulesByPrecedenceCases : List StepCase :=
  [([ipOrEthernet], [], [matchesByPrecedence])]

/-- For a PDU session of an IP or Ethernet type, the UE looks for the QFI of the packet in the signalled QoS rules with a matching UL or UL and DL filter and in the derived QoS rules with a matching UL filter, in increasing order of precedence, until one matches or none is left. -/
abbrev matchesRulesByPrecedence : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase matchesRulesByPrecedenceCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true)], deed := matchesByPrecedence, done := true }
  broken := { facts := [(ipOrEthernet, true)], deed := matchesByPrecedence, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchesRulesByPrecedence.watch : Watch matchesRulesByPrecedence where read := fun es => onlyAbout (matchesRulesByPrecedenceCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def unstructuredUsesDefaultQfiCases : List StepCase :=
  [([sessionType "Unstructured"], [], [qfiOfDefaultRule])]

/-- For an Unstructured PDU session, every UL packet goes with the QFI of the default QoS rule. -/
abbrev unstructuredUsesDefaultQfi : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.5.1.3"⟩, ⟨"24.501", "6.2.5.1.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unstructuredUsesDefaultQfiCases
  demands x := x.done = true
  respected := { facts := [(sessionType "Unstructured", true)], deed := qfiOfDefaultRule, done := true }
  broken := { facts := [(sessionType "Unstructured", true)], deed := qfiOfDefaultRule, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unstructuredUsesDefaultQfi.watch : Watch unstructuredUsesDefaultQfi where read := fun es => onlyAbout (unstructuredUsesDefaultQfiCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def passesQfiDownCases : List StepCase :=
  [([packetMatched], [], [passesQfi])]

/-- The QFI found goes with the packet to the lower layers. -/
abbrev passesQfiDown : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesQfiDownCases
  demands x := x.done = true
  respected := { facts := [(packetMatched, true)], deed := passesQfi, done := true }
  broken := { facts := [(packetMatched, true)], deed := passesQfi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesQfiDown.watch : Watch passesQfiDown where read := fun es => onlyAbout (passesQfiDownCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def discardsUnmatchedCases : List StepCase :=
  [([ipOrEthernet], [packetMatched], [discardsPacket])]

/-- A packet that no QoS rule matches is discarded. -/
abbrev discardsUnmatched : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase discardsUnmatchedCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (packetMatched, false)], deed := discardsPacket, done := true }
  broken := { facts := [(ipOrEthernet, true), (packetMatched, false)], deed := discardsPacket, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsUnmatched.watch : Watch discardsUnmatched where read := fun es => onlyAbout (discardsUnmatchedCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def keepsMatchedCases : List StepCase :=
  [([packetMatched], [], [discardsPacket])]

/-- A packet with a QFI is not discarded for this reason. -/
abbrev keepsMatched : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsMatchedCases
  demands x := x.done = false
  respected := { facts := [(packetMatched, true)], deed := discardsPacket, done := false }
  broken := { facts := [(packetMatched, true)], deed := discardsPacket, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsMatched.watch : Watch keepsMatched where read := fun es => onlyAbout (keepsMatchedCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def mayRevokeReflectiveQosCases : List StepCase :=
  [([indicatedRqos], [], [requestsRqosRevocation])]

/-- The UE may ask to stop reflective QoS in a PDU session for which it indicated support of it. -/
abbrev mayRevokeReflectiveQos : Rule (Step revokesRqos) where
  sources := [⟨"24.501", "6.2.5.1.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRevokeReflectiveQosCases
  demands x := x.done = true
  respected := { facts := [(indicatedRqos, true)], deed := requestsRqosRevocation, done := true }
  broken := { facts := [(indicatedRqos, true)], deed := requestsRqosRevocation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRevokeReflectiveQos.watch : Watch mayRevokeReflectiveQos where read := fun es => onlyAbout (mayRevokeReflectiveQosCases.flatMap (·.2.2)) (ueSteps revokesRqos .whole es)

def noRevocationWithoutSupportCases : List StepCase :=
  [([], [indicatedRqos], [requestsRqosRevocation])]

/-- It does not ask so in a PDU session for which it did not indicate this support. -/
abbrev noRevocationWithoutSupport : Rule (Step revokesRqos) where
  sources := [⟨"24.501", "6.2.5.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRevocationWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(indicatedRqos, false)], deed := requestsRqosRevocation, done := false }
  broken := { facts := [(indicatedRqos, false)], deed := requestsRqosRevocation, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRevocationWithoutSupport.watch : Watch noRevocationWithoutSupport where read := fun es => onlyAbout (noRevocationWithoutSupportCases.flatMap (·.2.2)) (ueSteps revokesRqos .whole es)

def derivesIpv4FilterCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "TCP"], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "TCP"], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"]),
   ([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP"], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP"], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"]),
   ([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP", ulSaExists], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP", ulSaExists], [], [derivesUlFilter, filterGets "IPv4 remote address from the source address", filterGets "IPv4 local address from the destination address", filterGets "protocol identifier from the protocol field"])]

/-- From an IPv4 packet of TCP, of UDP, or of ESP with an uplink IPsec SA for its SPI, in an IPv4 or IPv4v6 PDU session, the UL filter gets the source address as remote address, the destination address as local address, and the protocol. -/
abbrev derivesIpv4Filter : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesIpv4FilterCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", true)], deed := derivesUlFilter, done := true }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", true)], deed := derivesUlFilter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesIpv4Filter.watch : Watch derivesIpv4Filter where read := fun es => onlyAbout (derivesIpv4FilterCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def derivesIpv6FilterCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "TCP"], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "TCP"], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP"], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP"], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP", ulSaExists], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP", ulSaExists], [], [derivesUlFilter, filterGets "IPv6 remote address from the source address", filterGets "IPv6 local address from the destination address", filterGets "protocol identifier from the last next header field"])]

/-- From an IPv6 packet whose last next header is TCP, UDP, or ESP with an uplink IPsec SA for its SPI, in an IPv6 or IPv4v6 PDU session, the UL filter gets the source address as remote address, the destination address as local address, and the last next header. -/
abbrev derivesIpv6Filter : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesIpv6FilterCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv6", true), (dlPacket "IPv6", true), (dlPacket "TCP", true)], deed := derivesUlFilter, done := true }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv6", true), (dlPacket "IPv6", true), (dlPacket "TCP", true)], deed := derivesUlFilter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesIpv6Filter.watch : Watch derivesIpv6Filter where read := fun es => onlyAbout (derivesIpv6FilterCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def derivesPortsCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "TCP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "TCP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "TCP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "TCP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP"], [], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"])]

/-- For TCP or UDP, the filter also gets the destination port as single local port and the source port as single remote port. -/
abbrev derivesPorts : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesPortsCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", true)], deed := filterGets "single local port from the destination port", done := true }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", true)], deed := filterGets "single local port from the destination port", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesPorts.watch : Watch derivesPorts where read := fun es => onlyAbout (derivesPortsCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def noPortsOtherwiseCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4"], [dlPacket "TCP", dlPacket "UDP"], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4"], [dlPacket "TCP", dlPacket "UDP"], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6"], [dlPacket "TCP", dlPacket "UDP"], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6"], [dlPacket "TCP", dlPacket "UDP"], [filterGets "single local port from the destination port", filterGets "single remote port from the source port"])]

/-- For other protocols it gets no port. -/
abbrev noPortsOtherwise : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPortsOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", false), (dlPacket "UDP", false)], deed := filterGets "single local port from the destination port", done := false }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "TCP", false), (dlPacket "UDP", false)], deed := filterGets "single local port from the destination port", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPortsOtherwise.watch : Watch noPortsOtherwise where read := fun es => onlyAbout (noPortsOtherwiseCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def derivesSpiCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the downlink one"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the downlink one"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the downlink one"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the downlink one"]),
   ([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "UDP", dlPacket "a UDP-encapsulated ESP header", ulSaExists, spiKnown], [], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"])]

/-- For ESP, or UDP carrying an encapsulated ESP header, with an uplink IPsec SA for the SPI whose own SPI NAS knows, the filter also gets the SPI of this uplink SA. -/
abbrev derivesSpi : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesSpiCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "ESP", true), (ulSaExists, true), (spiKnown, true)], deed := filterGets "SPI of the uplink IPsec SA of the downlink one", done := true }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (dlPacket "ESP", true), (ulSaExists, true), (spiKnown, true)], deed := filterGets "SPI of the uplink IPsec SA of the downlink one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesSpi.watch : Watch derivesSpi where read := fun es => onlyAbout (derivesSpiCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def noSpiOtherwiseCases : List StepCase :=
  [([ipOrEthernet], [spiKnown], [filterGets "SPI of the uplink IPsec SA of the downlink one", filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet], [ulSaExists], [filterGets "SPI of the uplink IPsec SA of the downlink one", filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet], [dlPacket "ESP"], [filterGets "SPI of the uplink IPsec SA of the downlink one"]),
   ([ipOrEthernet], [dlPacket "UDP"], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"]),
   ([ipOrEthernet], [dlPacket "a UDP-encapsulated ESP header"], [filterGets "SPI of the uplink IPsec SA of the encapsulated ESP header"])]

/-- Without such an SA, without its SPI known to NAS, or without ESP, the filter gets no SPI. -/
abbrev noSpiOtherwise : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSpiOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (spiKnown, false)], deed := filterGets "SPI of the uplink IPsec SA of the downlink one", done := false }
  broken := { facts := [(ipOrEthernet, true), (spiKnown, false)], deed := filterGets "SPI of the uplink IPsec SA of the downlink one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSpiOtherwise.watch : Watch noSpiOtherwise where read := fun es => onlyAbout (noSpiOtherwiseCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def noFilterFromOtherIpPacketsCases : List StepCase :=
  [([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv4", dlPacket "IPv4", dlPacket "ESP"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv4", dlPacket "ESP"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", dlPacket "ESP"], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv6", dlPacket "IPv6", dlPacket "ESP"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists], [derivesUlFilter]),
   ([ipOrEthernet, sessionType "IPv4v6", dlPacket "IPv6", dlPacket "ESP"], [sessionType "Ethernet", dlPacket "TCP", dlPacket "UDP", ulSaExists], [derivesUlFilter]),
   ([], [ipOrEthernet], [derivesUlFilter])]

/-- No UL filter can be derived from an IP packet of another protocol, from ESP without uplink IPsec SA for its SPI, nor in a PDU session of another type than IP or Ethernet. -/
abbrev noFilterFromOtherIpPackets : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFilterFromOtherIpPacketsCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (sessionType "Ethernet", false), (dlPacket "TCP", false), (dlPacket "UDP", false), (dlPacket "ESP", false)], deed := derivesUlFilter, done := false }
  broken := { facts := [(ipOrEthernet, true), (sessionType "IPv4", true), (dlPacket "IPv4", true), (sessionType "Ethernet", false), (dlPacket "TCP", false), (dlPacket "UDP", false), (dlPacket "ESP", false)], deed := derivesUlFilter, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFilterFromOtherIpPackets.watch : Watch noFilterFromOtherIpPackets where read := fun es => onlyAbout (noFilterFromOtherIpPacketsCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def derivesEthernetFilterCases : List StepCase :=
  [([ipOrEthernet, sessionType "Ethernet"], [], [derivesUlFilter, filterGets "destination MAC address from the source MAC address", filterGets "source MAC address from the destination MAC address"]),
   ([ipOrEthernet, sessionType "Ethernet", dlPacket "a C-TAG"], [], [filterGets "VID and PCP/DEI of the outermost C-TAG"]),
   ([ipOrEthernet, sessionType "Ethernet", dlPacket "an S-TAG"], [], [filterGets "VID and PCP/DEI of the outermost S-TAG"]),
   ([ipOrEthernet, sessionType "Ethernet", dlPacket "an Ethertype of 1536 or above"], [], [filterGets "Ethertype"]),
   ([ipOrEthernet, sessionType "Ethernet", dlPacket "IPv4 data in its Ethernet frame"], [], [filterGets "IP components as for an IPv4 packet"]),
   ([ipOrEthernet, sessionType "Ethernet", dlPacket "IPv6 data in its Ethernet frame"], [], [filterGets "IP components as for an IPv6 packet"])]

/-- In an Ethernet PDU session, the UL filter gets the source MAC address as destination and the destination MAC address as source; the VID and PCP/DEI of the outermost C-TAG and S-TAG if there are some; the Ethertype if it is 1536 or above; and the IP components as for an IPv4 or IPv6 packet when the frame carries one. -/
abbrev derivesEthernetFilter : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase derivesEthernetFilterCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (sessionType "Ethernet", true)], deed := derivesUlFilter, done := true }
  broken := { facts := [(ipOrEthernet, true), (sessionType "Ethernet", true)], deed := derivesUlFilter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivesEthernetFilter.watch : Watch derivesEthernetFilter where read := fun es => onlyAbout (derivesEthernetFilterCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def noEthernetComponentsOtherwiseCases : List StepCase :=
  [([ipOrEthernet, sessionType "Ethernet"], [dlPacket "a C-TAG"], [filterGets "VID and PCP/DEI of the outermost C-TAG"]),
   ([ipOrEthernet, sessionType "Ethernet"], [dlPacket "an S-TAG"], [filterGets "VID and PCP/DEI of the outermost S-TAG"]),
   ([ipOrEthernet, sessionType "Ethernet"], [dlPacket "an Ethertype of 1536 or above"], [filterGets "Ethertype"]),
   ([ipOrEthernet, sessionType "Ethernet"], [dlPacket "IPv4 data in its Ethernet frame"], [filterGets "IP components as for an IPv4 packet"]),
   ([ipOrEthernet, sessionType "Ethernet"], [dlPacket "IPv6 data in its Ethernet frame"], [filterGets "IP components as for an IPv6 packet"])]

/-- Without such a tag, Ethertype or IP content, the filter gets no such component. -/
abbrev noEthernetComponentsOtherwise : Rule (Step derivesFilter) where
  sources := [⟨"24.501", "6.2.5.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEthernetComponentsOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, true), (sessionType "Ethernet", true), (dlPacket "a C-TAG", false)], deed := filterGets "VID and PCP/DEI of the outermost C-TAG", done := false }
  broken := { facts := [(ipOrEthernet, true), (sessionType "Ethernet", true), (dlPacket "a C-TAG", false)], deed := filterGets "VID and PCP/DEI of the outermost C-TAG", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEthernetComponentsOtherwise.watch : Watch noEthernetComponentsOtherwise where read := fun es => onlyAbout (noEthernetComponentsOtherwiseCases.flatMap (·.2.2)) (ueSteps derivesFilter .whole es)

def createsDerivedRuleFromRqiCases : List StepCase :=
  [([supportsRqos, ipOrEthernet, filterDerivable], [sameDerivedRule, controlPlaneOnly, nbN1], [createsDerivedRule, derivedRuleGets "the QFI received", derivedRuleGets "precedence 80", derivedRuleGets "the derived packet filter for UL direction"])]

/-- A UE that supports reflective QoS, getting a DL packet with a QFI and an RQI in a PDU session of an IP or Ethernet type, without a derived QoS rule of the same UL filter, creates one with the QFI received, precedence 80 and the derived filter. -/
abbrev createsDerivedRuleFromRqi : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.4.3"⟩, ⟨"24.501", "6.2.5.1.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsDerivedRuleFromRqiCases
  demands x := x.done = true
  respected := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (sameDerivedRule, false), (controlPlaneOnly, false), (nbN1, false)], deed := createsDerivedRule, done := true }
  broken := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (sameDerivedRule, false), (controlPlaneOnly, false), (nbN1, false)], deed := createsDerivedRule, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsDerivedRuleFromRqi.watch : Watch createsDerivedRuleFromRqi where read := fun es => onlyAbout (createsDerivedRuleFromRqiCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def startsRuleTimerCases : List StepCase :=
  [([supportsRqos, ipOrEthernet, filterDerivable, rqTimerReceived], [controlPlaneOnly, nbN1], [startsAsReceived t3583]),
   ([supportsRqos, ipOrEthernet, filterDerivable], [rqTimerReceived, controlPlaneOnly, nbN1], [startsWithDefault t3583])]

/-- Its T3583, for a new derived QoS rule or for the existing one, starts again with the last RQ timer value of the establishment or of a modification by the network, or the default standardized value if none came. -/
abbrev startsRuleTimer : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.4.3"⟩, ⟨"24.501", "6.2.5.1.4.4"⟩, ⟨"24.501", "6.2.5.1.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsRuleTimerCases
  demands x := x.done = true
  respected := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (rqTimerReceived, true), (controlPlaneOnly, false), (nbN1, false)], deed := startsAsReceived t3583, done := true }
  broken := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (rqTimerReceived, true), (controlPlaneOnly, false), (nbN1, false)], deed := startsAsReceived t3583, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsRuleTimer.watch : Watch startsRuleTimer where read := fun es => onlyAbout (startsRuleTimerCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def replacesDerivedQfiCases : List StepCase :=
  [([supportsRqos, ipOrEthernet, filterDerivable, sameDerivedRule, qfiChanged], [controlPlaneOnly, nbN1], [replacesQfi])]

/-- If the QFI of the packet differs from the one of the existing derived QoS rule, the rule takes the new QFI. -/
abbrev replacesDerivedQfi : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesDerivedQfiCases
  demands x := x.done = true
  respected := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (sameDerivedRule, true), (qfiChanged, true), (controlPlaneOnly, false), (nbN1, false)], deed := replacesQfi, done := true }
  broken := { facts := [(supportsRqos, true), (ipOrEthernet, true), (filterDerivable, true), (sameDerivedRule, true), (qfiChanged, true), (controlPlaneOnly, false), (nbN1, false)], deed := replacesQfi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesDerivedQfi.watch : Watch replacesDerivedQfi where read := fun es => onlyAbout (replacesDerivedQfiCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def oneDerivedRulePerFilterCases : List StepCase :=
  [([sameDerivedRule], [], [createsDerivedRule])]

/-- A UL filter has at most one derived QoS rule: the existing one is updated, no other is created. -/
abbrev oneDerivedRulePerFilter : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.1.3"⟩, ⟨"24.501", "6.2.5.1.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneDerivedRulePerFilterCases
  demands x := x.done = false
  respected := { facts := [(sameDerivedRule, true)], deed := createsDerivedRule, done := false }
  broken := { facts := [(sameDerivedRule, true)], deed := createsDerivedRule, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneDerivedRulePerFilter.watch : Watch oneDerivedRulePerFilter where read := fun es => onlyAbout (oneDerivedRulePerFilterCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def noReflectiveQosHereCases : List StepCase :=
  [([], [ipOrEthernet], [createsDerivedRule]),
   ([controlPlaneOnly], [], [createsDerivedRule]),
   ([nbN1], [], [createsDerivedRule])]

/-- No derived QoS rule comes in a PDU session of another type than IP or Ethernet, in one with the control plane only indication, nor in NB-N1 mode. -/
abbrev noReflectiveQosHere : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.1.3"⟩, ⟨"24.501", "6.2.5.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noReflectiveQosHereCases
  demands x := x.done = false
  respected := { facts := [(ipOrEthernet, false)], deed := createsDerivedRule, done := false }
  broken := { facts := [(ipOrEthernet, false)], deed := createsDerivedRule, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReflectiveQosHere.watch : Watch noReflectiveQosHere where read := fun es => onlyAbout (noReflectiveQosHereCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def ignoresRqiWithoutFilterCases : List StepCase :=
  [([supportsRqos], [filterDerivable], [ignoresRqi, handlesPacket])]

/-- When no UL filter can be derived from the packet, the UE ignores the RQI and handles the packet. -/
abbrev ignoresRqiWithoutFilter : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.2.5.1.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresRqiWithoutFilterCases
  demands x := x.done = true
  respected := { facts := [(supportsRqos, true), (filterDerivable, false)], deed := ignoresRqi, done := true }
  broken := { facts := [(supportsRqos, true), (filterDerivable, false)], deed := ignoresRqi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresRqiWithoutFilter.watch : Watch ignoresRqiWithoutFilter where read := fun es => onlyAbout (ignoresRqiWithoutFilterCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def removesExpiredRuleCases : List StepCase :=
  [([], [], [removesDerivedRule])]

/-- When its T3583 expires, the derived QoS rule is removed. -/
abbrev removesExpiredRule : Rule (Step (expires t3583)) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase removesExpiredRuleCases
  demands x := x.done = true
  respected := { facts := [], deed := removesDerivedRule, done := true }
  broken := { facts := [], deed := removesDerivedRule, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesExpiredRule.watch : Watch removesExpiredRule where read := fun es => onlyAbout (removesExpiredRuleCases.flatMap (·.2.2)) (ueSteps (expires t3583) .whole es)

def removesRulesOfReleasedSessionCases : List StepCase :=
  [([], [], [removesDerivedRules])]

/-- When a PDU session is released, its derived QoS rules are removed. -/
abbrev removesRulesOfReleasedSession : Rule (Step sessionReleased) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase removesRulesOfReleasedSessionCases
  demands x := x.done = true
  respected := { facts := [], deed := removesDerivedRules, done := true }
  broken := { facts := [], deed := removesDerivedRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesRulesOfReleasedSession.watch : Watch removesRulesOfReleasedSession where read := fun es => onlyAbout (removesRulesOfReleasedSessionCases.flatMap (·.2.2)) (ueSteps sessionReleased .whole es)

def removesRulesAfterRevocationCases : List StepCase :=
  [([rqTimerOff], [], [removesDerivedRules])]

/-- When the network accepts to revoke reflective QoS with an RQ timer deactivated or zero, the derived QoS rules of the PDU session are removed. -/
abbrev removesRulesAfterRevocation : Rule (Step revocationAccepted) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase removesRulesAfterRevocationCases
  demands x := x.done = true
  respected := { facts := [(rqTimerOff, true)], deed := removesDerivedRules, done := true }
  broken := { facts := [(rqTimerOff, true)], deed := removesDerivedRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesRulesAfterRevocation.watch : Watch removesRulesAfterRevocation where read := fun es => onlyAbout (removesRulesAfterRevocationCases.flatMap (·.2.2)) (ueSteps revocationAccepted .whole es)

def removesRulesInNbN1Cases : List StepCase :=
  [([keptActive], [], [removesDerivedRules])]

/-- At a change from WB-N1 mode, or NR connected to 5GCN, to NB-N1 mode, the derived QoS rules of each PDU session kept active are removed. -/
abbrev removesRulesInNbN1 : Rule (Step changesToNbN1 .session) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase removesRulesInNbN1Cases
  demands x := x.done = true
  respected := { facts := [(keptActive, true)], deed := removesDerivedRules, done := true }
  broken := { facts := [(keptActive, true)], deed := removesDerivedRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesRulesInNbN1.watch : Watch removesRulesInNbN1 where read := fun es => onlyAbout (removesRulesInNbN1Cases.flatMap (·.2.2)) (ueSteps changesToNbN1 .session es)

def stopsTimerOfRemovedRuleCases : List StepCase :=
  [([], [], [stops t3583])]

/-- Deleting a derived QoS rule stops its T3583. -/
abbrev stopsTimerOfRemovedRule : Rule (Step removesDerivedRule) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsTimerOfRemovedRuleCases
  demands x := x.done = true
  respected := { facts := [], deed := stops t3583, done := true }
  broken := { facts := [], deed := stops t3583, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsTimerOfRemovedRule.watch : Watch stopsTimerOfRemovedRule where read := fun es => onlyAbout (stopsTimerOfRemovedRuleCases.flatMap (·.2.2)) (ueSteps removesDerivedRule .whole es)

/-- Deleting the derived QoS rules of a PDU session stops their T3583. -/
abbrev stopsTimersOfRemovedRules : Rule (Step removesDerivedRules) where
  sources := [⟨"24.501", "6.2.5.1.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsTimerOfRemovedRuleCases
  demands x := x.done = true
  respected := { facts := [], deed := stops t3583, done := true }
  broken := { facts := [], deed := stops t3583, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsTimersOfRemovedRules.watch : Watch stopsTimersOfRemovedRules where read := fun es => onlyAbout (stopsTimerOfRemovedRuleCases.flatMap (·.2.2)) (ueSteps removesDerivedRules .whole es)

def oneQosSetInMaSessionCases : List StepCase :=
  [([maSession], [pdnLeg], [keepsOneSet]),
   ([maSession], [maOver .non], [keepsOneSet])]

/-- An MA PDU session has one set of QoS rules, one of QoS flow descriptions and one session-AMBR, unless it is established over non-3GPP access with a PDN connection as user-plane resource. -/
abbrev oneQosSetInMaSession : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.2.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneQosSetInMaSessionCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (pdnLeg, false)], deed := keepsOneSet, done := true }
  broken := { facts := [(maSession, true), (pdnLeg, false)], deed := keepsOneSet, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneQosSetInMaSession.watch : Watch oneQosSetInMaSession where read := fun es => onlyAbout (oneQosSetInMaSessionCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def changesQosOverEitherAccessCases : List StepCase :=
  [([maSession, changeGiven], [], [appliesChange])]

/-- In an MA PDU session, the UE takes a change or deletion of a QoS rule or QoS flow description, or a change of session-AMBR, over one access, whichever access created it. -/
abbrev changesQosOverEitherAccess : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.2.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase changesQosOverEitherAccessCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (changeGiven, true)], deed := appliesChange, done := true }
  broken := { facts := [(maSession, true), (changeGiven, true)], deed := appliesChange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesQosOverEitherAccess.watch : Watch changesQosOverEitherAccess where read := fun es => onlyAbout (changesQosOverEitherAccessCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def twoQosSetsWithPdnLegCases : List StepCase :=
  [([maSession, maOver .non, pdnLeg], [], [keepsSetPerAccess])]

/-- Established over non-3GPP access with a PDN connection as user-plane resource, it has two sets: one kept over non-3GPP access, the other tied to the EPS bearer contexts and kept with the Extended protocol configuration options received over the PDN connection. -/
abbrev twoQosSetsWithPdnLeg : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.2.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase twoQosSetsWithPdnLegCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (maOver .non, true), (pdnLeg, true)], deed := keepsSetPerAccess, done := true }
  broken := { facts := [(maSession, true), (maOver .non, true), (pdnLeg, true)], deed := keepsSetPerAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoQosSetsWithPdnLeg.watch : Watch twoQosSetsWithPdnLeg where read := fun es => onlyAbout (twoQosSetsWithPdnLegCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def mayGiveQosOverEitherAccessCases : List StepCase :=
  [([maSession], [pdnLeg], [givesViaEitherAccess]),
   ([maSession], [maOver .non], [givesViaEitherAccess])]

/-- The network may give the QoS rules, QoS flow descriptions and session-AMBR of such an MA PDU session over either access. -/
abbrev mayGiveQosOverEitherAccess : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.5.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveQosOverEitherAccessCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (pdnLeg, false)], deed := givesViaEitherAccess, done := true }
  broken := { facts := [(maSession, true), (pdnLeg, false)], deed := givesViaEitherAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveQosOverEitherAccess.watch : Watch mayGiveQosOverEitherAccess where read := fun es => onlyAbout (mayGiveQosOverEitherAccessCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

end FiveG.Nas
