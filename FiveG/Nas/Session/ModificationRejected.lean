import FiveG.Nas.Session.Vocabulary

/-! The PDU SESSION MODIFICATION COMMAND rejected by the UE, and the abnormal cases of the network-requested modification (24.501 6.3.2.4 to 6.3.2.6). -/
namespace FiveG.Nas

def rejectsModificationCases : List StepCase :=
  [([smMessageIs modificationCommandName, rejectsCommand], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf commandRejectName smCauseIe) "the reason of the rejection", transportsSm commandRejectName])]

/-- Rejecting the command, the UE transports a PDU SESSION MODIFICATION COMMAND REJECT, whose 5GSM cause says why, with the PDU session ID by the NAS transport of 5.4.5. The causes are usually #26, #44, #45, #83 or #84. -/
abbrev rejectsModification : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rejectsModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (rejectsCommand, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf commandRejectName smCauseIe) "the reason of the rejection", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (rejectsCommand, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf commandRejectName smCauseIe) "the reason of the rejection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsModification.watch : Watch rejectsModification where read := fun es => onlyAbout (rejectsModificationCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def insufficientResourcesCauseCases : List StepCase :=
  [([smMessageIs modificationCommandName, rejectsCommand, sscMode 3, smCauseIs 39, noResourcesToReestablish], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf commandRejectName smCauseIe) "#26"]),
   ([smMessageIs modificationCommandName, rejectsCommand, refusesForRuleRoom], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf commandRejectName smCauseIe) "#26"]),
   ([smMessageIs modificationCommandName, rejectsCommand, refusesForDescriptionRoom], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf commandRejectName smCauseIe) "#26"])]

/-- The cause is #26 when the UE cannot afford the establishment again that a reactivation of an SSC mode 3 PDU session with #39 asks, and when it refuses new or modified QoS rules or QoS flow descriptions for want of room. -/
abbrev insufficientResourcesCause : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase insufficientResourcesCauseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (rejectsCommand, true), (sscMode 3, true), (smCauseIs 39, true), (noResourcesToReestablish, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf commandRejectName smCauseIe) "#26", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (rejectsCommand, true), (sscMode 3, true), (smCauseIs 39, true), (noResourcesToReestablish, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf commandRejectName smCauseIe) "#26", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def insufficientResourcesCause.watch : Watch insufficientResourcesCause where read := fun es => onlyAbout (insufficientResourcesCauseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def answersSemanticQosErrorsCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects commandSemanticQos 4], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksReleaseWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 5, oldRuleNotDefault], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletesOldRule, asksQosDeletion "QoS rule" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 5], [oldRuleNotDefault, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksReleaseWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 6], [ruleIsDefault, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "QoS rule" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 6, ruleIsDefault], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksReleaseWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 7], [existingRuleDefault, newRuleDefault, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletesOldRule]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 7, existingRuleDefault], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 7, newRuleDefault], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 9], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "QoS rule" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 10], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "QoS rule" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 11], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, ruleDeleted]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 12], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletesOldDescription]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 14], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, descriptionDeleted]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 15], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "QoS flow description" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 16], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "QoS flow description" 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 3], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 8], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 13], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 17], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83]),
   ([smMessageIs modificationCommandName, detects commandSemanticQos 18], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 83])]

/-- Semantic errors in the QoS operations of the command, with #83: deleting the default QoS rule, one precedence shared with an old default rule, or the default rule left without packet filter, make the UE ask to release the PDU session; one precedence shared with an old rule that is not default, or a non-default rule left without packet filter, the rule of a non-default DQR in NB-N1 mode or in an Unstructured session, a QoS flow description of a QFI other than that of the default rule in NB-N1 mode or in an Unstructured session, make it ask after the complete to delete the rule or description, the request going on in the first case; creating a rule of an identifier in use goes on when neither is default, and is rejected otherwise; deleting a rule or description that does not exist, or creating a description of a QFI in use, goes on. The other cases reject the command. -/
abbrev answersSemanticQosErrors : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersSemanticQosErrorsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects commandSemanticQos 4, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksReleaseWith 83, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects commandSemanticQos 4, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksReleaseWith 83, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersSemanticQosErrors.watch : Watch answersSemanticQosErrors where read := fun es => onlyAbout (answersSemanticQosErrorsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def answersSyntacticQosErrorsCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects commandSyntacticQos 3], [filterErrorToo, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, filterDeleted]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 6], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksQosDeletion "all the packet filters of the default QoS rule" 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 7, otherValidRule], [filterErrorToo, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 7, otherValidRule, gbrRuleIsDefault], [filterErrorToo, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksReleaseWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 7, otherValidRule], [filterErrorToo, gbrRuleIsDefault, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "QoS rule without QoS flow description", asksQosDeletion "QoS rule" 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 8, defaultOfBadDescription], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksReleaseWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 8, otherValidRule], [defaultOfBadDescription, filterErrorToo, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletes "QoS flow description lacking parameters, with its QoS rules", asksQosDeletion "QoS flow description and its QoS rules" 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 8, otherValidDescription], [defaultOfBadDescription, filterErrorToo, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletes "QoS flow description lacking parameters, with its QoS rules", asksQosDeletion "QoS flow description and its QoS rules" 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 7], [otherValidRule, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 8], [defaultOfBadDescription, otherValidRule, otherValidDescription, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 84]),
   ([smMessageIs modificationCommandName, detects commandSyntacticQos 5], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 84])]

/-- Syntactical errors in the QoS operations of the command, with #84: deleting a packet filter the rule does not have goes on, the filter counting as deleted; packet filters in an Unstructured default rule make the UE ask after the modification to delete them all; a rule of a GBR flow without description, beside another valid rule, goes on, then the UE asks to release the PDU session if this rule is the default one, else deletes it and asks to delete it; a GBR description lacking a mandatory parameter makes it ask to release the PDU session if it is of the default rule, else, beside another valid rule or description, goes on, then the description and its rules are deleted and their deletion asked. The other cases reject the command. Where no error in packet filters is found. -/
abbrev answersSyntacticQosErrors : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersSyntacticQosErrorsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects commandSyntacticQos 3, true), (filterErrorToo, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects commandSyntacticQos 3, true), (filterErrorToo, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersSyntacticQosErrors.watch : Watch answersSyntacticQosErrors where read := fun es => onlyAbout (answersSyntacticQosErrorsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def answersFilterErrorsCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects commandSemanticFilter 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 44]),
   ([smMessageIs modificationCommandName, detects commandSyntacticFilter 1, filterIdsTwiceInMessage], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 45]),
   ([smMessageIs modificationCommandName, detects commandSyntacticFilter 1], [filterIdsTwiceInMessage, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "old packet filter replaced by the new one of the same identifier"]),
   ([smMessageIs modificationCommandName, detects commandSyntacticFilter 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [rejectsCommandWith 45])]

/-- A packet filter that no packet can match rejects the command with #44; two packet filters of one identifier in the command, or another coding error of packet filters, with #45. One identifier shared with an old packet filter goes on, the new filter replacing the old one. -/
abbrev answersFilterErrors : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersFilterErrorsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects commandSemanticFilter 1, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := rejectsCommandWith 44, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects commandSemanticFilter 1, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := rejectsCommandWith 44, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersFilterErrors.watch : Watch answersFilterErrors where read := fun es => onlyAbout (answersFilterErrorsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def discardsOtherIesAtRejectionCases : List StepCase :=
  [([smMessageIs modificationCommandName, semanticRejection, otherOptionalIes], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "other optional IEs of the command discarded", transportsSm commandRejectName])]

/-- Rejecting for a semantic error in QoS operations or packet filters a command that has other optional IEs, the UE discards them and sends the PDU SESSION MODIFICATION COMMAND REJECT as 6.3.2.4 says. -/
abbrev discardsOtherIesAtRejection : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase discardsOtherIesAtRejectionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (semanticRejection, true), (otherOptionalIes, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "other optional IEs of the command discarded", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (semanticRejection, true), (otherOptionalIes, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "other optional IEs of the command discarded", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsOtherIesAtRejection.watch : Watch discardsOtherIesAtRejection where read := fun es => onlyAbout (discardsOtherIesAtRejectionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ownModificationYieldsCases : List StepCase :=
  [([smMessageIs modificationCommandName, noPtiGiven, modifyingOwnIt], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts ueModificationProc, setsSessionState stateActive, continues nwModificationProc])]

/-- A command without procedure transaction identity for the PDU session that the UE is asking to modify ends this UE-requested modification inside the UE: the PDU session goes to PDU SESSION ACTIVE and the network-requested modification goes on. -/
abbrev ownModificationYields : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.6"⟩, ⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ownModificationYieldsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (noPtiGiven, true), (modifyingOwnIt, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts ueModificationProc, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (noPtiGiven, true), (modifyingOwnIt, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownModificationYields.watch : Watch ownModificationYields where read := fun es => onlyAbout (ownModificationYieldsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def endsAtCommandRejectCases : List StepCase :=
  [([smMessageIs commandRejectName, sessionState stateModificationPending], [smMessageIs authCompleteName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [stops t3591, setsSessionState stateActive, aborts nwModificationProc])]

/-- A PDU SESSION MODIFICATION COMMAND REJECT with a 5GSM cause in state PDU SESSION MODIFICATION PENDING makes the SMF stop T3591, enter PDU SESSION ACTIVE and abort the modification. -/
abbrev endsAtCommandReject : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase endsAtCommandRejectCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs commandRejectName, true), (sessionState stateModificationPending, true), (smMessageIs authCompleteName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3591, done := true }
  broken := { facts := [(smMessageIs commandRejectName, true), (sessionState stateModificationPending, true), (smMessageIs authCompleteName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3591, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAtCommandReject.watch : Watch endsAtCommandReject where read := fun es => onlyAbout (endsAtCommandRejectCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def mayKeepOrReleaseAfterT3591Cases : List StepCase :=
  [([], [], [smDeed "previous configuration of the PDU session kept", initiates nwReleaseProc]),
   ([keepsPrevious, withIe authorizedRulesIe], [], [smDeed "authorized QoS rules of the command marked to be synchronised with the UE"]),
   ([keepsPrevious, withIe authorizedDescriptionsIe], [], [smDeed "authorized QoS flow descriptions of the command marked to be synchronised with the UE"])]

/-- After the fifth expiry of T3591 the SMF may keep the previous configuration of the PDU session or start a network-requested release; keeping it, it may mark the authorized QoS rules, or QoS flow descriptions, that the command carried as to be synchronised with the UE. -/
abbrev mayKeepOrReleaseAfterT3591 : Rule (Step t3591Exhausted) where
  sources := [⟨"24.501", "6.3.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayKeepOrReleaseAfterT3591Cases
  demands x := x.done = true
  respected := { facts := [], deed := smDeed "previous configuration of the PDU session kept", done := true }
  broken := { facts := [], deed := smDeed "previous configuration of the PDU session kept", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayKeepOrReleaseAfterT3591.watch : Watch mayKeepOrReleaseAfterT3591 where read := fun es => onlyAbout (mayKeepOrReleaseAfterT3591Cases.flatMap (·.2.2)) (networkSteps t3591Exhausted .whole es)

def ignoresModificationRequestCases : List StepCase :=
  [([smMessageIs modificationRequestName, modifyingIt, withIe "URSP rule enforcement reports"], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores "the request but its URSP rule enforcement reports", continues nwModificationProc]),
   ([smMessageIs modificationRequestName, modifyingIt], [withIe "URSP rule enforcement reports", smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores theMessage, continues nwModificationProc]),
   ([smMessageIs modificationRequestName, releasingItNw], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores theMessage, continues nwReleaseProc])]

/-- A PDU SESSION MODIFICATION REQUEST for the PDU session that the network is modifying, in state PDU SESSION MODIFICATION PENDING, is ignored, except its URSP rule enforcement reports if any, and the modification goes on as if it had not come; one for the PDU session that the network is releasing is ignored, and the release goes on. -/
abbrev ignoresModificationRequest : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩, ⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ignoresModificationRequestCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (modifyingIt, true), (withIe "URSP rule enforcement reports", true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := ignores "the request but its URSP rule enforcement reports", done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (modifyingIt, true), (withIe "URSP rule enforcement reports", true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := ignores "the request but its URSP rule enforcement reports", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresModificationRequest.watch : Watch ignoresModificationRequest where read := fun es => onlyAbout (ignoresModificationRequestCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def abortsUnforwardedCommandCases : List StepCase :=
  [([modifyingIt], [], [aborts nwModificationProc, setsSessionState stateActive])]

/-- A command that the access network did not forward, for a handover or not, ends the procedure: the SMF enters PDU SESSION ACTIVE. -/
abbrev abortsUnforwardedCommand : Rule (Step commandNotForwarded) where
  sources := [⟨"24.501", "6.3.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase abortsUnforwardedCommandCases
  demands x := x.done = true
  respected := { facts := [(modifyingIt, true)], deed := aborts nwModificationProc, done := true }
  broken := { facts := [(modifyingIt, true)], deed := aborts nwModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUnforwardedCommand.watch : Watch abortsUnforwardedCommand where read := fun es => onlyAbout (abortsUnforwardedCommandCases.flatMap (·.2.2)) (networkSteps commandNotForwarded .whole es)

def mayRetryAfterHandoverCases : List StepCase :=
  [([modifyingIt, dueToHandover], [], [smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times"])]

/-- After a handover that kept it from the UE, the SMF may start the modification again, up to a configured number of times, when the handover succeeds or fails or its guard timer of 23.502 expires. -/
abbrev mayRetryAfterHandover : Rule (Step commandNotForwarded) where
  sources := [⟨"24.501", "6.3.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayRetryAfterHandoverCases
  demands x := x.done = true
  respected := { facts := [(modifyingIt, true), (dueToHandover, true)], deed := smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times", done := true }
  broken := { facts := [(modifyingIt, true), (dueToHandover, true)], deed := smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRetryAfterHandover.watch : Watch mayRetryAfterHandover where read := fun es => onlyAbout (mayRetryAfterHandoverCases.flatMap (·.2.2)) (networkSteps commandNotForwarded .whole es)

def noRetryWithoutHandoverCases : List StepCase :=
  [([modifyingIt], [dueToHandover], [smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times"])]

/-- Not for another reason of the access network. -/
abbrev noRetryWithoutHandover : Rule (Step commandNotForwarded) where
  sources := [⟨"24.501", "6.3.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRetryWithoutHandoverCases
  demands x := x.done = false
  respected := { facts := [(modifyingIt, true), (dueToHandover, false)], deed := smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times", done := false }
  broken := { facts := [(modifyingIt, true), (dueToHandover, false)], deed := smDeed "modification started again at the end of the handover or of its guard timer, up to a configured number of times", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRetryWithoutHandover.watch : Watch noRetryWithoutHandover where read := fun es => onlyAbout (noRetryWithoutHandoverCases.flatMap (·.2.2)) (networkSteps commandNotForwarded .whole es)

def userPlaneWinsOverModificationCases : List StepCase :=
  [([modifyingIt], [releasingItNw], [aborts nwModificationProc, performs userPlaneProc]),
   ([releasingItNw], [], [continues nwReleaseProc])]

/-- Asked to re-establish the user-plane resources of a PDU session that it is modifying, the SMF aborts the modification and re-establishes them; of one that it is releasing, it goes on with the release. -/
abbrev userPlaneWinsOverModification : Rule (Step userPlaneReestablishAsked) where
  sources := [⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase userPlaneWinsOverModificationCases
  demands x := x.done = true
  respected := { facts := [(modifyingIt, true), (releasingItNw, false)], deed := aborts nwModificationProc, done := true }
  broken := { facts := [(modifyingIt, true), (releasingItNw, false)], deed := aborts nwModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneWinsOverModification.watch : Watch userPlaneWinsOverModification where read := fun es => onlyAbout (userPlaneWinsOverModificationCases.flatMap (·.2.2)) (networkSteps userPlaneReestablishAsked .whole es)

def noUserPlaneDuringReleaseCases : List StepCase :=
  [([releasingItNw], [], [performs userPlaneProc])]

/-- It does not re-establish the user-plane resources of a PDU session it is releasing. -/
abbrev noUserPlaneDuringRelease : Rule (Step userPlaneReestablishAsked) where
  sources := [⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noUserPlaneDuringReleaseCases
  demands x := x.done = false
  respected := { facts := [(releasingItNw, true)], deed := performs userPlaneProc, done := false }
  broken := { facts := [(releasingItNw, true)], deed := performs userPlaneProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUserPlaneDuringRelease.watch : Watch noUserPlaneDuringRelease where read := fun es => onlyAbout (noUserPlaneDuringReleaseCases.flatMap (·.2.2)) (networkSteps userPlaneReestablishAsked .whole es)

def establishmentWinsOverModificationCases : List StepCase :=
  [([smMessageIs establishmentRequestName, modifyingIt, ieValue "Request type" "existing PDU session"], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [aborts nwModificationProc, continues establishmentProc]),
   ([smMessageIs establishmentRequestName, modifyingIt, ieValue "Request type" "existing emergency PDU session"], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [aborts nwModificationProc, continues establishmentProc])]

/-- A PDU SESSION ESTABLISHMENT REQUEST for an existing PDU session, emergency or not, with the PDU session ID of the one that the network is modifying, aborts the modification; the establishment goes on. -/
abbrev establishmentWinsOverModification : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase establishmentWinsOverModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs establishmentRequestName, true), (modifyingIt, true), (ieValue "Request type" "existing PDU session", true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := aborts nwModificationProc, done := true }
  broken := { facts := [(smMessageIs establishmentRequestName, true), (modifyingIt, true), (ieValue "Request type" "existing PDU session", true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := aborts nwModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentWinsOverModification.watch : Watch establishmentWinsOverModification where read := fun es => onlyAbout (establishmentWinsOverModificationCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
