import FiveG.Nas.Session.Vocabulary

/-! The rules of the UE-requested PDU session modification refused: the PDU SESSION MODIFICATION REJECT and what the UE does with it when the cause is not one of congestion (24.501 6.4.2.4.1, 6.4.2.4.3). -/
namespace FiveG.Nas

def rejectsUnacceptedModificationCases : List StepCase :=
  [([smMessageIs modificationRequestName, refusesModification], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [smDeed "PDU SESSION MODIFICATION REJECT created", sendsSmMessage modificationRejectName])]

/-- An SMF that does not accept the modification builds a PDU SESSION MODIFICATION REJECT and sends it. -/
abbrev rejectsUnacceptedModification : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsUnacceptedModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (refusesModification, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "PDU SESSION MODIFICATION REJECT created", done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (refusesModification, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "PDU SESSION MODIFICATION REJECT created", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsUnacceptedModification.watch : Watch rejectsUnacceptedModification where read := fun es => onlyAbout (rejectsUnacceptedModificationCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def givesRejectCauseCases : List StepCase :=
  [([], [], [modRejectHas smCauseIe "the reason of the rejection"])]

/-- Its 5GSM cause says why. -/
abbrev givesRejectCause : Rule (Step buildsModificationReject) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesRejectCauseCases
  demands x := x.done = true
  respected := { facts := [], deed := modRejectHas smCauseIe "the reason of the rejection", done := true }
  broken := { facts := [], deed := modRejectHas smCauseIe "the reason of the rejection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRejectCause.watch : Watch givesRejectCause where read := fun es => onlyAbout (givesRejectCauseCases.flatMap (·.2.2)) (networkSteps buildsModificationReject .whole es)

def specificRejectCausesCases : List StepCase :=
  [([ladnOutsideRequest], [dataOffChangeSeen], [modRejectHas smCauseIe "#46"]),
   ([networkFiltersTouched], [], [modRejectHas smCauseIe "#44"]),
   ([maUpgradeRefused], [], [modRejectHas smCauseIe "#33"]),
   ([deviceIdsMissing], [], [modRejectHas smCauseIe "#87"])]

/-- The cause is #46 for a PDU session for LADN outside its area, save for a changed 3GPP PS data off UE status that the next rule sets apart; #44 for packet filters that the network made unasked; #33 for an MA PDU request that policy and subscription refuse; #87 for non-3GPP device identifiers not available for the UE. -/
abbrev specificRejectCauses : Rule (Step buildsModificationReject) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase specificRejectCausesCases
  demands x := x.done = true
  respected := { facts := [(ladnOutsideRequest, true), (dataOffChangeSeen, false)], deed := modRejectHas smCauseIe "#46", done := true }
  broken := { facts := [(ladnOutsideRequest, true), (dataOffChangeSeen, false)], deed := modRejectHas smCauseIe "#46", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def specificRejectCauses.watch : Watch specificRejectCauses where read := fun es => onlyAbout (specificRejectCausesCases.flatMap (·.2.2)) (networkSteps buildsModificationReject .whole es)

def noCongestionCauseForDataOffCases : List StepCase :=
  [([dataOffChangeSeen], [], [modRejectHas smCauseIe "#26", modRejectHas smCauseIe "#67", modRejectHas smCauseIe "#69", modRejectHas smCauseIe "#46"])]

/-- When the request gives a 3GPP PS data off UE status that the SMF finds changed, the cause is none of #26, #67, #69 and #46. -/
abbrev noCongestionCauseForDataOff : Rule (Step buildsModificationReject) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noCongestionCauseForDataOffCases
  demands x := x.done = false
  respected := { facts := [(dataOffChangeSeen, true)], deed := modRejectHas smCauseIe "#26", done := false }
  broken := { facts := [(dataOffChangeSeen, true)], deed := modRejectHas smCauseIe "#26", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCongestionCauseForDataOff.watch : Watch noCongestionCauseForDataOff where read := fun es => onlyAbout (noCongestionCauseForDataOffCases.flatMap (·.2.2)) (networkSteps buildsModificationReject .whole es)

def mayGiveRejectBackOffCases : List StepCase :=
  [([rejectCauseIs 26], [priorityOrEmergency], [modRejectHas backOffValue ""]),
   ([rejectCauseIs 67], [priorityOrEmergency], [modRejectHas backOffValue ""]),
   ([rejectCauseIs 69], [priorityOrEmergency], [modRejectHas backOffValue ""]),
   ([], [rejectCauseIs 26, rejectCauseIs 67, rejectCauseIs 69], [modRejectHas backOffValue ""])]

/-- The network may give a back-off timer value; with #26, #67 or #69 only to a UE neither of high priority access nor in an emergency PDU session. -/
abbrev mayGiveRejectBackOff : Rule (Step buildsModificationReject) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveRejectBackOffCases
  demands x := x.done = true
  respected := { facts := [(rejectCauseIs 26, true), (priorityOrEmergency, false)], deed := modRejectHas backOffValue "", done := true }
  broken := { facts := [(rejectCauseIs 26, true), (priorityOrEmergency, false)], deed := modRejectHas backOffValue "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRejectBackOff.watch : Watch mayGiveRejectBackOff where read := fun es => onlyAbout (mayGiveRejectBackOffCases.flatMap (·.2.2)) (networkSteps buildsModificationReject .whole es)

def noRejectBackOffForPriorityCases : List StepCase :=
  [([rejectCauseIs 26, priorityOrEmergency], [], [modRejectHas backOffValue ""]),
   ([rejectCauseIs 67, priorityOrEmergency], [], [modRejectHas backOffValue ""]),
   ([rejectCauseIs 69, priorityOrEmergency], [], [modRejectHas backOffValue ""])]

/-- With #26, #67 or #69, none for a UE of high priority access or a PDU session established as an emergency one. -/
abbrev noRejectBackOffForPriority : Rule (Step buildsModificationReject) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRejectBackOffForPriorityCases
  demands x := x.done = false
  respected := { facts := [(rejectCauseIs 26, true), (priorityOrEmergency, true)], deed := modRejectHas backOffValue "", done := false }
  broken := { facts := [(rejectCauseIs 26, true), (priorityOrEmergency, true)], deed := modRejectHas backOffValue "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRejectBackOffForPriority.watch : Watch noRejectBackOffForPriority where read := fun es => onlyAbout (noRejectBackOffForPriorityCases.flatMap (·.2.2)) (networkSteps buildsModificationReject .whole es)

def endsAtModificationRejectCases : List StepCase :=
  [([smMessageIs modificationRejectName], [smMessageIs releaseRejectName], [stops t3581, releasesPtiValue, setsTransactionState transactionInactive])]

/-- At a PDU SESSION MODIFICATION REJECT the UE stops T3581, releases its PTI and enters PROCEDURE TRANSACTION INACTIVE. -/
abbrev endsAtModificationReject : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsAtModificationRejectCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAtModificationReject.watch : Watch endsAtModificationReject where read := fun es => onlyAbout (endsAtModificationRejectCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def mbsOutcomeAtRejectCases : List StepCase :=
  [([smMessageIs modificationRejectName, askedMbsJoin], [smMessageIs releaseRejectName], [smDeed "requested join of multicast MBS sessions considered rejected"]),
   ([smMessageIs modificationRejectName, askedMbsLeave], [smMessageIs releaseRejectName], [smDeed "multicast MBS sessions of the TMGIs of the request left locally"])]

/-- A join asked in the request counts as rejected; the multicast MBS sessions it asked to leave are left locally. -/
abbrev mbsOutcomeAtReject : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mbsOutcomeAtRejectCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (askedMbsJoin, true), (smMessageIs releaseRejectName, false)], deed := smDeed "requested join of multicast MBS sessions considered rejected", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (askedMbsJoin, true), (smMessageIs releaseRejectName, false)], deed := smDeed "requested join of multicast MBS sessions considered rejected", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsOutcomeAtReject.watch : Watch mbsOutcomeAtReject where read := fun es => onlyAbout (mbsOutcomeAtRejectCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def takesRejectBackOffCases : List StepCase :=
  [([smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the modification and the network, DNN and (mapped) S-NSSAI of the PDU session or their absence"]),
   ([smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "deactivated"], [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [deactivates rejectionBackOff])]

/-- With a cause other than #26, #37, #44, #45, #46, #59, #67, #69, #83 and #84 and a back-off timer value neither zero nor deactivated, the UE starts the back-off timer of the modification for the network, DNN and (mapped) S-NSSAI of the PDU session or their absence; deactivated, it holds it deactivated. -/
abbrev takesRejectBackOff : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesRejectBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := startsAsReceived rejectionBackOff, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := startsAsReceived rejectionBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesRejectBackOff.watch : Watch takesRejectBackOff where read := fun es => onlyAbout (takesRejectBackOffCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def heldBackByModificationBackOffCases : List StepCase :=
  [([blockedBy rejectionBackOff], [highPriority, dataOffChange], [initiates ueModificationProc])]

/-- While this timer runs or is deactivated for the combination, the UE sends no other modification request for it, but to report a change of the 3GPP PS data off UE status; a UE of high priority access has the exceptions of 6.2.12. -/
abbrev heldBackByModificationBackOff : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase heldBackByModificationBackOffCases
  demands x := x.done = false
  respected := { facts := [(blockedBy rejectionBackOff, true), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(blockedBy rejectionBackOff, true), (highPriority, false), (dataOffChange, false)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldBackByModificationBackOff.watch : Watch heldBackByModificationBackOff where read := fun es => onlyAbout (heldBackByModificationBackOffCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayModifyAfterZeroBackOffCases : List StepCase :=
  [([smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "zero"], [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [initiates ueModificationProc])]

/-- A zero value leaves it free to ask again for the same combination. -/
abbrev mayModifyAfterZeroBackOff : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayModifyAfterZeroBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, true), (backOffValueIs "zero", true), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, true), (backOffValueIs "zero", true), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayModifyAfterZeroBackOff.watch : Watch mayModifyAfterZeroBackOff where read := fun es => onlyAbout (mayModifyAfterZeroBackOffCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def ignoresReattemptWithoutBackOffCases : List StepCase :=
  [([smMessageIs modificationRejectName], [backOffInMessage, smCauseIs 26, smCauseIs 67, smCauseIs 69, smMessageIs releaseRejectName], [ignores "Re-attempt indicator IE"])]

/-- Without back-off timer value the Re-attempt indicator IE is ignored. -/
abbrev ignoresReattemptWithoutBackOff : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresReattemptWithoutBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false), (smMessageIs releaseRejectName, false)], deed := ignores "Re-attempt indicator IE", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (backOffInMessage, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false), (smMessageIs releaseRejectName, false)], deed := ignores "Re-attempt indicator IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReattemptWithoutBackOff.watch : Watch ignoresReattemptWithoutBackOff where read := fun es => onlyAbout (ignoresReattemptWithoutBackOffCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def retryTimerFor32And33Cases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 32, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode, smMessageIs releaseRejectName], [startsBackOffWith "the configured SM Retry Timer value"]),
   ([smMessageIs modificationRejectName, smCauseIs 32], [backOffInMessage, snpnMode, inHomePlmn, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"]),
   ([smMessageIs modificationRejectName, smCauseIs 32], [backOffInMessage, snpnMode, smRetryConfigured, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"]),
   ([smMessageIs modificationRejectName, smCauseIs 32, snpnMode, snpnRetryAvailable], [backOffInMessage, smMessageIs releaseRejectName], [startsBackOffWith "the configured SM Retry Timer value"]),
   ([smMessageIs modificationRejectName, smCauseIs 32, snpnMode], [backOffInMessage, snpnRetryAvailable, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"]),
   ([smMessageIs modificationRejectName, smCauseIs 33, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode, smMessageIs releaseRejectName], [startsBackOffWith "the configured SM Retry Timer value"]),
   ([smMessageIs modificationRejectName, smCauseIs 33], [backOffInMessage, snpnMode, inHomePlmn, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"]),
   ([smMessageIs modificationRejectName, smCauseIs 33], [backOffInMessage, snpnMode, smRetryConfigured, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"]),
   ([smMessageIs modificationRejectName, smCauseIs 33, snpnMode, snpnRetryAvailable], [backOffInMessage, smMessageIs releaseRejectName], [startsBackOffWith "the configured SM Retry Timer value"]),
   ([smMessageIs modificationRejectName, smCauseIs 33, snpnMode], [backOffInMessage, snpnRetryAvailable, smMessageIs releaseRejectName], [startsBackOffWith "12 minutes"])]

/-- With #32 or #33 and no back-off timer value, the UE does as above with the SM Retry Timer value configured for the HPLMN or EHPLMN where it is, or for the current SNPN, or else with 12 minutes. -/
abbrev retryTimerFor32And33 : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retryTimerFor32And33Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 32, true), (inHomePlmn, true), (smRetryConfigured, true), (backOffInMessage, false), (snpnMode, false), (smMessageIs releaseRejectName, false)], deed := startsBackOffWith "the configured SM Retry Timer value", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 32, true), (inHomePlmn, true), (smRetryConfigured, true), (backOffInMessage, false), (snpnMode, false), (smMessageIs releaseRejectName, false)], deed := startsBackOffWith "the configured SM Retry Timer value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retryTimerFor32And33.watch : Watch retryTimerFor32And33 where read := fun es => onlyAbout (retryTimerFor32And33Cases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def keepsModificationBackOffCases : List StepCase :=
  [([holdsTimer rejectionBackOff], [], [stops rejectionBackOff])]

/-- A change of PLMN or SNPN, an inter-system change or a registration over the other access neither stops the back-off timer of the establishment or of the modification of a PDU session nor ends its deactivation. -/
abbrev keepsModificationBackOff : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩, ⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsModificationBackOffCases
  demands x := x.done = false
  respected := { facts := [(holdsTimer rejectionBackOff, true)], deed := stops rejectionBackOff, done := false }
  broken := { facts := [(holdsTimer rejectionBackOff, true)], deed := stops rejectionBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsModificationBackOff.watch : Watch keepsModificationBackOff where read := fun es => onlyAbout (keepsModificationBackOffCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def mayModifyInNewNetworkCases : List StepCase :=
  [([backOffOfLeftNetwork], [backOffForNewNetwork], [initiates ueModificationProc])]

/-- After a change of PLMN or SNPN, it may ask a modification for the combination of the new network, if no back-off timer runs or is deactivated for it there. -/
abbrev mayModifyInNewNetwork : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayModifyInNewNetworkCases
  demands x := x.done = true
  respected := { facts := [(backOffOfLeftNetwork, true), (backOffForNewNetwork, false)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(backOffOfLeftNetwork, true), (backOffForNewNetwork, false)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayModifyInNewNetwork.watch : Watch mayModifyInNewNetwork where read := fun es => onlyAbout (mayModifyInNewNetworkCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def mayNotRetryInEquivalentCases : List StepCase :=
  [([rejected32or33Bare, toEquivalentNetwork], [snpnMode], [smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination"]),
   ([rejected32or33Bare, toEquivalentNetwork, snpnMode, supportsEquivalentSnpns], [], [smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination"])]

/-- Rejected with #32 or #33 without Re-attempt indicator IE, the UE may choose not to ask again by itself for the same combination in an equivalent PLMN, or in an equivalent SNPN if it supports them. -/
abbrev mayNotRetryInEquivalent : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayNotRetryInEquivalentCases
  demands x := x.done = true
  respected := { facts := [(rejected32or33Bare, true), (toEquivalentNetwork, true), (snpnMode, false)], deed := smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination", done := true }
  broken := { facts := [(rejected32or33Bare, true), (toEquivalentNetwork, true), (snpnMode, false)], deed := smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNotRetryInEquivalent.watch : Watch mayNotRetryInEquivalent where read := fun es => onlyAbout (mayNotRetryInEquivalentCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def appliesRetryAtRatChangeCases : List StepCase :=
  [([smMessageIs modificationRejectName, inHomePlmn, backOffForTheDnn, retryAtRatConfigured], [reattemptS1Given, smMessageIs releaseRejectName], [smDeed "SM_RetryAtRATChange value used to decide on EPS bearer resource allocation or modification for the PLMN and DNN in S1 mode"])]

/-- Without a Re-attempt indicator about S1 mode that holds, a UE in its HPLMN or an EHPLMN with the back-off timer running for the PLMN and DNN decides with its configured SM_RetryAtRATChange value whether it may try the EPS bearer resource procedures for them in S1 mode. -/
abbrev appliesRetryAtRatChange : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesRetryAtRatChangeCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (inHomePlmn, true), (backOffForTheDnn, true), (retryAtRatConfigured, true), (reattemptS1Given, false), (smMessageIs releaseRejectName, false)], deed := smDeed "SM_RetryAtRATChange value used to decide on EPS bearer resource allocation or modification for the PLMN and DNN in S1 mode", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (inHomePlmn, true), (backOffForTheDnn, true), (retryAtRatConfigured, true), (reattemptS1Given, false), (smMessageIs releaseRejectName, false)], deed := smDeed "SM_RetryAtRATChange value used to decide on EPS bearer resource allocation or modification for the PLMN and DNN in S1 mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesRetryAtRatChange.watch : Watch appliesRetryAtRatChange where read := fun es => onlyAbout (appliesRetryAtRatChangeCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def equivalentBackOffCases : List StepCase :=
  [([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "neither zero nor deactivated", reattemptAllowed], [snpnMode, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [startsAsReceived "back-off timer of the modification for each equivalent PLMN, in N1 mode only"]),
   ([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [snpnMode, reattemptAllowed, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [startsAsReceived "back-off timer of the modification for each equivalent PLMN, in S1 and N1 mode"]),
   ([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, supportsEquivalentSnpns], [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [startsAsReceived "back-off timer of the modification for each equivalent SNPN, in N1 mode"]),
   ([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "deactivated", reattemptAllowed], [snpnMode, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [deactivates "back-off timer of the modification for each equivalent PLMN, in N1 mode only"]),
   ([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "deactivated"], [snpnMode, reattemptAllowed, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [deactivates "back-off timer of the modification for each equivalent PLMN, in S1 and N1 mode"]),
   ([smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "deactivated", snpnMode, supportsEquivalentSnpns], [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName], [deactivates "back-off timer of the modification for each equivalent SNPN, in N1 mode"])]

/-- Told that re-attempt in an equivalent PLMN is not allowed, the UE starts or deactivates, as the value says, the back-off timer of the modification for each equivalent PLMN and the combination, for N1 mode only if re-attempt in S1 mode is allowed, else for both; in an SNPN, for each equivalent SNPN if it supports them, in N1 mode. -/
abbrev equivalentBackOff : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase equivalentBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (equivalentReattemptRefused, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (reattemptAllowed, true), (snpnMode, false), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := startsAsReceived "back-off timer of the modification for each equivalent PLMN, in N1 mode only", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (equivalentReattemptRefused, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (reattemptAllowed, true), (snpnMode, false), (smCauseIs 26, false), (smCauseIs 37, false), (smCauseIs 44, false), (smCauseIs 45, false), (smCauseIs 46, false), (smCauseIs 59, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 83, false), (smCauseIs 84, false), (smMessageIs releaseRejectName, false)], deed := startsAsReceived "back-off timer of the modification for each equivalent PLMN, in N1 mode only", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentBackOff.watch : Watch equivalentBackOff where read := fun es => onlyAbout (equivalentBackOffCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def noModificationAfterS1RefusalCases : List StepCase :=
  [([blockedBy s1BackOff, s1BackOffForbidsN1], [dataOffChange], [initiates ueModificationProc])]

/-- A back-off timer of S1 mode for the PLMN and DNN that came with re-attempt in N1 mode not allowed keeps the UE, in this PLMN after the change to N1 mode, from asking a modification for this DNN with any S-NSSAI or none, but to report a change of the 3GPP PS data off UE status. -/
abbrev noModificationAfterS1Refusal : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noModificationAfterS1RefusalCases
  demands x := x.done = false
  respected := { facts := [(blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (dataOffChange, false)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(blockedBy s1BackOff, true), (s1BackOffForbidsN1, true), (dataOffChange, false)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noModificationAfterS1Refusal.watch : Watch noModificationAfterS1Refusal where read := fun es => onlyAbout (noModificationAfterS1RefusalCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def s1BackOffNoBarrierCases : List StepCase :=
  [([holdsTimer s1BackOff, s1BackOffAllowsN1], [], [initiates ueModificationProc])]

/-- One that came with re-attempt in N1 mode allowed does not keep it from asking a modification for this DNN after the change to N1 mode. -/
abbrev s1BackOffNoBarrier : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase s1BackOffNoBarrierCases
  demands x := x.done = true
  respected := { facts := [(holdsTimer s1BackOff, true), (s1BackOffAllowsN1, true)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(holdsTimer s1BackOff, true), (s1BackOffAllowsN1, true)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1BackOffNoBarrier.watch : Watch s1BackOffNoBarrier where read := fun es => onlyAbout (s1BackOffNoBarrierCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def ignoresBackOffForSomeCausesCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 46], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 87], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 37], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 44], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 45], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 59], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 83], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 84], [smMessageIs releaseRejectName], [ignores backOffValue, ignores "Re-attempt indicator IE"])]

/-- With #46, #87, #37, #44, #45, #59, #83 or #84 the back-off timer value and the Re-attempt indicator IE are ignored. -/
abbrev ignoresBackOffForSomeCauses : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresBackOffForSomeCausesCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (smMessageIs releaseRejectName, false)], deed := ignores backOffValue, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (smMessageIs releaseRejectName, false)], deed := ignores backOffValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresBackOffForSomeCauses.watch : Watch ignoresBackOffForSomeCauses where read := fun es => onlyAbout (ignoresBackOffForSomeCausesCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def noBackOffWhenIgnoredCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 46, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 87, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 37, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 44, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 45, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 59, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 83, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff]),
   ([smMessageIs modificationRejectName, smCauseIs 84, backOffInMessage], [smMessageIs releaseRejectName], [startsAsReceived rejectionBackOff, deactivates rejectionBackOff])]

/-- So such a value neither starts nor deactivates the back-off timer. -/
abbrev noBackOffWhenIgnored : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noBackOffWhenIgnoredCases
  demands x := x.done = false
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (backOffInMessage, true), (smMessageIs releaseRejectName, false)], deed := startsAsReceived rejectionBackOff, done := false }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 46, true), (backOffInMessage, true), (smMessageIs releaseRejectName, false)], deed := startsAsReceived rejectionBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffWhenIgnored.watch : Watch noBackOffWhenIgnored where read := fun es => onlyAbout (noBackOffWhenIgnoredCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def noLadnSessionInUplinkStatusCases : List StepCase :=
  [([ladnRejectStands, outsideLadn], [], [smDeed "PDU session indicated in the Uplink data status IE"])]

/-- After #46, outside the LADN service area, the PDU session of the LADN DNN is not indicated in the Uplink data status IE of a SERVICE REQUEST until new LADN information comes. -/
abbrev noLadnSessionInUplinkStatus : Rule (Step fillsUplinkStatus) where
  sources := [⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noLadnSessionInUplinkStatusCases
  demands x := x.done = false
  respected := { facts := [(ladnRejectStands, true), (outsideLadn, true)], deed := smDeed "PDU session indicated in the Uplink data status IE", done := false }
  broken := { facts := [(ladnRejectStands, true), (outsideLadn, true)], deed := smDeed "PDU session indicated in the Uplink data status IE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLadnSessionInUplinkStatus.watch : Watch noLadnSessionInUplinkStatus where read := fun es => onlyAbout (noLadnSessionInUplinkStatusCases.flatMap (·.2.2)) (ueSteps fillsUplinkStatus .whole es)

def passesErrorCauseUpCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 87], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 37], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 44], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 45], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 59], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 83], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"]),
   ([smMessageIs modificationRejectName, smCauseIs 84], [smMessageIs releaseRejectName], [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"])]

/-- With #87, #37, #44, #45, #59, #83 or #84 the UE should pass the cause to the upper layers. -/
abbrev passesErrorCauseUp : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.1"⟩, ⟨"24.501", "6.4.2.4.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase passesErrorCauseUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 87, true), (smMessageIs releaseRejectName, false)], deed := tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 87, true), (smMessageIs releaseRejectName, false)], deed := tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesErrorCauseUp.watch : Watch passesErrorCauseUp where read := fun es => onlyAbout (passesErrorCauseUpCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

end FiveG.Nas
