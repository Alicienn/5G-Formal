import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Story

/-! The subjects of the UE-requested PDU session modification refused: the PDU SESSION MODIFICATION REJECT and what the UE does with it when the cause is not one of congestion (24.501 6.4.2.4.1, 6.4.2.4.3). -/
namespace FiveG.Nas

def umr1Scenario : List Event :=
  story 1000 "Umrar0x0" (know [isNetwork, smMessageIs modificationRequestName, refusesModification] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [smDeed "PDU SESSION MODIFICATION REJECT created", sendsSmMessage modificationRejectName] ++ ends)
  ++   story 2000 "Umrar1x0" (know [isNetwork] ++ on buildsModificationReject [modRejectHas smCauseIe "the reason of the rejection"] ++ ends)
  ++   story 3000 "Umrar2x0" (know [isNetwork, ladnOutsideRequest] ++ lack [dataOffChangeSeen] ++ on buildsModificationReject [modRejectHas smCauseIe "#46"] ++ ends)
  ++   story 3100 "Umrar2x1" (know [isNetwork, networkFiltersTouched] ++ on buildsModificationReject [modRejectHas smCauseIe "#44"] ++ ends)
  ++   story 4000 "Umrar3x0" (know [isNetwork, dataOffChangeSeen] ++ on buildsModificationReject [] [modRejectHas smCauseIe "#26", modRejectHas smCauseIe "#67", modRejectHas smCauseIe "#69", modRejectHas smCauseIe "#46"] ++ ends)
  ++   story 5000 "Umrar4x0" (know [isNetwork, rejectCauseIs 26] ++ lack [priorityOrEmergency] ++ on buildsModificationReject [modRejectHas backOffValue ""] ++ ends)
  ++   story 5100 "Umrar4x1" (know [isNetwork, rejectCauseIs 67] ++ lack [priorityOrEmergency] ++ on buildsModificationReject [modRejectHas backOffValue ""] ++ ends)

def umr1Subject : Subject where
  title := "5GSM: the refused UE-requested modification, part 1"
  members := [⟨rejectsUnacceptedModification.watch⟩, ⟨givesRejectCause.watch⟩, ⟨specificRejectCauses.watch⟩, ⟨noCongestionCauseForDataOff.watch⟩, ⟨mayGiveRejectBackOff.watch⟩]
  scenario := umr1Scenario
  together := Or.inr (by decide +kernel)

def umr2Scenario : List Event :=
  story 1000 "Umrbr0x0" (know [isNetwork, rejectCauseIs 26, priorityOrEmergency] ++ on buildsModificationReject [] [modRejectHas backOffValue ""] ++ ends)
  ++   story 1100 "Umrbr0x1" (know [isNetwork, rejectCauseIs 67, priorityOrEmergency] ++ on buildsModificationReject [] [modRejectHas backOffValue ""] ++ ends)
  ++   story 2000 "Umrbr1x0" (know [isUe, smMessageIs modificationRejectName] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [stops t3581, releasesPtiValue, setsTransactionState transactionInactive] ++ ends)
  ++   story 3000 "Umrbr2x0" (know [isUe, smMessageIs modificationRejectName, askedMbsJoin] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [smDeed "requested join of multicast MBS sessions considered rejected"] ++ ends)
  ++   story 3100 "Umrbr2x1" (know [isUe, smMessageIs modificationRejectName, askedMbsLeave] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [smDeed "multicast MBS sessions of the TMGIs of the request left locally"] ++ ends)
  ++   story 4000 "Umrbr3x0" (know [isUe, smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the modification and the network, DNN and (mapped) S-NSSAI of the PDU session or their absence"] ++ ends)
  ++   story 4100 "Umrbr3x1" (know [isUe, smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "deactivated"] ++ lack [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName] ++ on getsOwnAnswer [deactivates rejectionBackOff] ++ ends)
  ++   story 5000 "Umrbr4x0" (know [isUe, blockedBy rejectionBackOff] ++ lack [highPriority, dataOffChange] ++ on wantsSm [] [initiates ueModificationProc] ++ ends)

def umr2Subject : Subject where
  title := "5GSM: the refused UE-requested modification, part 2"
  members := [⟨noRejectBackOffForPriority.watch⟩, ⟨endsAtModificationReject.watch⟩, ⟨mbsOutcomeAtReject.watch⟩, ⟨takesRejectBackOff.watch⟩, ⟨heldBackByModificationBackOff.watch⟩]
  scenario := umr2Scenario
  together := Or.inr (by decide +kernel)

def umr3Scenario : List Event :=
  story 1000 "Umrcr0x0" (know [isUe, smMessageIs modificationRejectName, backOffInMessage, backOffValueIs "zero"] ++ lack [smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName] ++ on getsOwnAnswer [initiates ueModificationProc] ++ ends)
  ++   story 2000 "Umrcr1x0" (know [isUe, smMessageIs modificationRejectName] ++ lack [backOffInMessage, smCauseIs 26, smCauseIs 67, smCauseIs 69, smMessageIs releaseRejectName] ++ on getsOwnAnswer [ignores "Re-attempt indicator IE"] ++ ends)
  ++   story 3000 "Umrcr2x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 32, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, snpnMode, smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++   story 3100 "Umrcr2x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 32] ++ lack [backOffInMessage, snpnMode, inHomePlmn, smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsBackOffWith "12 minutes"] ++ ends)
  ++   story 4000 "Umrcr3x0" (know [isUe, holdsTimer rejectionBackOff] ++ on changesNetwork [] [stops rejectionBackOff] ++ ends)
  ++   story 5000 "Umrcr4x0" (know [isUe, backOffOfLeftNetwork] ++ lack [backOffForNewNetwork] ++ on changesNetwork [initiates ueModificationProc] ++ ends)

def umr3Subject : Subject where
  title := "5GSM: the refused UE-requested modification, part 3"
  members := [⟨mayModifyAfterZeroBackOff.watch⟩, ⟨ignoresReattemptWithoutBackOff.watch⟩, ⟨retryTimerFor32And33.watch⟩, ⟨keepsModificationBackOff.watch⟩, ⟨mayModifyInNewNetwork.watch⟩]
  scenario := umr3Scenario
  together := Or.inr (by decide +kernel)

def umr4Scenario : List Event :=
  story 1000 "Umrdr0x0" (know [isUe, rejected32or33Bare, toEquivalentNetwork] ++ lack [snpnMode] ++ on changesNetwork [smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination"] ++ ends)
  ++   story 1100 "Umrdr0x1" (know [isUe, rejected32or33Bare, toEquivalentNetwork, snpnMode, supportsEquivalentSnpns] ++ on changesNetwork [smDeed "no automatic new PDU SESSION MODIFICATION REQUEST for the same combination"] ++ ends)
  ++   story 2000 "Umrdr1x0" (know [isUe, smMessageIs modificationRejectName, inHomePlmn, backOffForTheDnn, retryAtRatConfigured] ++ lack [reattemptS1Given, smMessageIs releaseRejectName] ++ on getsOwnAnswer [smDeed "SM_RetryAtRATChange value used to decide on EPS bearer resource allocation or modification for the PLMN and DNN in S1 mode"] ++ ends)
  ++   story 3000 "Umrdr2x0" (know [isUe, smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "neither zero nor deactivated", reattemptAllowed] ++ lack [snpnMode, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsAsReceived "back-off timer of the modification for each equivalent PLMN, in N1 mode only"] ++ ends)
  ++   story 3100 "Umrdr2x1" (know [isUe, smMessageIs modificationRejectName, equivalentReattemptRefused, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [snpnMode, reattemptAllowed, smCauseIs 26, smCauseIs 37, smCauseIs 44, smCauseIs 45, smCauseIs 46, smCauseIs 59, smCauseIs 67, smCauseIs 69, smCauseIs 83, smCauseIs 84, smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsAsReceived "back-off timer of the modification for each equivalent PLMN, in S1 and N1 mode"] ++ ends)
  ++   story 4000 "Umrdr3x0" (know [isUe, blockedBy s1BackOff, s1BackOffForbidsN1] ++ lack [dataOffChange] ++ on wantsSm [] [initiates ueModificationProc] ++ ends)
  ++   story 5000 "Umrdr4x0" (know [isUe, holdsTimer s1BackOff, s1BackOffAllowsN1] ++ on changesNetwork [initiates ueModificationProc] ++ ends)

def umr4Subject : Subject where
  title := "5GSM: the refused UE-requested modification, part 4"
  members := [⟨mayNotRetryInEquivalent.watch⟩, ⟨appliesRetryAtRatChange.watch⟩, ⟨equivalentBackOff.watch⟩, ⟨noModificationAfterS1Refusal.watch⟩, ⟨s1BackOffNoBarrier.watch⟩]
  scenario := umr4Scenario
  together := Or.inr (by decide +kernel)

def umr5Scenario : List Event :=
  story 1000 "Umrer0x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 46] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++   story 1100 "Umrer0x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 87] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++   story 2000 "Umrer1x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 46, backOffInMessage] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [] [startsAsReceived rejectionBackOff, deactivates rejectionBackOff] ++ ends)
  ++   story 2100 "Umrer1x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 87, backOffInMessage] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [] [startsAsReceived rejectionBackOff, deactivates rejectionBackOff] ++ ends)
  ++   story 3000 "Umrer2x0" (know [isUe, ladnRejectStands, outsideLadn] ++ on fillsUplinkStatus [] [smDeed "PDU session indicated in the Uplink data status IE"] ++ ends)
  ++   story 4000 "Umrer3x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 87] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"] ++ ends)
  ++   story 4100 "Umrer3x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 37] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [tellsUpper "5GSM cause of the PDU SESSION MODIFICATION REJECT"] ++ ends)

def umr5Subject : Subject where
  title := "5GSM: the refused UE-requested modification, part 5"
  members := [⟨ignoresBackOffForSomeCauses.watch⟩, ⟨noBackOffWhenIgnored.watch⟩, ⟨noLadnSessionInUplinkStatus.watch⟩, ⟨passesErrorCauseUp.watch⟩]
  scenario := umr5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
