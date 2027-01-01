import FiveG.Security.NasProtection
import FiveG.Security.AccessProtection
import FiveG.Security.AlgorithmChoice
import FiveG.Security.SecurityModes
import FiveG.Security.RegistrationStates
import FiveG.Security.RrcInactive
import FiveG.Security.HandoverKeys
import FiveG.Security.HandoverNas
import FiveG.Security.RegistrationKeys
import FiveG.Security.KeyChange

/-! The rules of 33.501 6.4 to 6.9 put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def mobileSecuritySubject1 : Subject where
  title := "5G security: one UE with two NAS connections (33.501 6.4.2)"
  members := [⟨eachContextIsComplete.watch⟩, ⟨mechanismsApplyOnEachAccess.watch⟩, ⟨connectionHasItsParameters.watch⟩, ⟨connectionIdentifierHasItsValue.watch⟩, ⟨newContextIsForThisAccess.watch⟩, ⟨otherAccessKeepsItsContext.watch⟩, ⟨secondCommandRepeatsTheFirst.watch⟩, ⟨oldContextIsDeleted.watch⟩, ⟨oldContextIsKeptUntilThen.watch⟩, ⟨commandServesTheIdleAccess.watch⟩, ⟨commandLeavesTheConnectedAccess.watch⟩, ⟨accessesAreAlignedAfterAMove.watch⟩, ⟨nativeContextIsNotReplacedByMapped.watch⟩, ⟨acceptServesTheIdleAccess.watch⟩, ⟨acceptLeavesTheConnectedAccess.watch⟩, ⟨nativeContextIsKept.watch⟩, ⟨keptContextNeedsACommand.watch⟩, ⟨mismatchMayBeRepaired.watch⟩]
  scenario := securityCourse 1 eachContextIsComplete.respected ++
    securityCourse 2 mechanismsApplyOnEachAccess.respected ++
    securityCourse 3 connectionHasItsParameters.respected ++
    securityCourse 4 connectionIdentifierHasItsValue.respected ++
    securityCourse 5 newContextIsForThisAccess.respected ++
    securityCourse 6 otherAccessKeepsItsContext.respected ++
    securityCourse 7 secondCommandRepeatsTheFirst.respected ++
    securityCourse 8 oldContextIsDeleted.respected ++
    securityCourse 9 oldContextIsKeptUntilThen.respected ++
    securityCourse 10 commandServesTheIdleAccess.respected ++
    securityCourse 11 commandLeavesTheConnectedAccess.respected ++
    securityCourse 12 accessesAreAlignedAfterAMove.respected ++
    securityCourse 13 nativeContextIsNotReplacedByMapped.respected ++
    securityCourse 14 acceptServesTheIdleAccess.respected ++
    securityCourse 15 acceptLeavesTheConnectedAccess.respected ++
    securityCourse 16 nativeContextIsKept.respected ++
    securityCourse 17 keptContextNeedsACommand.respected ++
    securityCourse 18 mismatchMayBeRepaired.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject2 : Subject where
  title := "5G security: integrity, ciphering and NAS COUNTs (33.501 6.4.3 to 6.4.5)"
  members := [⟨nasProtectsItself.watch⟩, ⟨nasAlgorithmInputsAreSet.watch⟩, ⟨nasCountIsBuilt.watch⟩, ⟨overflowCountsOnlyWraps.watch⟩, ⟨nasProtectionStartsByItsProcedures.watch⟩, ⟨replayProtectionComesWithIntegrity.watch⟩, ⟨nasCountIsAcceptedOnce.watch⟩, ⟨unprotectedNasIsRefused.watch⟩, ⟨unprotectedNasMayBeAcceptedBefore.watch⟩, ⟨nasProtectionStaysOn.watch⟩, ⟨nasIntegrityIsChecked.watch⟩, ⟨failedNasMessageIsDiscarded.watch⟩, ⟨nasCountsStartOnlyWithANewKey.watch⟩, ⟨nasCountStartsAtZero.watch⟩]
  scenario := securityCourse 1 nasProtectsItself.respected ++
    securityCourse 2 nasAlgorithmInputsAreSet.respected ++
    securityCourse 3 nasCountIsBuilt.respected ++
    securityCourse 4 overflowCountsOnlyWraps.respected ++
    securityCourse 5 nasProtectionStartsByItsProcedures.respected ++
    securityCourse 6 replayProtectionComesWithIntegrity.respected ++
    securityCourse 7 nasCountIsAcceptedOnce.respected ++
    securityCourse 8 unprotectedNasIsRefused.respected ++
    securityCourse 9 unprotectedNasMayBeAcceptedBefore.respected ++
    securityCourse 10 nasProtectionStaysOn.respected ++
    securityCourse 11 nasIntegrityIsChecked.respected ++
    securityCourse 12 failedNasMessageIsDiscarded.respected ++
    securityCourse 13 nasCountsStartOnlyWithANewKey.respected ++
    securityCourse 14 nasCountStartsAtZero.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject3 : Subject where
  title := "5G security: the initial NAS message, and SMS (33.501 6.4.6 and 6.4.7)"
  members := [⟨initialMessageIsProtected.watch⟩, ⟨onlyCleartextIesAreClear.watch⟩, ⟨nullCipheringContextIsDiscarded.watch⟩, ⟨unknownContextBringsAuthentication.watch⟩, ⟨knownContextMaySufficeAlone.watch⟩, ⟨noShortcutWithoutTheContext.watch⟩, ⟨containerIsTheMessageAtOnce.watch⟩, ⟨commandFollowsAuthentication.watch⟩, ⟨noCommandAfterAFailure.watch⟩, ⟨completeMessageIsRequested.watch⟩, ⟨completeAnswersTheCommand.watch⟩, ⟨completeHoldsTheInitialMessage.watch⟩, ⟨containerIsTheMessageToAnswer.watch⟩, ⟨answerToTheInitialMessageIsProtected.watch⟩, ⟨smsRegistrationMayBeProtected.watch⟩, ⟨smsIsProtected.watch⟩]
  scenario := securityCourse 1 initialMessageIsProtected.respected ++
    securityCourse 2 onlyCleartextIesAreClear.respected ++
    securityCourse 3 nullCipheringContextIsDiscarded.respected ++
    securityCourse 4 unknownContextBringsAuthentication.respected ++
    securityCourse 5 knownContextMaySufficeAlone.respected ++
    securityCourse 6 noShortcutWithoutTheContext.respected ++
    securityCourse 7 containerIsTheMessageAtOnce.respected ++
    securityCourse 8 commandFollowsAuthentication.respected ++
    securityCourse 9 noCommandAfterAFailure.respected ++
    securityCourse 10 completeMessageIsRequested.respected ++
    securityCourse 11 completeAnswersTheCommand.respected ++
    securityCourse 12 completeHoldsTheInitialMessage.respected ++
    securityCourse 13 containerIsTheMessageToAnswer.respected ++
    securityCourse 14 answerToTheInitialMessageIsProtected.respected ++
    securityCourse 15 smsRegistrationMayBeProtected.respected ++
    securityCourse 16 smsIsProtected.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject4 : Subject where
  title := "5G security: protection of RRC (33.501 6.5)"
  members := [⟨rrcProtectionIsInPdcp.watch⟩, ⟨nothingBelowPdcpHasIntegrity.watch⟩, ⟨rrcReplayProtectionComesWithIntegrity.watch⟩, ⟨rrcCountIsAcceptedOnce.watch⟩, ⟨rrcAlgorithmInputsAreSet.watch⟩, ⟨rrcIntegrityIsChecked.watch⟩, ⟨failedRrcMessageIsDiscarded.watch⟩, ⟨ueMayRecoverFromAFailure.watch⟩, ⟨capabilityTransferWaitsForSecurity.watch⟩, ⟨earlyCapabilitiesAreNotKept.watch⟩, ⟨earlyCapabilitiesAreAskedAgain.watch⟩]
  scenario := securityCourse 1 rrcProtectionIsInPdcp.respected ++
    securityCourse 2 nothingBelowPdcpHasIntegrity.respected ++
    securityCourse 3 rrcReplayProtectionComesWithIntegrity.respected ++
    securityCourse 4 rrcCountIsAcceptedOnce.respected ++
    securityCourse 5 rrcAlgorithmInputsAreSet.respected ++
    securityCourse 6 rrcIntegrityIsChecked.respected ++
    securityCourse 7 failedRrcMessageIsDiscarded.respected ++
    securityCourse 8 ueMayRecoverFromAFailure.respected ++
    securityCourse 9 capabilityTransferWaitsForSecurity.respected ++
    securityCourse 10 earlyCapabilitiesAreNotKept.respected ++
    securityCourse 11 earlyCapabilitiesAreAskedAgain.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject5 : Subject where
  title := "5G security: the UP security policy (33.501 6.6.1)"
  members := [⟨smfGivesThePolicy.watch⟩, ⟨policySaysBothProtections.watch⟩, ⟨ranFollowsThePolicy.watch⟩, ⟨ranDoesNotOverruleThePolicy.watch⟩, ⟨ngEnbMayProtectIntegrity.watch⟩, ⟨ngEnbNeedsTheIndication.watch⟩]
  scenario := securityCourse 1 smfGivesThePolicy.respected ++
    securityCourse 2 policySaysBothProtections.respected ++
    securityCourse 3 ranFollowsThePolicy.respected ++
    securityCourse 4 ranDoesNotOverruleThePolicy.respected ++
    securityCourse 5 ngEnbMayProtectIntegrity.respected ++
    securityCourse 6 ngEnbNeedsTheIndication.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject6 : Subject where
  title := "5G security: the UP security policy in handovers (33.501 6.6.1)"
  members := [⟨targetRejectsWhatItCannotProtect.watch⟩, ⟨targetFollowsThePolicy.watch⟩, ⟨ngEnbReadsTheEpsCapabilities.watch⟩, ⟨ueActivatesWhatTheCommandEnables.watch⟩, ⟨targetReturnsThePolicy.watch⟩, ⟨smfChecksThePolicy.watch⟩, ⟨smfMayRaiseAnAlarm.watch⟩, ⟨targetTakesTheStoredPolicy.watch⟩, ⟨newUserKeysAreUsed.watch⟩, ⟨amfCorrectsTheEpsCapabilities.watch⟩, ⟨ngEnbTakesTheCorrection.watch⟩]
  scenario := securityCourse 1 targetRejectsWhatItCannotProtect.respected ++
    securityCourse 2 targetFollowsThePolicy.respected ++
    securityCourse 3 ngEnbReadsTheEpsCapabilities.respected ++
    securityCourse 4 ueActivatesWhatTheCommandEnables.respected ++
    securityCourse 5 targetReturnsThePolicy.respected ++
    securityCourse 6 smfChecksThePolicy.respected ++
    securityCourse 7 smfMayRaiseAnAlarm.respected ++
    securityCourse 8 targetTakesTheStoredPolicy.respected ++
    securityCourse 9 newUserKeysAreUsed.respected ++
    securityCourse 10 amfCorrectsTheEpsCapabilities.respected ++
    securityCourse 11 ngEnbTakesTheCorrection.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject7 : Subject where
  title := "5G security: activation and mechanisms of user plane protection (33.501 6.6.2 to 6.6.4)"
  members := [⟨protectionStartsWithTheBearers.watch⟩, ⟨bearersWaitForRrcSecurity.watch⟩, ⟨ranStartsTheProtection.watch⟩, ⟨ueStartsTheProtection.watch⟩, ⟨ueStartsNothingUnverified.watch⟩, ⟨unprotectedBearersStayPlain.watch⟩, ⟨userDataIsProtectedInPdcp.watch⟩, ⟨userDataAlgorithmInputsAreSet.watch⟩, ⟨algorithmHasItsAnnex.watch⟩, ⟨failedUserPacketIsDiscarded.watch⟩, ⟨ueSetsEia7.watch⟩, ⟨ngEnbUserKeyComesFromKgnb.watch⟩]
  scenario := securityCourse 1 protectionStartsWithTheBearers.respected ++
    securityCourse 2 bearersWaitForRrcSecurity.respected ++
    securityCourse 3 ranStartsTheProtection.respected ++
    securityCourse 4 ueStartsTheProtection.respected ++
    securityCourse 5 ueStartsNothingUnverified.respected ++
    securityCourse 6 unprotectedBearersStayPlain.respected ++
    securityCourse 7 userDataIsProtectedInPdcp.respected ++
    securityCourse 8 userDataAlgorithmInputsAreSet.respected ++
    securityCourse 9 algorithmHasItsAnnex.respected ++
    securityCourse 10 failedUserPacketIsDiscarded.respected ++
    securityCourse 11 ueSetsEia7.respected ++
    securityCourse 12 ngEnbUserKeyComesFromKgnb.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject8 : Subject where
  title := "5G security: choice of the algorithms (33.501 6.7.1, 6.7.3.0 to 6.7.3.3)"
  members := [⟨algorithmListsAreConfigured.watch⟩, ⟨amfChoosesNasAlgorithms.watch⟩, ⟨amfChoosesByPriority.watch⟩, ⟨newAmfTellsTheUe.watch⟩, ⟨newAmfDerivesNasKeys.watch⟩, ⟨amfGivesTheCapabilities.watch⟩, ⟨ranChoosesByPriority.watch⟩, ⟨ranTellsTheAlgorithms.watch⟩, ⟨chosenAlgorithmsServeBoth.watch⟩, ⟨protectionIsActivatedByItsClause.watch⟩, ⟨sourceGivesItsSecurity.watch⟩, ⟨sourceGivesItsAlgorithmsOverN2.watch⟩, ⟨targetAmfGivesTheCapabilities.watch⟩, ⟨ueKeepsItsAlgorithms.watch⟩, ⟨algorithmsMayStayWithinANode.watch⟩]
  scenario := securityCourse 1 algorithmListsAreConfigured.respected ++
    securityCourse 2 amfChoosesNasAlgorithms.respected ++
    securityCourse 3 amfChoosesByPriority.respected ++
    securityCourse 4 newAmfTellsTheUe.respected ++
    securityCourse 5 newAmfDerivesNasKeys.respected ++
    securityCourse 6 amfGivesTheCapabilities.respected ++
    securityCourse 7 ranChoosesByPriority.respected ++
    securityCourse 8 ranTellsTheAlgorithms.respected ++
    securityCourse 9 chosenAlgorithmsServeBoth.respected ++
    securityCourse 10 protectionIsActivatedByItsClause.respected ++
    securityCourse 11 sourceGivesItsSecurity.respected ++
    securityCourse 12 sourceGivesItsAlgorithmsOverN2.respected ++
    securityCourse 13 targetAmfGivesTheCapabilities.respected ++
    securityCourse 14 ueKeepsItsAlgorithms.respected ++
    securityCourse 15 algorithmsMayStayWithinANode.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject9 : Subject where
  title := "5G security: capabilities and algorithms after a path switch, in a resume and in an emergency (33.501 6.7.3.1 to 6.7.3.6)"
  members := [⟨targetReturnsTheCapabilities.watch⟩, ⟨amfChecksTheCapabilities.watch⟩, ⟨amfMayRaiseAnAlarm.watch⟩, ⟨targetTakesTheStoredCapabilities.watch⟩, ⟨contextHoldsTheAlgorithms.watch⟩, ⟨newNodeChecksTheAlgorithms.watch⟩, ⟨newNodeFallsBack.watch⟩, ⟨newNodeDoesNotResumeThen.watch⟩, ⟨ueNegotiatesAfterAFallback.watch⟩, ⟨emergencyWithoutAuthenticationIsConfigurable.watch⟩, ⟨unauthenticatedUeMayBeLetIn.watch⟩, ⟨unauthenticatedUeIsKeptOut.watch⟩, ⟨nullAlgorithmsAreSelected.watch⟩, ⟨nullCapabilitiesAreSent.watch⟩, ⟨sessionWithNullIntegrityIsRejected.watch⟩, ⟨nullNasIntegrityFollowsClause10.watch⟩, ⟨nullAsIntegrityIsAccepted.watch⟩, ⟨nullAsIntegrityIsRefused.watch⟩]
  scenario := securityCourse 1 targetReturnsTheCapabilities.respected ++
    securityCourse 2 amfChecksTheCapabilities.respected ++
    securityCourse 3 amfMayRaiseAnAlarm.respected ++
    securityCourse 4 targetTakesTheStoredCapabilities.respected ++
    securityCourse 5 contextHoldsTheAlgorithms.respected ++
    securityCourse 6 newNodeChecksTheAlgorithms.respected ++
    securityCourse 7 newNodeFallsBack.respected ++
    securityCourse 8 newNodeDoesNotResumeThen.respected ++
    securityCourse 9 ueNegotiatesAfterAFallback.respected ++
    securityCourse 10 emergencyWithoutAuthenticationIsConfigurable.respected ++
    securityCourse 11 unauthenticatedUeMayBeLetIn.respected ++
    securityCourse 12 unauthenticatedUeIsKeptOut.respected ++
    securityCourse 13 nullAlgorithmsAreSelected.respected ++
    securityCourse 14 nullCapabilitiesAreSent.respected ++
    securityCourse 15 sessionWithNullIntegrityIsRejected.respected ++
    securityCourse 16 nullNasIntegrityFollowsClause10.respected ++
    securityCourse 17 nullAsIntegrityIsAccepted.respected ++
    securityCourse 18 nullAsIntegrityIsRefused.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject10 : Subject where
  title := "5G security: the NAS security mode command procedure (33.501 6.7.2)"
  members := [⟨nasSecurityComesWithTheProcedure.watch⟩, ⟨amfActivatesInOrder.watch⟩, ⟨amfDoesNotCipherTooEarly.watch⟩, ⟨commandIsComplete.watch⟩, ⟨commandIsNotCiphered.watch⟩, ⟨commandMayHoldMore.watch⟩, ⟨flagTellsTheNewKey.watch⟩, ⟨flagNeedsANewKey.watch⟩, ⟨epsAlgorithmsAreGiven.watch⟩, ⟨ueVerifiesTheCommand.watch⟩, ⟨flagBringsANewKey.watch⟩, ⟨noFlagNoHorizontalKey.watch⟩, ⟨ueStartsNasProtection.watch⟩, ⟨ueDoesNotStartUnverified.watch⟩, ⟨ueStoresEpsAlgorithms.watch⟩]
  scenario := securityCourse 1 nasSecurityComesWithTheProcedure.respected ++
    securityCourse 2 amfActivatesInOrder.respected ++
    securityCourse 3 amfDoesNotCipherTooEarly.respected ++
    securityCourse 4 commandIsComplete.respected ++
    securityCourse 5 commandIsNotCiphered.respected ++
    securityCourse 6 commandMayHoldMore.respected ++
    securityCourse 7 flagTellsTheNewKey.respected ++
    securityCourse 8 flagNeedsANewKey.respected ++
    securityCourse 9 epsAlgorithmsAreGiven.respected ++
    securityCourse 10 ueVerifiesTheCommand.respected ++
    securityCourse 11 flagBringsANewKey.respected ++
    securityCourse 12 noFlagNoHorizontalKey.respected ++
    securityCourse 13 ueStartsNasProtection.respected ++
    securityCourse 14 ueDoesNotStartUnverified.respected ++
    securityCourse 15 ueStoresEpsAlgorithms.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject11 : Subject where
  title := "5G security: the answer to the NAS security mode command (33.501 6.7.2)"
  members := [⟨ueAnswersByTheVerification.watch⟩, ⟨ueDoesNotMixItsAnswers.watch⟩, ⟨completeMayHoldTheInitialMessage.watch⟩, ⟨rejectUsesThePreviousContext.watch⟩, ⟨rejectStaysUnprotectedWithoutOne.watch⟩, ⟨amfChecksTheComplete.watch⟩]
  scenario := securityCourse 1 ueAnswersByTheVerification.respected ++
    securityCourse 2 ueDoesNotMixItsAnswers.respected ++
    securityCourse 3 completeMayHoldTheInitialMessage.respected ++
    securityCourse 4 rejectUsesThePreviousContext.respected ++
    securityCourse 5 rejectStaysUnprotectedWithoutOne.respected ++
    securityCourse 6 amfChecksTheComplete.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject12 : Subject where
  title := "5G security: the AS security mode command procedure (33.501 6.7.4)"
  members := [⟨asCommandMayOpenSignalling.watch⟩, ⟨asCommandIsComplete.watch⟩, ⟨ranDoesNotDecipherTooEarly.watch⟩, ⟨asCommandIsForInitialSetup.watch⟩, ⟨ueCompletesTheAsProcedure.watch⟩, ⟨ueReportsAFailedCheck.watch⟩, ⟨ueStartsNothingAfterAFailedCheck.watch⟩]
  scenario := securityCourse 1 asCommandMayOpenSignalling.respected ++
    securityCourse 2 asCommandIsComplete.respected ++
    securityCourse 3 ranDoesNotDecipherTooEarly.respected ++
    securityCourse 4 asCommandIsForInitialSetup.respected ++
    securityCourse 5 ueCompletesTheAsProcedure.respected ++
    securityCourse 6 ueReportsAFailedCheck.respected ++
    securityCourse 7 ueStartsNothingAfterAFailedCheck.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject13 : Subject where
  title := "5G security: leaving the registered state (33.501 6.8.1.1.0 and 6.8.1.1.1)"
  members := [⟨registrationStateIsPerAccess.watch⟩, ⟨connectionStateIsPerAccess.watch⟩, ⟨deregisteringMessageIsProtected.watch⟩, ⟨nativeContextBecomesCurrent.watch⟩, ⟨remainingParametersAreRemoved.watch⟩, ⟨nativeContextOutlivesSwitchOff.watch⟩, ⟨remainingParametersAreKept.watch⟩, ⟨otherCasesFollowNas.watch⟩, ⟨storedContextFollowsTheUsim.watch⟩, ⟨storedContextLeavesThingsOut.watch⟩]
  scenario := securityCourse 1 registrationStateIsPerAccess.respected ++
    securityCourse 2 connectionStateIsPerAccess.respected ++
    securityCourse 3 deregisteringMessageIsProtected.respected ++
    securityCourse 4 nativeContextBecomesCurrent.respected ++
    securityCourse 5 remainingParametersAreRemoved.respected ++
    securityCourse 6 nativeContextOutlivesSwitchOff.respected ++
    securityCourse 7 remainingParametersAreKept.respected ++
    securityCourse 8 otherCasesFollowNas.respected ++
    securityCourse 9 storedContextFollowsTheUsim.respected ++
    securityCourse 10 storedContextLeavesThingsOut.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject14 : Subject where
  title := "5G security: entering the registered state (33.501 6.8.1.1.2)"
  members := [⟨storedContextIsRetrieved.watch⟩, ⟨invalidContextIsNotRetrieved.watch⟩, ⟨storedContextBecomesInvalid.watch⟩, ⟨retrievedContextIsCompleted.watch⟩, ⟨countsAreUpdatedInMemory.watch⟩, ⟨contextIsStoredAfterAFailure.watch⟩, ⟨registrationUsesTheContext.watch⟩, ⟨usedContextBecomesCurrent.watch⟩, ⟨missingContextBringsAuthentication.watch⟩, ⟨authenticationMayComeAnyway.watch⟩, ⟨newKeysNeedACommand.watch⟩, ⟨countsRestartWithTheKey.watch⟩, ⟨commandUsesTheNewKeys.watch⟩, ⟨completeStartsTheCount.watch⟩, ⟨changedAlgorithmsNeedACommand.watch⟩, ⟨secondAccessUsesTheContext.watch⟩, ⟨secondAccessMayAuthenticate.watch⟩, ⟨newContextReachesBothAccesses.watch⟩]
  scenario := securityCourse 1 storedContextIsRetrieved.respected ++
    securityCourse 2 invalidContextIsNotRetrieved.respected ++
    securityCourse 3 storedContextBecomesInvalid.respected ++
    securityCourse 4 retrievedContextIsCompleted.respected ++
    securityCourse 5 countsAreUpdatedInMemory.respected ++
    securityCourse 6 contextIsStoredAfterAFailure.respected ++
    securityCourse 7 registrationUsesTheContext.respected ++
    securityCourse 8 usedContextBecomesCurrent.respected ++
    securityCourse 9 missingContextBringsAuthentication.respected ++
    securityCourse 10 authenticationMayComeAnyway.respected ++
    securityCourse 11 newKeysNeedACommand.respected ++
    securityCourse 12 countsRestartWithTheKey.respected ++
    securityCourse 13 commandUsesTheNewKeys.respected ++
    securityCourse 14 completeStartsTheCount.respected ++
    securityCourse 15 changedAlgorithmsNeedACommand.respected ++
    securityCourse 16 secondAccessUsesTheContext.respected ++
    securityCourse 17 secondAccessMayAuthenticate.respected ++
    securityCourse 18 newContextReachesBothAccesses.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject15 : Subject where
  title := "5G security: connecting and the keys of the access (33.501 6.8.1.2 and 6.8.1.3)"
  members := [⟨initialMessageUsesTheContext.watch⟩, ⟨noKeyIsSaidOnlyWithoutOne.watch⟩, ⟨amfCanCheckTheNeed.watch⟩, ⟨bearersAreAskedByNas.watch⟩, ⟨amfMayStartTheBearers.watch⟩, ⟨kgnbComesFromTheRightCount.watch⟩, ⟨olderCountIsNotUsed.watch⟩, ⟨amfGivesKgnb.watch⟩, ⟨ranSendsTheAsCommand.watch⟩, ⟨trafficKeysComeFromKgnb.watch⟩, ⟨asSecurityEndsWithTheConnection.watch⟩, ⟨nasContextSurvives.watch⟩, ⟨ipsecProtectsNonThreeGpp.watch⟩, ⟨mainSaCarriesNasOnly.watch⟩, ⟨childSasMayBeOneOrMore.watch⟩, ⟨registeredUeUsesItsContext.watch⟩, ⟨registrationRequestIsNotCiphered.watch⟩, ⟨bearersComeWithTheRegistration.watch⟩, ⟨kn3iwfComesFromItsCount.watch⟩, ⟨kn3iwfServesTheSa.watch⟩]
  scenario := securityCourse 1 initialMessageUsesTheContext.respected ++
    securityCourse 2 noKeyIsSaidOnlyWithoutOne.respected ++
    securityCourse 3 amfCanCheckTheNeed.respected ++
    securityCourse 4 bearersAreAskedByNas.respected ++
    securityCourse 5 amfMayStartTheBearers.respected ++
    securityCourse 6 kgnbComesFromTheRightCount.respected ++
    securityCourse 7 olderCountIsNotUsed.respected ++
    securityCourse 8 amfGivesKgnb.respected ++
    securityCourse 9 ranSendsTheAsCommand.respected ++
    securityCourse 10 trafficKeysComeFromKgnb.respected ++
    securityCourse 11 asSecurityEndsWithTheConnection.respected ++
    securityCourse 12 nasContextSurvives.respected ++
    securityCourse 13 ipsecProtectsNonThreeGpp.respected ++
    securityCourse 14 mainSaCarriesNasOnly.respected ++
    securityCourse 15 childSasMayBeOneOrMore.respected ++
    securityCourse 16 registeredUeUsesItsContext.respected ++
    securityCourse 17 registrationRequestIsNotCiphered.respected ++
    securityCourse 18 bearersComeWithTheRegistration.respected ++
    securityCourse 19 kn3iwfComesFromItsCount.respected ++
    securityCourse 20 kn3iwfServesTheSa.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject16 : Subject where
  title := "5G security: suspending a UE to RRC_INACTIVE (33.501 6.8.2.1.1, 6.8.2.1.2 and 6.8.2.2.1)"
  members := [⟨inactiveUeKeepsItsContext.watch⟩, ⟨ngEnbSupportsInactive.watch⟩, ⟨ueMayComeBackAnywhere.watch⟩, ⟨releaseIsProtectedAndComplete.watch⟩, ⟨suspendingNodeSortsItsKeys.watch⟩, ⟨suspendingNodeKeepsWhatItNeeds.watch⟩, ⟨suspendedUeSortsItsKeys.watch⟩, ⟨suspendedUeKeepsWhatItNeeds.watch⟩]
  scenario := securityCourse 1 inactiveUeKeepsItsContext.respected ++
    securityCourse 2 ngEnbSupportsInactive.respected ++
    securityCourse 3 ueMayComeBackAnywhere.respected ++
    securityCourse 4 releaseIsProtectedAndComplete.respected ++
    securityCourse 5 suspendingNodeSortsItsKeys.respected ++
    securityCourse 6 suspendingNodeKeepsWhatItNeeds.respected ++
    securityCourse 7 suspendedUeSortsItsKeys.respected ++
    securityCourse 8 suspendedUeKeepsWhatItNeeds.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject17 : Subject where
  title := "5G security: resuming a UE, the request and the source (33.501 6.8.2.1.3)"
  members := [⟨resumeRequestNamesAndProves.watch⟩, ⟨resumeRequestHasNoMac.watch⟩, ⟨resumeTokenHasItsInputs.watch⟩, ⟨resumingUeDerivesKeys.watch⟩, ⟨resumingUeMayDeriveUserKeys.watch⟩, ⟨newNodeAsksTheSource.watch⟩, ⟨oneNodeCanBeBoth.watch⟩, ⟨sourceVerifiesTheToken.watch⟩, ⟨sourceGivesNothingUnverified.watch⟩, ⟨sourceMayLookUpTheCell.watch⟩, ⟨sourceGivesTheKeyAndItsContext.watch⟩]
  scenario := securityCourse 1 resumeRequestNamesAndProves.respected ++
    securityCourse 2 resumeRequestHasNoMac.respected ++
    securityCourse 3 resumeTokenHasItsInputs.respected ++
    securityCourse 4 resumingUeDerivesKeys.respected ++
    securityCourse 5 resumingUeMayDeriveUserKeys.respected ++
    securityCourse 6 newNodeAsksTheSource.respected ++
    securityCourse 7 oneNodeCanBeBoth.respected ++
    securityCourse 8 sourceVerifiesTheToken.respected ++
    securityCourse 9 sourceGivesNothingUnverified.respected ++
    securityCourse 10 sourceMayLookUpTheCell.respected ++
    securityCourse 11 sourceGivesTheKeyAndItsContext.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject18 : Subject where
  title := "5G security: resuming a UE, the new node and the end (33.501 6.8.2.1.3)"
  members := [⟨newNodeResumesTheUe.watch⟩, ⟨newNodeFallsBackForUserPlane.watch⟩, ⟨newNodeDoesNotSetUpWithoutCause.watch⟩, ⟨resumedUeUsesTheNewKeys.watch⟩, ⟨resumeNeedsTheVerification.watch⟩, ⟨rejectedUeGoesBack.watch⟩, ⟨resumedUeMayExchangeData.watch⟩, ⟨dataWaitsForTheResume.watch⟩, ⟨pathSwitchFollowsTheResume.watch⟩, ⟨freshPairComesBeforeTheRelease.watch⟩, ⟨sourceMayKeepTheContext.watch⟩, ⟨sourceReleasesThroughTheNewNode.watch⟩]
  scenario := securityCourse 1 newNodeResumesTheUe.respected ++
    securityCourse 2 newNodeFallsBackForUserPlane.respected ++
    securityCourse 3 newNodeDoesNotSetUpWithoutCause.respected ++
    securityCourse 4 resumedUeUsesTheNewKeys.respected ++
    securityCourse 5 resumeNeedsTheVerification.respected ++
    securityCourse 6 rejectedUeGoesBack.respected ++
    securityCourse 7 resumedUeMayExchangeData.respected ++
    securityCourse 8 dataWaitsForTheResume.respected ++
    securityCourse 9 pathSwitchFollowsTheResume.respected ++
    securityCourse 10 freshPairComesBeforeTheRelease.respected ++
    securityCourse 11 sourceMayKeepTheContext.respected ++
    securityCourse 12 sourceReleasesThroughTheNewNode.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject19 : Subject where
  title := "5G security: the chain of keys and the handovers of the NG-RAN (33.501 6.9.2.1 to 6.9.2.3.2)"
  members := [⟨chainStartsFromKamf.watch⟩, ⟨nhIsNotGivenAtSetup.watch⟩, ⟨kgnbHasTheNccOfItsNh.watch⟩, ⟨freshKgnbReachesTheNode.watch⟩, ⟨freshKgnbIsBoundToTheCell.watch⟩, ⟨gnbHasAPolicyForItsKey.watch⟩, ⟨keyIsRetainedWithinTheCuOnly.watch⟩, ⟨keyAfterAnInternalHandover.watch⟩, ⟨unusedPairIsDerivedFrom.watch⟩, ⟨unusedPairIsNotPassedOver.watch⟩, ⟨sourceForwardsTheKey.watch⟩, ⟨targetUsesTheKeyAsItCame.watch⟩]
  scenario := securityCourse 1 chainStartsFromKamf.respected ++
    securityCourse 2 nhIsNotGivenAtSetup.respected ++
    securityCourse 3 kgnbHasTheNccOfItsNh.respected ++
    securityCourse 4 freshKgnbReachesTheNode.respected ++
    securityCourse 5 freshKgnbIsBoundToTheCell.respected ++
    securityCourse 6 gnbHasAPolicyForItsKey.respected ++
    securityCourse 7 keyIsRetainedWithinTheCuOnly.respected ++
    securityCourse 8 keyAfterAnInternalHandover.respected ++
    securityCourse 9 unusedPairIsDerivedFrom.respected ++
    securityCourse 10 unusedPairIsNotPassedOver.respected ++
    securityCourse 11 sourceForwardsTheKey.respected ++
    securityCourse 12 targetUsesTheKeyAsItCame.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject20 : Subject where
  title := "5G security: the path switch, and the source AMF of an N2 handover (33.501 6.9.2.3.2 and 6.9.2.3.3)"
  members := [⟨pathSwitchBringsAFreshNh.watch⟩, ⟨pathSwitchCarriesTheNewContext.watch⟩, ⟨newContextIndicatorNeedsOne.watch⟩, ⟨targetKeepsTheLatestPair.watch⟩, ⟨newContextIsUsedAtOnce.watch⟩, ⟨sourceAmfAsksItsPolicy.watch⟩, ⟨sourceAmfMakesAFreshPair.watch⟩, ⟨sourceAmfGivesItsContext.watch⟩, ⟨sourceAmfTellsAPendingContext.watch⟩, ⟨sourceAmfTellsADerivedKey.watch⟩, ⟨indicatorsNeedTheirReason.watch⟩, ⟨sourceAmfCountsTheRequest.watch⟩, ⟨oldContextIsNotForwarded.watch⟩]
  scenario := securityCourse 1 pathSwitchBringsAFreshNh.respected ++
    securityCourse 2 pathSwitchCarriesTheNewContext.respected ++
    securityCourse 3 newContextIndicatorNeedsOne.respected ++
    securityCourse 4 targetKeepsTheLatestPair.respected ++
    securityCourse 5 newContextIsUsedAtOnce.respected ++
    securityCourse 6 sourceAmfAsksItsPolicy.respected ++
    securityCourse 7 sourceAmfMakesAFreshPair.respected ++
    securityCourse 8 sourceAmfGivesItsContext.respected ++
    securityCourse 9 sourceAmfTellsAPendingContext.respected ++
    securityCourse 10 sourceAmfTellsADerivedKey.respected ++
    securityCourse 11 indicatorsNeedTheirReason.respected ++
    securityCourse 12 sourceAmfCountsTheRequest.respected ++
    securityCourse 13 oldContextIsNotForwarded.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject21 : Subject where
  title := "5G security: the target of an N2 handover (33.501 6.9.2.3.3)"
  members := [⟨derivedKeyIsTakenOver.watch⟩, ⟨changedAlgorithmsNeedAContainer.watch⟩, ⟨flagAndCountsFollowTheIndication.watch⟩, ⟨containerIsComplete.watch⟩, ⟨containerMacHasItsInputs.watch⟩, ⟨containerMacDoesNotCount.watch⟩, ⟨targetAmfGivesThePair.watch⟩, ⟨indicatorFollowsTheSource.watch⟩, ⟨targetNodeDerivesItsKey.watch⟩, ⟨targetNodeTellsTheUe.watch⟩, ⟨changeIndicatorNeedsItsReason.watch⟩]
  scenario := securityCourse 1 derivedKeyIsTakenOver.respected ++
    securityCourse 2 changedAlgorithmsNeedAContainer.respected ++
    securityCourse 3 flagAndCountsFollowTheIndication.respected ++
    securityCourse 4 containerIsComplete.respected ++
    securityCourse 5 containerMacHasItsInputs.respected ++
    securityCourse 6 containerMacDoesNotCount.respected ++
    securityCourse 7 targetAmfGivesThePair.respected ++
    securityCourse 8 indicatorFollowsTheSource.respected ++
    securityCourse 9 targetNodeDerivesItsKey.respected ++
    securityCourse 10 targetNodeTellsTheUe.respected ++
    securityCourse 11 changeIndicatorNeedsItsReason.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject22 : Subject where
  title := "5G security: the UE in a handover (33.501 6.9.2.3.3 and 6.9.2.3.4)"
  members := [⟨ueVerifiesTheContainer.watch⟩, ⟨containerIsAcceptedOnce.watch⟩, ⟨flagInTheContainerBringsANewKey.watch⟩, ⟨containerWithoutFlagKeepsTheKey.watch⟩, ⟨countsAreKeptWithoutTheFlag.watch⟩, ⟨failedContainerStopsTheHandover.watch⟩, ⟨ueFollowsTheChangeIndicator.watch⟩, ⟨ueFollowsTheNcc.watch⟩, ⟨ueDoesNotTakeTheOtherKey.watch⟩, ⟨ueBindsTheKeyToTheCell.watch⟩, ⟨ueMayRetainItsKey.watch⟩, ⟨ueRetainsNoKeyByItself.watch⟩]
  scenario := securityCourse 1 ueVerifiesTheContainer.respected ++
    securityCourse 2 containerIsAcceptedOnce.respected ++
    securityCourse 3 flagInTheContainerBringsANewKey.respected ++
    securityCourse 4 containerWithoutFlagKeepsTheKey.respected ++
    securityCourse 5 countsAreKeptWithoutTheFlag.respected ++
    securityCourse 6 failedContainerStopsTheHandover.respected ++
    securityCourse 7 ueFollowsTheChangeIndicator.respected ++
    securityCourse 8 ueFollowsTheNcc.respected ++
    securityCourse 9 ueDoesNotTakeTheOtherKey.respected ++
    securityCourse 10 ueBindsTheKeyToTheCell.respected ++
    securityCourse 11 ueMayRetainItsKey.respected ++
    securityCourse 12 ueRetainsNoKeyByItself.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject23 : Subject where
  title := "5G security: context transfer in a mobility registration update (33.501 6.9.3)"
  members := [⟨newAmfAsksForTheContext.watch⟩, ⟨oldAmfChecksTheRequest.watch⟩, ⟨oldAmfAnswersWithTheSupi.watch⟩, ⟨oldAmfDerivesANewKey.watch⟩, ⟨oldAmfMayGiveTheContext.watch⟩, ⟨oldKeyStaysBehind.watch⟩, ⟨unknownUeIsReported.watch⟩, ⟨unknownUeGetsNothing.watch⟩, ⟨oldAmfDeletesTheContext.watch⟩, ⟨newAmfTakesTheAnswer.watch⟩, ⟨newAmfMayAuthenticate.watch⟩, ⟨newAmfUsesTheDerivedKey.watch⟩, ⟨ueFollowsTheDerivedKey.watch⟩, ⟨ueDerivesItsKgnbAgain.watch⟩, ⟨newKeyIsStoredAtTheEnd.watch⟩, ⟨oldKeyStaysUntilTheEnd.watch⟩]
  scenario := securityCourse 1 newAmfAsksForTheContext.respected ++
    securityCourse 2 oldAmfChecksTheRequest.respected ++
    securityCourse 3 oldAmfAnswersWithTheSupi.respected ++
    securityCourse 4 oldAmfDerivesANewKey.respected ++
    securityCourse 5 oldAmfMayGiveTheContext.respected ++
    securityCourse 6 oldKeyStaysBehind.respected ++
    securityCourse 7 unknownUeIsReported.respected ++
    securityCourse 8 unknownUeGetsNothing.respected ++
    securityCourse 9 oldAmfDeletesTheContext.respected ++
    securityCourse 10 newAmfTakesTheAnswer.respected ++
    securityCourse 11 newAmfMayAuthenticate.respected ++
    securityCourse 12 newAmfUsesTheDerivedKey.respected ++
    securityCourse 13 ueFollowsTheDerivedKey.respected ++
    securityCourse 14 ueDerivesItsKgnbAgain.respected ++
    securityCourse 15 newKeyIsStoredAtTheEnd.respected ++
    securityCourse 16 oldKeyStaysUntilTheEnd.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject24 : Subject where
  title := "5G security: security procedures at the same time, and the reroute of a registration (33.501 6.9.5 and 6.9.6)"
  members := [⟨newKeyWaitsForTheCommand.watch⟩, ⟨commandWaitsForOtherProcedures.watch⟩, ⟨authenticationWaitsForTheOtherConnection.watch⟩, ⟨newContextsComeOneAtATime.watch⟩, ⟨handoverWaitsForSecurity.watch⟩, ⟨sourceAmfFallsSilent.watch⟩, ⟨transferWaitsForTheCommand.watch⟩, ⟨secondRegistrationWaits.watch⟩, ⟨initialAmfGivesTheClearRequest.watch⟩, ⟨initialAmfDoesNotMixTheContexts.watch⟩, ⟨rerouteTargetUsesTheContext.watch⟩]
  scenario := securityCourse 1 newKeyWaitsForTheCommand.respected ++
    securityCourse 2 commandWaitsForOtherProcedures.respected ++
    securityCourse 3 authenticationWaitsForTheOtherConnection.respected ++
    securityCourse 4 newContextsComeOneAtATime.respected ++
    securityCourse 5 handoverWaitsForSecurity.respected ++
    securityCourse 6 sourceAmfFallsSilent.respected ++
    securityCourse 7 transferWaitsForTheCommand.respected ++
    securityCourse 8 secondRegistrationWaits.respected ++
    securityCourse 9 initialAmfGivesTheClearRequest.respected ++
    securityCourse 10 initialAmfDoesNotMixTheContexts.respected ++
    securityCourse 11 rerouteTargetUsesTheContext.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject25 : Subject where
  title := "5G security: keys changed in use (33.501 6.9.4)"
  members := [⟨keyChangesArePossible.watch⟩, ⟨nodeStartsTheRefresh.watch⟩, ⟨amfStartsTheRekeying.watch⟩, ⟨wholeHierarchyGoesDownwards.watch⟩, ⟨asKeysChangeInTheCell.watch⟩, ⟨newKamfGivesNewNasKeys.watch⟩, ⟨nativeContextComesBack.watch⟩, ⟨nasCountDoesNotWrap.watch⟩, ⟨amfMayRefreshInTwoWays.watch⟩, ⟨horizontalRefreshNeedsAnInitialMessage.watch⟩, ⟨horizontalRefreshIsCarriedThrough.watch⟩, ⟨horizontalRefreshReachesTheAccess.watch⟩]
  scenario := securityCourse 1 keyChangesArePossible.respected ++
    securityCourse 2 nodeStartsTheRefresh.respected ++
    securityCourse 3 amfStartsTheRekeying.respected ++
    securityCourse 4 wholeHierarchyGoesDownwards.respected ++
    securityCourse 5 asKeysChangeInTheCell.respected ++
    securityCourse 6 newKamfGivesNewNasKeys.respected ++
    securityCourse 7 nativeContextComesBack.respected ++
    securityCourse 8 nasCountDoesNotWrap.respected ++
    securityCourse 9 amfMayRefreshInTwoWays.respected ++
    securityCourse 10 horizontalRefreshNeedsAnInitialMessage.respected ++
    securityCourse 11 horizontalRefreshIsCarriedThrough.respected ++
    securityCourse 12 horizontalRefreshReachesTheAccess.respected
  together := Or.inr (by decide +kernel)

def mobileSecuritySubject26 : Subject where
  title := "5G security: re-keying of the access stratum (33.501 6.9.4.4)"
  members := [⟨rekeyingHasFourOccasions.watch⟩, ⟨rekeyingHasNoOtherOccasion.watch⟩, ⟨rekeyingUsesAFreshCount.watch⟩, ⟨nodeRunsTheKeyChange.watch⟩, ⟨ueDerivesATemporaryKgnb.watch⟩, ⟨failedRekeyingNeedsANewCount.watch⟩, ⟨oldNhIsDeleted.watch⟩, ⟨freshNhComesFromTheActiveKey.watch⟩]
  scenario := securityCourse 1 rekeyingHasFourOccasions.respected ++
    securityCourse 2 rekeyingHasNoOtherOccasion.respected ++
    securityCourse 3 rekeyingUsesAFreshCount.respected ++
    securityCourse 4 nodeRunsTheKeyChange.respected ++
    securityCourse 5 ueDerivesATemporaryKgnb.respected ++
    securityCourse 6 failedRekeyingNeedsANewCount.respected ++
    securityCourse 7 oldNhIsDeleted.respected ++
    securityCourse 8 freshNhComesFromTheActiveKey.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
