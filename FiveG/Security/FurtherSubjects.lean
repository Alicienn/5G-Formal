import FiveG.Security.DualConnectivity
import FiveG.Security.ConditionalChange
import FiveG.Security.Reestablishment
import FiveG.Security.IdentityPrivacy
import FiveG.Security.HomeUpdates
import FiveG.Security.HomeCounters
import FiveG.Security.CellularIot
import FiveG.Security.IotResumption
import FiveG.Security.EpsMoves
import FiveG.Security.EpsHandovers
import FiveG.Security.NetworkInterfaces

/-! The rules of 33.501 6.10 to 6.17, 8 and 9 put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def furtherSecuritySubject1 : Subject where
  title := "5G security: the nodes of dual connectivity, and the addition of a secondary node (33.501 6.10.1 and 6.10.2.1), part 1"
  members := [⟨variantsHaveTheirNodes.watch⟩, ⟨ksnIsDerivedForTheSn.watch⟩, ⟨eachCandidateHasItsKsn.watch⟩, ⟨snIsToldTheSecurityOfTheUe.watch⟩, ⟨snIsToldTheUpPolicy.watch⟩, ⟨requestMayTellTheUpDecision.watch⟩, ⟨bearerIdentityIsNotUsedAgain.watch⟩, ⟨exhaustedIdentitiesBringANewKsn.watch⟩, ⟨snSelectsTheAlgorithms.watch⟩, ⟨snAllocatesResources.watch⟩, ⟨snComputesItsRrcKeys.watch⟩, ⟨snMayComputeItsUpKeysThen.watch⟩, ⟨snAppliesTheUpPolicy.watch⟩, ⟨snAnswersWithItsChoice.watch⟩, ⟨snGivesTheUpIndications.watch⟩, ⟨mnPassesTheChoiceToTheUe.watch⟩]
  scenario := securityCourse 1 variantsHaveTheirNodes.respected ++
    securityCourse 2 ksnIsDerivedForTheSn.respected ++
    securityCourse 3 eachCandidateHasItsKsn.respected ++
    securityCourse 4 snIsToldTheSecurityOfTheUe.respected ++
    securityCourse 5 snIsToldTheUpPolicy.respected ++
    securityCourse 6 requestMayTellTheUpDecision.respected ++
    securityCourse 7 bearerIdentityIsNotUsedAgain.respected ++
    securityCourse 8 exhaustedIdentitiesBringANewKsn.respected ++
    securityCourse 9 snSelectsTheAlgorithms.respected ++
    securityCourse 10 snAllocatesResources.respected ++
    securityCourse 11 snComputesItsRrcKeys.respected ++
    securityCourse 12 snMayComputeItsUpKeysThen.respected ++
    securityCourse 13 snAppliesTheUpPolicy.respected ++
    securityCourse 14 snAnswersWithItsChoice.respected ++
    securityCourse 15 snGivesTheUpIndications.respected ++
    securityCourse 16 mnPassesTheChoiceToTheUe.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject2 : Subject where
  title := "5G security: the nodes of dual connectivity, and the addition of a secondary node (33.501 6.10.1 and 6.10.2.1), part 2"
  members := [⟨mnForwardsTheUpIndications.watch⟩, ⟨counterTellsANewKsn.watch⟩, ⟨noCounterWithoutANewKsn.watch⟩, ⟨configurationsOfAnSnShareTheCounter.watch⟩, ⟨rrcSecurityPrecedesTheSn.watch⟩, ⟨ueVerifiesTheReconfiguration.watch⟩, ⟨tamperedReconfigurationIsRefused.watch⟩, ⟨ueComputesTheKsnOfTheCounter.watch⟩, ⟨ueProtectsItsSnTraffic.watch⟩, ⟨mnInformsTheSn.watch⟩, ⟨snMayActivateAtTheCompletion.watch⟩, ⟨snActivatesAtTheRandomAccess.watch⟩]
  scenario := securityCourse 1 mnForwardsTheUpIndications.respected ++
    securityCourse 2 counterTellsANewKsn.respected ++
    securityCourse 3 noCounterWithoutANewKsn.respected ++
    securityCourse 4 configurationsOfAnSnShareTheCounter.respected ++
    securityCourse 5 rrcSecurityPrecedesTheSn.respected ++
    securityCourse 6 ueVerifiesTheReconfiguration.respected ++
    securityCourse 7 tamperedReconfigurationIsRefused.respected ++
    securityCourse 8 ueComputesTheKsnOfTheCounter.respected ++
    securityCourse 9 ueProtectsItsSnTraffic.respected ++
    securityCourse 10 mnInformsTheSn.respected ++
    securityCourse 11 snMayActivateAtTheCompletion.respected ++
    securityCourse 12 snActivatesAtTheRandomAccess.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject3 : Subject where
  title := "5G security: update and deletion of KSN (33.501 6.10.2.2 and 6.10.2.3)"
  members := [⟨snAsksForAKeyUpdate.watch⟩, ⟨ksnFollowsTheKeyOfTheMn.watch⟩, ⟨freshKsnRenewsTheKeys.watch⟩, ⟨mnMayUpdateKsn.watch⟩, ⟨mnUpdateReachesBothSides.watch⟩, ⟨mnAnswersTheKeyUpdate.watch⟩, ⟨snKeysAreDeleted.watch⟩]
  scenario := securityCourse 1 snAsksForAKeyUpdate.respected ++
    securityCourse 2 ksnFollowsTheKeyOfTheMn.respected ++
    securityCourse 3 freshKsnRenewsTheKeys.respected ++
    securityCourse 4 mnMayUpdateKsn.respected ++
    securityCourse 5 mnUpdateReachesBothSides.respected ++
    securityCourse 6 mnAnswersTheKeyUpdate.respected ++
    securityCourse 7 snKeysAreDeleted.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject4 : Subject where
  title := "5G security: the SN Counter (33.501 6.10.3.1)"
  members := [⟨mnKeepsTheSnCounter.watch⟩, ⟨snCounterStartsAtZero.watch⟩, ⟨ksnTakesTheSnCounter.watch⟩, ⟨snCounterIsNotUsedTwice.watch⟩, ⟨snCounterMovesOn.watch⟩, ⟨snCounterSurvivesARelease.watch⟩, ⟨snCounterIsNotResetByARelease.watch⟩, ⟨keyIsRefreshedBeforeTheCounterWraps.watch⟩, ⟨ueMayForgetTheSnCounter.watch⟩]
  scenario := securityCourse 1 mnKeepsTheSnCounter.respected ++
    securityCourse 2 snCounterStartsAtZero.respected ++
    securityCourse 3 ksnTakesTheSnCounter.respected ++
    securityCourse 4 snCounterIsNotUsedTwice.respected ++
    securityCourse 5 snCounterMovesOn.respected ++
    securityCourse 6 snCounterSurvivesARelease.respected ++
    securityCourse 7 snCounterIsNotResetByARelease.respected ++
    securityCourse 8 keyIsRefreshedBeforeTheCounterWraps.respected ++
    securityCourse 9 ueMayForgetTheSnCounter.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject5 : Subject where
  title := "5G security: keys and algorithms of the secondary node (33.501 6.10.3.2 and 6.10.3.3)"
  members := [⟨ksnIsDerivedAsInTheAnnex.watch⟩, ⟨snKeysComeFromKsn.watch⟩, ⟨ksnMayBeDeletedAfterUse.watch⟩, ⟨ksnIsNotDeletedBeforeUse.watch⟩, ⟨mnKnowsBothCapabilities.watch⟩]
  scenario := securityCourse 1 ksnIsDerivedAsInTheAnnex.respected ++
    securityCourse 2 snKeysComeFromKsn.respected ++
    securityCourse 3 ksnMayBeDeletedAfterUse.respected ++
    securityCourse 4 ksnIsNotDeletedBeforeUse.respected ++
    securityCourse 5 mnKnowsBothCapabilities.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject6 : Subject where
  title := "5G security: handover, counter check and radio link failure in dual connectivity (33.501 6.10.5 to 6.10.7)"
  members := [⟨handoverReleasesTheSn.watch⟩, ⟨targetMnRenewsKsn.watch⟩, ⟨snMayAskForACounterCheck.watch⟩, ⟨counterCheckRequestIsComplete.watch⟩, ⟨reestablishmentIsWithTheMn.watch⟩, ⟨reestablishmentReleasesTheSn.watch⟩]
  scenario := securityCourse 1 handoverReleasesTheSn.respected ++
    securityCourse 2 targetMnRenewsKsn.respected ++
    securityCourse 3 snMayAskForACounterCheck.respected ++
    securityCourse 4 counterCheckRequestIsComplete.respected ++
    securityCourse 5 reestablishmentIsWithTheMn.respected ++
    securityCourse 6 reestablishmentReleasesTheSn.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject7 : Subject where
  title := "5G security: subsequent conditional changes of the PSCell: preparation (33.501 6.10.2.4.1 and 6.10.2.4.2)"
  members := [⟨mnMayPrepareSeveralCells.watch⟩, ⟨eachSnHasItsCounterValues.watch⟩, ⟨eachSnHasTheKeysOfItsValues.watch⟩, ⟨eachCandidateIsAsked.watch⟩, ⟨candidatesComeInOneMessage.watch⟩, ⟨largestCounterValueIsKept.watch⟩, ⟨countersAreStored.watch⟩, ⟨newKgnbBringsNewSequences.watch⟩, ⟨oldSequencesAreReplaced.watch⟩, ⟨singleValueMayBeConfigured.watch⟩, ⟨singleValueIsUnique.watch⟩, ⟨singleValueStaysOutOfTheLists.watch⟩]
  scenario := securityCourse 1 mnMayPrepareSeveralCells.respected ++
    securityCourse 2 eachSnHasItsCounterValues.respected ++
    securityCourse 3 eachSnHasTheKeysOfItsValues.respected ++
    securityCourse 4 eachCandidateIsAsked.respected ++
    securityCourse 5 candidatesComeInOneMessage.respected ++
    securityCourse 6 largestCounterValueIsKept.respected ++
    securityCourse 7 countersAreStored.respected ++
    securityCourse 8 newKgnbBringsNewSequences.respected ++
    securityCourse 9 oldSequencesAreReplaced.respected ++
    securityCourse 10 singleValueMayBeConfigured.respected ++
    securityCourse 11 singleValueIsUnique.respected ++
    securityCourse 12 singleValueStaysOutOfTheLists.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject8 : Subject where
  title := "5G security: subsequent conditional changes of the PSCell: access (33.501 6.10.2.4.1, 6.10.2.4.3 and 6.10.2.4.4)"
  members := [⟨ueMaySelectACandidate.watch⟩, ⟨ueExecutesOneCandidate.watch⟩, ⟨selectedConfigurationStaysValid.watch⟩, ⟨ueTakesTheFirstUnusedValue.watch⟩, ⟨ueNamesTheValue.watch⟩, ⟨userKeysComeFromKsn.watch⟩, ⟨ueActivatesTheIndicatedProtection.watch⟩, ⟨mnRelaysTheValue.watch⟩, ⟨snActivatesAtOneOfTheTwo.watch⟩, ⟨snTakesTheFirstUnusedKey.watch⟩, ⟨snTakesTheKeyOfTheValue.watch⟩, ⟨snLooksForAMismatch.watch⟩, ⟨usedKeyIsDeleted.watch⟩, ⟨keyIsKeptUntilTheCheck.watch⟩, ⟨unconfirmedUeIsLetGo.watch⟩]
  scenario := securityCourse 1 ueMaySelectACandidate.respected ++
    securityCourse 2 ueExecutesOneCandidate.respected ++
    securityCourse 3 selectedConfigurationStaysValid.respected ++
    securityCourse 4 ueTakesTheFirstUnusedValue.respected ++
    securityCourse 5 ueNamesTheValue.respected ++
    securityCourse 6 userKeysComeFromKsn.respected ++
    securityCourse 7 ueActivatesTheIndicatedProtection.respected ++
    securityCourse 8 mnRelaysTheValue.respected ++
    securityCourse 9 snActivatesAtOneOfTheTwo.respected ++
    securityCourse 10 snTakesTheFirstUnusedKey.respected ++
    securityCourse 11 snTakesTheKeyOfTheValue.respected ++
    securityCourse 12 snLooksForAMismatch.respected ++
    securityCourse 13 usedKeyIsDeleted.respected ++
    securityCourse 14 keyIsKeptUntilTheCheck.respected ++
    securityCourse 15 unconfirmedUeIsLetGo.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject9 : Subject where
  title := "5G security: traffic between the UE and the secondary node (33.501 6.10.4)"
  members := [⟨snTrafficKeysMayComeAtOnce.watch⟩, ⟨snTrafficHasItsKeys.watch⟩, ⟨snTrafficHasItsMechanism.watch⟩, ⟨splitSessionHasOneProtection.watch⟩, ⟨impossibleIntegrityIsRejected.watch⟩, ⟨protectedSessionStaysAtTheGnb.watch⟩, ⟨unprotectedSessionMayGoToTheNgEnb.watch⟩, ⟨integrityStaysOff.watch⟩, ⟨snIndicatesNoIntegrity.watch⟩, ⟨eachGnbDecidesForItsSessions.watch⟩, ⟨policyDecidesForASupportingUe.watch⟩, ⟨policyDecidesCiphering.watch⟩]
  scenario := securityCourse 1 snTrafficKeysMayComeAtOnce.respected ++
    securityCourse 2 snTrafficHasItsKeys.respected ++
    securityCourse 3 snTrafficHasItsMechanism.respected ++
    securityCourse 4 splitSessionHasOneProtection.respected ++
    securityCourse 5 impossibleIntegrityIsRejected.respected ++
    securityCourse 6 protectedSessionStaysAtTheGnb.respected ++
    securityCourse 7 unprotectedSessionMayGoToTheNgEnb.respected ++
    securityCourse 8 integrityStaysOff.respected ++
    securityCourse 9 snIndicatesNoIntegrity.respected ++
    securityCourse 10 eachGnbDecidesForItsSessions.respected ++
    securityCourse 11 policyDecidesForASupportingUe.respected ++
    securityCourse 12 policyDecidesCiphering.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject10 : Subject where
  title := "5G security: mobility triggered by layer 1 or 2 (33.501 6.17)"
  members := [⟨ltmRequestHoldsTheSecurity.watch⟩, ⟨ltmCandidateAnswers.watch⟩, ⟨ueGetsTheLtmConfigurations.watch⟩, ⟨ltmKeysAreUpdated.watch⟩, ⟨cellSwitchTellsTheNcc.watch⟩, ⟨ueSwitchesWithTheNewKey.watch⟩, ⟨ltmTargetMayCorrectItsSecurity.watch⟩, ⟨ltmConfigurationFollows.watch⟩, ⟨ueFollowsTheLtmConfiguration.watch⟩, ⟨scgLtmIsSecuredLikeScpac.watch⟩, ⟨mcgLtmFollowsTheSingleCase.watch⟩, ⟨ueKeepsTheCounterInMcgLtm.watch⟩, ⟨snDefersEarlyMessages.watch⟩, ⟨snActivatesInMcgLtm.watch⟩]
  scenario := securityCourse 1 ltmRequestHoldsTheSecurity.respected ++
    securityCourse 2 ltmCandidateAnswers.respected ++
    securityCourse 3 ueGetsTheLtmConfigurations.respected ++
    securityCourse 4 ltmKeysAreUpdated.respected ++
    securityCourse 5 cellSwitchTellsTheNcc.respected ++
    securityCourse 6 ueSwitchesWithTheNewKey.respected ++
    securityCourse 7 ltmTargetMayCorrectItsSecurity.respected ++
    securityCourse 8 ltmConfigurationFollows.respected ++
    securityCourse 9 ueFollowsTheLtmConfiguration.respected ++
    securityCourse 10 scgLtmIsSecuredLikeScpac.respected ++
    securityCourse 11 mcgLtmFollowsTheSingleCase.respected ++
    securityCourse 12 ueKeepsTheCounterInMcgLtm.respected ++
    securityCourse 13 snDefersEarlyMessages.respected ++
    securityCourse 14 snActivatesInMcgLtm.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject11 : Subject where
  title := "5G security: re-establishment of the RRC connection: preparation (33.501 6.11)"
  members := [⟨sourceMayPrepareSeveralCells.watch⟩, ⟨preparedKeyIsOfTheCell.watch⟩, ⟨preparationGivesKeysAndTokens.watch⟩, ⟨tokenHasItsInputs.watch⟩, ⟨sourceKeyIsKeptByTheUe.watch⟩, ⟨preparedKeysServeXnOnly.watch⟩]
  scenario := securityCourse 1 sourceMayPrepareSeveralCells.respected ++
    securityCourse 2 preparedKeyIsOfTheCell.respected ++
    securityCourse 3 preparationGivesKeysAndTokens.respected ++
    securityCourse 4 tokenHasItsInputs.respected ++
    securityCourse 5 sourceKeyIsKeptByTheUe.respected ++
    securityCourse 6 preparedKeysServeXnOnly.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject12 : Subject where
  title := "5G security: re-establishment of the RRC connection: request and answer (33.501 6.11), part 1"
  members := [⟨requestHasTheToken.watch⟩, ⟨requestHasNoIntegrity.watch⟩, ⟨preparedGnbChecksTheToken.watch⟩, ⟨unpreparedGnbAsksTheSource.watch⟩, ⟨sourceVerifiesTheReestablishment.watch⟩, ⟨sourceGivesTheContext.watch⟩, ⟨wrongTokenGetsNoContext.watch⟩, ⟨sourceMayLookUpTheTargetCell.watch⟩, ⟨algorithmsOfTheSourceAreChecked.watch⟩, ⟨targetReestablishes.watch⟩, ⟨targetStartsAgain.watch⟩, ⟨targetDoesNotReestablish.watch⟩, ⟨ueSynchronizesItsNh.watch⟩, ⟨ueDerivesAndVerifies.watch⟩, ⟨ueCompletesTheReestablishment.watch⟩, ⟨forgedReestablishmentIsNotCompleted.watch⟩]
  scenario := securityCourse 1 requestHasTheToken.respected ++
    securityCourse 2 requestHasNoIntegrity.respected ++
    securityCourse 3 preparedGnbChecksTheToken.respected ++
    securityCourse 4 unpreparedGnbAsksTheSource.respected ++
    securityCourse 5 sourceVerifiesTheReestablishment.respected ++
    securityCourse 6 sourceGivesTheContext.respected ++
    securityCourse 7 wrongTokenGetsNoContext.respected ++
    securityCourse 8 sourceMayLookUpTheTargetCell.respected ++
    securityCourse 9 algorithmsOfTheSourceAreChecked.respected ++
    securityCourse 10 targetReestablishes.respected ++
    securityCourse 11 targetStartsAgain.respected ++
    securityCourse 12 targetDoesNotReestablish.respected ++
    securityCourse 13 ueSynchronizesItsNh.respected ++
    securityCourse 14 ueDerivesAndVerifies.respected ++
    securityCourse 15 ueCompletesTheReestablishment.respected ++
    securityCourse 16 forgedReestablishmentIsNotCompleted.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject13 : Subject where
  title := "5G security: re-establishment of the RRC connection: request and answer (33.501 6.11), part 2"
  members := [⟨otherBearersComeBackProtected.watch⟩, ⟨setupMeansANewConnection.watch⟩]
  scenario := securityCourse 1 otherBearersComeBackProtected.respected ++
    securityCourse 2 setupMeansANewConnection.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject14 : Subject where
  title := "5G security: check of the PDCP COUNTs (33.501 6.13 and 6.10.6)"
  members := [⟨counterCheckIsOptional.watch⟩, ⟨countsAreMonitored.watch⟩, ⟨noCheckWithoutACriticalValue.watch⟩, ⟨counterCheckGivesTheCounts.watch⟩, ⟨counterCheckIsAnswered.watch⟩, ⟨differentCountsAreTold.watch⟩, ⟨equalCountsAreNotTold.watch⟩, ⟨differenceMayHaveConsequences.watch⟩, ⟨equalCountsEndTheCheck.watch⟩, ⟨equalCountsHaveNoConsequence.watch⟩]
  scenario := securityCourse 1 counterCheckIsOptional.respected ++
    securityCourse 2 countsAreMonitored.respected ++
    securityCourse 3 noCheckWithoutACriticalValue.respected ++
    securityCourse 4 counterCheckGivesTheCounts.respected ++
    securityCourse 5 counterCheckIsAnswered.respected ++
    securityCourse 6 differentCountsAreTold.respected ++
    securityCourse 7 equalCountsAreNotTold.respected ++
    securityCourse 8 differenceMayHaveConsequences.respected ++
    securityCourse 9 equalCountsEndTheCheck.respected ++
    securityCourse 10 equalCountsHaveNoConsequence.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject15 : Subject where
  title := "5G security: the concealed identity, and how it is made (33.501 6.12.1 and 6.12.2)"
  members := [⟨supiGoesAsASuci.watch⟩, ⟨suciUsesTheHomePublicKey.watch⟩, ⟨schemeTakesTheSubscriberPart.watch⟩, ⟨schemeOutputIsTheResult.watch⟩, ⟨routingStaysVisible.watch⟩, ⟨imsiSuciHasItsFields.watch⟩, ⟨naiSuciHasItsParts.watch⟩, ⟨nullSchemeHasItsCases.watch⟩, ⟨missingDataMeanTheNullScheme.watch⟩]
  scenario := securityCourse 1 supiGoesAsASuci.respected ++
    securityCourse 2 suciUsesTheHomePublicKey.respected ++
    securityCourse 3 schemeTakesTheSubscriberPart.respected ++
    securityCourse 4 schemeOutputIsTheResult.respected ++
    securityCourse 5 routingStaysVisible.respected ++
    securityCourse 6 imsiSuciHasItsFields.respected ++
    securityCourse 7 naiSuciHasItsParts.respected ++
    securityCourse 8 nullSchemeHasItsCases.respected ++
    securityCourse 9 missingDataMeanTheNullScheme.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject16 : Subject where
  title := "5G security: where the SUCI goes, and who calculates it (33.501 6.12.2)"
  members := [⟨messageIncludesASuci.watch⟩, ⟨otherMessagesHaveNoSuci.watch⟩, ⟨usimKeepsItsParameters.watch⟩, ⟨meForgetsTheParameters.watch⟩, ⟨schemesAreListedInTheUsim.watch⟩, ⟨usimSchemesAreProprietary.watch⟩, ⟨meReadsTheUsim.watch⟩, ⟨meTakesTheBestScheme.watch⟩]
  scenario := securityCourse 1 messageIncludesASuci.respected ++
    securityCourse 2 otherMessagesHaveNoSuci.respected ++
    securityCourse 3 usimKeepsItsParameters.respected ++
    securityCourse 4 meForgetsTheParameters.respected ++
    securityCourse 5 schemesAreListedInTheUsim.respected ++
    securityCourse 6 usimSchemesAreProprietary.respected ++
    securityCourse 7 meReadsTheUsim.respected ++
    securityCourse 8 meTakesTheBestScheme.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject17 : Subject where
  title := "5G security: temporary identities (33.501 6.12.3)"
  members := [⟨gutiWaitsForNasSecurity.watch⟩, ⟨registrationBringsANewGuti.watch⟩, ⟨periodicUpdateBringsANewGuti.watch⟩, ⟨pagingBringsANewGuti.watch⟩, ⟨tmsiIsUnpredictable.watch⟩, ⟨irntiWaitsForAsSecurity.watch⟩, ⟨inactiveUeGetsANewIrnti.watch⟩]
  scenario := securityCourse 1 gutiWaitsForNasSecurity.respected ++
    securityCourse 2 registrationBringsANewGuti.respected ++
    securityCourse 3 periodicUpdateBringsANewGuti.respected ++
    securityCourse 4 pagingBringsANewGuti.respected ++
    securityCourse 5 tmsiIsUnpredictable.respected ++
    securityCourse 6 irntiWaitsForAsSecurity.respected ++
    securityCourse 7 inactiveUeGetsANewIrnti.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject18 : Subject where
  title := "5G security: identification of a subscriber, and the SIDF (33.501 6.12.4 and 6.12.5)"
  members := [⟨identificationMayBeUsed.watch⟩, ⟨identificationIsUsedWithoutSupi.watch⟩, ⟨knownUeIsNotAsked.watch⟩, ⟨ueAnswersWithAFreshSuci.watch⟩, ⟨freshSucisAreLimited.watch⟩, ⟨amfMayAskForTheSupi.watch⟩, ⟨sidfFindsTheSupi.watch⟩, ⟨sidfServesTheHomeNetworkOnly.watch⟩, ⟨sidfHasAccessRights.watch⟩]
  scenario := securityCourse 1 identificationMayBeUsed.respected ++
    securityCourse 2 identificationIsUsedWithoutSupi.respected ++
    securityCourse 3 knownUeIsNotAsked.respected ++
    securityCourse 4 ueAnswersWithAFreshSuci.respected ++
    securityCourse 5 freshSucisAreLimited.respected ++
    securityCourse 6 amfMayAskForTheSupi.respected ++
    securityCourse 7 sidfFindsTheSupi.respected ++
    securityCourse 8 sidfServesTheHomeNetworkOnly.respected ++
    securityCourse 9 sidfHasAccessRights.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject19 : Subject where
  title := "5G security: steering of roaming: the home network prepares (33.501 6.14.1 and 6.14.2)"
  members := [⟨latestKausfServesTheHome.watch⟩, ⟨steeringListHasOneContent.watch⟩, ⟨visitedAmfRegistersTheUe.watch⟩, ⟨udmObtainsTheSteeringList.watch⟩, ⟨udmMayObtainMoreSteering.watch⟩, ⟨steeringMayBeLeftOut.watch⟩, ⟨udmHasTheSteeringProtected.watch⟩, ⟨udmAsksForTheExpectedSteeringCode.watch⟩, ⟨noExpectedSteeringCodeWithoutAck.watch⟩, ⟨steeringContentMayBeProtected.watch⟩, ⟨steeringContainerNeedsTheAmf.watch⟩, ⟨steeringGoesByNotification.watch⟩, ⟨steeringTakesTheRightService.watch⟩, ⟨steeringSuitsTheAmf.watch⟩, ⟨expectedSteeringCodeIsStored.watch⟩]
  scenario := securityCourse 1 latestKausfServesTheHome.respected ++
    securityCourse 2 steeringListHasOneContent.respected ++
    securityCourse 3 visitedAmfRegistersTheUe.respected ++
    securityCourse 4 udmObtainsTheSteeringList.respected ++
    securityCourse 5 udmMayObtainMoreSteering.respected ++
    securityCourse 6 steeringMayBeLeftOut.respected ++
    securityCourse 7 udmHasTheSteeringProtected.respected ++
    securityCourse 8 udmAsksForTheExpectedSteeringCode.respected ++
    securityCourse 9 noExpectedSteeringCodeWithoutAck.respected ++
    securityCourse 10 steeringContentMayBeProtected.respected ++
    securityCourse 11 steeringContainerNeedsTheAmf.respected ++
    securityCourse 12 steeringGoesByNotification.respected ++
    securityCourse 13 steeringTakesTheRightService.respected ++
    securityCourse 14 steeringSuitsTheAmf.respected ++
    securityCourse 15 expectedSteeringCodeIsStored.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject20 : Subject where
  title := "5G security: steering of roaming: the UE checks and acknowledges (33.501 6.14.2.1 and 6.14.2.2)"
  members := [⟨amfPassesTheSteeringContainer.watch⟩, ⟨steeringTakesTheRightNasMessage.watch⟩, ⟨ueVerifiesTheSteering.watch⟩, ⟨steeringOutcomeIsInStageTwo.watch⟩, ⟨ueAcknowledgesTheSteering.watch⟩, ⟨steeringIsNotAcknowledgedOtherwise.watch⟩, ⟨amfReturnsTheSteeringCode.watch⟩, ⟨udmComparesTheSteeringCode.watch⟩, ⟨counterMayBeRefreshed.watch⟩]
  scenario := securityCourse 1 amfPassesTheSteeringContainer.respected ++
    securityCourse 2 steeringTakesTheRightNasMessage.respected ++
    securityCourse 3 ueVerifiesTheSteering.respected ++
    securityCourse 4 steeringOutcomeIsInStageTwo.respected ++
    securityCourse 5 ueAcknowledgesTheSteering.respected ++
    securityCourse 6 steeringIsNotAcknowledgedOtherwise.respected ++
    securityCourse 7 amfReturnsTheSteeringCode.respected ++
    securityCourse 8 udmComparesTheSteeringCode.respected ++
    securityCourse 9 counterMayBeRefreshed.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject21 : Subject where
  title := "5G security: update of the UE parameters: the home network prepares (33.501 6.15.2.1)"
  members := [⟨updateMayComeAtAnyTime.watch⟩, ⟨updateWaitsForTheRegistration.watch⟩, ⟨usimParametersAreInASecuredPacket.watch⟩, ⟨upuHeaderMayBeProtected.watch⟩, ⟨upuHeaderNeedsAKnownCapability.watch⟩, ⟨unknownCapabilityIsAskedFor.watch⟩, ⟨udmHasTheUpdateProtected.watch⟩, ⟨udmAsksForTheExpectedUpdateCode.watch⟩, ⟨noExpectedUpdateCodeWithoutAck.watch⟩, ⟨updateSuitsTheAmf.watch⟩, ⟨expectedUpdateCodeIsStored.watch⟩]
  scenario := securityCourse 1 updateMayComeAtAnyTime.respected ++
    securityCourse 2 updateWaitsForTheRegistration.respected ++
    securityCourse 3 usimParametersAreInASecuredPacket.respected ++
    securityCourse 4 upuHeaderMayBeProtected.respected ++
    securityCourse 5 upuHeaderNeedsAKnownCapability.respected ++
    securityCourse 6 unknownCapabilityIsAskedFor.respected ++
    securityCourse 7 udmHasTheUpdateProtected.respected ++
    securityCourse 8 udmAsksForTheExpectedUpdateCode.respected ++
    securityCourse 9 noExpectedUpdateCodeWithoutAck.respected ++
    securityCourse 10 updateSuitsTheAmf.respected ++
    securityCourse 11 expectedUpdateCodeIsStored.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject22 : Subject where
  title := "5G security: update of the UE parameters: the UE checks and acknowledges (33.501 6.15.2.1)"
  members := [⟨amfPassesTheUpdate.watch⟩, ⟨ueVerifiesTheUpdate.watch⟩, ⟨verifiedUpdateIsCarriedOut.watch⟩, ⟨unverifiedUpdateIsNotCarriedOut.watch⟩, ⟨protectedUpuHeaderIsUsed.watch⟩, ⟨ueAcknowledgesTheUpdate.watch⟩, ⟨updateIsNotAcknowledgedOtherwise.watch⟩, ⟨amfReturnsTheUpdateCode.watch⟩, ⟨udmComparesTheUpdateCode.watch⟩]
  scenario := securityCourse 1 amfPassesTheUpdate.respected ++
    securityCourse 2 ueVerifiesTheUpdate.respected ++
    securityCourse 3 verifiedUpdateIsCarriedOut.respected ++
    securityCourse 4 unverifiedUpdateIsNotCarriedOut.respected ++
    securityCourse 5 protectedUpuHeaderIsUsed.respected ++
    securityCourse 6 ueAcknowledgesTheUpdate.respected ++
    securityCourse 7 updateIsNotAcknowledgedOtherwise.respected ++
    securityCourse 8 amfReturnsTheUpdateCode.respected ++
    securityCourse 9 udmComparesTheUpdateCode.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject23 : Subject where
  title := "5G security: the counters of steering and of the parameters update (33.501 6.14.2.3 and 6.15.2.2)"
  members := [⟨countersBelongToKausf.watch⟩, ⟨ueCountersStartAtZero.watch⟩, ⟨ausfCountersStartAtOne.watch⟩, ⟨newKausfResumesTheService.watch⟩, ⟨ueStoresItsCounters.watch⟩, ⟨ausfCodeTakesItsCounter.watch⟩, ⟨counterZeroGivesNoCode.watch⟩, ⟨oldCounterIsRefused.watch⟩, ⟨verifiedCounterIsStored.watch⟩, ⟨unverifiedCounterIsNotStored.watch⟩, ⟨ueCodeTakesTheReceivedCounter.watch⟩, ⟨wrappingCounterSuspendsTheService.watch⟩, ⟨suspendedServiceWaitsForANewKey.watch⟩]
  scenario := securityCourse 1 countersBelongToKausf.respected ++
    securityCourse 2 ueCountersStartAtZero.respected ++
    securityCourse 3 ausfCountersStartAtOne.respected ++
    securityCourse 4 newKausfResumesTheService.respected ++
    securityCourse 5 ueStoresItsCounters.respected ++
    securityCourse 6 ausfCodeTakesItsCounter.respected ++
    securityCourse 7 counterZeroGivesNoCode.respected ++
    securityCourse 8 oldCounterIsRefused.respected ++
    securityCourse 9 verifiedCounterIsStored.respected ++
    securityCourse 10 unverifiedCounterIsNotStored.respected ++
    securityCourse 11 ueCodeTakesTheReceivedCounter.respected ++
    securityCourse 12 wrappingCounterSuspendsTheService.respected ++
    securityCourse 13 suspendedServiceWaitsForANewKey.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject24 : Subject where
  title := "5G security: small data over the control plane (33.501 6.16.1.1)"
  members := [⟨smallDataGoInNas.watch⟩, ⟨smallDataAreProtected.watch⟩, ⟨receivedSmallDataAreChecked.watch⟩, ⟨containerLengthIsTheInput.watch⟩, ⟨downlinkSmallDataAreProtected.watch⟩]
  scenario := securityCourse 1 smallDataGoInNas.respected ++
    securityCourse 2 smallDataAreProtected.respected ++
    securityCourse 3 receivedSmallDataAreChecked.respected ++
    securityCourse 4 containerLengthIsTheInput.respected ++
    securityCourse 5 downlinkSmallDataAreProtected.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject25 : Subject where
  title := "5G security: re-establishment without AS security (33.501 6.16.1.2)"
  members := [⟨ueMayReestablishWithoutAs.watch⟩, ⟨nasProtectsTheReestablishment.watch⟩, ⟨asDoesNotProtectTheReestablishment.watch⟩, ⟨nasMacHasItsInputs.watch⟩, ⟨nasMacIsCutInTwo.watch⟩, ⟨reestablishmentRequestNamesTheUe.watch⟩, ⟨ngEnbRelaysTheReestablishment.watch⟩, ⟨amfVerifiesTheReestablishment.watch⟩, ⟨amfAnswersTheReestablishment.watch⟩, ⟨ngEnbPassesTheAnswerOn.watch⟩, ⟨ueRecognisesTheNetwork.watch⟩, ⟨falseNetworkIsNotFollowed.watch⟩]
  scenario := securityCourse 1 ueMayReestablishWithoutAs.respected ++
    securityCourse 2 nasProtectsTheReestablishment.respected ++
    securityCourse 3 asDoesNotProtectTheReestablishment.respected ++
    securityCourse 4 nasMacHasItsInputs.respected ++
    securityCourse 5 nasMacIsCutInTwo.respected ++
    securityCourse 6 reestablishmentRequestNamesTheUe.respected ++
    securityCourse 7 ngEnbRelaysTheReestablishment.respected ++
    securityCourse 8 amfVerifiesTheReestablishment.respected ++
    securityCourse 9 amfAnswersTheReestablishment.respected ++
    securityCourse 10 ngEnbPassesTheAnswerOn.respected ++
    securityCourse 11 ueRecognisesTheNetwork.respected ++
    securityCourse 12 falseNetworkIsNotFollowed.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject26 : Subject where
  title := "5G security: suspension of the RRC connection (33.501 6.16.2.1 and 6.16.2.2)"
  members := [⟨ngEnbMaySuspend.watch⟩, ⟨ueMayResumeAnywhere.watch⟩, ⟨asContextSurvivesTheSuspension.watch⟩, ⟨suspendIsToldToTheAmf.watch⟩, ⟨amfLooksAtItsPolicy.watch⟩, ⟨policyBringsAFreshNh.watch⟩, ⟨noFreshNhAgainstThePolicy.watch⟩, ⟨freshPairReplacesTheOthers.watch⟩, ⟨suspendReleaseIsProtected.watch⟩, ⟨suspendReleaseGivesTheRightNcc.watch⟩, ⟨keysAfterTheSuspendRelease.watch⟩, ⟨ueChecksTheSuspendRelease.watch⟩, ⟨forgedSuspendNccIsNotStored.watch⟩]
  scenario := securityCourse 1 ngEnbMaySuspend.respected ++
    securityCourse 2 ueMayResumeAnywhere.respected ++
    securityCourse 3 asContextSurvivesTheSuspension.respected ++
    securityCourse 4 suspendIsToldToTheAmf.respected ++
    securityCourse 5 amfLooksAtItsPolicy.respected ++
    securityCourse 6 policyBringsAFreshNh.respected ++
    securityCourse 7 noFreshNhAgainstThePolicy.respected ++
    securityCourse 8 freshPairReplacesTheOthers.respected ++
    securityCourse 9 suspendReleaseIsProtected.respected ++
    securityCourse 10 suspendReleaseGivesTheRightNcc.respected ++
    securityCourse 11 keysAfterTheSuspendRelease.respected ++
    securityCourse 12 ueChecksTheSuspendRelease.respected ++
    securityCourse 13 forgedSuspendNccIsNotStored.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject27 : Subject where
  title := "5G security: resumption by the User Plane CIoT 5GS Optimisation: the request (33.501 6.16.2.3)"
  members := [⟨iotResumeNamesTheContext.watch⟩, ⟨iotResumeHasNoIntegrity.watch⟩, ⟨shortResumeMacHasItsInputs.watch⟩, ⟨iotKeysAreRenewed.watch⟩, ⟨iotUserKeysAreOptional.watch⟩, ⟨iotTargetAsksTheSource.watch⟩, ⟨iotSourceChecksTheToken.watch⟩, ⟨iotSourceGivesTheContext.watch⟩, ⟨iotWrongTokenGetsNoContext.watch⟩, ⟨iotSourceMayLookUpTheCell.watch⟩]
  scenario := securityCourse 1 iotResumeNamesTheContext.respected ++
    securityCourse 2 iotResumeHasNoIntegrity.respected ++
    securityCourse 3 shortResumeMacHasItsInputs.respected ++
    securityCourse 4 iotKeysAreRenewed.respected ++
    securityCourse 5 iotUserKeysAreOptional.respected ++
    securityCourse 6 iotTargetAsksTheSource.respected ++
    securityCourse 7 iotSourceChecksTheToken.respected ++
    securityCourse 8 iotSourceGivesTheContext.respected ++
    securityCourse 9 iotWrongTokenGetsNoContext.respected ++
    securityCourse 10 iotSourceMayLookUpTheCell.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject28 : Subject where
  title := "5G security: resumption by the User Plane CIoT 5GS Optimisation: the answer (33.501 6.16.2.3)"
  members := [⟨iotTargetChecksTheAlgorithms.watch⟩, ⟨iotTargetFallsBack.watch⟩, ⟨iotTargetResumes.watch⟩, ⟨iotFallbackIsNoResumption.watch⟩, ⟨iotUserProtectionContinues.watch⟩, ⟨iotUeChecksTheResume.watch⟩, ⟨iotUeCompletesTheResume.watch⟩, ⟨forgedIotResumeIsNotCompleted.watch⟩, ⟨iotRejectDropsTheNewKeys.watch⟩, ⟨iotResumeReachesTheAmf.watch⟩, ⟨iotPathSwitchIsVerified.watch⟩, ⟨earlyDataAreCiphered.watch⟩]
  scenario := securityCourse 1 iotTargetChecksTheAlgorithms.respected ++
    securityCourse 2 iotTargetFallsBack.respected ++
    securityCourse 3 iotTargetResumes.respected ++
    securityCourse 4 iotFallbackIsNoResumption.respected ++
    securityCourse 5 iotUserProtectionContinues.respected ++
    securityCourse 6 iotUeChecksTheResume.respected ++
    securityCourse 7 iotUeCompletesTheResume.respected ++
    securityCourse 8 forgedIotResumeIsNotCompleted.respected ++
    securityCourse 9 iotRejectDropsTheNewKeys.respected ++
    securityCourse 10 iotResumeReachesTheAmf.respected ++
    securityCourse 11 iotPathSwitchIsVerified.respected ++
    securityCourse 12 earlyDataAreCiphered.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject29 : Subject where
  title := "5G security: resumption at the same ng-eNB, non-IP data, and redirection to EPS (33.501 6.16.2.4 to 6.16.4)"
  members := [⟨sameNodeStillRenewsTheKey.watch⟩, ⟨receivedPairMayServeLater.watch⟩, ⟨niddUsesTls.watch⟩, ⟨amfMayRedirectToEps.watch⟩, ⟨redirectionNeedsNasSecurity.watch⟩, ⟨forgedRedirectionIsIgnored.watch⟩]
  scenario := securityCourse 1 sameNodeStillRenewsTheKey.respected ++
    securityCourse 2 receivedPairMayServeLater.respected ++
    securityCourse 3 niddUsesTls.respected ++
    securityCourse 4 amfMayRedirectToEps.respected ++
    securityCourse 5 redirectionNeedsNasSecurity.respected ++
    securityCourse 6 forgedRedirectionIsIgnored.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject30 : Subject where
  title := "5G security: interworking with EPS in general, and without N26 (33.501 8.1 and 8.7)"
  members := [⟨dualModeKeepsTwoContexts.watch⟩, ⟨singleModeFollowsTheClause.watch⟩, ⟨udmMayAuthenticateAfterAMove.watch⟩, ⟨ownContextServesWithoutN26.watch⟩]
  scenario := securityCourse 1 dualModeKeepsTwoContexts.respected ++
    securityCourse 2 singleModeFollowsTheClause.respected ++
    securityCourse 3 udmMayAuthenticateAfterAMove.respected ++
    securityCourse 4 ownContextServesWithoutN26.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject31 : Subject where
  title := "5G security: idle mode mobility from EPS to the 5G system: the request (33.501 8.2)"
  members := [⟨nativeContextReturnsFromEps.watch⟩, ⟨epsRegistrationNamesItsContexts.watch⟩, ⟨currentContextProtectsTheRequest.watch⟩, ⟨requestWithoutContextIsPlain.watch⟩, ⟨requestHoldsTheEpsRequest.watch⟩]
  scenario := securityCourse 1 nativeContextReturnsFromEps.respected ++
    securityCourse 2 epsRegistrationNamesItsContexts.respected ++
    securityCourse 3 currentContextProtectsTheRequest.respected ++
    securityCourse 4 requestWithoutContextIsPlain.respected ++
    securityCourse 5 requestHoldsTheEpsRequest.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject32 : Subject where
  title := "5G security: idle mode mobility from EPS to the 5G system: the network (33.501 8.2)"
  members := [⟨amfAsksTheMme.watch⟩, ⟨amfVerifiesWithTheNativeContext.watch⟩, ⟨unverifiedRequestIsUnprotected.watch⟩, ⟨amfMayMapOrAuthenticate.watch⟩, ⟨verifiedRequestIsNotMapped.watch⟩, ⟨homeMayAskForTheAuthentication.watch⟩, ⟨mmeVerifiesTheRequest.watch⟩, ⟨mmeGivesNothingOtherwise.watch⟩, ⟨mappedContextIsSetUp.watch⟩, ⟨mappedContextIsToldToTheUe.watch⟩, ⟨newContextNeedsACommand.watch⟩, ⟨unchangedContextMayGoOn.watch⟩, ⟨changedContextDoesNotGoOn.watch⟩, ⟨ueMapsItsContext.watch⟩, ⟨acceptHasTheRightContext.watch⟩, ⟨initialKgnbAfterTheMove.watch⟩]
  scenario := securityCourse 1 amfAsksTheMme.respected ++
    securityCourse 2 amfVerifiesWithTheNativeContext.respected ++
    securityCourse 3 unverifiedRequestIsUnprotected.respected ++
    securityCourse 4 amfMayMapOrAuthenticate.respected ++
    securityCourse 5 verifiedRequestIsNotMapped.respected ++
    securityCourse 6 homeMayAskForTheAuthentication.respected ++
    securityCourse 7 mmeVerifiesTheRequest.respected ++
    securityCourse 8 mmeGivesNothingOtherwise.respected ++
    securityCourse 9 mappedContextIsSetUp.respected ++
    securityCourse 10 mappedContextIsToldToTheUe.respected ++
    securityCourse 11 newContextNeedsACommand.respected ++
    securityCourse 12 unchangedContextMayGoOn.respected ++
    securityCourse 13 changedContextDoesNotGoOn.respected ++
    securityCourse 14 ueMapsItsContext.respected ++
    securityCourse 15 acceptHasTheRightContext.respected ++
    securityCourse 16 initialKgnbAfterTheMove.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject33 : Subject where
  title := "5G security: idle mode mobility from the 5G system to EPS (33.501 8.5)"
  members := [⟨tauNamesTheFiveGContext.watch⟩, ⟨tauIsProtectedLikeFiveGNas.watch⟩, ⟨ueMapsToEpsAtOnce.watch⟩, ⟨mmeForwardsTheRequest.watch⟩, ⟨amfVerifiesTheTau.watch⟩, ⟨amfGivesAMappedContext.watch⟩, ⟨wrongTauGetsNoContext.watch⟩, ⟨fiveGParametersStayInside.watch⟩, ⟨mmeComparesTheAlgorithms.watch⟩, ⟨mmeChangesTheAlgorithms.watch⟩, ⟨mmeKeepsTheAlgorithms.watch⟩, ⟨newAlgorithmsBringNewKeys.watch⟩, ⟨mappedContextEndsInEps.watch⟩]
  scenario := securityCourse 1 tauNamesTheFiveGContext.respected ++
    securityCourse 2 tauIsProtectedLikeFiveGNas.respected ++
    securityCourse 3 ueMapsToEpsAtOnce.respected ++
    securityCourse 4 mmeForwardsTheRequest.respected ++
    securityCourse 5 amfVerifiesTheTau.respected ++
    securityCourse 6 amfGivesAMappedContext.respected ++
    securityCourse 7 wrongTauGetsNoContext.respected ++
    securityCourse 8 fiveGParametersStayInside.respected ++
    securityCourse 9 mmeComparesTheAlgorithms.respected ++
    securityCourse 10 mmeChangesTheAlgorithms.respected ++
    securityCourse 11 mmeKeepsTheAlgorithms.respected ++
    securityCourse 12 newAlgorithmsBringNewKeys.respected ++
    securityCourse 13 mappedContextEndsInEps.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject34 : Subject where
  title := "5G security: mapping of security contexts (33.501 8.6)"
  members := [⟨epsKeyIsMapped.watch⟩, ⟨epsContextIsMapped.watch⟩, ⟨fiveGKeyIsMapped.watch⟩, ⟨fiveGContextIsMapped.watch⟩]
  scenario := securityCourse 1 epsKeyIsMapped.respected ++
    securityCourse 2 epsContextIsMapped.respected ++
    securityCourse 3 fiveGKeyIsMapped.respected ++
    securityCourse 4 fiveGContextIsMapped.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject35 : Subject where
  title := "5G security: handover from the 5G system to EPS: the network (33.501 8.3.2)"
  members := [⟨ranAsksForTheHandover.watch⟩, ⟨amfPreparesAMappedContext.watch⟩, ⟨amfPreparesTheRadioKeys.watch⟩, ⟨amfTransfersTheMappedContext.watch⟩, ⟨nrCapabilitiesMayGoAlong.watch⟩, ⟨mmeTakesTheMappedContext.watch⟩, ⟨enbSelectsForTheUe.watch⟩, ⟨mmeReturnsTheContainer.watch⟩, ⟨commandTellsTheDownlinkCount.watch⟩]
  scenario := securityCourse 1 ranAsksForTheHandover.respected ++
    securityCourse 2 amfPreparesAMappedContext.respected ++
    securityCourse 3 amfPreparesTheRadioKeys.respected ++
    securityCourse 4 amfTransfersTheMappedContext.respected ++
    securityCourse 5 nrCapabilitiesMayGoAlong.respected ++
    securityCourse 6 mmeTakesTheMappedContext.respected ++
    securityCourse 7 enbSelectsForTheUe.respected ++
    securityCourse 8 mmeReturnsTheContainer.respected ++
    securityCourse 9 commandTellsTheDownlinkCount.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject36 : Subject where
  title := "5G security: handover from the 5G system to EPS: the UE (33.501 8.3.2)"
  members := [⟨ueEstimatesTheCount.watch⟩, ⟨ueDerivesTheMappedEpsKeys.watch⟩, ⟨oldCountGivesNoKey.watch⟩, ⟨ueDerivesTheLteRadioKeys.watch⟩, ⟨mappedEpsContextIsUsedAtOnce.watch⟩, ⟨epsHandoverEndsProtected.watch⟩]
  scenario := securityCourse 1 ueEstimatesTheCount.respected ++
    securityCourse 2 ueDerivesTheMappedEpsKeys.respected ++
    securityCourse 3 oldCountGivesNoKey.respected ++
    securityCourse 4 ueDerivesTheLteRadioKeys.respected ++
    securityCourse 5 mappedEpsContextIsUsedAtOnce.respected ++
    securityCourse 6 epsHandoverEndsProtected.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject37 : Subject where
  title := "5G security: handover from EPS to the 5G system: the AMF (33.501 8.4.2)"
  members := [⟨enbAsksForTheHandover.watch⟩, ⟨mmeTransfersItsContext.watch⟩, ⟨amfMapsTheEpsContext.watch⟩, ⟨amfSelectsFiveGAlgorithms.watch⟩, ⟨amfAssumesADefaultSet.watch⟩, ⟨amfDerivesATemporaryKgnb.watch⟩, ⟨containerTellsTheUe.watch⟩, ⟨requestGivesTheTemporaryKey.watch⟩]
  scenario := securityCourse 1 enbAsksForTheHandover.respected ++
    securityCourse 2 mmeTransfersItsContext.respected ++
    securityCourse 3 amfMapsTheEpsContext.respected ++
    securityCourse 4 amfSelectsFiveGAlgorithms.respected ++
    securityCourse 5 amfAssumesADefaultSet.respected ++
    securityCourse 6 amfDerivesATemporaryKgnb.respected ++
    securityCourse 7 containerTellsTheUe.respected ++
    securityCourse 8 requestGivesTheTemporaryKey.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject38 : Subject where
  title := "5G security: handover from EPS to the 5G system: the radio network and the UE (33.501 8.4.2)"
  members := [⟨targetDerivesItsKeys.watch⟩, ⟨targetAnswersWithAContainer.watch⟩, ⟨securityParametersReachTheUe.watch⟩, ⟨ueMapsToFiveG.watch⟩, ⟨mappedContextBecomesCurrent.watch⟩, ⟨wrongMacAbortsTheHandover.watch⟩, ⟨wrongMacGivesNoContext.watch⟩, ⟨fiveGHandoverEndsProtected.watch⟩]
  scenario := securityCourse 1 targetDerivesItsKeys.respected ++
    securityCourse 2 targetAnswersWithAContainer.respected ++
    securityCourse 3 securityParametersReachTheUe.respected ++
    securityCourse 4 ueMapsToFiveG.respected ++
    securityCourse 5 mappedContextBecomesCurrent.respected ++
    securityCourse 6 wrongMacAbortsTheHandover.respected ++
    securityCourse 7 wrongMacGivesNoContext.respected ++
    securityCourse 8 fiveGHandoverEndsProtected.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject39 : Subject where
  title := "5G security: registration after a handover from EPS (33.501 8.4.2)"
  members := [⟨ueNamesItsNativeContext.watch⟩, ⟨amfFetchesTheNativeContext.watch⟩, ⟨unvalidatedUeIsNotVouchedFor.watch⟩, ⟨nativeContextComesByCommand.watch⟩, ⟨withoutNativeContextAuthenticate.watch⟩, ⟨oldAmfTrustsTheValidation.watch⟩, ⟨failedHandoverDeletesTheContext.watch⟩, ⟨failedHandoverContextIsNotUsed.watch⟩]
  scenario := securityCourse 1 ueNamesItsNativeContext.respected ++
    securityCourse 2 amfFetchesTheNativeContext.respected ++
    securityCourse 3 unvalidatedUeIsNotVouchedFor.respected ++
    securityCourse 4 nativeContextComesByCommand.respected ++
    securityCourse 5 withoutNativeContextAuthenticate.respected ++
    securityCourse 6 oldAmfTrustsTheValidation.respected ++
    securityCourse 7 failedHandoverDeletesTheContext.respected ++
    securityCourse 8 failedHandoverContextIsNotUsed.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject40 : Subject where
  title := "5G security: IPsec and IKEv2 (33.501 9.1)"
  members := [⟨signallingMayUseNds.watch⟩, ⟨ipsecFollowsItsProfiles.watch⟩, ⟨transportModeIsOptional.watch⟩, ⟨trafficClassesHaveTheirSas.watch⟩]
  scenario := securityCourse 1 signallingMayUseNds.respected ++
    securityCourse 2 ipsecFollowsItsProfiles.respected ++
    securityCourse 3 transportModeIsOptional.respected ++
    securityCourse 4 trafficClassesHaveTheirSas.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject41 : Subject where
  title := "5G security: protection of each interface (33.501 9.2 to 9.4, 9.8 to 9.10)"
  members := [⟨interfacesAreProtected.watch⟩, ⟨radioNodesHaveIpsec.watch⟩, ⟨coreSideHasIpsec.watch⟩, ⟨splitNodesHaveIpsec.watch⟩, ⟨dtlsIsSupported.watch⟩, ⟨dtlsGivesEachProtection.watch⟩, ⟨interfaceEndsAuthenticateEachOther.watch⟩, ⟨gatewayMayEndTheTunnel.watch⟩, ⟨ipsecIsUsedInTheCore.watch⟩]
  scenario := securityCourse 1 interfacesAreProtected.respected ++
    securityCourse 2 radioNodesHaveIpsec.respected ++
    securityCourse 3 coreSideHasIpsec.respected ++
    securityCourse 4 splitNodesHaveIpsec.respected ++
    securityCourse 5 dtlsIsSupported.respected ++
    securityCourse 6 dtlsGivesEachProtection.respected ++
    securityCourse 7 interfaceEndsAuthenticateEachOther.respected ++
    securityCourse 8 gatewayMayEndTheTunnel.respected ++
    securityCourse 9 ipsecIsUsedInTheCore.respected
  together := Or.inr (by decide +kernel)

def furtherSecuritySubject42 : Subject where
  title := "5G security: interfaces based on DIAMETER or GTP (33.501 9.5)"
  members := [⟨legacyInterfacesSupportNds.watch⟩, ⟨legacyTlsFollowsTheProfile.watch⟩, ⟨oldDiameterSuitesAreGone.watch⟩]
  scenario := securityCourse 1 legacyInterfacesSupportNds.respected ++
    securityCourse 2 legacyTlsFollowsTheProfile.respected ++
    securityCourse 3 oldDiameterSuitesAreGone.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
