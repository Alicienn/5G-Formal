import FiveG.Ngap.MobilityScenarios

/-! The subjects of the mobility of the UE (38.413 8.4), each with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def handoverSubject : Subject where
  title := "NGAP: handover"
  members := [⟨actsOnContextRequest.watch⟩, ⟨actsOnMobility.watch⟩, ⟨shouldActOnContext.watch⟩, ⟨releaseNamesTheConnection.watch⟩, ⟨sentOnItsOccasion.watch⟩,
    ⟨mdtConfigurationFitsNode.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨reportsRrcTransitions.watch⟩, ⟨reportsTheCurrentState.watch⟩, ⟨storesFlowIes.watch⟩,
    ⟨usesFlowIes.watch⟩, ⟨storesUeIes.watch⟩, ⟨usesUeIes.watch⟩, ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩,
    ⟨smfUsesIes.watch⟩, ⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩,
    ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩, ⟨carriesTheIdentifier.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩,
    ⟨indicatesWhatIsSo.watch⟩, ⟨encodesForTheTarget.watch⟩, ⟨includesWhatItHas.watch⟩, ⟨listsWhatIsDue.watch⟩, ⟨includesWhatIsDue.watch⟩,
    ⟨mayIncludeOrOmit.watch⟩, ⟨givesTheStatusOfEachDrb.watch⟩, ⟨answersOnIeSupport.watch⟩, ⟨onePreparationAtATime.watch⟩, ⟨acknowledgesAfterAllocation.watch⟩,
    ⟨knowsActiveMbsSessions.watch⟩, ⟨notifiesTheArrival.watch⟩, ⟨informsTheSource.watch⟩, ⟨sendsStatusWhenFrozen.watch⟩, ⟨sendsEarlyStatusInItsCase.watch⟩,
    ⟨dropsPacketsBelowTheCount.watch⟩, ⟨cagOnlyWithAllowedList.watch⟩, ⟨notifiesPreferredProtection.watch⟩, ⟨reportsEachResult.watch⟩, ⟨reportsTheTrueResult.watch⟩,
    ⟨reportsItsEndpoint.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨givesPreciseCause.watch⟩, ⟨failedSessionHasACause.watch⟩, ⟨reportsSecondaryNode.watch⟩,
    ⟨amfTransfersToSmf.watch⟩]
  scenario := handoverScenario
  together := Or.inr (by decide +kernel)

def refusalSubject : Subject where
  title := "NGAP: handovers that are refused, cancelled or between systems"
  members := [⟨actsOnMobility.watch⟩, ⟨amfActsAsDefined.watch⟩, ⟨noCommonAlgorithmFails.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨storesUeIes.watch⟩,
    ⟨usesUeIes.watch⟩, ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩,
    ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩, ⟨carriesTheIdentifier.watch⟩,
    ⟨respondsToARequest.watch⟩, ⟨concernsEstablishedSessions.watch⟩, ⟨answersTheRequest.watch⟩, ⟨indicatesWhatIsSo.watch⟩, ⟨encodesForTheTarget.watch⟩,
    ⟨includesWhatItHas.watch⟩, ⟨includesWhatIsDue.watch⟩, ⟨mayIncludeOrOmit.watch⟩, ⟨answersOnIeSupport.watch⟩, ⟨onePreparationAtATime.watch⟩,
    ⟨choosesBetweenProcedures.watch⟩, ⟨cancelsAtExpiry.watch⟩, ⟨rejectsImpossibleHandover.watch⟩, ⟨noListMeansNoRestriction.watch⟩, ⟨closesInterruptedProcedure.watch⟩,
    ⟨reportsEachResult.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨failedSessionHasACause.watch⟩]
  scenario := refusalScenario
  together := Or.inr (by decide +kernel)

def pathSwitchSubject : Subject where
  title := "NGAP: path switch"
  members := [⟨notifiesInTheRightList.watch⟩, ⟨actsOnContextRequest.watch⟩, ⟨actsOnMobility.watch⟩, ⟨amfActsAsDefined.watch⟩, ⟨shouldActOnContext.watch⟩,
    ⟨sentOnItsOccasion.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨reportsRrcTransitions.watch⟩, ⟨stopsReporting.watch⟩, ⟨reportsStateAfterPathSwitch.watch⟩,
    ⟨reportsTheCurrentState.watch⟩, ⟨mayStartProcedure.watch⟩, ⟨storesSessionIes.watch⟩, ⟨usesSessionIes.watch⟩, ⟨storesUeIes.watch⟩,
    ⟨usesUeIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨smfUsesIes.watch⟩, ⟨smfTakesNewValues.watch⟩, ⟨smfMayUseIes.watch⟩,
    ⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩,
    ⟨carriesTheIdentifier.watch⟩, ⟨respondsToARequest.watch⟩, ⟨concernsEstablishedSessions.watch⟩, ⟨includesWhatItHas.watch⟩, ⟨listsWhatIsDue.watch⟩,
    ⟨includesWhatIsDue.watch⟩, ⟨mayIncludeOrOmit.watch⟩, ⟨repeatedSessionFailsPathSwitch.watch⟩, ⟨notifiesRefusedParameters.watch⟩, ⟨contradictoryNssaiFails.watch⟩,
    ⟨givesAppropriateCause.watch⟩, ⟨failedSessionHasACause.watch⟩, ⟨amfTransfersToSmf.watch⟩]
  scenario := pathSwitchScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
