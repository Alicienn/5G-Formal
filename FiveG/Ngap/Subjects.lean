import FiveG.Ngap.Scenarios

/-! The subjects of NGAP (38.413), each with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def setupSubject : Subject where
  title := "NGAP: PDU session setup"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨criticalityAsAssigned.watch⟩, ⟨containersHoldTheirContent.watch⟩,
    ⟨usesUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩, ⟨storesSessionIes.watch⟩, ⟨usesSessionIes.watch⟩,
    ⟨commonNetworkInstancePrevails.watch⟩, ⟨storesFlowIes.watch⟩, ⟨usesFlowIes.watch⟩, ⟨storesUeIes.watch⟩, ⟨usesUeIes.watch⟩,
    ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨smfUsesIes.watch⟩, ⟨listsEverySessionAsked.watch⟩, ⟨sendsUeAmbrOnce.watch⟩,
    ⟨executesTheRequest.watch⟩, ⟨allocatesOrFreesResources.watch⟩, ⟨establishesADrb.watch⟩, ⟨acceptedFlowHasADrb.watch⟩, ⟨passesNasOfSession.watch⟩,
    ⟨withholdsNasOfFailedSession.watch⟩, ⟨passesNasOfRequest.watch⟩, ⟨mayAllocateFurtherBearer.watch⟩, ⟨reportsFlowsOfFurtherBearer.watch⟩, ⟨smfTakesBackUnusedProposal.watch⟩,
    ⟨mayCompressEthernet.watch⟩, ⟨neverCompressesUnstructured.watch⟩, ⟨performsRequiredProtection.watch⟩, ⟨performsPreferredProtection.watch⟩, ⟨omitsUnneededProtection.watch⟩,
    ⟨rejectsImpossibleProtection.watch⟩, ⟨notifiesPreferredProtection.watch⟩, ⟨ngEnbFollows33501.watch⟩, ⟨mayAcceptWithAlternatives.watch⟩, ⟨acceptsOnlyWhatItFulfils.watch⟩,
    ⟨indicatesTheSetFulfilled.watch⟩, ⟨mayTriggerPreemption.watch⟩, ⟨triggersPreemptionOnlyIfAllowed.watch⟩, ⟨includesOnlyPreemptable.watch⟩, ⟨lastRetentionValuesPrevail.watch⟩,
    ⟨preemptsLowerPriorityFirst.watch⟩, ⟨mayPreemptAnyUe.watch⟩, ⟨initiatesImsVoiceFallback.watch⟩, ⟨mayInterruptForHandover.watch⟩, ⟨closesInterruptedProcedure.watch⟩,
    ⟨reportsEachResult.watch⟩, ⟨reportsTheTrueResult.watch⟩, ⟨reportsItsEndpoint.watch⟩, ⟨wrongSessionFails.watch⟩, ⟨givesAppropriateCause.watch⟩,
    ⟨givesPreciseCause.watch⟩, ⟨failedSessionHasACause.watch⟩, ⟨reportsImsVoiceFallback.watch⟩, ⟨includesTheReplyDue.watch⟩, ⟨mayReportAnDelayBudget.watch⟩,
    ⟨reportsSecondaryNode.watch⟩, ⟨reportsUserLocation.watch⟩, ⟨amfTransfersToSmf.watch⟩]
  scenario := setupScenario
  together := Or.inr (by decide +kernel)

def modifySubject : Subject where
  title := "NGAP: PDU session modification and release"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩,
    ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩, ⟨storesSessionIes.watch⟩, ⟨replacesSnssai.watch⟩, ⟨usesSessionIes.watch⟩,
    ⟨overwritesFlowItem.watch⟩, ⟨usesFlowIes.watch⟩, ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨smfUsesIes.watch⟩,
    ⟨smfTakesNewValues.watch⟩, ⟨listsEverySessionAsked.watch⟩, ⟨executesTheRequest.watch⟩, ⟨allocatesOrFreesResources.watch⟩, ⟨releasesOnceDespiteDuplicates.watch⟩,
    ⟨preparedForNewSetup.watch⟩, ⟨acceptedFlowHasADrb.watch⟩, ⟨releasedFlowLeavesItsDrb.watch⟩, ⟨modifiedFlowMayKeepItsDrb.watch⟩, ⟨mayChangeConfiguration.watch⟩,
    ⟨passesNasOfSession.watch⟩, ⟨withholdsNasOfFailedSession.watch⟩, ⟨passesNasOfRequest.watch⟩, ⟨mayAllocateFurtherBearer.watch⟩, ⟨reportsRedundantEndpoint.watch⟩,
    ⟨reportsEachResult.watch⟩, ⟨reportsTheTrueResult.watch⟩, ⟨wrongSessionFails.watch⟩, ⟨wrongFlowFails.watch⟩, ⟨keepsFlowInBothLists.watch⟩,
    ⟨givesAppropriateCause.watch⟩, ⟨failedSessionHasACause.watch⟩, ⟨includesTheReplyDue.watch⟩, ⟨reportsUserLocation.watch⟩, ⟨amfTransfersToSmf.watch⟩,
    ⟨stopsRedundantTransmission.watch⟩, ⟨updatesUplinkEndpoint.watch⟩, ⟨mayIndicateMapping.watch⟩, ⟨reactsToTunnelFailure.watch⟩, ⟨reportsFailureDecision.watch⟩,
    ⟨carriesOutFailureDecision.watch⟩, ⟨updatesOnlyMaximumRates.watch⟩, ⟨fallsBackToConfiguration.watch⟩, ⟨notifiesReleasedSession.watch⟩]
  scenario := modifyScenario
  together := Or.inr (by decide +kernel)

def notifySubject : Subject where
  title := "NGAP: PDU session notification and modification indication"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩,
    ⟨respondsToARequest.watch⟩, ⟨concernsEstablishedSessions.watch⟩, ⟨answersTheRequest.watch⟩, ⟨amfUsesIes.watch⟩, ⟨smfUsesIes.watch⟩,
    ⟨smfTakesNewValues.watch⟩, ⟨reportsEachResult.watch⟩, ⟨reportsTheTrueResult.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨failedSessionHasACause.watch⟩,
    ⟨reportsUserLocation.watch⟩, ⟨amfTransfersToSmf.watch⟩, ⟨emptyBearerIsRemoved.watch⟩, ⟨notifiesInTheRightList.watch⟩, ⟨notifiesOnlyWithNotificationControl.watch⟩,
    ⟨mayAddToNotification.watch⟩, ⟨notifiesReleasedSession.watch⟩, ⟨smfNormallyReacts.watch⟩, ⟨smfConfirmsUplinkAddress.watch⟩, ⟨smfMayConfirmFurtherAddresses.watch⟩,
    ⟨indicatesBearersWithFlows.watch⟩, ⟨releasesOrKeepsAfterRefusal.watch⟩, ⟨proceedsWithIndication.watch⟩]
  scenario := notifyScenario
  together := Or.inr (by decide +kernel)

def nasSubject : Subject where
  title := "NGAP: transport of NAS messages"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨containersHoldTheirContent.watch⟩,
    ⟨indicationsAreTrue.watch⟩, ⟨storesUeIes.watch⟩, ⟨coverageRestrictionPrevails.watch⟩, ⟨usesUeIes.watch⟩, ⟨extendedOldAmfPrevails.watch⟩,
    ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨sendsUeAmbrOnce.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨passesNasUnchanged.watch⟩,
    ⟨forwardsNasInTheRightMessage.watch⟩, ⟨usesNasTransportWhenItApplies.watch⟩, ⟨allocatesUniqueIdentifier.watch⟩, ⟨establishesConnectionByDownlinkNas.watch⟩, ⟨includesWhatTheRadioGave.watch⟩,
    ⟨indicatesSelectedNetwork.watch⟩, ⟨startsTheProcedureAsked.watch⟩, ⟨missingTmsiFails.watch⟩, ⟨contradictoryNssaiFails.watch⟩, ⟨noListMeansNoRestriction.watch⟩,
    ⟨cagOnlyWithAllowedList.watch⟩, ⟨reportsNonDelivery.watch⟩, ⟨reportsOnlyReceivedNas.watch⟩, ⟨reroutesToTheAmfSet.watch⟩, ⟨reroutesTheSameMessage.watch⟩,
    ⟨propagatesInReroutedMessage.watch⟩, ⟨amfSetIdOnlyWhenRerouted.watch⟩]
  scenario := nasScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
