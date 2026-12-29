import FiveG.Ngap.ContextScenarios

/-! The subjects of the UE context (38.413 8.3), each with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def contextSubject : Subject where
  title := "NGAP: Initial Context Setup"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨containersHoldTheirContent.watch⟩,
    ⟨indicationsAreTrue.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩, ⟨usesSessionIes.watch⟩,
    ⟨storesFlowIes.watch⟩, ⟨usesFlowIes.watch⟩, ⟨storesUeIes.watch⟩, ⟨coverageRestrictionPrevails.watch⟩, ⟨usesUeIes.watch⟩,
    ⟨extendedOldAmfPrevails.watch⟩, ⟨ignoresContextIes.watch⟩, ⟨mayUseIes.watch⟩, ⟨passesNasOfRequest.watch⟩, ⟨reportsEachResult.watch⟩,
    ⟨reportsTheTrueResult.watch⟩, ⟨amfTransfersToSmf.watch⟩, ⟨passesNasUnchanged.watch⟩, ⟨forwardsNasInTheRightMessage.watch⟩, ⟨usesNasTransportWhenItApplies.watch⟩,
    ⟨allocatesUniqueIdentifier.watch⟩, ⟨establishesConnectionByDownlinkNas.watch⟩, ⟨contradictoryNssaiFails.watch⟩, ⟨noListMeansNoRestriction.watch⟩, ⟨cagOnlyWithAllowedList.watch⟩,
    ⟨actsOnContextRequest.watch⟩, ⟨shouldActOnContext.watch⟩, ⟨mayActOnContext.watch⟩, ⟨setupHasWhatIsDue.watch⟩, ⟨mdtConfigurationFitsNode.watch⟩,
    ⟨coreIsPreparedForData.watch⟩, ⟨noCommonAlgorithmFails.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨sendsMissingCapability.watch⟩, ⟨sendsAllPagingCapabilities.watch⟩,
    ⟨mayStartProcedure.watch⟩]
  scenario := contextScenario
  together := Or.inr (by decide +kernel)

def modificationSubject : Subject where
  title := "NGAP: modification and release of the UE context, RRC state and paging"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨containersHoldTheirContent.watch⟩,
    ⟨usesUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩, ⟨storesUeIes.watch⟩, ⟨usesUeIes.watch⟩,
    ⟨ignoresContextIes.watch⟩, ⟨mayUseIes.watch⟩, ⟨amfUsesIes.watch⟩, ⟨amfStoresIes.watch⟩, ⟨amfMayUseIes.watch⟩,
    ⟨smfUsesIes.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨actsOnContextRequest.watch⟩, ⟨actsOnReleaseSuspendOrPaging.watch⟩, ⟨releaseNamesTheConnection.watch⟩,
    ⟨sentOnItsOccasion.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨releasesOnRequest.watch⟩, ⟨requestsReleaseAtExpiry.watch⟩, ⟨servesReturnedUe.watch⟩,
    ⟨reportsRrcTransitions.watch⟩, ⟨stopsReporting.watch⟩, ⟨reportsStateInResponse.watch⟩, ⟨reportsTheCurrentState.watch⟩, ⟨mayStartProcedure.watch⟩,
    ⟨handlesMtCommunication.watch⟩]
  scenario := modificationScenario
  together := Or.inr (by decide +kernel)

def iotSubject : Subject where
  title := "NGAP: suspension, resumption and relocation for Cellular IoT"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨containersHoldTheirContent.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩,
    ⟨respondsToARequest.watch⟩, ⟨storesUeIes.watch⟩, ⟨usesUeIes.watch⟩, ⟨ignoresContextIes.watch⟩, ⟨amfUsesIes.watch⟩,
    ⟨amfStoresIes.watch⟩, ⟨amfMayUseIes.watch⟩, ⟨smfUsesIes.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨usesNasTransportWhenItApplies.watch⟩,
    ⟨allocatesUniqueIdentifier.watch⟩, ⟨reportsNonDelivery.watch⟩, ⟨reportsOnlyReceivedNas.watch⟩, ⟨actsOnContextRequest.watch⟩, ⟨actsOnReleaseSuspendOrPaging.watch⟩,
    ⟨amfActsAsDefined.watch⟩, ⟨shouldActOnContext.watch⟩, ⟨onlyWithNgEnb.watch⟩, ⟨usesNonUeAssociatedSignalling.watch⟩, ⟨releaseNamesTheConnection.watch⟩,
    ⟨sentOnItsOccasion.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨sendsMissingCapability.watch⟩, ⟨answersRelocation.watch⟩, ⟨releasesTheOldConnection.watch⟩,
    ⟨mayStartProcedure.watch⟩, ⟨indicatesFailedToResume.watch⟩]
  scenario := iotScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
