import FiveG.Ngap.InterfaceScenarios

/-! The subjects of paging, the NG-C interface, configuration transfer, warnings, trace, location and MBS sessions (38.413 8.5 and 8.7 to 8.19), each with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def interfaceSubject : Subject where
  title := "NGAP: management of the NG-C interface"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨usesNonUeAssociatedSignalling.watch⟩,
    ⟨respondsToARequest.watch⟩, ⟨sentOnItsOccasion.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨includesWhatIsDue.watch⟩,
    ⟨storesInterfaceIes.watch⟩, ⟨mayStoreNames.watch⟩, ⟨usesInterfaceIes.watch⟩, ⟨ignoresInterfaceIes.watch⟩, ⟨mayUseInterfaceIes.watch⟩,
    ⟨amfStoresInterfaceIes.watch⟩, ⟨amfUsesInterfaceIes.watch⟩, ⟨amfIgnoresInterfaceIes.watch⟩, ⟨amfMayUseInterfaceIes.watch⟩, ⟨considersAiotSupport.watch⟩,
    ⟨ignoresWhatAiotDoesNotNeed.watch⟩, ⟨actsOnInterfaceMessage.watch⟩, ⟨carriesOutReset.watch⟩, ⟨mayActOnInterfaceMessage.watch⟩, ⟨configurationAfterProcedure.watch⟩,
    ⟨contextsFollowRetention.watch⟩, ⟨acceptsOnlyWhatIsProposed.watch⟩, ⟨mayRetainContexts.watch⟩, ⟨ngSetupComesFirst.watch⟩, ⟨waitsBeforeReinitiating.watch⟩,
    ⟨repeatsTheSameUpdate.watch⟩, ⟨mayRepeatTheUpdate.watch⟩, ⟨answersNgSetup.watch⟩, ⟨shouldRefuseNgSetup.watch⟩, ⟨acknowledgesEachConnection.watch⟩,
    ⟨mayReturnEmptyItems.watch⟩, ⟨mayOmitEmptyItems.watch⟩, ⟨answersOnceReleased.watch⟩, ⟨mayAnswerBeforeRadioRelease.watch⟩, ⟨errorIndicationIdentifies.watch⟩,
    ⟨identifiesUeByTmsi.watch⟩, ⟨changesTnlAssociations.watch⟩, ⟨assumesDefaultPort.watch⟩, ⟨reportsTnlSetups.watch⟩, ⟨rejectsSignallingInOverload.watch⟩,
    ⟨sendsMessageDue.watch⟩]
  scenario := interfaceScenario
  together := Or.inr (by decide +kernel)

def transferSubject : Subject where
  title := "NGAP: configuration transfer and RIM information"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨usesInterfaceIes.watch⟩, ⟨ignoresInterfaceIes.watch⟩, ⟨mayUseInterfaceIes.watch⟩,
    ⟨amfUsesInterfaceIes.watch⟩, ⟨targetCellPrevails.watch⟩, ⟨actsOnInterfaceMessage.watch⟩, ⟨mayActOnInterfaceMessage.watch⟩, ⟨forwardsTransparently.watch⟩,
    ⟨xnTrafficFollowsAddresses.watch⟩, ⟨givesXnConfiguration.watch⟩]
  scenario := transferScenario
  together := Or.inr (by decide +kernel)

def serviceSubject : Subject where
  title := "NGAP: paging, warnings, trace, location reporting and radio capability"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨enumeratedValues.watch⟩, ⟨usesUeAssociatedSignalling.watch⟩,
    ⟨usesNonUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersTheRequest.watch⟩, ⟨sentOnItsOccasion.watch⟩, ⟨givesAppropriateCause.watch⟩,
    ⟨includesWhatIsDue.watch⟩, ⟨mayIncludeOrOmit.watch⟩, ⟨storesInterfaceIes.watch⟩, ⟨usesInterfaceIes.watch⟩, ⟨ignoresInterfaceIes.watch⟩,
    ⟨mayUseInterfaceIes.watch⟩, ⟨amfStoresInterfaceIes.watch⟩, ⟨amfUsesInterfaceIes.watch⟩, ⟨amfIgnoresInterfaceIes.watch⟩, ⟨actsOnInterfaceMessage.watch⟩,
    ⟨amfActsOnInterfaceMessage.watch⟩, ⟨shouldActOnInterfaceMessage.watch⟩, ⟨mayActOnInterfaceMessage.watch⟩, ⟨copiesFromRequest.watch⟩, ⟨broadcastsTheWarning.watch⟩,
    ⟨broadcastsEachPart.watch⟩, ⟨cancelsTheWarning.watch⟩, ⟨reportsCancelledAreas.watch⟩, ⟨considersMissingAreas.watch⟩, ⟨sendsMessageDue.watch⟩,
    ⟨reportsLocation.watch⟩, ⟨endsLocationReports.watch⟩, ⟨providesMappedCapability.watch⟩]
  scenario := serviceScenario
  together := Or.inr (by decide +kernel)

def mbsSubject : Subject where
  title := "NGAP: MBS sessions and timing synchronisation status"
  members := [⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩, ⟨listsWithinRange.watch⟩, ⟨usesNonUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩,
    ⟨answersTheRequest.watch⟩, ⟨sentOnItsOccasion.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨includesWhatIsDue.watch⟩,
    ⟨storesInterfaceIes.watch⟩, ⟨usesInterfaceIes.watch⟩, ⟨mbSmfUsesIes.watch⟩, ⟨actsOnInterfaceMessage.watch⟩, ⟨amfActsOnInterfaceMessage.watch⟩,
    ⟨mbSmfActs.watch⟩, ⟨mayActOnInterfaceMessage.watch⟩, ⟨answersOnceReleased.watch⟩, ⟨copiesFromRequest.watch⟩, ⟨forwardsTransparently.watch⟩,
    ⟨reportsOnceStarted.watch⟩]
  scenario := mbsScenario
  together := Or.inr (by decide +kernel)

/-- The number 212 is a multicast session whose shared NG-U transport is over unicast. -/
def unicastDistributionScenario : List Event := inOrder (
  theNodes [] [] [] ++ [fun n => nodeIs n "MBSMF1" "MB-SMF"] ++
  [toAmfOn 212 "DISTRIBUTION SETUP REQUEST" [mbs, group "MBS Distribution Setup Request Transfer" [unicast]]] ++
  inNode "MBSMF1" 212 [.uses unicast "downlink termination point for the shared NG-U transport"] ++ inNode "AMF1" 212 [.succeeds "DISTRIBUTION SETUP REQUEST"] ++
  [toRanOn 212 "DISTRIBUTION SETUP RESPONSE" [mbs, group "MBS Distribution Setup Response Transfer" [mbs, num "MBS Session Status" 1]]])

def unicastDistributionSubject : Subject where
  title := "NGAP: a multicast session whose shared NG-U transport is over unicast"
  members := [⟨sentInItsDirection.watch⟩, ⟨respondsToARequest.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨mbSmfUsesIes.watch⟩, ⟨omitsWhatIsNotIndicated.watch⟩]
  scenario := unicastDistributionScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
