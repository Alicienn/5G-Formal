import FiveG.CommonData.ServiceValues
import FiveG.CommonData.QosRules
import FiveG.CommonData.TraceRules
import FiveG.CommonData.MbsRules
import FiveG.CommonData.ImsRules

/-! The subjects of the common data types about QoS, trace, barring, charging, MBS, time, IMS and ambient IoT (29.571 5.5 to 5.12). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.CommonData

def serviceValues1Subject : Subject where
  title := "5G common data: simple types and enumerations of services, 1"
  members := [⟨qosSimpleValuesHaveTheirForm.watch⟩, ⟨chargingAndAreaCodesHaveTheirForm.watch⟩, ⟨traceSimpleValuesHaveTheirForm.watch⟩, ⟨mbsSimpleValuesHaveTheirForm.watch⟩, ⟨imsSimpleValuesHaveTheirForm.watch⟩, ⟨nullableServiceDataHaveTheirForm.watch⟩, ⟨nullMayStandForServiceData.watch⟩, ⟨removableAttributesMayBeNull.watch⟩, ⟨qosEnumerationsHaveOneOfTheirValues.watch⟩, ⟨qosValuesSayWhatIsMeant.watch⟩, ⟨qosValuesAreUnderstood.watch⟩, ⟨barringEnumerationsHaveOneOfTheirValues.watch⟩]
  scenario := courseOfValue 1 qosSimpleValuesHaveTheirForm.respected ++
    courseOfValue 2 chargingAndAreaCodesHaveTheirForm.respected ++
    courseOfValue 3 traceSimpleValuesHaveTheirForm.respected ++
    courseOfValue 4 mbsSimpleValuesHaveTheirForm.respected ++
    courseOfValue 5 imsSimpleValuesHaveTheirForm.respected ++
    courseOfValue 6 nullableServiceDataHaveTheirForm.respected ++
    courseOfValue 7 nullMayStandForServiceData.respected ++
    courseOfValue 8 removableAttributesMayBeNull.respected ++
    courseOfValue 9 qosEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 10 qosValuesSayWhatIsMeant.respected ++
    courseOfConclusion 11 qosValuesAreUnderstood.respected ++
    courseOfValue 12 barringEnumerationsHaveOneOfTheirValues.respected
  together := Or.inr (by decide +kernel)

def serviceValues2Subject : Subject where
  title := "5G common data: simple types and enumerations of services, 2"
  members := [⟨barringValuesSayWhatIsMeant.watch⟩, ⟨barringValuesAreUnderstood.watch⟩, ⟨traceEnumerationsHaveOneOfTheirValues.watch⟩, ⟨traceValuesSayWhatIsMeant.watch⟩, ⟨traceValuesAreUnderstood.watch⟩, ⟨traceCountEnumerationsHaveOneOfTheirValues.watch⟩, ⟨traceCountValuesSayWhatIsMeant.watch⟩, ⟨traceCountValuesAreUnderstood.watch⟩, ⟨mbsEnumerationsHaveOneOfTheirValues.watch⟩, ⟨mbsValuesSayWhatIsMeant.watch⟩, ⟨mbsValuesAreUnderstood.watch⟩, ⟨imsEnumerationsHaveOneOfTheirValues.watch⟩]
  scenario := courseOfValue 1 barringValuesSayWhatIsMeant.respected ++
    courseOfConclusion 2 barringValuesAreUnderstood.respected ++
    courseOfValue 3 traceEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 4 traceValuesSayWhatIsMeant.respected ++
    courseOfConclusion 5 traceValuesAreUnderstood.respected ++
    courseOfValue 6 traceCountEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 7 traceCountValuesSayWhatIsMeant.respected ++
    courseOfConclusion 8 traceCountValuesAreUnderstood.respected ++
    courseOfValue 9 mbsEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 10 mbsValuesSayWhatIsMeant.respected ++
    courseOfConclusion 11 mbsValuesAreUnderstood.respected ++
    courseOfValue 12 imsEnumerationsHaveOneOfTheirValues.respected
  together := Or.inr (by decide +kernel)

def serviceValues3Subject : Subject where
  title := "5G common data: simple types and enumerations of services, 3"
  members := [⟨imsValuesSayWhatIsMeant.watch⟩, ⟨imsValuesAreUnderstood.watch⟩, ⟨numbersAreWrittenInTheirUnit.watch⟩, ⟨numbersAreReadInTheirUnit.watch⟩, ⟨serviceHexadecimalsWriteTheirNumber.watch⟩, ⟨serviceValuesSayWhatIsKnown.watch⟩, ⟨referencesAreMadeOfTheirParts.watch⟩, ⟨identitiesAreNotGivenTwice.watch⟩, ⟨newAttributesCarryTheChargingIdentifierOfTheSmf.watch⟩]
  scenario := courseOfValue 1 imsValuesSayWhatIsMeant.respected ++
    courseOfConclusion 2 imsValuesAreUnderstood.respected ++
    courseOfValue 3 numbersAreWrittenInTheirUnit.respected ++
    courseOfConclusion 4 numbersAreReadInTheirUnit.respected ++
    courseOfValue 5 serviceHexadecimalsWriteTheirNumber.respected ++
    courseOfValue 6 serviceValuesSayWhatIsKnown.respected ++
    courseOfValue 7 referencesAreMadeOfTheirParts.respected ++
    courseOfValue 8 identitiesAreNotGivenTwice.respected ++
    courseOfValue 9 newAttributesCarryTheChargingIdentifierOfTheSmf.respected
  together := Or.inr (by decide +kernel)

def qosRules1Subject : Subject where
  title := "5G common data: quality of service, charging and time, 1"
  members := [⟨qosObjectsHaveTheirAttributes.watch⟩, ⟨chargingAndClockObjectsHaveTheirAttributes.watch⟩, ⟨usableHeaderExtensionIsDescribed.watch⟩, ⟨qosAttributesStayInTheirCase.watch⟩, ⟨qosAttributesMayBeGivenInTheirCase.watch⟩, ⟨optionalQosAttributesMayBeGiven.watch⟩, ⟨optionalChargingAndClockAttributesMayBeGiven.watch⟩, ⟨qosAttributesAgree.watch⟩, ⟨qosAttributesSayWhatIsKnown.watch⟩, ⟨chargingAndClockAttributesSayWhatIsKnown.watch⟩, ⟨lowerLevelIsAHigherPriority.watch⟩, ⟨burstVolumeGoesInTwoAttributes.watch⟩]
  scenario := courseOfValue 1 qosObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 chargingAndClockObjectsHaveTheirAttributes.respected ++
    courseOfValue 3 usableHeaderExtensionIsDescribed.respected ++
    courseOfValue 4 qosAttributesStayInTheirCase.respected ++
    courseOfValue 5 qosAttributesMayBeGivenInTheirCase.respected ++
    courseOfValue 6 optionalQosAttributesMayBeGiven.respected ++
    courseOfValue 7 optionalChargingAndClockAttributesMayBeGiven.respected ++
    courseOfValue 8 qosAttributesAgree.respected ++
    courseOfValue 9 qosAttributesSayWhatIsKnown.respected ++
    courseOfValue 10 chargingAndClockAttributesSayWhatIsKnown.respected ++
    courseOfConclusion 11 lowerLevelIsAHigherPriority.respected ++
    courseOfValue 12 burstVolumeGoesInTwoAttributes.respected
  together := Or.inr (by decide +kernel)

def qosRules2Subject : Subject where
  title := "5G common data: quality of service, charging and time, 2"
  members := [⟨extendedValueIsUsedByWhoSupportsIt.watch⟩, ⟨givenValueReplacesTheUsualOne.watch⟩, ⟨averagingWindowIsTwoSecondsByDefault.watch⟩, ⟨arpProtectsOtherFlows.watch⟩, ⟨preemptionMayTakePlace.watch⟩, ⟨metadataReachTheServiceFunctions.watch⟩, ⟨firstPduSetParametersAreComplete.watch⟩, ⟨headerExtensionFlagsSayWhatIsMeant.watch⟩, ⟨headerExtensionFlagsAreUnderstood.watch⟩, ⟨upfMayReadOnlyTheListedPayloads.watch⟩, ⟨upfShouldReadEveryPacketWithoutAList.watch⟩, ⟨oneDescriptionOfPayloads.watch⟩]
  scenario := courseOfConclusion 1 extendedValueIsUsedByWhoSupportsIt.respected ++
    courseOfConclusion 2 givenValueReplacesTheUsualOne.respected ++
    courseOfConclusion 3 averagingWindowIsTwoSecondsByDefault.respected ++
    courseOfDeed 4 arpProtectsOtherFlows.respected ++
    courseOfDeed 5 preemptionMayTakePlace.respected ++
    courseOfDeed 6 metadataReachTheServiceFunctions.respected ++
    courseOfValue 7 firstPduSetParametersAreComplete.respected ++
    courseOfValue 8 headerExtensionFlagsSayWhatIsMeant.respected ++
    courseOfConclusion 9 headerExtensionFlagsAreUnderstood.respected ++
    courseOfDeed 10 upfMayReadOnlyTheListedPayloads.respected ++
    courseOfDeed 11 upfShouldReadEveryPacketWithoutAList.respected ++
    courseOfValue 12 oneDescriptionOfPayloads.respected
  together := Or.inr (by decide +kernel)

def qosRules3Subject : Subject where
  title := "5G common data: quality of service, charging and time, 3"
  members := [⟨vendorsMayAddToProtocolDescriptions.watch⟩, ⟨pduSetMarkingShouldComeFirst.watch⟩, ⟨payloadTypesAreThoseOfTheFormat.watch⟩, ⟨traceabilityFlagsSayWhatIsMeant.watch⟩, ⟨traceabilityFlagsAreUnderstood.watch⟩]
  scenario := courseOfValue 1 vendorsMayAddToProtocolDescriptions.respected ++
    courseOfValue 2 pduSetMarkingShouldComeFirst.respected ++
    courseOfValue 3 payloadTypesAreThoseOfTheFormat.respected ++
    courseOfValue 4 traceabilityFlagsSayWhatIsMeant.respected ++
    courseOfConclusion 5 traceabilityFlagsAreUnderstood.respected
  together := Or.inr (by decide +kernel)

def traceRules1Subject : Subject where
  title := "5G common data: trace and drive tests, 1"
  members := [⟨traceObjectsHaveTheirAttributes.watch⟩, ⟨availableTraceAttributesAreGiven.watch⟩, ⟨mbsfnAreasAreForLte.watch⟩, ⟨optionalTraceAttributesMayBeGiven.watch⟩, ⟨traceAttributesAgree.watch⟩, ⟨traceAttributesSayWhatIsKnown.watch⟩, ⟨mdtAttributesFollowTheJob.watch⟩, ⟨jobTypeFitsItsConfiguration.watch⟩, ⟨triggersAreOfOneSort.watch⟩, ⟨gnssInLteNeedsM1.watch⟩, ⟨measurementNamesAreOfTheirNetwork.watch⟩, ⟨traceFlagsSayWhatIsMeant.watch⟩]
  scenario := courseOfValue 1 traceObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 availableTraceAttributesAreGiven.respected ++
    courseOfValue 3 mbsfnAreasAreForLte.respected ++
    courseOfValue 4 optionalTraceAttributesMayBeGiven.respected ++
    courseOfValue 5 traceAttributesAgree.respected ++
    courseOfValue 6 traceAttributesSayWhatIsKnown.respected ++
    courseOfValue 7 mdtAttributesFollowTheJob.respected ++
    courseOfValue 8 jobTypeFitsItsConfiguration.respected ++
    courseOfValue 9 triggersAreOfOneSort.respected ++
    courseOfValue 10 gnssInLteNeedsM1.respected ++
    courseOfValue 11 measurementNamesAreOfTheirNetwork.respected ++
    courseOfValue 12 traceFlagsSayWhatIsMeant.respected
  together := Or.inr (by decide +kernel)

def traceRules2Subject : Subject where
  title := "5G common data: trace and drive tests, 2"
  members := [⟨traceFlagsAreUnderstood.watch⟩, ⟨mbsfnAreasAreReadTogether.watch⟩, ⟨uriOfTheConsumerComesFirst.watch⟩, ⟨periodGivenShouldBeUsed.watch⟩, ⟨everyInterfaceShouldBeTraced.watch⟩, ⟨jobIsDoneAsConfigured.watch⟩, ⟨jobStaysInItsArea.watch⟩]
  scenario := courseOfConclusion 1 traceFlagsAreUnderstood.respected ++
    courseOfConclusion 2 mbsfnAreasAreReadTogether.respected ++
    courseOfConclusion 3 uriOfTheConsumerComesFirst.respected ++
    courseOfConclusion 4 periodGivenShouldBeUsed.respected ++
    courseOfDeed 5 everyInterfaceShouldBeTraced.respected ++
    courseOfDeed 6 jobIsDoneAsConfigured.respected ++
    courseOfDeed 7 jobStaysInItsArea.respected
  together := Or.inr (by decide +kernel)

def mbsRules1Subject : Subject where
  title := "5G common data: multicast and broadcast, 1"
  members := [⟨mbsObjectsHaveTheirAttributes.watch⟩, ⟨neededMbsAttributesAreGiven.watch⟩, ⟨mbsAttributesStayInTheirCase.watch⟩, ⟨mbsAttributesMayBeGivenInTheirCase.watch⟩, ⟨optionalMbsAttributesMayBeGiven.watch⟩, ⟨mbsAttributesAgree.watch⟩, ⟨mbsAttributesSayWhatIsKnown.watch⟩, ⟨timeOfAnMbsEventShouldBeGiven.watch⟩, ⟨mbsAttributesShouldGoInTheirDirection.watch⟩, ⟨locationDependentSessionIsMarked.watch⟩, ⟨noTmgiIsAskedBesideATmgi.watch⟩, ⟨tmgiMayBeAskedBesideAnSsm.watch⟩]
  scenario := courseOfValue 1 mbsObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 neededMbsAttributesAreGiven.respected ++
    courseOfValue 3 mbsAttributesStayInTheirCase.respected ++
    courseOfValue 4 mbsAttributesMayBeGivenInTheirCase.respected ++
    courseOfValue 5 optionalMbsAttributesMayBeGiven.respected ++
    courseOfValue 6 mbsAttributesAgree.respected ++
    courseOfValue 7 mbsAttributesSayWhatIsKnown.respected ++
    courseOfValue 8 timeOfAnMbsEventShouldBeGiven.respected ++
    courseOfValue 9 mbsAttributesShouldGoInTheirDirection.respected ++
    courseOfValue 10 locationDependentSessionIsMarked.respected ++
    courseOfValue 11 noTmgiIsAskedBesideATmgi.respected ++
    courseOfValue 12 tmgiMayBeAskedBesideAnSsm.respected
  together := Or.inr (by decide +kernel)

def mbsRules2Subject : Subject where
  title := "5G common data: multicast and broadcast, 2"
  members := [⟨mbsFlagsSayWhatIsMeant.watch⟩, ⟨mbsFlagsAreUnderstood.watch⟩, ⟨ssmGoesFromOneToMany.watch⟩, ⟨serviceAreaJoinsCellsAndTrackingAreas.watch⟩, ⟨mbsNodesRefrain.watch⟩, ⟨mbsNodesPassOnAndDivideAreas.watch⟩, ⟨mbsAreasMayBeUsedOtherwise.watch⟩, ⟨keysOfASecurityContextDiffer.watch⟩, ⟨availableMtkIsIdentified.watch⟩, ⟨keyDomainOfAnSnpnShouldHaveItsPlmn.watch⟩, ⟨mediaComponentsStandUnderTheirNumber.watch⟩, ⟨priorityOfTheComponentPrevails.watch⟩]
  scenario := courseOfValue 1 mbsFlagsSayWhatIsMeant.respected ++
    courseOfConclusion 2 mbsFlagsAreUnderstood.respected ++
    courseOfValue 3 ssmGoesFromOneToMany.respected ++
    courseOfConclusion 4 serviceAreaJoinsCellsAndTrackingAreas.respected ++
    courseOfDeed 5 mbsNodesRefrain.respected ++
    courseOfDeed 6 mbsNodesPassOnAndDivideAreas.respected ++
    courseOfDeed 7 mbsAreasMayBeUsedOtherwise.respected ++
    courseOfValue 8 keysOfASecurityContextDiffer.respected ++
    courseOfValue 9 availableMtkIsIdentified.respected ++
    courseOfValue 10 keyDomainOfAnSnpnShouldHaveItsPlmn.respected ++
    courseOfValue 11 mediaComponentsStandUnderTheirNumber.respected ++
    courseOfConclusion 12 priorityOfTheComponentPrevails.respected
  together := Or.inr (by decide +kernel)

def imsRules1Subject : Subject where
  title := "5G common data: IMS and data channels, 1"
  members := [⟨channelObjectsHaveTheirAttributes.watch⟩, ⟨imsEventObjectsHaveTheirAttributes.watch⟩, ⟨callerObjectsHaveTheirAttributes.watch⟩, ⟨secureChannelAttributesAreGiven.watch⟩, ⟨expiryIsGivenWhenThePolicyAsks.watch⟩, ⟨securitySetupIsForDtls.watch⟩, ⟨oneTimeReportIsAnImmediateOne.watch⟩, ⟨securitySetupMayBeGivenForDtls.watch⟩, ⟨oneReportMayBeAskedFor.watch⟩, ⟨optionalChannelAttributesMayBeGiven.watch⟩, ⟨optionalImsEventAttributesMayBeGiven.watch⟩, ⟨optionalCallerAttributesMayBeGiven.watch⟩]
  scenario := courseOfValue 1 channelObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 imsEventObjectsHaveTheirAttributes.respected ++
    courseOfValue 3 callerObjectsHaveTheirAttributes.respected ++
    courseOfValue 4 secureChannelAttributesAreGiven.respected ++
    courseOfValue 5 expiryIsGivenWhenThePolicyAsks.respected ++
    courseOfValue 6 securitySetupIsForDtls.respected ++
    courseOfValue 7 oneTimeReportIsAnImmediateOne.respected ++
    courseOfValue 8 securitySetupMayBeGivenForDtls.respected ++
    courseOfValue 9 oneReportMayBeAskedFor.respected ++
    courseOfValue 10 optionalChannelAttributesMayBeGiven.respected ++
    courseOfValue 11 optionalImsEventAttributesMayBeGiven.respected ++
    courseOfValue 12 optionalCallerAttributesMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def imsRules2Subject : Subject where
  title := "5G common data: IMS and data channels, 2"
  members := [⟨oneLimitOfTransmissionAtMost.watch⟩, ⟨imsEventAttributesAgree.watch⟩, ⟨channelAttributesSayWhatIsKnown.watch⟩, ⟨imsEventAttributesSayWhatIsKnown.watch⟩, ⟨callerAttributesSayWhatIsKnown.watch⟩, ⟨streamsAreNumberedByKind.watch⟩, ⟨kindOfAStreamIsReadInItsNumber.watch⟩, ⟨bootstrapChannelSpeaksHttp.watch⟩, ⟨streamKeepsItsPropertiesOnceEstablished.watch⟩, ⟨channelAndReportSettingsSayWhatIsMeant.watch⟩, ⟨channelAndReportSettingsAreUnderstood.watch⟩, ⟨dataChannelEndsShouldBeListed.watch⟩]
  scenario := courseOfValue 1 oneLimitOfTransmissionAtMost.respected ++
    courseOfValue 2 imsEventAttributesAgree.respected ++
    courseOfValue 3 channelAttributesSayWhatIsKnown.respected ++
    courseOfValue 4 imsEventAttributesSayWhatIsKnown.respected ++
    courseOfValue 5 callerAttributesSayWhatIsKnown.respected ++
    courseOfValue 6 streamsAreNumberedByKind.respected ++
    courseOfConclusion 7 kindOfAStreamIsReadInItsNumber.respected ++
    courseOfConclusion 8 bootstrapChannelSpeaksHttp.respected ++
    courseOfValue 9 streamKeepsItsPropertiesOnceEstablished.respected ++
    courseOfValue 10 channelAndReportSettingsSayWhatIsMeant.respected ++
    courseOfConclusion 11 channelAndReportSettingsAreUnderstood.respected ++
    courseOfValue 12 dataChannelEndsShouldBeListed.respected
  together := Or.inr (by decide +kernel)

def imsRules3Subject : Subject where
  title := "5G common data: IMS and data channels, 3"
  members := [⟨applicationFilterIsForItsEvents.watch⟩, ⟨expiryMayBeAskedFor.watch⟩, ⟨subscriptionWithItsOnlyReportExpiresAtOnce.watch⟩, ⟨reportingFollowsItsOptions.watch⟩, ⟨presentStatusIsNoReport.watch⟩, ⟨uidMayBeAFreeText.watch⟩, ⟨jcardTextsAreSeparated.watch⟩]
  scenario := courseOfValue 1 applicationFilterIsForItsEvents.respected ++
    courseOfValue 2 expiryMayBeAskedFor.respected ++
    courseOfValue 3 subscriptionWithItsOnlyReportExpiresAtOnce.respected ++
    courseOfDeed 4 reportingFollowsItsOptions.respected ++
    courseOfDeed 5 presentStatusIsNoReport.respected ++
    courseOfValue 6 uidMayBeAFreeText.respected ++
    courseOfValue 7 jcardTextsAreSeparated.respected
  together := Or.inr (by decide +kernel)

end FiveG.CommonData
