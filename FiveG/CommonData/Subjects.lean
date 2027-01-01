import FiveG.CommonData.SimpleRules
import FiveG.CommonData.GenericRules
import FiveG.CommonData.GenericUse
import FiveG.CommonData.IdentityRules
import FiveG.CommonData.NetworkObjects
import FiveG.CommonData.NetworkContents
import FiveG.CommonData.NetworkUse

/-! The subjects of the common data types (29.571 5.1 to 5.4). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.CommonData

def simpleRules1Subject : Subject where
  title := "5G common data: simple types and enumerations, 1"
  members := [⟨genericSimpleValuesHaveTheirForm.watch⟩, ⟨nullAndLinksHaveTheirForm.watch⟩, ⟨identitySimpleValuesHaveTheirForm.watch⟩, ⟨networkSimpleValuesHaveTheirForm.watch⟩, ⟨objectsInKeysHaveTheirForm.watch⟩, ⟨keysNameTheirObject.watch⟩, ⟨nullableSimpleValuesHaveTheirForm.watch⟩, ⟨nullableEnumerationsHaveTheirForm.watch⟩, ⟨nullableObjectsHaveTheirForm.watch⟩, ⟨nullMayStandForSimpleValues.watch⟩, ⟨nullMayStandForEnumeratedValues.watch⟩, ⟨nullMayStandForObjects.watch⟩]
  scenario := courseOfValue 1 genericSimpleValuesHaveTheirForm.respected ++
    courseOfValue 2 nullAndLinksHaveTheirForm.respected ++
    courseOfValue 3 identitySimpleValuesHaveTheirForm.respected ++
    courseOfValue 4 networkSimpleValuesHaveTheirForm.respected ++
    courseOfValue 5 objectsInKeysHaveTheirForm.respected ++
    courseOfValue 6 keysNameTheirObject.respected ++
    courseOfValue 7 nullableSimpleValuesHaveTheirForm.respected ++
    courseOfValue 8 nullableEnumerationsHaveTheirForm.respected ++
    courseOfValue 9 nullableObjectsHaveTheirForm.respected ++
    courseOfValue 10 nullMayStandForSimpleValues.respected ++
    courseOfValue 11 nullMayStandForEnumeratedValues.respected ++
    courseOfValue 12 nullMayStandForObjects.respected
  together := Or.inr (by decide +kernel)

def simpleRules2Subject : Subject where
  title := "5G common data: simple types and enumerations, 2"
  members := [⟨genericEnumerationsHaveOneOfTheirValues.watch⟩, ⟨genericValuesSayWhatIsMeant.watch⟩, ⟨genericValuesAreUnderstood.watch⟩, ⟨accessEnumerationsHaveOneOfTheirValues.watch⟩, ⟨accessValuesSayWhatIsMeant.watch⟩, ⟨accessValuesAreUnderstood.watch⟩, ⟨serviceEnumerationsHaveOneOfTheirValues.watch⟩, ⟨serviceValuesSayWhatIsMeant.watch⟩, ⟨serviceValuesAreUnderstood.watch⟩, ⟨numbersSayWhatIsMeant.watch⟩, ⟨numbersAreUnderstood.watch⟩, ⟨featuresAreMarkedInTheMask.watch⟩]
  scenario := courseOfValue 1 genericEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 2 genericValuesSayWhatIsMeant.respected ++
    courseOfConclusion 3 genericValuesAreUnderstood.respected ++
    courseOfValue 4 accessEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 5 accessValuesSayWhatIsMeant.respected ++
    courseOfConclusion 6 accessValuesAreUnderstood.respected ++
    courseOfValue 7 serviceEnumerationsHaveOneOfTheirValues.respected ++
    courseOfValue 8 serviceValuesSayWhatIsMeant.respected ++
    courseOfConclusion 9 serviceValuesAreUnderstood.respected ++
    courseOfValue 10 numbersSayWhatIsMeant.respected ++
    courseOfConclusion 11 numbersAreUnderstood.respected ++
    courseOfValue 12 featuresAreMarkedInTheMask.respected
  together := Or.inr (by decide +kernel)

def simpleRules3Subject : Subject where
  title := "5G common data: simple types and enumerations, 3"
  members := [⟨maskIsReadBitByBit.watch⟩, ⟨reservedCharactersAreEncoded.watch⟩, ⟨namesAreComparedWithoutCase.watch⟩, ⟨reusedTypesFollowTheirOwnSpecification.watch⟩, ⟨simpleValuesSayWhatIsKnown.watch⟩]
  scenario := courseOfConclusion 1 maskIsReadBitByBit.respected ++
    courseOfValue 2 reservedCharactersAreEncoded.respected ++
    courseOfConclusion 3 namesAreComparedWithoutCase.respected ++
    courseOfValue 4 reusedTypesFollowTheirOwnSpecification.respected ++
    courseOfValue 5 simpleValuesSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def genericRules1Subject : Subject where
  title := "5G common data: types for generic usage, 1"
  members := [⟨genericObjectsHaveTheirAttributes.watch⟩, ⟨neededGenericAttributesAreGiven.watch⟩, ⟨genericAttributesStayInTheirCase.watch⟩, ⟨genericAttributesMayBeGivenInTheirCase.watch⟩, ⟨optionalGenericAttributesMayBeGiven.watch⟩, ⟨genericAttributesAgree.watch⟩, ⟨genericAttributesSayWhatIsKnown.watch⟩, ⟨problemShouldNameItsCause.watch⟩, ⟨problemShouldPassOnTheErrors.watch⟩, ⟨titleShouldStayTheSame.watch⟩, ⟨problemMayHaveMoreAttributes.watch⟩, ⟨majorVersionsAreWrittenAsInTheUri.watch⟩]
  scenario := courseOfValue 1 genericObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 neededGenericAttributesAreGiven.respected ++
    courseOfValue 3 genericAttributesStayInTheirCase.respected ++
    courseOfValue 4 genericAttributesMayBeGivenInTheirCase.respected ++
    courseOfValue 5 optionalGenericAttributesMayBeGiven.respected ++
    courseOfValue 6 genericAttributesAgree.respected ++
    courseOfValue 7 genericAttributesSayWhatIsKnown.respected ++
    courseOfValue 8 problemShouldNameItsCause.respected ++
    courseOfValue 9 problemShouldPassOnTheErrors.respected ++
    courseOfValue 10 titleShouldStayTheSame.respected ++
    courseOfValue 11 problemMayHaveMoreAttributes.respected ++
    courseOfValue 12 majorVersionsAreWrittenAsInTheUri.respected
  together := Or.inr (by decide +kernel)

def genericRules2Subject : Subject where
  title := "5G common data: types for generic usage, 2"
  members := [⟨circumstancesSettleGenericValues.watch⟩, ⟨invalidParameterIsNamedByItsKind.watch⟩, ⟨failedOperationShouldBeNumbered.watch⟩, ⟨newValueHasTheTypeOfItsTarget.watch⟩, ⟨changeDescribesWhatHappened.watch⟩, ⟨originalValueIsTheOneBefore.watch⟩, ⟨rangeDoesNotEndBeforeItsStart.watch⟩]
  scenario := courseOfValue 1 circumstancesSettleGenericValues.respected ++
    courseOfValue 2 invalidParameterIsNamedByItsKind.respected ++
    courseOfValue 3 failedOperationShouldBeNumbered.respected ++
    courseOfValue 4 newValueHasTheTypeOfItsTarget.respected ++
    courseOfValue 5 changeDescribesWhatHappened.respected ++
    courseOfValue 6 originalValueIsTheOneBefore.respected ++
    courseOfValue 7 rangeDoesNotEndBeforeItsStart.respected
  together := Or.inr (by decide +kernel)

def genericUse1Subject : Subject where
  title := "5G common data: use of the types for generic usage, 1"
  members := [⟨genericFlagsSayWhatIsMeant.watch⟩, ⟨genericFlagsAreUnderstood.watch⟩, ⟨changeIsReadWithItsOperation.watch⟩, ⟨everyWayToTellAChangeIsUnderstood.watch⟩, ⟨queryIsReadWithItsConnectives.watch⟩, ⟨unknownMethodIsTakenForGet.watch⟩, ⟨methodOfTheTemplateShouldBeUsed.watch⟩, ⟨mediaTypeOfTheTemplateShouldBeUsed.watch⟩, ⟨propertiesOfTheTemplateShouldBeSent.watch⟩, ⟨textIsMatchedByEveryCondition.watch⟩, ⟨rangeGoesFromItsStartToItsEnd.watch⟩, ⟨failedRequestsAreThoseRejectedOrLeft.watch⟩]
  scenario := courseOfValue 1 genericFlagsSayWhatIsMeant.respected ++
    courseOfConclusion 2 genericFlagsAreUnderstood.respected ++
    courseOfConclusion 3 changeIsReadWithItsOperation.respected ++
    courseOfConclusion 4 everyWayToTellAChangeIsUnderstood.respected ++
    courseOfConclusion 5 queryIsReadWithItsConnectives.respected ++
    courseOfConclusion 6 unknownMethodIsTakenForGet.respected ++
    courseOfConclusion 7 methodOfTheTemplateShouldBeUsed.respected ++
    courseOfConclusion 8 mediaTypeOfTheTemplateShouldBeUsed.respected ++
    courseOfConclusion 9 propertiesOfTheTemplateShouldBeSent.respected ++
    courseOfConclusion 10 textIsMatchedByEveryCondition.respected ++
    courseOfConclusion 11 rangeGoesFromItsStartToItsEnd.respected ++
    courseOfConclusion 12 failedRequestsAreThoseRejectedOrLeft.respected
  together := Or.inr (by decide +kernel)

def genericUse2Subject : Subject where
  title := "5G common data: use of the types for generic usage, 2"
  members := [⟨nullIsAcceptedAsNewValue.watch⟩]
  scenario := courseOfConclusion 1 nullIsAcceptedAsNewValue.respected
  together := Or.inr (by decide +kernel)

def identityRules1Subject : Subject where
  title := "5G common data: identities and numbers, 1"
  members := [⟨identityObjectsHaveTheirAttributes.watch⟩, ⟨networkIdentityHasACode.watch⟩, ⟨identityAttributesSayWhatIsKnown.watch⟩, ⟨identityIsWrittenWithItsKind.watch⟩, ⟨supiFitsInAUri.watch⟩, ⟨instanceShouldBeInLowerCase.watch⟩, ⟨everyUuidIsAcceptedForAnInstance.watch⟩, ⟨groupIdentityNamesItsService.watch⟩, ⟨operatorGroupsStayAtHome.watch⟩, ⟨hexadecimalStringsWriteTheirNumber.watch⟩, ⟨gnbIdentityFillsItsDigits.watch⟩, ⟨setNameHasItsParts.watch⟩]
  scenario := courseOfValue 1 identityObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 networkIdentityHasACode.respected ++
    courseOfValue 3 identityAttributesSayWhatIsKnown.respected ++
    courseOfValue 4 identityIsWrittenWithItsKind.respected ++
    courseOfValue 5 supiFitsInAUri.respected ++
    courseOfValue 6 instanceShouldBeInLowerCase.respected ++
    courseOfConclusion 7 everyUuidIsAcceptedForAnInstance.respected ++
    courseOfValue 8 groupIdentityNamesItsService.respected ++
    courseOfValue 9 operatorGroupsStayAtHome.respected ++
    courseOfValue 10 hexadecimalStringsWriteTheirNumber.respected ++
    courseOfValue 11 gnbIdentityFillsItsDigits.respected ++
    courseOfValue 12 setNameHasItsParts.respected
  together := Or.inr (by decide +kernel)

def identityRules2Subject : Subject where
  title := "5G common data: identities and numbers, 2"
  members := [⟨amfIdentityHasItsThreeParts.watch⟩, ⟨trackingAreaCodeHasItsLength.watch⟩, ⟨sstIsInItsHalf.watch⟩, ⟨offloadIdentifierNamesItsNetwork.watch⟩, ⟨higherVersionOfAPolicyIsKept.watch⟩, ⟨typeAllocationCodeBeginsTheImei.watch⟩, ⟨uselessZeroOfAnMncMayBeRemoved.watch⟩, ⟨sessionOfAPdnConnectionHasItsNumber.watch⟩, ⟨coreGivesReservedSessionNumbers.watch⟩, ⟨reservedSessionNumbersStayInTheCore.watch⟩]
  scenario := courseOfValue 1 amfIdentityHasItsThreeParts.respected ++
    courseOfValue 2 trackingAreaCodeHasItsLength.respected ++
    courseOfValue 3 sstIsInItsHalf.respected ++
    courseOfValue 4 offloadIdentifierNamesItsNetwork.respected ++
    courseOfConclusion 5 higherVersionOfAPolicyIsKept.respected ++
    courseOfValue 6 typeAllocationCodeBeginsTheImei.respected ++
    courseOfConclusion 7 uselessZeroOfAnMncMayBeRemoved.respected ++
    courseOfValue 8 sessionOfAPdnConnectionHasItsNumber.respected ++
    courseOfValue 9 coreGivesReservedSessionNumbers.respected ++
    courseOfValue 10 reservedSessionNumbersStayInTheCore.respected
  together := Or.inr (by decide +kernel)

def networkObjects1Subject : Subject where
  title := "5G common data: structured types of the network, 1"
  members := [⟨sliceObjectsHaveTheirAttributes.watch⟩, ⟨locationObjectsHaveTheirAttributes.watch⟩, ⟨areaObjectsHaveTheirAttributes.watch⟩, ⟨authorizationObjectsHaveTheirAttributes.watch⟩, ⟨trafficObjectsHaveTheirAttributes.watch⟩, ⟨sessionObjectsHaveTheirAttributes.watch⟩, ⟨neededSliceAttributesAreGiven.watch⟩, ⟨neededLocationAttributesAreGiven.watch⟩, ⟨neededAreaAttributesAreGiven.watch⟩, ⟨availableAuthorizationsAreGiven.watch⟩, ⟨availableServerDataAreGiven.watch⟩, ⟨neededSessionAttributesAreGiven.watch⟩]
  scenario := courseOfValue 1 sliceObjectsHaveTheirAttributes.respected ++
    courseOfValue 2 locationObjectsHaveTheirAttributes.respected ++
    courseOfValue 3 areaObjectsHaveTheirAttributes.respected ++
    courseOfValue 4 authorizationObjectsHaveTheirAttributes.respected ++
    courseOfValue 5 trafficObjectsHaveTheirAttributes.respected ++
    courseOfValue 6 sessionObjectsHaveTheirAttributes.respected ++
    courseOfValue 7 neededSliceAttributesAreGiven.respected ++
    courseOfValue 8 neededLocationAttributesAreGiven.respected ++
    courseOfValue 9 neededAreaAttributesAreGiven.respected ++
    courseOfValue 10 availableAuthorizationsAreGiven.respected ++
    courseOfValue 11 availableServerDataAreGiven.respected ++
    courseOfValue 12 neededSessionAttributesAreGiven.respected
  together := Or.inr (by decide +kernel)

def networkObjects2Subject : Subject where
  title := "5G common data: structured types of the network, 2"
  members := [⟨sliceAttributesStayInTheirCase.watch⟩, ⟨locationAttributesStayInTheirCase.watch⟩, ⟨areaAttributesStayInTheirCase.watch⟩, ⟨roundTripCapabilityIsOfTheUpf.watch⟩, ⟨sessionAttributesStayInTheirCase.watch⟩, ⟨mitigationOfAReplacementMayBeGiven.watch⟩, ⟨locationAttributesMayBeGivenInTheirCase.watch⟩, ⟨areaAttributesMayBeGivenInTheirCase.watch⟩, ⟨sliceCountsMayBeGiven.watch⟩, ⟨optionalSliceAttributesMayBeSent.watch⟩, ⟨optionalLocationAttributesMayBeGiven.watch⟩, ⟨optionalAreaAttributesMayBeGiven.watch⟩]
  scenario := courseOfValue 1 sliceAttributesStayInTheirCase.respected ++
    courseOfValue 2 locationAttributesStayInTheirCase.respected ++
    courseOfValue 3 areaAttributesStayInTheirCase.respected ++
    courseOfValue 4 roundTripCapabilityIsOfTheUpf.respected ++
    courseOfValue 5 sessionAttributesStayInTheirCase.respected ++
    courseOfValue 6 mitigationOfAReplacementMayBeGiven.respected ++
    courseOfValue 7 locationAttributesMayBeGivenInTheirCase.respected ++
    courseOfValue 8 areaAttributesMayBeGivenInTheirCase.respected ++
    courseOfValue 9 sliceCountsMayBeGiven.respected ++
    courseOfValue 10 optionalSliceAttributesMayBeSent.respected ++
    courseOfValue 11 optionalLocationAttributesMayBeGiven.respected ++
    courseOfValue 12 optionalAreaAttributesMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def networkObjects3Subject : Subject where
  title := "5G common data: structured types of the network, 3"
  members := [⟨optionalCapabilitiesMayBeGiven.watch⟩, ⟨optionalTrafficAttributesMayBeGiven.watch⟩, ⟨optionalSessionAttributesMayBeGiven.watch⟩, ⟨sliceAttributesAgree.watch⟩, ⟨locationAttributesAgree.watch⟩, ⟨areaAttributesAgree.watch⟩, ⟨capabilitiesAgree.watch⟩, ⟨trafficAttributesAgree.watch⟩, ⟨sessionIndicationNeedsACount.watch⟩, ⟨severalLocationsMayBeGiven.watch⟩, ⟨localAddressOfTheUeIsGiven.watch⟩, ⟨eNodeBIsNamedForUesWithoutNas.watch⟩]
  scenario := courseOfValue 1 optionalCapabilitiesMayBeGiven.respected ++
    courseOfValue 2 optionalTrafficAttributesMayBeGiven.respected ++
    courseOfValue 3 optionalSessionAttributesMayBeGiven.respected ++
    courseOfValue 4 sliceAttributesAgree.respected ++
    courseOfValue 5 locationAttributesAgree.respected ++
    courseOfValue 6 areaAttributesAgree.respected ++
    courseOfValue 7 capabilitiesAgree.respected ++
    courseOfValue 8 trafficAttributesAgree.respected ++
    courseOfValue 9 sessionIndicationNeedsACount.respected ++
    courseOfValue 10 severalLocationsMayBeGiven.respected ++
    courseOfValue 11 localAddressOfTheUeIsGiven.respected ++
    courseOfValue 12 eNodeBIsNamedForUesWithoutNas.respected
  together := Or.inr (by decide +kernel)

def networkObjects4Subject : Subject where
  title := "5G common data: structured types of the network, 4"
  members := [⟨wirelineAreaFitsItsDevice.watch⟩, ⟨networkOfTheSliceMayBeGiven.watch⟩]
  scenario := courseOfValue 1 wirelineAreaFitsItsDevice.respected ++
    courseOfValue 2 networkOfTheSliceMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def networkContents1Subject : Subject where
  title := "5G common data: contents of the structured types of the network, 1"
  members := [⟨sliceAttributesSayWhatIsKnown.watch⟩, ⟨locationAttributesSayWhatIsKnown.watch⟩, ⟨areaAttributesSayWhatIsKnown.watch⟩, ⟨authorizationsSayWhatIsKnown.watch⟩, ⟨trafficAttributesSayWhatIsKnown.watch⟩, ⟨sessionAttributesSayWhatIsKnown.watch⟩, ⟨networkFlagsSayWhatIsMeant.watch⟩, ⟨absenceIsMeant.watch⟩, ⟨circumstancesSettleNetworkValues.watch⟩, ⟨circumstancesShutValuesOut.watch⟩, ⟨changeOfDnaiMayBeEarlyLateOrBoth.watch⟩, ⟨observedChangeOfDnaiMayBeEarlyOrLate.watch⟩]
  scenario := courseOfValue 1 sliceAttributesSayWhatIsKnown.respected ++
    courseOfValue 2 locationAttributesSayWhatIsKnown.respected ++
    courseOfValue 3 areaAttributesSayWhatIsKnown.respected ++
    courseOfValue 4 authorizationsSayWhatIsKnown.respected ++
    courseOfValue 5 trafficAttributesSayWhatIsKnown.respected ++
    courseOfValue 6 sessionAttributesSayWhatIsKnown.respected ++
    courseOfValue 7 networkFlagsSayWhatIsMeant.respected ++
    courseOfValue 8 absenceIsMeant.respected ++
    courseOfValue 9 circumstancesSettleNetworkValues.respected ++
    courseOfValue 10 circumstancesShutValuesOut.respected ++
    courseOfValue 11 changeOfDnaiMayBeEarlyLateOrBoth.respected ++
    courseOfValue 12 observedChangeOfDnaiMayBeEarlyOrLate.respected
  together := Or.inr (by decide +kernel)

def networkContents2Subject : Subject where
  title := "5G common data: contents of the structured types of the network, 2"
  members := [⟨missingTrackingAreaHasAReservedCode.watch⟩, ⟨satelliteLocationHasTheDerivedArea.watch⟩, ⟨forbiddenAreasAreLeftOut.watch⟩, ⟨placeIsAPointWithACircle.watch⟩, ⟨presenceAreaHasANumberOfItsSort.watch⟩, ⟨presenceIsToldForTheSingleArea.watch⟩, ⟨presenceOverNon3gppUsesItsTrackingArea.watch⟩, ⟨sdStandsForItsRanges.watch⟩]
  scenario := courseOfValue 1 missingTrackingAreaHasAReservedCode.respected ++
    courseOfValue 2 satelliteLocationHasTheDerivedArea.respected ++
    courseOfValue 3 forbiddenAreasAreLeftOut.respected ++
    courseOfValue 4 placeIsAPointWithACircle.respected ++
    courseOfValue 5 presenceAreaHasANumberOfItsSort.respected ++
    courseOfValue 6 presenceIsToldForTheSingleArea.respected ++
    courseOfValue 7 presenceOverNon3gppUsesItsTrackingArea.respected ++
    courseOfValue 8 sdStandsForItsRanges.respected
  together := Or.inr (by decide +kernel)

def networkUse1Subject : Subject where
  title := "5G common data: use of the values about the network, 1"
  members := [⟨networkFlagsAreUnderstood.watch⟩, ⟨absenceIsUnderstood.watch⟩, ⟨requiredProtectionApplies.watch⟩, ⟨preferredProtectionShouldApply.watch⟩, ⟨unneededProtectionDoesNotApply.watch⟩, ⟨markedPartsOfALocationAreIgnored.watch⟩, ⟨otherPartsOfALocationCount.watch⟩, ⟨mutedEventsAreKept.watch⟩, ⟨exceptionsShouldFollowTheInstructions.watch⟩, ⟨sliceValuesAreFollowed.watch⟩, ⟨trafficValuesAreFollowed.watch⟩, ⟨cagPeriodsAreFollowed.watch⟩]
  scenario := courseOfConclusion 1 networkFlagsAreUnderstood.respected ++
    courseOfConclusion 2 absenceIsUnderstood.respected ++
    courseOfDeed 3 requiredProtectionApplies.respected ++
    courseOfDeed 4 preferredProtectionShouldApply.respected ++
    courseOfDeed 5 unneededProtectionDoesNotApply.respected ++
    courseOfDeed 6 markedPartsOfALocationAreIgnored.respected ++
    courseOfDeed 7 otherPartsOfALocationCount.respected ++
    courseOfDeed 8 mutedEventsAreKept.respected ++
    courseOfDeed 9 exceptionsShouldFollowTheInstructions.respected ++
    courseOfDeed 10 sliceValuesAreFollowed.respected ++
    courseOfDeed 11 trafficValuesAreFollowed.respected ++
    courseOfDeed 12 cagPeriodsAreFollowed.respected
  together := Or.inr (by decide +kernel)

def networkUse2Subject : Subject where
  title := "5G common data: use of the values about the network, 2"
  members := [⟨cagListFollowsItsOperation.watch⟩, ⟨periodFollowsTheLoad.watch⟩, ⟨extendedSliceCoversItsSlices.watch⟩]
  scenario := courseOfConclusion 1 cagListFollowsItsOperation.respected ++
    courseOfConclusion 2 periodFollowsTheLoad.respected ++
    courseOfConclusion 3 extendedSliceCoversItsSlices.respected
  together := Or.inr (by decide +kernel)

end FiveG.CommonData
