import FiveG.Nssf.SelectionAnswers
import FiveG.Nssf.Notifications
import FiveG.Nssf.Api
import FiveG.Nssf.Decisions

/-! The subjects of the services of the NSSF (29.531). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Nssf
open FiveG.Sbi

def typesSubject : Subject where
  title := "5G NSSF: data types"
  members := [⟨sliceRequestHasItsTypes.watch⟩, ⟨sliceInformationHasItsTypes.watch⟩, ⟨availabilityRequestHasItsTypes.watch⟩, ⟨availabilityInformationHasItsTypes.watch⟩, ⟨allowedNssaiIsBounded.watch⟩]
  scenario := nssfCourseOfMessage 1 sliceRequestHasItsTypes.respected ++ nssfCourseOfMessage 2 sliceInformationHasItsTypes.respected ++ nssfCourseOfMessage 3 availabilityRequestHasItsTypes.respected ++
    nssfCourseOfMessage 4 availabilityInformationHasItsTypes.respected ++ nssfCourseOfMessage 5 allowedNssaiIsBounded.respected
  together := Or.inr (by decide +kernel)

def selectionRequestsSubject : Subject where
  title := "5G NSSF: requests for slice information"
  members := [⟨requestNamesItsConsumer.watch⟩, ⟨procedureDecidesTheParameters.watch⟩, ⟨conditionalSliceAttributesAreGiven.watch⟩, ⟨selectionRequestSaysSomething.watch⟩, ⟨mappingRequestHasBothParts.watch⟩,
    ⟨optionalSliceAttributesMayBeGiven.watch⟩, ⟨optionalSliceAttributesStayInTheirCase.watch⟩, ⟨sliceRequestIsTrue.watch⟩, ⟨roamingIsIndicated.watch⟩, ⟨indicationsAreTrue.watch⟩, ⟨mappingCoversTheSlicesOfTheRequest.watch⟩]
  scenario := nssfCourseOfMessage 1 requestNamesItsConsumer.respected ++ nssfCourseOfMessage 2 procedureDecidesTheParameters.respected ++ nssfCourseOfMessage 3 conditionalSliceAttributesAreGiven.respected ++
    nssfCourseOfMessage 4 selectionRequestSaysSomething.respected ++ nssfCourseOfMessage 5 mappingRequestHasBothParts.respected ++ nssfCourseOfMessage 6 optionalSliceAttributesMayBeGiven.respected ++
    nssfCourseOfMessage 7 optionalSliceAttributesStayInTheirCase.respected ++ nssfCourseOfMessage 8 sliceRequestIsTrue.respected ++ nssfCourseOfMessage 9 roamingIsIndicated.respected ++
    nssfCourseOfMessage 10 indicationsAreTrue.respected ++ nssfCourseOfMessage 11 mappingCoversTheSlicesOfTheRequest.respected
  together := Or.inr (by decide +kernel)

def selectionAnswersSubject : Subject where
  title := "5G NSSF: slice information"
  members := [⟨conditionalAttributesOfTheAnswerAreGiven.watch⟩, ⟨selectionAnswerNamesTheAmfs.watch⟩, ⟨reallocationNeedsTheAmfSet.watch⟩, ⟨mappingAnswerHasNoAmf.watch⟩, ⟨optionalAttributesOfTheAnswerMayBeGiven.watch⟩,
    ⟨optionalAttributesOfTheAnswerStayInTheirCase.watch⟩, ⟨attributesDoNotCrowdEachOther.watch⟩, ⟨managementUriGoesWithTheDiscoveryUri.watch⟩, ⟨nrfUrisAreOfTheirService.watch⟩, ⟨mappingAnswersEachSlice.watch⟩,
    ⟨nwdafGetsTheInstances.watch⟩, ⟨allowedSlicesShareAGroup.watch⟩, ⟨allowedNssaiMayHaveOtherSlices.watch⟩, ⟨sliceInformationIsTrue.watch⟩, ⟨mappingsAreTrue.watch⟩, ⟨homeInstanceIsPassedOn.watch⟩, ⟨nsagOnlyForUesThatSupportIt.watch⟩]
  scenario := nssfCourseOfMessage 1 conditionalAttributesOfTheAnswerAreGiven.respected ++ nssfCourseOfMessage 2 selectionAnswerNamesTheAmfs.respected ++ nssfCourseOfMessage 3 reallocationNeedsTheAmfSet.respected ++
    nssfCourseOfMessage 4 mappingAnswerHasNoAmf.respected ++ nssfCourseOfMessage 5 optionalAttributesOfTheAnswerMayBeGiven.respected ++ nssfCourseOfMessage 6 optionalAttributesOfTheAnswerStayInTheirCase.respected ++
    nssfCourseOfMessage 7 attributesDoNotCrowdEachOther.respected ++ nssfCourseOfMessage 8 managementUriGoesWithTheDiscoveryUri.respected ++ nssfCourseOfMessage 9 nrfUrisAreOfTheirService.respected ++
    nssfCourseOfMessage 10 mappingAnswersEachSlice.respected ++ nssfCourseOfMessage 11 nwdafGetsTheInstances.respected ++ nssfCourseOfMessage 12 allowedSlicesShareAGroup.respected ++
    nssfCourseOfMessage 13 allowedNssaiMayHaveOtherSlices.respected ++ nssfCourseOfMessage 14 sliceInformationIsTrue.respected ++ nssfCourseOfMessage 15 mappingsAreTrue.respected ++
    nssfCourseOfMessage 16 homeInstanceIsPassedOn.respected ++ nssfCourseOfMessage 17 nsagOnlyForUesThatSupportIt.respected
  together := Or.inr (by decide +kernel)

def availabilityRequestsSubject : Subject where
  title := "5G NSSF: availability information and subscriptions"
  members := [⟨subscriptionHasWhatItsEventsNeed.watch⟩, ⟨instanceSubscriptionSaysWhatToWatch.watch⟩, ⟨subscriptionNamesTheEventsWanted.watch⟩, ⟨emptyTaiListNeedsAnotherWay.watch⟩, ⟨emptyListMeansAll.watch⟩, ⟨wholeAmfSetIsIndicated.watch⟩,
    ⟨patchKeepsTheEvent.watch⟩, ⟨patchMayEmptyTheTaiList.watch⟩, ⟨emptyTaiListPatchNeedsTheFeature.watch⟩, ⟨optionalAvailabilityAttributesMayBeGiven.watch⟩, ⟨optionalAvailabilityAttributesStayInTheirCase.watch⟩,
    ⟨availabilityRequestIsTrue.watch⟩, ⟨areaIsNotListedTwice.watch⟩, ⟨rangeMayCoverTheArea.watch⟩, ⟨restrictionsComeFromTheNssf.watch⟩]
  scenario := nssfCourseOfMessage 1 subscriptionHasWhatItsEventsNeed.respected ++ nssfCourseOfMessage 2 instanceSubscriptionSaysWhatToWatch.respected ++ nssfCourseOfMessage 3 subscriptionNamesTheEventsWanted.respected ++
    nssfCourseOfMessage 4 emptyTaiListNeedsAnotherWay.respected ++ nssfCourseOfMessage 5 emptyListMeansAll.respected ++ nssfCourseOfMessage 6 wholeAmfSetIsIndicated.respected ++ nssfCourseOfMessage 7 patchKeepsTheEvent.respected ++
    nssfCourseOfMessage 8 patchMayEmptyTheTaiList.respected ++ nssfCourseOfMessage 9 emptyTaiListPatchNeedsTheFeature.respected ++ nssfCourseOfMessage 10 optionalAvailabilityAttributesMayBeGiven.respected ++
    nssfCourseOfMessage 11 optionalAvailabilityAttributesStayInTheirCase.respected ++ nssfCourseOfMessage 12 availabilityRequestIsTrue.respected ++ nssfCourseOfMessage 13 areaIsNotListedTwice.respected ++
    nssfCourseOfMessage 14 rangeMayCoverTheArea.respected ++ nssfCourseOfMessage 15 restrictionsComeFromTheNssf.respected
  together := Or.inr (by decide +kernel)

def availabilityAnswersSubject : Subject where
  title := "5G NSSF: answers on availability and subscriptions"
  members := [⟨authorizedAvailabilityIsTrue.watch⟩, ⟨areaWithoutSlicesIsLeftOut.watch⟩, ⟨authorizedDataMayHaveMore.watch⟩, ⟨nsagMayBeLimitedToAreas.watch⟩, ⟨createdSubscriptionIsAtItsUri.watch⟩, ⟨neededExpiryIsGiven.watch⟩,
    ⟨optionalSubscriptionDataMayBeGiven.watch⟩, ⟨optionalSubscriptionDataStayInTheirCase.watch⟩, ⟨acceptedEventsAreTrue.watch⟩]
  scenario := nssfCourseOfMessage 1 authorizedAvailabilityIsTrue.respected ++ nssfCourseOfMessage 2 areaWithoutSlicesIsLeftOut.respected ++ nssfCourseOfMessage 3 authorizedDataMayHaveMore.respected ++
    nssfCourseOfMessage 4 nsagMayBeLimitedToAreas.respected ++ nssfCourseOfMessage 5 createdSubscriptionIsAtItsUri.respected ++ nssfCourseOfMessage 6 neededExpiryIsGiven.respected ++
    nssfCourseOfMessage 7 optionalSubscriptionDataMayBeGiven.respected ++ nssfCourseOfMessage 8 optionalSubscriptionDataStayInTheirCase.respected ++ nssfCourseOfMessage 9 acceptedEventsAreTrue.respected
  together := Or.inr (by decide +kernel)

def noticesSubject : Subject where
  title := "5G NSSF: notifications"
  members := [⟨noticeHasThePartOfItsEvent.watch⟩, ⟨noticeStaysInTheSubscription.watch⟩, ⟨noticeNamesItsSubscription.watch⟩, ⟨noticeIsTrue.watch⟩, ⟨replacementSaysTheStatus.watch⟩, ⟨replacementGivesTheAlternative.watch⟩,
    ⟨homeReplacementNamesThePlmn.watch⟩, ⟨endOfReplacementIsExplained.watch⟩, ⟨mitigationMayBeGiven.watch⟩, ⟨nothingAuthorizedIsAnEmptyArray.watch⟩, ⟨emptyArrayIsForEanan.watch⟩]
  scenario := nssfCourseOfMessage 1 noticeHasThePartOfItsEvent.respected ++ nssfCourseOfMessage 2 noticeStaysInTheSubscription.respected ++ nssfCourseOfMessage 3 noticeNamesItsSubscription.respected ++
    nssfCourseOfMessage 4 noticeIsTrue.respected ++ nssfCourseOfMessage 5 replacementSaysTheStatus.respected ++ nssfCourseOfMessage 6 replacementGivesTheAlternative.respected ++
    nssfCourseOfMessage 7 homeReplacementNamesThePlmn.respected ++ nssfCourseOfMessage 8 endOfReplacementIsExplained.respected ++ nssfCourseOfMessage 9 mitigationMayBeGiven.respected ++
    nssfCourseOfMessage 10 nothingAuthorizedIsAnEmptyArray.respected ++ nssfCourseOfMessage 11 emptyArrayIsForEanan.respected
  together := Or.inr (by decide +kernel)

def methodsAndCodesSubject : Subject where
  title := "5G NSSF: methods, status codes and errors"
  members := [⟨operationsHaveTheirMethodAndUri.watch⟩, ⟨apiVersionIsTheOneOfTheApi.watch⟩, ⟨subscriptionIsAddressedByItsId.watch⟩, ⟨someMessagesHaveNoBody.watch⟩, ⟨successHasTheCodeOfItsOperation.watch⟩, ⟨reasonHasItsCode.watch⟩,
    ⟨causeOfARefusalIsGiven.watch⟩, ⟨causeOfAFailureMayBeGiven.watch⟩, ⟨applicationErrorMeansWhatItSays.watch⟩, ⟨commonErrorsMayBeUsed.watch⟩, ⟨failureHasAListedCode.watch⟩]
  scenario := nssfCourseOfMessage 1 operationsHaveTheirMethodAndUri.respected ++ nssfCourseOfMessage 2 apiVersionIsTheOneOfTheApi.respected ++ nssfCourseOfMessage 3 subscriptionIsAddressedByItsId.respected ++
    nssfCourseOfMessage 4 someMessagesHaveNoBody.respected ++ nssfCourseOfMessage 5 successHasTheCodeOfItsOperation.respected ++ nssfCourseOfMessage 6 reasonHasItsCode.respected ++
    nssfCourseOfMessage 7 causeOfARefusalIsGiven.respected ++ nssfCourseOfMessage 8 causeOfAFailureMayBeGiven.respected ++ nssfCourseOfMessage 9 applicationErrorMeansWhatItSays.respected ++
    nssfCourseOfMessage 10 commonErrorsMayBeUsed.respected ++ nssfCourseOfMessage 11 failureHasAListedCode.respected
  together := Or.inr (by decide +kernel)

def redirectionsAndHeadersSubject : Subject where
  title := "5G NSSF: redirections, headers and features told"
  members := [⟨redirectionMayBeUsed.watch⟩, ⟨redirectionGivesAnotherUri.watch⟩, ⟨newNssfIsNamed.watch⟩, ⟨newTargetMayBeNamed.watch⟩, ⟨relayMayInsertTheRedirection.watch⟩, ⟨optionsTellTheEncodings.watch⟩, ⟨contentEncodingMayBeUsed.watch⟩,
    ⟨putAnswerMayTellTheEncodings.watch⟩, ⟨bodiesHaveTheirMediaType.watch⟩, ⟨nssfFeaturesAreTold.watch⟩, ⟨attributesNeedTheirFeature.watch⟩]
  scenario := nssfCourseOfMessage 1 redirectionMayBeUsed.respected ++ nssfCourseOfMessage 2 redirectionGivesAnotherUri.respected ++ nssfCourseOfMessage 3 newNssfIsNamed.respected ++ nssfCourseOfMessage 4 newTargetMayBeNamed.respected ++
    nssfCourseOfMessage 5 relayMayInsertTheRedirection.respected ++ nssfCourseOfMessage 6 optionsTellTheEncodings.respected ++ nssfCourseOfMessage 7 contentEncodingMayBeUsed.respected ++
    nssfCourseOfMessage 8 putAnswerMayTellTheEncodings.respected ++ nssfCourseOfMessage 9 bodiesHaveTheirMediaType.respected ++ nssfCourseOfMessage 10 nssfFeaturesAreTold.respected ++
    nssfCourseOfMessage 11 attributesNeedTheirFeature.respected
  together := Or.inr (by decide +kernel)

def apiSupportSubject : Subject where
  title := "5G NSSF: what the APIs require"
  members := [⟨nssfContentTypesAreSupported.watch⟩, ⟨nssfShouldSupportGzip.watch⟩, ⟨commonHttpClausesAreFollowed.watch⟩, ⟨tokenIsObtainedFirst.watch⟩, ⟨extendedRedirectionIsSupported.watch⟩, ⟨otherNssfFeaturesAreOptional.watch⟩,
    ⟨supportedFeatureIsCarriedOut.watch⟩, ⟨withoutTheFeatureOldRedirection.watch⟩]
  scenario := nssfCourseOf 1 nssfContentTypesAreSupported.respected ++ nssfCourseOf 2 nssfShouldSupportGzip.respected ++ nssfCourseOf 3 commonHttpClausesAreFollowed.respected ++ nssfCourseOf 4 tokenIsObtainedFirst.respected ++
    nssfCourseOf 5 extendedRedirectionIsSupported.respected ++ nssfCourseOf 6 otherNssfFeaturesAreOptional.respected ++ nssfCourseOf 7 supportedFeatureIsCarriedOut.respected ++ nssfCourseOf 8 withoutTheFeatureOldRedirection.respected
  together := Or.inr (by decide +kernel)

def notificationDecisionsSubject : Subject where
  title := "5G NSSF: notification of events"
  members := [⟨eventsAreNotified.watch⟩, ⟨noticesAreHeldBack.watch⟩, ⟨newDataReplaceTheOld.watch⟩, ⟨emptyArrayRemovesTheOld.watch⟩, ⟨subscriptionIdMayCorrelate.watch⟩]
  scenario := nssfCourseOf 1 eventsAreNotified.respected ++ nssfCourseOf 2 noticesAreHeldBack.respected ++ nssfCourseOf 3 newDataReplaceTheOld.respected ++ nssfCourseOf 4 emptyArrayRemovesTheOld.respected ++
    nssfCourseOf 5 subscriptionIdMayCorrelate.respected
  together := Or.inr (by decide +kernel)

def nodeDecisionsSubject : Subject where
  title := "5G NSSF: decisions of the NSSF and its consumers"
  members := [⟨nssfOffersItsServices.watch⟩, ⟨operationsServeTheirPurpose.watch⟩, ⟨updateMayCarryGroups.watch⟩, ⟨getIsUsedInItsProcedures.watch⟩, ⟨nssfMayBeFoundInTwoWays.watch⟩, ⟨replacementIsSubscribedStepByStep.watch⟩,
    ⟨amfDoesNotSubscribeAtHome.watch⟩, ⟨homeEventsArePassedOn.watch⟩, ⟨nrfMayBeAskedForTheAmfSet.watch⟩, ⟨knownAmfSetIsNotAskedFor.watch⟩, ⟨overloadedSlicesMayBeExcluded.watch⟩, ⟨overloadedSlicesMayBeRejected.watch⟩,
    ⟨configuredSlicesIgnoreTheGroups.watch⟩, ⟨attributesAreUsedForTheirPurpose.watch⟩, ⟨absenceHasItsMeaning.watch⟩, ⟨homePlmnCountsUnlessAllAreRestricted.watch⟩, ⟨acceptedRequestsAreCarriedOut.watch⟩, ⟨expiryTimesAreSpread.watch⟩,
    ⟨expiredSubscriptionIsRenewed.watch⟩, ⟨expiredCopyIsDeleted.watch⟩, ⟨ownSubscriptionMayBeModified.watch⟩, ⟨otherSubscriptionsAreNotModified.watch⟩]
  scenario := nssfCourseOf 1 nssfOffersItsServices.respected ++ nssfCourseOf 2 operationsServeTheirPurpose.respected ++ nssfCourseOf 3 updateMayCarryGroups.respected ++ nssfCourseOf 4 getIsUsedInItsProcedures.respected ++
    nssfCourseOf 5 nssfMayBeFoundInTwoWays.respected ++ nssfCourseOf 6 replacementIsSubscribedStepByStep.respected ++ nssfCourseOf 7 amfDoesNotSubscribeAtHome.respected ++ nssfCourseOf 8 homeEventsArePassedOn.respected ++
    nssfCourseOf 9 nrfMayBeAskedForTheAmfSet.respected ++ nssfCourseOf 10 knownAmfSetIsNotAskedFor.respected ++ nssfCourseOf 11 overloadedSlicesMayBeExcluded.respected ++ nssfCourseOf 12 overloadedSlicesMayBeRejected.respected ++
    nssfCourseOf 13 configuredSlicesIgnoreTheGroups.respected ++ nssfCourseOf 14 attributesAreUsedForTheirPurpose.respected ++ nssfCourseOf 15 absenceHasItsMeaning.respected ++
    nssfCourseOf 16 homePlmnCountsUnlessAllAreRestricted.respected ++ nssfCourseOf 17 acceptedRequestsAreCarriedOut.respected ++ nssfCourseOf 18 expiryTimesAreSpread.respected ++
    nssfCourseOf 19 expiredSubscriptionIsRenewed.respected ++ nssfCourseOf 20 expiredCopyIsDeleted.respected ++ nssfCourseOf 21 ownSubscriptionMayBeModified.respected ++ nssfCourseOf 22 otherSubscriptionsAreNotModified.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nssf
