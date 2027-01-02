import FiveG.Amf.ExposureObjects
import FiveG.Amf.ExposureMeanings
import FiveG.Amf.ExposureNotes
import FiveG.Amf.ExposureDuties

/-! The subjects of the rules on the data types of the event exposure of the AMF. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def objectsOfEventSubscriptionsSubject : Subject where
  title := "5G AMF objects of event subscriptions"
  members := [⟨objectsOfEventSubscriptionsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfEventSubscriptionsAreGiven.watch⟩, ⟨attributesOfEventSubscriptionsStayInTheirCase.watch⟩,
    ⟨attributesOfEventSubscriptionsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfEventSubscriptionsMayBeGiven.watch⟩, ⟨recommendedAttributesOfEventSubscriptionsAreGiven.watch⟩,
    ⟨attributesOfEventSubscriptionsSayWhatIsKnown.watch⟩, ⟨attributesOfEventSubscriptionsKeepTheirBonds.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfEventSubscriptionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfEventSubscriptionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfEventSubscriptionsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfEventSubscriptionsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfEventSubscriptionsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfEventSubscriptionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfEventSubscriptionsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 8 attributesOfEventSubscriptionsKeepTheirBonds.respected
  together := Or.inr (by decide +kernel)

def objectsOfSubscriptionMessagesSubject : Subject where
  title := "5G AMF objects of subscription messages"
  members := [⟨objectsOfSubscriptionMessagesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSubscriptionMessagesAreGiven.watch⟩, ⟨attributesOfSubscriptionMessagesStayInTheirCase.watch⟩,
    ⟨attributesOfSubscriptionMessagesMayBeGivenInTheirCase.watch⟩, ⟨attributesOfSubscriptionMessagesSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfSubscriptionMessagesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSubscriptionMessagesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSubscriptionMessagesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSubscriptionMessagesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfSubscriptionMessagesSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def objectsOfEventReportsSubject : Subject where
  title := "5G AMF objects of event reports"
  members := [⟨objectsOfEventReportsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfEventReportsAreGiven.watch⟩, ⟨attributesOfEventReportsStayInTheirCase.watch⟩,
    ⟨attributesOfEventReportsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfEventReportsMayBeGiven.watch⟩, ⟨recommendedAttributesOfEventReportsAreGiven.watch⟩,
    ⟨attributesOfEventReportsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfEventReportsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfEventReportsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfEventReportsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfEventReportsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfEventReportsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfEventReportsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfEventReportsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def objectsOfStatisticsInReportsSubject : Subject where
  title := "5G AMF objects of statistics in reports"
  members := [⟨objectsOfEventStatisticsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfEventStatisticsAreGiven.watch⟩, ⟨attributesOfEventStatisticsStayInTheirCase.watch⟩,
    ⟨attributesOfEventStatisticsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfEventStatisticsMayBeGiven.watch⟩, ⟨attributesOfEventStatisticsSayWhatIsKnown.watch⟩,
    ⟨attributesOfEventStatisticsKeepTheirBonds.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfEventStatisticsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfEventStatisticsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfEventStatisticsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfEventStatisticsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfEventStatisticsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfEventStatisticsSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfEventStatisticsKeepTheirBonds.respected
  together := Or.inr (by decide +kernel)

def meaningOfFlagsAndAbsentAttributesInEventExposureSubject : Subject where
  title := "5G AMF meaning of flags and absent attributes in event exposure"
  members := [⟨flagsOfEventExposureAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfEventExposureAreReadWithTheirMeaning.watch⟩, ⟨dispersionFlagShouldBeWrittenWithItsMeaning.watch⟩,
    ⟨dispersionFlagShouldBeReadWithItsMeaning.watch⟩, ⟨absencesInEventExposureHaveTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 flagsOfEventExposureAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 flagsOfEventExposureAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 dispersionFlagShouldBeWrittenWithItsMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 4 dispersionFlagShouldBeReadWithItsMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 absencesInEventExposureHaveTheirMeaning.respected
  together := Or.inr (by decide +kernel)

def meaningOfEnumerationsInEventExposureSubject : Subject where
  title := "5G AMF meaning of enumerations in event exposure"
  members := [⟨valuesOfEventSubscriptionsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfEventSubscriptionsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfEventSubscriptionsAreInTheirTable.watch⟩,
    ⟨valuesOfEventReportsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfEventReportsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfEventReportsAreInTheirTable.watch⟩, ⟨amfSendsNoMissingUserState.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfEventSubscriptionsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 2 valuesOfEventSubscriptionsAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 3 valuesOfEventSubscriptionsAreInTheirTable.respected ++
    SmPolicy.courseOfPolicyValue 4 valuesOfEventReportsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 5 valuesOfEventReportsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 6 valuesOfEventReportsAreInTheirTable.respected ++ SmPolicy.courseOfPolicyValue 7 amfSendsNoMissingUserState.respected
  together := Or.inr (by decide +kernel)

def notesOnTheUEsOfAnEventSubscriptionSubject : Subject where
  title := "5G AMF notes on the UEs of an event subscription"
  members := [⟨valuesDueInEventExposureAreGiven.watch⟩, ⟨subscriptionNamesOneTarget.watch⟩, ⟨subscriptionHasOneIdentityOfTheUe.watch⟩, ⟨sliceMappingIsSubscribedForAnyUe.watch⟩,
    ⟨targetAreaIsNamedInOneWay.watch⟩, ⟨mappingOfAllAreasSaysAnyArea.watch⟩, ⟨severalAreasArePresenceReportingAreas.watch⟩, ⟨mapOfPresenceAreasIsKeyedByThem.watch⟩,
    ⟨subscribedPresenceAreasHaveNoState.watch⟩, ⟨ueSpecificPresenceAreaIsDescribed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesDueInEventExposureAreGiven.respected ++ SmPolicy.courseOfPolicyValue 2 subscriptionNamesOneTarget.respected ++
    SmPolicy.courseOfPolicyValue 3 subscriptionHasOneIdentityOfTheUe.respected ++ SmPolicy.courseOfPolicyValue 4 sliceMappingIsSubscribedForAnyUe.respected ++
    SmPolicy.courseOfPolicyValue 5 targetAreaIsNamedInOneWay.respected ++ SmPolicy.courseOfPolicyValue 6 mappingOfAllAreasSaysAnyArea.respected ++
    SmPolicy.courseOfPolicyValue 7 severalAreasArePresenceReportingAreas.respected ++ SmPolicy.courseOfPolicyValue 8 mapOfPresenceAreasIsKeyedByThem.respected ++
    SmPolicy.courseOfPolicyValue 9 subscribedPresenceAreasHaveNoState.respected ++ SmPolicy.courseOfPolicyValue 10 ueSpecificPresenceAreaIsDescribed.respected
  together := Or.inr (by decide +kernel)

def notesOnTheEventsOfASubscriptionSubject : Subject where
  title := "5G AMF notes on the events of a subscription"
  members := [⟨setOfPresenceAreasHasItsIdentities.watch⟩, ⟨trendsOfTheLocationHaveTheirFilters.watch⟩, ⟨transactionsAreWantedInOneWay.watch⟩, ⟨currentLocationIsNotAskedForAtOnce.watch⟩,
    ⟨newSubscriptionCountsItsReportsInOnePlace.watch⟩, ⟨transferredSubscriptionTellsItsNumbers.watch⟩, ⟨oneReportInTheAnswerEndsTheSubscription.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 setOfPresenceAreasHasItsIdentities.respected ++ SmPolicy.courseOfPolicyValue 2 trendsOfTheLocationHaveTheirFilters.respected ++
    SmPolicy.courseOfPolicyValue 3 transactionsAreWantedInOneWay.respected ++ SmPolicy.courseOfPolicyValue 4 currentLocationIsNotAskedForAtOnce.respected ++
    SmPolicy.courseOfPolicyValue 5 newSubscriptionCountsItsReportsInOnePlace.respected ++ SmPolicy.courseOfPolicyValue 6 transferredSubscriptionTellsItsNumbers.respected ++
    SmPolicy.courseOfPolicyValue 7 oneReportInTheAnswerEndsTheSubscription.respected
  together := Or.inr (by decide +kernel)

def notesOnEventsWithANumberOfReportsOfTheirOwnSubject : Subject where
  title := "5G AMF notes on events with a number of reports of their own"
  members := [⟨eventsOfANewSubscriptionHaveTheSameNumber.watch⟩, ⟨optionsPrevailOnTheNumberOfReports.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 eventsOfANewSubscriptionHaveTheSameNumber.respected ++ SmPolicy.courseOfPolicyConclusion 2 optionsPrevailOnTheNumberOfReports.respected
  together := Or.inr (by decide +kernel)

def notesOnTheChangeOfAnEventSubscriptionSubject : Subject where
  title := "5G AMF notes on the change of an event subscription"
  members := [⟨newEventIsOnlyAdded.watch⟩, ⟨changeLeadsToItsPlace.watch⟩, ⟨changeOfAnOptionLeadsToIt.watch⟩, ⟨changeNeedsItsFeature.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 newEventIsOnlyAdded.respected ++ SmPolicy.courseOfPolicyValue 2 changeLeadsToItsPlace.respected ++
    SmPolicy.courseOfPolicyValue 3 changeOfAnOptionLeadsToIt.respected ++ SmPolicy.courseOfPolicyValue 4 changeNeedsItsFeature.respected
  together := Or.inr (by decide +kernel)

def notesOnEventReportsSubject : Subject where
  title := "5G AMF notes on event reports"
  members := [⟨reportOfANewSubscriptionIsActive.watch⟩, ⟨identityOfASubscriptionIsItsUri.watch⟩, ⟨reportNamesItsUe.watch⟩, ⟨emptyAreaIsReportedAsSubscribed.watch⟩,
    ⟨reportOnASetNamesTheSingleArea.watch⟩, ⟨locationTrendsGoFromLongToShort.watch⟩, ⟨locationIsOfOneKind.watch⟩, ⟨eventNotificationGivesTheCorrelationBack.watch⟩,
    ⟨requestsAreCountedFromTheReport.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 reportOfANewSubscriptionIsActive.respected ++ SmPolicy.courseOfPolicyValue 2 identityOfASubscriptionIsItsUri.respected ++
    SmPolicy.courseOfPolicyValue 3 reportNamesItsUe.respected ++ SmPolicy.courseOfPolicyValue 4 emptyAreaIsReportedAsSubscribed.respected ++
    SmPolicy.courseOfPolicyValue 5 reportOnASetNamesTheSingleArea.respected ++ SmPolicy.courseOfPolicyValue 6 locationTrendsGoFromLongToShort.respected ++
    SmPolicy.courseOfPolicyValue 7 locationIsOfOneKind.respected ++ courseOfAmfMessage 8 eventNotificationGivesTheCorrelationBack.respected ++
    SmPolicy.courseOfPolicyConclusion 9 requestsAreCountedFromTheReport.respected
  together := Or.inr (by decide +kernel)

def reportsThatASubscriptionCallsForSubject : Subject where
  title := "5G AMF reports that a subscription calls for"
  members := [⟨eventsAreReportedAsAsked.watch⟩, ⟨otherChangesOfLocationShouldBeReported.watch⟩, ⟨triggerSaysHowLongToReport.watch⟩, ⟨oneTimeEventIsNotReportedAgain.watch⟩,
    ⟨eventsAreNotReportedOutOfPlace.watch⟩, ⟨identitiesMayBeKeptOutOfReports.watch⟩, ⟨areaMayBeAdjusted.watch⟩, ⟨areaStaysAsItIs.watch⟩]
  scenario := courseOfAmfDeed 1 eventsAreReportedAsAsked.respected ++ courseOfAmfDeed 2 otherChangesOfLocationShouldBeReported.respected ++ courseOfAmfDeed 3 triggerSaysHowLongToReport.respected ++
    courseOfAmfDeed 4 oneTimeEventIsNotReportedAgain.respected ++ courseOfAmfDeed 5 eventsAreNotReportedOutOfPlace.respected ++ courseOfAmfDeed 6 identitiesMayBeKeptOutOfReports.respected ++
    courseOfAmfDeed 7 areaMayBeAdjusted.respected ++ courseOfAmfDeed 8 areaStaysAsItIs.respected
  together := Or.inr (by decide +kernel)

def handlingOfAnEventSubscriptionSubject : Subject where
  title := "5G AMF handling of an event subscription"
  members := [⟨optionsApplyToEachEventAndMember.watch⟩, ⟨subscriptionIsHandledAsItSays.watch⟩, ⟨subscriptionIsNotMishandled.watch⟩, ⟨transferredSubscriptionMayBeRefused.watch⟩,
    ⟨consumerKeepsItsCorrelationIdentities.watch⟩, ⟨correlationIdentityIsNotReused.watch⟩, ⟨expectedAvailabilityMayOrderMessages.watch⟩]
  scenario := courseOfAmfDeed 1 optionsApplyToEachEventAndMember.respected ++ courseOfAmfDeed 2 subscriptionIsHandledAsItSays.respected ++ courseOfAmfDeed 3 subscriptionIsNotMishandled.respected ++
    courseOfAmfDeed 4 transferredSubscriptionMayBeRefused.respected ++ courseOfAmfDeed 5 consumerKeepsItsCorrelationIdentities.respected ++
    courseOfAmfDeed 6 correlationIdentityIsNotReused.respected ++ courseOfAmfDeed 7 expectedAvailabilityMayOrderMessages.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
