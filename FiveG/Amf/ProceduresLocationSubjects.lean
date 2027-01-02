import FiveG.Amf.ProceduresLocation

/-! The subjects of the rules of `FiveG/Amf/ProceduresLocation.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def positioningSubject : Subject where
  title := "5G AMF procedures: location of a UE"
  members := [⟨locationIsAskedForInItsProcedures.watch⟩, ⟨unwantedLocationReportsAreCancelled.watch⟩, ⟨locationRequestsHaveTheirMethodAndUri.watch⟩, ⟨lmfIsAskedForTheLocation.watch⟩,
    ⟨locationRequestMayHaveItsOptions.watch⟩, ⟨wantedLocationEventsHaveTheirUri.watch⟩, ⟨severalLocationsMayBeAskedFor.watch⟩, ⟨singleLocationHasNoIntermediateOnes.watch⟩,
    ⟨locationSuccessHasItsCode.watch⟩, ⟨deferredLocationHasNoContent.watch⟩, ⟨locationAnswerMayHaveItsResults.watch⟩, ⟨locationAnswerNamesWhatFollows.watch⟩,
    ⟨directReportIsNotToldInVain.watch⟩, ⟨missingLmfShouldBeTold.watch⟩, ⟨missingLmfIsNotToldOtherwise.watch⟩, ⟨failedLocationRequestHasAListedCode.watch⟩,
    ⟨failedLocationRequestIsExplained.watch⟩]
  scenario := courseOfAmfDeed 1 locationIsAskedForInItsProcedures.respected ++ courseOfAmfDeed 2 unwantedLocationReportsAreCancelled.respected ++
    courseOfAmfMessage 3 locationRequestsHaveTheirMethodAndUri.respected ++ courseOfAmfDeed 4 lmfIsAskedForTheLocation.respected ++ courseOfAmfMessage 5 locationRequestMayHaveItsOptions.respected ++
    courseOfAmfMessage 6 wantedLocationEventsHaveTheirUri.respected ++ courseOfAmfMessage 7 severalLocationsMayBeAskedFor.respected ++
    courseOfAmfMessage 8 singleLocationHasNoIntermediateOnes.respected ++ courseOfAmfMessage 9 locationSuccessHasItsCode.respected ++ courseOfAmfMessage 10 deferredLocationHasNoContent.respected ++
    courseOfAmfMessage 11 locationAnswerMayHaveItsResults.respected ++ courseOfAmfMessage 12 locationAnswerNamesWhatFollows.respected ++ courseOfAmfMessage 13 directReportIsNotToldInVain.respected ++
    courseOfAmfMessage 14 missingLmfShouldBeTold.respected ++ courseOfAmfMessage 15 missingLmfIsNotToldOtherwise.respected ++ courseOfAmfMessage 16 failedLocationRequestHasAListedCode.respected ++
    courseOfAmfMessage 17 failedLocationRequestIsExplained.respected
  together := Or.inr (by decide +kernel)

def locationNoticeSubject : Subject where
  title := "5G AMF procedures: events of a location"
  members := [⟨locationEventsAreNotified.watch⟩, ⟨regulatoryEventsHaveTheirUri.watch⟩, ⟨deferredEventsGoToTheUriGiven.watch⟩, ⟨locationNoticeNamesItsEventAndUe.watch⟩, ⟨locationNoticeMayHaveMore.watch⟩,
    ⟨periodicEstimatesAreMarked.watch⟩, ⟨otherEstimatesAreNotMarked.watch⟩]
  scenario := courseOfAmfDeed 1 locationEventsAreNotified.respected ++ courseOfAmfDeed 2 regulatoryEventsHaveTheirUri.respected ++ courseOfAmfMessage 3 deferredEventsGoToTheUriGiven.respected ++
    courseOfAmfMessage 4 locationNoticeNamesItsEventAndUe.respected ++ courseOfAmfMessage 5 locationNoticeMayHaveMore.respected ++ courseOfAmfMessage 6 periodicEstimatesAreMarked.respected ++
    courseOfAmfMessage 7 otherEstimatesAreNotMarked.respected
  together := Or.inr (by decide +kernel)

def networkLocationSubject : Subject where
  title := "5G AMF procedures: what the network knows of the location"
  members := [⟨locationInformationIsNamed.watch⟩, ⟨currentLocationIsAskedFor.watch⟩, ⟨locationInformationSuccessHasItsCode.watch⟩, ⟨locationInformationIsGiven.watch⟩, ⟨currentLocationIsLookedFor.watch⟩,
    ⟨locationSaysIfItIsCurrent.watch⟩, ⟨otherAccessLocationIsGiven.watch⟩, ⟨cancellationNamesItsReports.watch⟩, ⟨cancellationHasNoContent.watch⟩,
    ⟨networkMeasurementsAreCancelledWithoutTheUe.watch⟩]
  scenario := courseOfAmfMessage 1 locationInformationIsNamed.respected ++ courseOfAmfMessage 2 currentLocationIsAskedFor.respected ++ courseOfAmfMessage 3 locationInformationSuccessHasItsCode.respected ++
    courseOfAmfMessage 4 locationInformationIsGiven.respected ++ courseOfAmfDeed 5 currentLocationIsLookedFor.respected ++ courseOfAmfMessage 6 locationSaysIfItIsCurrent.respected ++
    courseOfAmfMessage 7 otherAccessLocationIsGiven.respected ++ courseOfAmfMessage 8 cancellationNamesItsReports.respected ++ courseOfAmfMessage 9 cancellationHasNoContent.respected ++
    courseOfAmfDeed 10 networkMeasurementsAreCancelledWithoutTheUe.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
